//! Reading the chain on another thread, while blocks are applied to it: what a
//! node serves of it.
//!
//! The blocks and the state are read by views of their files (see
//! `page_file`), each the chain as it was after some block. So are the final
//! headers, which never change once they're there. The last ones, which a reorg
//! may change, are in a copy of the store's ([`Last`]): it's locked only to
//! change it, or to copy some of it out.
//!
//! What a reader finds may be a block behind, or be gone by the time it reads
//! it. So it finds nothing then, which is what it would have found a moment
//! later.
//!
//! A block that's yet to be applied may be there too, after the tip ([`Ahead`]):
//! it's read from memory, and the chain to it is the tip's with it.

use super::{Store, serves};
use crate::blocks;
use crate::domain::Hash;
use crate::error::Error;
use crate::header::{self, Header};
use crate::headers;
use crate::packet;
use crate::page_file::Disk;
use crate::state;
use crate::state_unit::{self, Unit, UnitRoom};
use std::fs::File;
use std::sync::{Arc, Mutex};

/// The chain's last headers, from `reorg` below the tip.
pub(super) struct Last {
	/// How deep a reorg can be.
	reorg: u32,
	/// The tip's height; none while another chain is put in this one's place,
	/// with the final headers changing too.
	tip: Option<u32>,
	/// How many times one was.
	swaps: u64,
	/// Each at its height modulo `reorg + 1`, and its id.
	headers: Vec<Header>,
	ids: Vec<Hash>,
	/// The blocks after the tip that are yet to be applied, each after the one
	/// before it: at most [`AHEAD`].
	pub(super) ahead: Vec<Coming>,
}

/// The most blocks after the tip that are read before they're applied. (More come
/// at once only as a node catches up, when nobody waits for them.)
pub const AHEAD: usize = 4;

/// A block yet to be applied.
pub(super) struct Coming {
	header: Header,
	id: Hash,
	block: Arc<Vec<u8>>,
}

impl Last {
	pub(super) fn new(reorg: u32, first: &Header) -> Arc<Mutex<Self>> {
		let last = Mutex::new(Self {
			reorg,
			tip: None,
			swaps: 0,
			headers: vec![*first; reorg as usize + 1],
			ids: vec![first.id(); reorg as usize + 1],
			ahead: Vec::with_capacity(AHEAD),
		});
		// Some systems (macOS) allocate a lock when it's first used: that's now.
		drop(last.lock());
		Arc::new(last)
	}

	/// From here on none is right, nor are the final ones, until
	/// [`Last::all`].
	pub(super) fn swapping(&mut self) {
		self.tip = None;
		self.swaps += 1;
		self.ahead.clear();
	}

	/// The tip is at `height`, and these are all of them.
	pub(super) fn all(&mut self, height: u32, headers: &[Header]) {
		self.headers.copy_from_slice(headers);
		for (id, header) in self.ids.iter_mut().zip(headers) {
			*id = header.id();
		}
		self.tip = Some(height);
	}

	/// The tip is at `height`, and of the others only `header` changed.
	pub(super) fn moved(&mut self, height: u32, header: &Header) {
		let at = self.place(header.height);
		(self.headers[at], self.ids[at]) = (*header, header.id());
		self.tip = Some(height);
		// Of those ahead, the first may be the tip now; and if they don't go on
		// from it, they're of no chain there is.
		let tip = self.ids[self.place(height)];
		if self.ahead.first().is_some_and(|coming| coming.id == tip) {
			self.ahead.remove(0);
		}
		if (self.ahead.first()).is_some_and(|coming| coming.header.before != tip) {
			self.ahead.clear();
		}
	}

	fn place(&self, height: u32) -> usize {
		height as usize % self.headers.len()
	}

	/// The block whose header's id is `id`, of those yet to be applied.
	fn coming(&self, id: &Hash) -> Option<&Coming> {
		self.ahead.iter().find(|coming| coming.id == *id)
	}

	/// The header at `height`, from the lowest there is here to the last ahead.
	fn header(&self, height: u32) -> &Header {
		let ours = self.tip.unwrap_or(height);
		match height.checked_sub(ours + 1) {
			Some(above) => &self.ahead[above as usize].header,
			None => &self.headers[self.place(height)],
		}
	}

	/// The height of the header whose id is `tip`, if it's one of these, or one
	/// ahead; and the lowest there is here. A batch from `first` of the chain to
	/// it has to be one there is.
	fn batch_to(&self, tip: &Hash, first: u32) -> Option<(u32, u32)> {
		let ours = self.tip?;
		// (A place not yet filled, of a chain shorter than `reorg`, holds the
		// first header, whose id is found where the first header is. One
		// undone, of such a chain, is still at its place.)
		let lowest = ours.saturating_sub(self.reorg);
		let height = match self.ids.iter().position(|id| id == tip) {
			Some(at) => Some(self.headers[at].height).filter(|at| (lowest..=ours).contains(at)),
			None => self.coming(tip).map(|coming| coming.header.height),
		}?;
		(first.is_multiple_of(packet::BATCH) && first < height).then_some((height, lowest))
	}
}

/// Where a block is shown to who reads the chain, before it's applied: by the
/// thread that has checked all else of it.
pub struct Ahead(Arc<Mutex<Last>>);

impl Ahead {
	/// `block`, whose header is `header`, can be read from now on: until it no
	/// longer goes on from the tip, or is the tip, and read as any is. False if it
	/// isn't after the tip, nor after the last there is here; or if there's no
	/// room.
	pub fn push(&self, header: &Header, block: &Arc<Vec<u8>>) -> bool {
		let id = header.id();
		let mut last = self.0.lock().unwrap();
		let Some(height) = last.tip else {
			return false;
		};
		let tip = last.ids[last.place(height)];
		if id == tip || last.coming(&id).is_some() {
			return true;
		}
		let (height, before) = match last.ahead.last() {
			Some(coming) => (coming.header.height, coming.id),
			None => (height, tip),
		};
		let after = header.before == before && header.height == height + 1;
		if !after || last.ahead.len() == AHEAD {
			return false;
		}
		last.ahead.push(Coming {
			header: *header,
			id,
			block: Arc::clone(block),
		});
		true
	}

	/// The block `id` can't be read any more, nor those after it.
	pub fn forget(&self, id: &Hash) {
		let mut last = self.0.lock().unwrap();
		if let Some(at) = last.ahead.iter().position(|coming| coming.id == *id) {
			last.ahead.truncate(at);
		}
	}

	/// None can be read any more.
	pub fn clear(&self) {
		self.0.lock().unwrap().ahead.clear();
	}
}

/// What a thread reads the chain by. It has a place in each file's table of
/// readers (`views::READERS`) from when it's made until it's dropped.
pub struct Reader<D: Disk> {
	last: Arc<Mutex<Last>>,
	headers: headers::Reader<D>,
	blocks: blocks::Reader<D>,
	state: state::Reader<D>,
	/// Room for reading a unit of the state.
	room: UnitRoom,
	unit: Vec<u8>,
}

impl<D: Disk> Store<D> {
	/// What another thread reads this chain by. `disks` are its files, opened
	/// once more: the headers', the blocks' and the state's.
	pub fn reader<R: Disk>(&self, (headers, blocks, state): (R, R, R)) -> Reader<R> {
		Reader::new(
			self,
			self.headers.reader(headers),
			self.blocks.reader(blocks),
			self.state.reader(state),
		)
	}

	/// Where this chain's readers are shown a block before it's applied.
	pub fn ahead(&self) -> Ahead {
		Ahead(Arc::clone(&self.last))
	}
}

impl Store<File> {
	/// The same, of its files.
	pub fn file_reader(&self) -> Result<Reader<File>, Error> {
		Ok(Reader::new(
			self,
			self.headers.file_reader()?,
			self.blocks.file_reader()?,
			self.state.file_reader()?,
		))
	}

	/// What another thread follows the chain by: the state after the last block,
	/// and the blocks.
	pub fn followed_by(&self) -> Result<(state::Reader<File>, blocks::Reader<File>), Error> {
		Ok((self.state.file_reader()?, self.blocks.file_reader()?))
	}
}

impl<D: Disk> Reader<D> {
	fn new(
		store: &Store<impl Disk>,
		headers: headers::Reader<D>,
		blocks: blocks::Reader<D>,
		state: state::Reader<D>,
	) -> Self {
		Self {
			last: Arc::clone(&store.last),
			headers,
			blocks,
			state,
			room: UnitRoom::new(),
			unit: state_unit::unit_room(),
		}
	}

	/// The block `id`, if it's one that's yet to be applied. (Looked for before
	/// those kept: by the time it isn't here it's there.)
	fn coming(&self, id: &Hash) -> Option<Arc<Vec<u8>>> {
		let last = self.last.lock().unwrap();
		last.coming(id).map(|coming| Arc::clone(&coming.block))
	}

	/// Whether the block of the header at `height` whose id is `id` is kept, of any
	/// branch, or yet to be applied. It reads only the pages that say which are.
	pub fn has_block(&mut self, height: u32, id: &Hash) -> Result<bool, Error> {
		if self.coming(id).is_some() {
			return Ok(true);
		}
		let kept = self.blocks.view()?.get(height, id)?;
		Ok(kept.is_some_and(|kept| kept.block))
	}

	/// The block of the header at `height` whose id is `id`, of any branch, or yet
	/// to be applied, read into the front of `buf` (room for `block_bytes::MOST`):
	/// how many bytes, if there's one.
	pub fn block(
		&mut self,
		height: u32,
		id: &Hash,
		buf: &mut [u8],
	) -> Result<Option<usize>, Error> {
		if let Some(block) = self.coming(id) {
			buf[..block.len()].copy_from_slice(&block);
			return Ok(Some(block.len()));
		}
		let mut view = self.blocks.view()?;
		Ok(view.block(height, id, buf)?.map(|block| block.len()))
	}

	/// Whether there's a batch from `first` of the chain to `tip`
	/// ([`Reader::batch`]). It reads no disk.
	pub fn has_batch(&self, tip: &Hash, first: u32) -> bool {
		self.last.lock().unwrap().batch_to(tip, first).is_some()
	}

	/// The batch from the height `first` of the chain to `tip`
	/// (`packet::batch_of`), a `GET_HEADERS`', into the front of `out` (room
	/// for `packet::BATCH` headers): how many bytes, or `None` if `tip` isn't
	/// one of the best chain's last headers, nor one after it that's yet to be
	/// applied, or has no such batch.
	pub fn batch(&self, tip: &Hash, first: u32, out: &mut [u8]) -> Result<Option<usize>, Error> {
		let last = self.last.lock().unwrap();
		let Some((height, lowest)) = last.batch_to(tip, first) else {
			return Ok(None);
		};
		let count = packet::batch_of(height, first) as usize;
		let (lines, _) = out.as_chunks_mut::<{ header::BYTES }>();
		// Those below the lowest here are final, so in the file.
		let in_file = (lowest.saturating_sub(first) as usize).min(count);
		let (finals, rest) = lines[..count].split_at_mut(in_file);
		for (line, height) in rest.iter_mut().zip(first + in_file as u32..) {
			*line = last.header(height).to_bytes();
		}
		let swaps = last.swaps;
		drop(last);
		// (None from the file, for a batch above its last header.)
		let read = match finals.is_empty() {
			true => Ok(()),
			false => self.headers.read_run(first, finals.as_flattened_mut()),
		};
		// If another chain was put in its place, they may be of either.
		if self.last.lock().unwrap().swaps != swaps {
			return Ok(None);
		}
		read.map(|()| Some(count * header::BYTES))
	}

	/// Whether the unit `unit` of the state at the sync point whose block's
	/// id is `point` is served: a past of it is kept, and the unit begins
	/// below its next position (the rest are empty, and never asked for).
	pub fn has_unit(&mut self, point: &Hash, unit: Unit) -> Result<bool, Error> {
		let view = self.state.view()?;
		Ok((view.reading().pasts()).any(|past| serves(past, point, unit)))
	}

	/// The unit `unit` of the state at the sync point `point`, into the front
	/// of `buf` (room for `state_unit::MOST`): how many bytes, or `None` if it
	/// isn't served ([`Reader::has_unit`]). Allocates nothing.
	pub fn unit(
		&mut self,
		point: &Hash,
		unit: Unit,
		buf: &mut [u8],
	) -> Result<Option<usize>, Error> {
		let view = self.state.view()?;
		let state = view.reading();
		if !state.pasts().any(|past| serves(past, point, unit)) {
			return Ok(None);
		}
		self.unit.clear();
		state.unit(point, unit, &mut self.room, &mut self.unit)?;
		buf[..self.unit.len()].copy_from_slice(&self.unit);
		Ok(Some(self.unit.len()))
	}
}
