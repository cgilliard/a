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
}

impl Last {
	pub(super) fn new(reorg: u32, first: &Header) -> Arc<Mutex<Self>> {
		let last = Mutex::new(Self {
			reorg,
			tip: None,
			swaps: 0,
			headers: vec![*first; reorg as usize + 1],
			ids: vec![first.id(); reorg as usize + 1],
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
	}

	fn place(&self, height: u32) -> usize {
		height as usize % self.headers.len()
	}

	/// The height of the header whose id is `tip`, if it's one of these; and the
	/// lowest there is here. A batch from `first` of the chain to it has to be
	/// one there is.
	fn batch_to(&self, tip: &Hash, first: u32) -> Option<(u32, u32)> {
		let ours = self.tip?;
		let at = self.ids.iter().position(|id| id == tip)?;
		let height = self.headers[at].height;
		// (A place not yet filled, of a chain shorter than `reorg`, holds the
		// first header, whose id is found where the first header is. One
		// undone, of such a chain, is still at its place.)
		let lowest = ours.saturating_sub(self.reorg);
		let there = (lowest..=ours).contains(&height);
		(there && first.is_multiple_of(packet::BATCH) && first < height).then_some((height, lowest))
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

	/// Whether the block of the header at `height` whose id is `id` is kept:
	/// of any branch. It reads only the pages that say which are.
	pub fn has_block(&mut self, height: u32, id: &Hash) -> Result<bool, Error> {
		let kept = self.blocks.view()?.get(height, id)?;
		Ok(kept.is_some_and(|kept| kept.block))
	}

	/// The block of the header at `height` whose id is `id`, of any branch,
	/// read into the front of `buf` (room for `block_bytes::MOST`): how many
	/// bytes, if it's kept.
	pub fn block(
		&mut self,
		height: u32,
		id: &Hash,
		buf: &mut [u8],
	) -> Result<Option<usize>, Error> {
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
	/// one of the best chain's last headers, or has no such batch.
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
			*line = last.headers[last.place(height)].to_bytes();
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
