//! `blocks.dat`: the recent headers of every branch and their blocks, by
//! height and id, on a page file (see `page_file`). The final headers are
//! in `headers.dat` (see `headers`); what's here goes as its height passes
//! the horizon ([`Blocks::prune`]).
//!
//! ```text
//! root record's payload, or nothing when just created:
//!    0..4   the lowest height kept
//!    4..8   how many heights the list has
//!    8..24  reference to the list page, or zeros
//! list page: a reference to each height's page, from the lowest, or zeros
//! height page: its headers, each followed by a reference to its block's
//!              list, or zeros before the block has come:
//!              header (236) | block (16)
//! block list: a reference to each of the block's pages, in order
//! block page: the block's bytes, as sent (see `block_bytes`), or a part
//! ```
//!
//! A block is one page: a page is at most 8 MiB (`page_file::MAX_PAGE`),
//! and a block at most about 2 MB. Its list lets it be more, as it is in the
//! unit tests, whose pages are small.
//!
//! Each change is one commit, so after a power cut the file is as before it
//! or after it. The kept heights are a window of [`HEIGHTS`] from the
//! lowest, and a height has at most [`AT_HEIGHT`] headers (one more, and the
//! oldest goes, with its block: [`Blocks::put`]): so all this takes
//! of memory is the list and a height's page (about 50 KB), taken when the
//! file is opened, however long the chain or many its branches.

use crate::block_bytes;
use crate::domain::Hash;
use crate::error::{Error, StoreFileProblem};
use crate::header::{self, Header};
use crate::page_file::{self, Disk, PageFile, PageRef, Transaction, View};
use crate::state::MAX_REORG;
use crate::state_tree::Pages;
use crate::touch;
use std::fs::File;
use std::ops::RangeInclusive;
use std::path::Path;

const MAGIC: &[u8; 8] = b"TABBLOCK";
/// How many heights are kept: those down to the horizon below the tip, and
/// as many above it, for a node catching up.
pub const HEIGHTS: usize = 2 * MAX_REORG;
/// The most headers at one height, of all branches.
pub const AT_HEIGHT: usize = 64;
const ENTRY: usize = header::BYTES + PageRef::SIZE;
/// The most pages a block is.
const PARTS: usize = block_bytes::MOST.div_ceil(page_file::MAX_PAGE);
const ROOT: usize = 24;
const NONE: [u8; PageRef::SIZE] = [0; PageRef::SIZE];
// A block is one page, and a height's page and the list fit in one. (The
// unit tests' pages are smaller.)
#[cfg(not(test))]
const _: () = assert!(PARTS == 1);
const _: () = assert!(AT_HEIGHT * ENTRY <= page_file::MAX_PAGE);
const _: () = assert!(HEIGHTS * PageRef::SIZE <= page_file::MAX_PAGE);

/// Creates an empty `blocks.dat` at `path`, where there's no file yet.
pub fn create(path: &Path) -> Result<(), Error> {
	page_file::create(path, MAGIC)
}

/// Opens `blocks.dat` at `path`.
pub fn open(path: &Path) -> Result<Blocks<File>, Error> {
	Blocks::load(page_file::open(path, MAGIC)?)
}

/// Opens it on `disk`, the file at `path`.
pub fn open_on<D: Disk>(disk: D, path: &Path) -> Result<Blocks<D>, Error> {
	Blocks::load(page_file::open_on(disk, path, MAGIC)?)
}

/// What putting a header did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Put {
	Added,
	/// It was there already.
	There,
}

/// A header kept, and whether its block is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Kept {
	pub header: Header,
	pub block: bool,
}

pub struct Blocks<D: Disk> {
	file: PageFile<D>,
	kept: Heights,
	/// Room for the list a change makes, which becomes the one kept once it's
	/// committed.
	spare: Vec<Option<PageRef>>,
	/// Room for a height's new page.
	new: Vec<u8>,
}

/// What the root record says is kept, and room for reading it: all that
/// reading takes.
struct Heights {
	/// The lowest height kept.
	low: u32,
	/// The page of each height from `low`, or `None`.
	list: Vec<Option<PageRef>>,
	/// The list's own page.
	list_page: Option<PageRef>,
	/// Room for a height's page, or the list's.
	page: Vec<u8>,
	/// Room for a block's list.
	parts: Vec<u8>,
}

/// Room for `len`, in memory that's really there.
fn room<T: Clone>(len: usize, filler: T) -> Vec<T> {
	let mut list = Vec::with_capacity(len);
	touch::vec(&mut list, filler);
	list
}

fn page_ref(bytes: &[u8]) -> Option<PageRef> {
	let bytes: &[u8; PageRef::SIZE] = bytes.try_into().expect("a reference");
	(*bytes != NONE).then(|| PageRef::from_bytes(bytes))
}

fn ref_bytes(page: Option<PageRef>) -> [u8; PageRef::SIZE] {
	page.map_or(NONE, |p| p.to_bytes())
}

impl Heights {
	fn new() -> Self {
		let page_room = (AT_HEIGHT * ENTRY).max(HEIGHTS * PageRef::SIZE);
		let mut heights = Self {
			low: 0,
			list: room(HEIGHTS, None),
			list_page: None,
			page: room(page_room, 0),
			parts: room(PARTS * PageRef::SIZE, 0),
		};
		heights.parts.resize(PARTS * PageRef::SIZE, 0);
		heights.page.resize(page_room, 0);
		heights
	}

	/// Those that the root record's payload `root` has, on `pages`.
	fn read(&mut self, pages: &impl Pages, root: &[u8]) -> Result<(), Error> {
		let wrong = || pages.problem(StoreFileProblem::WrongKind);
		let (low, heights, list_page) = match root {
			// Just created.
			[] => (0, 0, None),
			root => {
				let root: &[u8; ROOT] = root.try_into().map_err(|_| wrong())?;
				let low = u32::from_le_bytes(root[..4].try_into().expect("4 bytes"));
				let heights = u32::from_le_bytes(root[4..8].try_into().expect("4 bytes"));
				(low, heights as usize, page_ref(&root[8..]))
			}
		};
		(self.low, self.list_page) = (low, list_page);
		self.list.clear();
		match list_page {
			None if heights == 0 => {}
			Some(list) if heights <= HEIGHTS && list.len() == heights * PageRef::SIZE => {
				let bytes = pages.read(list, &mut self.page)?;
				let refs = bytes.as_chunks::<{ PageRef::SIZE }>().0;
				self.list.extend(refs.iter().map(|r| page_ref(r)));
			}
			Some(list) => return Err(pages.bad_page(list)),
			None => return Err(wrong()),
		}
		Ok(())
	}

	/// See [`Blocks::holds`].
	fn holds(&self, height: u32) -> bool {
		height
			.checked_sub(self.low)
			.is_some_and(|above| (above as usize) < HEIGHTS)
	}

	/// The page of the headers at `height`, if there's one.
	fn height_page(&self, height: u32) -> Option<PageRef> {
		let at = height.checked_sub(self.low)? as usize;
		*self.list.get(at)?
	}

	/// Reads the page of `height`'s headers into `self.page`: how many
	/// there are.
	fn read_height(&mut self, pages: &impl Pages, height: u32) -> Result<usize, Error> {
		let Some(page) = self.height_page(height) else {
			return Ok(0);
		};
		if page.len() > AT_HEIGHT * ENTRY || !page.len().is_multiple_of(ENTRY) {
			return Err(pages.bad_page(page));
		}
		let bytes = pages.read(page, &mut self.page)?;
		let (entries, _) = bytes.as_chunks::<ENTRY>();
		if entries.iter().any(|e| entry(e).0.height != height) {
			return Err(pages.bad_page(page));
		}
		Ok(entries.len())
	}

	fn entries(&self, n: usize) -> &[[u8; ENTRY]] {
		self.page[..n * ENTRY].as_chunks::<ENTRY>().0
	}

	fn find(&self, n: usize, id: &Hash) -> Option<usize> {
		self.entries(n).iter().position(|e| entry(e).0.id() == *id)
	}

	/// See [`Blocks::at`].
	fn at(
		&mut self,
		pages: &impl Pages,
		height: u32,
		mut each: impl FnMut(Kept),
	) -> Result<(), Error> {
		let n = self.read_height(pages, height)?;
		for e in self.entries(n) {
			each(kept(e));
		}
		Ok(())
	}

	/// See [`Blocks::get`].
	fn get(&mut self, pages: &impl Pages, height: u32, id: &Hash) -> Result<Option<Kept>, Error> {
		let n = self.read_height(pages, height)?;
		Ok(self.find(n, id).map(|at| kept(&self.entries(n)[at])))
	}

	/// See [`Blocks::block`].
	fn block<'b>(
		&mut self,
		pages: &impl Pages,
		height: u32,
		id: &Hash,
		buf: &'b mut [u8],
	) -> Result<Option<&'b [u8]>, Error> {
		let n = self.read_height(pages, height)?;
		let Some(list) = self
			.find(n, id)
			.and_then(|at| entry(&self.entries(n)[at]).1)
		else {
			return Ok(None);
		};
		let parts = read_parts(pages, list, &mut self.parts)?;
		let len: usize = parts.iter().map(|p| PageRef::from_bytes(p).len()).sum();
		if len > block_bytes::MOST {
			return Err(pages.bad_page(list));
		}
		assert!(buf.len() >= len, "room for the block");
		let mut at = 0;
		for part in parts {
			let part = PageRef::from_bytes(part);
			pages.read(part, &mut buf[at..])?;
			at += part.len();
		}
		Ok(Some(&buf[..len]))
	}
}

/// Reads the blocks kept while another thread keeps more.
pub struct Reader<D> {
	file: page_file::Reader<D>,
	/// What the last view had, and which commit's that was.
	kept: Heights,
	of: Option<u64>,
}

/// The blocks as they were kept after some commit, whatever is kept or let go
/// of since.
pub struct BlocksView<'a, D: Disk> {
	view: View<'a, D>,
	kept: &'a mut Heights,
}

impl<D: Disk> Reader<D> {
	fn new(file: page_file::Reader<D>) -> Self {
		Self {
			file,
			kept: Heights::new(),
			of: None,
		}
	}

	/// The blocks as they're kept now, until the view is dropped. It's for one
	/// piece of work: see `page_file::Reader::view`.
	pub fn view(&mut self) -> Result<BlocksView<'_, D>, Error> {
		let view = self.file.view();
		if self.of != Some(view.sequence()) {
			self.of = None;
			self.kept.read(&view, view.root())?;
			self.of = Some(view.sequence());
		}
		Ok(BlocksView {
			view,
			kept: &mut self.kept,
		})
	}
}

impl<D: Disk> BlocksView<'_, D> {
	/// See [`Blocks::low`].
	pub fn low(&self) -> u32 {
		self.kept.low
	}

	/// See [`Blocks::at`].
	pub fn at(&mut self, height: u32, each: impl FnMut(Kept)) -> Result<(), Error> {
		self.kept.at(&self.view, height, each)
	}

	/// See [`Blocks::get`].
	pub fn get(&mut self, height: u32, id: &Hash) -> Result<Option<Kept>, Error> {
		self.kept.get(&self.view, height, id)
	}

	/// See [`Blocks::block`].
	pub fn block<'b>(
		&mut self,
		height: u32,
		id: &Hash,
		buf: &'b mut [u8],
	) -> Result<Option<&'b [u8]>, Error> {
		self.kept.block(&self.view, height, id, buf)
	}
}

impl Blocks<File> {
	/// The same, of a file.
	pub fn file_reader(&self) -> Result<Reader<File>, Error> {
		Ok(Reader::new(self.file.file_reader()?))
	}
}

impl<D: Disk> Blocks<D> {
	pub(crate) fn load(file: PageFile<D>) -> Result<Self, Error> {
		let mut kept = Heights::new();
		kept.read(&file, file.root())?;
		Ok(Self {
			file,
			kept,
			spare: room(HEIGHTS, None),
			new: room(AT_HEIGHT * ENTRY, 0),
		})
	}

	/// What another thread reads these by. `disk` is their file, opened once
	/// more. There can be `views::READERS`.
	pub fn reader<R: Disk>(&self, disk: R) -> Reader<R> {
		Reader::new(self.file.reader(disk))
	}

	/// The lowest height kept.
	pub fn low(&self) -> u32 {
		self.kept.low
	}

	/// The heights that can be kept now: from [`Blocks::low`], [`HEIGHTS`]
	/// of them.
	pub fn holds(&self, height: u32) -> bool {
		self.kept.holds(height)
	}

	/// The headers kept at `height`, in the order they came.
	pub fn at(&mut self, height: u32, each: impl FnMut(Kept)) -> Result<(), Error> {
		self.kept.at(&self.file, height, each)
	}

	/// The header at `height` whose id is `id`, if it's kept.
	pub fn get(&mut self, height: u32, id: &Hash) -> Result<Option<Kept>, Error> {
		self.kept.get(&self.file, height, id)
	}

	/// The block of the header at `height` whose id is `id`, read into the
	/// front of `buf` (room for `block_bytes::MOST`), if it's kept.
	pub fn block<'b>(
		&mut self,
		height: u32,
		id: &Hash,
		buf: &'b mut [u8],
	) -> Result<Option<&'b [u8]>, Error> {
		self.kept.block(&self.file, height, id, buf)
	}

	/// Keeps `header`, at its height, which must be one that's held
	/// ([`Blocks::holds`]). It's there for good when this returns
	/// [`Put::Added`]. If the height has [`AT_HEIGHT`] headers already, the
	/// oldest goes, with its block, in the same commit: a header put is of
	/// the chain the store goes on to (the one after its tip, or one of a
	/// state swapped in), which has no other there, so the one that goes is
	/// another branch's, and fetched again if it's ever wanted. (Else a
	/// miner of most of the work, going back and forth between branches,
	/// could leave a height with no room for the chain's.)
	pub fn put(&mut self, header: &Header) -> Result<Put, Error> {
		let height = header.height;
		let added = self.put_run(height..=height, |_| Ok(*header))?;
		Ok(if added { Put::Added } else { Put::There })
	}

	/// Keeps a header at each of `heights`, the one `header` has for it, as
	/// [`Blocks::put`] does one: but all in one commit, so it takes no more
	/// syncs than one does, and after a power cut they're all there or none is.
	/// Whether any wasn't there already. If `header` fails, none is kept.
	pub fn put_run(
		&mut self,
		heights: RangeInclusive<u32>,
		mut header: impl FnMut(u32) -> Result<Header, Error>,
	) -> Result<bool, Error> {
		let (kept, list) = (&mut self.kept, &mut self.spare);
		list.clone_from(&kept.list);
		let mut added = false;
		let mut txn = self.file.begin()?;
		for height in heights {
			let header = header(height)?;
			assert_eq!(header.height, height, "a header of its height");
			assert!(kept.holds(height), "a height that's held");
			let n = kept.read_height(&txn, height)?;
			if kept.find(n, &header.id()).is_some() {
				continue;
			}
			let (from, gone) = match n == AT_HEIGHT {
				true => (1, entry(&kept.entries(n)[0]).1),
				false => (0, None),
			};
			self.new.clear();
			self.new
				.extend_from_slice(&kept.page[from * ENTRY..n * ENTRY]);
			self.new.extend_from_slice(&header.to_bytes());
			self.new.extend_from_slice(&NONE);
			if let Some(block) = gone {
				free_block(&mut txn, block, &mut kept.parts)?;
			}
			write_height(&mut txn, list, (height - kept.low) as usize, &self.new)?;
			added = true;
		}
		if added {
			commit(txn, kept, kept.low, list)?;
		}
		Ok(added)
	}

	/// Keeps `bytes` (at most `block_bytes::MOST`) as the block of the header
	/// at `height` whose id is `id`, which must be kept. False if its block was already. It's there
	/// for good when this returns.
	pub fn put_block(&mut self, height: u32, id: &Hash, bytes: &[u8]) -> Result<bool, Error> {
		assert!(bytes.len() <= block_bytes::MOST, "a block");
		let (kept, list) = (&mut self.kept, &mut self.spare);
		let n = kept.read_height(&self.file, height)?;
		let at = kept.find(n, id).expect("a header that's kept");
		if entry(&kept.entries(n)[at]).1.is_some() {
			return Ok(false);
		}
		self.new.clear();
		self.new.extend_from_slice(&kept.page[..n * ENTRY]);
		list.clone_from(&kept.list);
		let mut txn = self.file.begin()?;
		kept.parts.clear();
		for part in bytes.chunks(page_file::MAX_PAGE) {
			kept.parts.extend_from_slice(&txn.write(part)?.to_bytes());
		}
		let block = txn.write_index(&kept.parts);
		kept.parts.resize(PARTS * PageRef::SIZE, 0);
		let to = &mut self.new[at * ENTRY + header::BYTES..][..PageRef::SIZE];
		to.copy_from_slice(&block?.to_bytes());
		write_height(&mut txn, list, (height - kept.low) as usize, &self.new)?;
		commit(txn, kept, kept.low, list)?;
		Ok(true)
	}

	/// Lets go of every height below `below`, with their headers and
	/// blocks: for heights that have passed the horizon, once their final
	/// header is in `headers.dat`. Nothing, if `below` isn't above the
	/// lowest kept.
	pub fn prune(&mut self, below: u32) -> Result<(), Error> {
		if below <= self.kept.low {
			return Ok(());
		}
		let (kept, list) = (&mut self.kept, &mut self.spare);
		let gone = ((below - kept.low) as usize).min(kept.list.len());
		let mut txn = self.file.begin()?;
		for page in kept.list[..gone].iter().flatten() {
			if page.len() > AT_HEIGHT * ENTRY || !page.len().is_multiple_of(ENTRY) {
				return Err(txn.bad_page(*page));
			}
			let bytes = txn.read(*page, &mut kept.page)?;
			for e in bytes.as_chunks::<ENTRY>().0 {
				if let Some(block) = entry(e).1 {
					free_block(&mut txn, block, &mut kept.parts)?;
				}
			}
			txn.free(*page)?;
		}
		list.clear();
		list.extend_from_slice(&kept.list[gone..]);
		commit(txn, kept, below, list)
	}

	/// Compares the free-space map with the pages kept: they must be the
	/// same.
	pub fn check(&mut self) -> Result<(), Error> {
		let mut check = self.file.check()?;
		if let Some(list) = self.kept.list_page {
			check.mark(list)?;
		}
		for page in self.kept.list.iter().flatten() {
			check.mark(*page)?;
			let bytes = self.file.read(*page, &mut self.kept.page)?;
			for e in bytes.as_chunks::<ENTRY>().0 {
				if let Some(list) = entry(e).1 {
					check.mark(list)?;
					for part in read_parts(&self.file, list, &mut self.kept.parts)? {
						check.mark(PageRef::from_bytes(part))?;
					}
				}
			}
		}
		check.finish()
	}

	/// How many commits there were so far.
	#[cfg(test)]
	pub(crate) fn commits(&self) -> u64 {
		self.file.sequence()
	}

	#[cfg(test)]
	pub(crate) fn disk(&self) -> &D {
		self.file.disk()
	}

	#[cfg(test)]
	pub(crate) fn into_disk(self) -> D {
		self.file.into_disk()
	}
}

/// The references in a block's list, read into `room`.
fn read_parts<'b>(
	pages: &impl Pages,
	list: PageRef,
	room: &'b mut [u8],
) -> Result<&'b [[u8; PageRef::SIZE]], Error> {
	let len = list.len();
	if len > PARTS * PageRef::SIZE || !len.is_multiple_of(PageRef::SIZE) {
		return Err(pages.bad_page(list));
	}
	Ok(pages.read(list, room)?.as_chunks().0)
}

/// What's kept of a height's entry `e`.
fn kept(e: &[u8; ENTRY]) -> Kept {
	let (header, block) = entry(e);
	Kept {
		header,
		block: block.is_some(),
	}
}

/// A header, and its block's list if it has come.
fn entry(e: &[u8; ENTRY]) -> (Header, Option<PageRef>) {
	let (header, block) = e.split_at(header::BYTES);
	(
		Header::from_bytes(header.try_into().expect("a header")),
		page_ref(block),
	)
}

fn root(low: u32, heights: usize, list: Option<PageRef>) -> [u8; ROOT] {
	let mut root = [0; ROOT];
	root[..4].copy_from_slice(&low.to_le_bytes());
	root[4..8].copy_from_slice(&(heights as u32).to_le_bytes());
	root[8..].copy_from_slice(&ref_bytes(list));
	root
}

/// Frees a block's pages: `block` is its list, read into `room`.
fn free_block<D: Disk>(
	txn: &mut Transaction<'_, D>,
	block: PageRef,
	room: &mut [u8],
) -> Result<(), Error> {
	for part in read_parts(txn, block, room)? {
		txn.free(PageRef::from_bytes(part))?;
	}
	txn.free(block)
}

/// Writes a height's page, `entries`, in place of the one that `list` has
/// for it, at `at`.
fn write_height<D: Disk>(
	txn: &mut Transaction<'_, D>,
	list: &mut Vec<Option<PageRef>>,
	at: usize,
	entries: &[u8],
) -> Result<(), Error> {
	let page = txn.write_index(entries)?;
	if list.len() <= at {
		list.resize(at + 1, None);
	}
	match list[at].replace(page) {
		Some(old) => txn.free(old),
		None => Ok(()),
	}
}

/// Commits `txn`, after which the heights kept are those from `low` whose
/// pages `list` has: it's in `kept` then, and the one from before in `list`.
fn commit<D: Disk>(
	mut txn: Transaction<'_, D>,
	kept: &mut Heights,
	low: u32,
	list: &mut Vec<Option<PageRef>>,
) -> Result<(), Error> {
	let list_page = write_list(&mut txn, list, &mut kept.page)?;
	if let Some(old) = kept.list_page {
		txn.free(old)?;
	}
	txn.commit(&root(low, list.len(), list_page))?;
	(kept.low, kept.list_page) = (low, list_page);
	std::mem::swap(&mut kept.list, list);
	Ok(())
}

/// Writes the list's page, with `room` to build it in: `None` for an empty
/// list.
fn write_list<D: Disk>(
	txn: &mut Transaction<'_, D>,
	list: &[Option<PageRef>],
	room: &mut Vec<u8>,
) -> Result<Option<PageRef>, Error> {
	if list.is_empty() {
		return Ok(None);
	}
	room.clear();
	for page in list {
		room.extend_from_slice(&ref_bytes(*page));
	}
	let page = txn.write_index(room);
	// Back to its whole room, for a height's page.
	room.resize(room.capacity(), 0);
	page.map(Some)
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::page_file::tests::{Fault, SimDisk, open_disk};
	use crate::test_support::{FuzzRng, allocations_during, fuzz, temp_dir};
	use std::collections::BTreeMap;
	use std::fs;

	pub(crate) fn load(disk: SimDisk) -> Blocks<SimDisk> {
		Blocks::load(open_disk(disk).unwrap()).unwrap()
	}

	fn header(height: u32, n: u8) -> Header {
		Header {
			height,
			nonce: [n; 32],
			..Header::default()
		}
	}

	/// What should be kept: the lowest height, and each height's headers in
	/// the order they came, with their blocks.
	#[derive(Clone, Debug, Default, PartialEq)]
	struct Model {
		low: u32,
		at: BTreeMap<u32, Vec<Entry>>,
	}

	/// A header, and its block if it's come.
	type Entry = (Header, Option<Vec<u8>>);

	impl Model {
		fn put(&mut self, header: Header) -> Put {
			let here = self.at.entry(header.height).or_default();
			if here.iter().any(|(h, _)| *h == header) {
				return Put::There;
			}
			if here.len() == AT_HEIGHT {
				here.remove(0);
			}
			here.push((header, None));
			Put::Added
		}

		fn prune(&mut self, below: u32) {
			self.low = self.low.max(below);
			self.at.retain(|&height, _| height >= below);
		}

		/// A change, made to the model and to `blocks`.
		fn change<D: Disk>(&mut self, rng: &mut FuzzRng, blocks: &mut Blocks<D>) {
			let height = self.low + rng.below(6) as u32;
			match rng.below(12) {
				0..5 => {
					let header = header(height, rng.below(4) as u8);
					assert_eq!(blocks.put(&header).unwrap(), self.put(header));
				}
				5..9 => {
					let waiting: Vec<(u32, usize)> = (self.at.iter())
						.flat_map(|(&h, here)| {
							let none = here.iter().enumerate().filter(|(_, e)| e.1.is_none());
							none.map(move |(at, _)| (h, at))
						})
						.collect();
					if waiting.is_empty() {
						return;
					}
					let (h, at) = waiting[rng.below(waiting.len())];
					let bytes = block(rng);
					let entry = &mut self.at.get_mut(&h).unwrap()[at];
					assert!(blocks.put_block(h, &entry.0.id(), &bytes).unwrap());
					assert!(!blocks.put_block(h, &entry.0.id(), &[1]).unwrap());
					entry.1 = Some(bytes);
				}
				9..11 => {
					let last = height + rng.below(6) as u32;
					let n = rng.below(4) as u8;
					let put = blocks.put_run(height..=last, |at| Ok(header(at, n)));
					let new = (height..=last).filter(|at| self.put(header(*at, n)) == Put::Added);
					assert_eq!(put.unwrap(), new.count() > 0);
				}
				_ => {
					let below = self.low + rng.below(3) as u32;
					blocks.prune(below).unwrap();
					self.prune(below);
				}
			}
		}
	}

	/// Up to 80 KB: some past the write buffers, and more than a page, which
	/// in the unit tests is 32 KB.
	fn block(rng: &mut FuzzRng) -> Vec<u8> {
		let len = if rng.one_in(4) {
			20_000 + rng.below(60_000)
		} else {
			1 + rng.below(3000)
		};
		(0..len).map(|_| rng.below(256) as u8).collect()
	}

	fn assert_is(blocks: &mut Blocks<SimDisk>, model: &Model) {
		assert_eq!(blocks.low(), model.low);
		let mut buf = vec![0; 80_000];
		for height in model.low..model.low + 12 {
			let mut kept = Vec::new();
			blocks.at(height, |k| kept.push(k)).unwrap();
			let here = model.at.get(&height).map_or(&[][..], |h| &h[..]);
			let expected: Vec<Kept> = here
				.iter()
				.map(|(header, block)| Kept {
					header: *header,
					block: block.is_some(),
				})
				.collect();
			assert_eq!(kept, expected, "at {height}");
			for (header, bytes) in here {
				let id = header.id();
				let got = blocks.get(height, &id).unwrap().unwrap();
				assert_eq!(got.header, *header);
				let block = blocks.block(height, &id, &mut buf).unwrap();
				assert_eq!(block, bytes.as_deref());
			}
			assert_eq!(blocks.get(height, &[9; 32]).unwrap(), None);
			assert_eq!(blocks.block(height, &[9; 32], &mut buf).unwrap(), None);
		}
		blocks.check().unwrap();
	}

	fn round(seed: u64) {
		let mut rng = FuzzRng::new(seed);
		let mut blocks = load(SimDisk::new());
		let mut model = Model::default();
		for _ in 0..60 {
			model.change(&mut rng, &mut blocks);
			if rng.one_in(8) {
				blocks = load(blocks.into_disk());
			}
			assert_is(&mut blocks, &model);
		}
	}

	#[test]
	fn changes_kept_and_read_back() {
		for seed in 0..4 {
			round(seed);
		}
	}

	#[test]
	#[ignore = "fuzz: slow, has its own CI job"]
	#[cfg(not(coverage))]
	fn fuzz_blocks_file() {
		fuzz("blocks_file", round);
	}

	#[test]
	fn in_a_file() {
		let dir = temp_dir("blocks-file");
		let path = dir.join("blocks.dat");
		create(&path).unwrap();
		let mut blocks = open(&path).unwrap();
		assert_eq!(blocks.low(), 0);
		let (first, second) = (header(0, 1), header(1, 2));
		assert_eq!(blocks.put(&first).unwrap(), Put::Added);
		assert_eq!(blocks.put(&second).unwrap(), Put::Added);
		assert!(blocks.put_block(1, &second.id(), b"the block").unwrap());
		blocks.prune(1).unwrap();
		drop(blocks);
		let mut blocks = open(&path).unwrap();
		assert_eq!(blocks.low(), 1);
		let kept = blocks.get(1, &second.id()).unwrap();
		assert_eq!(
			kept,
			Some(Kept {
				header: second,
				block: true
			})
		);
		let mut buf = [0; 100];
		let block = blocks.block(1, &second.id(), &mut buf).unwrap();
		assert_eq!(block, Some(&b"the block"[..]));
		assert_eq!(blocks.get(0, &first.id()).unwrap(), None);
		blocks.check().unwrap();
		fs::remove_dir_all(&dir).unwrap();
	}

	/// What another thread sees is as it was when it began to look, whatever is
	/// kept and let go of meanwhile.
	#[test]
	fn a_view_of_the_blocks_stays_as_it_was() {
		let dir = temp_dir("blocks-views");
		let path = dir.join("blocks.dat");
		create(&path).unwrap();
		let mut blocks = open(&path).unwrap();
		let mut reader = blocks.file_reader().unwrap();
		let mut rng = FuzzRng::new(7);
		let mut model = Model::default();
		let mut buf = vec![0; 80_000];
		for _ in 0..20 {
			let mut view = reader.view().unwrap();
			let then = model.clone();
			for _ in 0..rng.below(5) {
				model.change(&mut rng, &mut blocks);
			}
			assert_eq!(view.low(), then.low);
			for height in then.low..then.low + 12 {
				let here = then.at.get(&height).map_or(&[][..], |h| &h[..]);
				let mut ids = Vec::new();
				view.at(height, |kept| ids.push(kept.header.id())).unwrap();
				assert!(
					ids.into_iter()
						.eq(here.iter().map(|(header, _)| header.id()))
				);
				for (header, bytes) in here {
					let id = header.id();
					let kept = view.get(height, &id).unwrap().unwrap();
					assert_eq!((kept.header, kept.block), (*header, bytes.is_some()));
					let block = view.block(height, &id, &mut buf).unwrap();
					assert_eq!(block, bytes.as_deref());
				}
				assert_eq!(view.get(height, &[9; 32]).unwrap(), None);
			}
		}
		drop((blocks, reader));
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_height_holds_so_many_and_the_oldest_makes_room() {
		let mut blocks = load(SimDisk::new());
		for n in 0..AT_HEIGHT {
			let header = header(3, n as u8);
			assert_eq!(blocks.put(&header).unwrap(), Put::Added);
			let bytes = format!("block {n}").into_bytes();
			assert!(blocks.put_block(3, &header.id(), &bytes).unwrap());
		}
		assert_eq!(blocks.put(&header(3, 0)).unwrap(), Put::There);
		// One more: the oldest goes, with its block, and its pages are free.
		assert_eq!(blocks.put(&header(3, 200)).unwrap(), Put::Added);
		let mut kept = Vec::new();
		blocks.at(3, |k| kept.push(k.header)).unwrap();
		let mut expected: Vec<Header> = (1..AT_HEIGHT).map(|n| header(3, n as u8)).collect();
		expected.push(header(3, 200));
		assert_eq!(kept, expected);
		assert_eq!(blocks.get(3, &header(3, 0).id()).unwrap(), None);
		let mut buf = [0; 100];
		let block = blocks.block(3, &header(3, 1).id(), &mut buf).unwrap();
		assert_eq!(block, Some(&b"block 1"[..]));
		blocks.check().unwrap();
		assert_eq!(blocks.put(&header(4, 200)).unwrap(), Put::Added);
	}

	/// A run of headers is one commit, of those that aren't there yet: or none,
	/// if all are, or if one can't be had.
	#[test]
	fn a_run_of_headers_is_one_commit() {
		let mut blocks = load(SimDisk::new());
		blocks.put(&header(5, 1)).unwrap();
		assert!(blocks.put_block(5, &header(5, 1).id(), b"5's").unwrap());
		let mut model = Model::default();
		model
			.at
			.insert(5, vec![(header(5, 1), Some(b"5's".into()))]);
		let other = open_disk(SimDisk::new()).unwrap();
		let commits = blocks.commits();
		let failed = blocks.put_run(3..=8, |at| match at {
			8 => Err(other.problem(StoreFileProblem::NotInStep)),
			at => Ok(header(at, 1)),
		});
		assert!(failed.is_err());
		assert_is(&mut blocks, &model);
		assert_eq!(blocks.commits(), commits);
		for (added, commits) in [(true, commits + 1), (false, commits + 1)] {
			let put = blocks.put_run(3..=8, |at| Ok(header(at, 1)));
			assert_eq!(put.unwrap(), added);
			assert_eq!(blocks.commits(), commits);
		}
		for at in [3, 4, 6, 7, 8] {
			model.put(header(at, 1));
		}
		assert_is(&mut blocks, &model);
		assert_is(&mut load(blocks.into_disk()), &model);
	}

	#[test]
	fn the_heights_held() {
		let mut blocks = load(SimDisk::new());
		let last = HEIGHTS as u32 - 1;
		assert!(blocks.holds(0) && blocks.holds(last) && !blocks.holds(last + 1));
		assert_eq!(blocks.put(&header(last, 1)).unwrap(), Put::Added);
		blocks.prune(10).unwrap();
		assert!(!blocks.holds(9) && blocks.holds(10) && blocks.holds(last + 10));
		assert!(!blocks.holds(last + 11));
		// Pruned past all that's kept, and back: nothing below changes.
		blocks.prune(last + 5).unwrap();
		let commits = blocks.file.sequence();
		blocks.prune(3).unwrap();
		blocks.prune(last + 5).unwrap();
		assert_eq!(blocks.file.sequence(), commits);
		assert_eq!(blocks.low(), last + 5);
		let mut blocks = load(blocks.into_disk());
		assert_eq!(blocks.low(), last + 5);
		assert_eq!(blocks.get(last, &header(last, 1).id()).unwrap(), None);
		blocks.check().unwrap();
	}

	#[test]
	#[should_panic(expected = "a height that's held")]
	fn only_heights_held_are_put() {
		let mut blocks = load(SimDisk::new());
		blocks.prune(5).unwrap();
		let _ = blocks.put(&header(4, 1));
	}

	#[test]
	#[should_panic(expected = "a header that's kept")]
	fn only_the_blocks_of_headers_kept_are_put() {
		let _ = load(SimDisk::new()).put_block(0, &[1; 32], b"block");
	}

	#[test]
	fn pruning_gives_the_space_back() {
		let mut blocks = load(SimDisk::new());
		let mut rng = FuzzRng::new(5);
		// Committed once, with nothing kept: the page file's own pages.
		blocks.put(&header(0, 0)).unwrap();
		blocks.prune(1).unwrap();
		let empty = blocks.file.space().0;
		for height in 1..9 {
			for n in 0..3 {
				let header = header(height, n);
				blocks.put(&header).unwrap();
				blocks
					.put_block(height, &header.id(), &block(&mut rng))
					.unwrap();
			}
		}
		assert!(blocks.file.space().0 > empty + 24 * 1000);
		blocks.prune(5).unwrap();
		blocks.check().unwrap();
		blocks.prune(9).unwrap();
		blocks.check().unwrap();
		assert_eq!(blocks.file.space().0, empty);
	}

	/// Blocks whose height 5 has the page `bytes`.
	fn with_height_page(bytes: &[u8]) -> Blocks<SimDisk> {
		with_pages(bytes, None)
	}

	/// The same, with the list `list` for the block of its first header.
	fn with_pages(bytes: &[u8], list: Option<&[u8]>) -> Blocks<SimDisk> {
		let mut file = open_disk(SimDisk::new()).unwrap();
		let mut txn = file.begin().unwrap();
		let mut bytes = bytes.to_vec();
		if let Some(list) = list {
			let list = txn.write_index(list).unwrap();
			bytes[header::BYTES..ENTRY].copy_from_slice(&list.to_bytes());
		}
		let page = txn.write_index(&bytes).unwrap();
		let heights = txn.write_index(&page.to_bytes()).unwrap();
		txn.commit(&root(5, 1, Some(heights))).unwrap();
		Blocks::load(open_disk(file.into_disk()).unwrap()).unwrap()
	}

	#[test]
	fn a_damaged_height_is_a_bad_page() {
		let is_bad = |result: Result<Option<Kept>, Error>| {
			let e = result.unwrap_err();
			assert!(format!("{e}").contains("bad page at byte"), "{e}");
		};
		let mut good = [0; ENTRY];
		good[..header::BYTES].copy_from_slice(&header(5, 1).to_bytes());
		let id = header(5, 1).id();
		assert!(with_height_page(&good).get(5, &id).unwrap().is_some());
		// Not whole entries; a header of another height.
		is_bad(with_height_page(&good[..ENTRY - 1]).get(5, &id));
		let mut other = good;
		other[..header::BYTES].copy_from_slice(&header(6, 1).to_bytes());
		is_bad(with_height_page(&other).get(5, &id));
		// Its block longer than a block can be, by what its list says, or
		// its list longer than a block's.
		let mut part = [0; PageRef::SIZE];
		part[0] = 40;
		let too_long = (block_bytes::MOST + 1) as u32;
		part[5..8].copy_from_slice(&too_long.to_le_bytes()[..3]);
		let mut blocks = with_pages(&good, Some(&part));
		// Room for the most a block can be: a list of more is wrong.
		let mut buf = vec![0; block_bytes::MOST];
		let e = blocks.block(5, &id, &mut buf).unwrap_err();
		assert!(format!("{e}").contains("bad page at byte"), "{e}");
		part[5..8].copy_from_slice(&[9, 0, 0]);
		let long_list = vec![0; (PARTS + 1) * PageRef::SIZE];
		for list in [&part[..], &part[..15], &long_list] {
			let e = with_pages(&good, Some(list))
				.block(5, &id, &mut buf)
				.unwrap_err();
			assert!(format!("{e}").contains("bad page at byte"), "{e}");
		}
	}

	#[test]
	#[should_panic(expected = "room for the block")]
	fn a_block_is_read_into_room_for_it() {
		let mut blocks = load(SimDisk::new());
		let header = header(0, 0);
		blocks.put(&header).unwrap();
		blocks.put_block(0, &header.id(), &[1; 10]).unwrap();
		let _ = blocks.block(0, &header.id(), &mut [0; 9]);
	}

	#[test]
	fn a_file_that_isnt_this_kind() {
		// A root of the wrong length, and a list that isn't the one said.
		let bad = |root: &[u8]| {
			let mut file = open_disk(SimDisk::new()).unwrap();
			let txn = file.begin().unwrap();
			txn.commit(root).unwrap();
			match Blocks::load(open_disk(file.into_disk()).unwrap()) {
				Err(e) => format!("{e}"),
				Ok(_) => panic!("opened"),
			}
		};
		assert!(bad(&[0; 23]).contains("not a tabminer file of this kind"));
		let mut root = [0; ROOT];
		root[4] = 1;
		assert!(bad(&root).contains("not a tabminer file of this kind"));
		root[8..].copy_from_slice(&[1; 16]);
		assert!(!bad(&root).contains("this kind"));
	}

	type Change = fn(&mut Blocks<SimDisk>, &[u8]) -> Result<(), Error>;

	/// Three headers at height 2, on a disk; a large block; each kind of
	/// change, and what it makes of them.
	fn each_change() -> (SimDisk, Model, Vec<u8>, [(Change, Model); 4]) {
		let mut blocks = load(SimDisk::new());
		let mut model = Model::default();
		for n in 0..3 {
			let header = header(2, n);
			model.put(header);
			blocks.put(&header).unwrap();
		}
		let big: Vec<u8> = (0..70_000).map(|i| i as u8).collect();
		let mut with_block = model.clone();
		with_block.at.get_mut(&2).unwrap()[1].1 = Some(big.clone());
		let mut added = model.clone();
		added.put(header(2, 7));
		let mut run = model.clone();
		(1..=9).for_each(|at| _ = run.put(header(at, 7)));
		let mut pruned = model.clone();
		pruned.prune(3);
		let changes: [(Change, Model); 4] = [
			(
				|b, _| {
					b.put_run(1..=9, |at| Ok(header(at, 7)))
						.map(|added| assert!(added))
				},
				run,
			),
			(
				|b, _| b.put(&header(2, 7)).map(|put| assert_eq!(put, Put::Added)),
				added,
			),
			(
				|b, big| {
					b.put_block(2, &header(2, 1).id(), big)
						.map(|new| assert!(new))
				},
				with_block,
			),
			(|b, _| b.prune(3), pruned),
		];
		(blocks.into_disk(), model, big, changes)
	}

	/// Whether `blocks`, which was `before`, has had the change.
	fn changed(blocks: &mut Blocks<SimDisk>, before: &Model) -> bool {
		let mut now = blocks.low();
		blocks.at(2, |_| now += 1).unwrap();
		let mut buf = vec![0; 80_000];
		let block = blocks.block(2, &header(2, 1).id(), &mut buf).unwrap();
		blocks.low() != before.low || now != 3 || block.is_some()
	}

	/// The power is cut at every write and sync of each kind of change: the
	/// file is as before it or as after, and goes on from there.
	#[test]
	fn a_power_cut_leaves_it_whole() {
		let mut rng = FuzzRng::new(11);
		let (disk, model, big, changes) = each_change();
		for (change, after) in &changes {
			let mut outcomes = [0, 0];
			for at in 0.. {
				let mut blocks = load(disk.clone().with(Fault::PowerCut(at)));
				if change(&mut blocks, &big).is_ok() {
					assert_is(&mut blocks, after);
					break;
				}
				let cut = blocks.into_disk();
				for (odds, torn) in [(0, false), (2, true), (4, false)] {
					let mut blocks = load(cut.after_power_cut(&mut rng, odds, torn));
					let is_after = changed(&mut blocks, &model);
					outcomes[usize::from(is_after)] += 1;
					assert_is(&mut blocks, if is_after { after } else { &model });
				}
			}
			assert!(outcomes[0] > 2 && outcomes[1] > 0, "{outcomes:?}");
		}
	}

	/// A write or a sync that fails, or a read, at each moment of opening
	/// and of each kind of change: an error, and the file as before or as
	/// after when it's opened again.
	#[test]
	fn a_failure_at_any_moment_is_the_change_or_none() {
		let (disk, model, big, changes) = each_change();
		let faults: [fn(usize) -> Fault; 2] = [Fault::Fails, Fault::ReadFails];
		for fault in faults {
			for (change, after) in &changes {
				let mut failed = 0;
				for at in 0.. {
					let faulty = disk.clone().with(fault(at));
					let opened = open_disk(faulty).and_then(Blocks::load);
					let Ok(mut blocks) = opened else {
						failed += 1;
						continue;
					};
					let done = change(&mut blocks, &big).is_ok();
					let mut blocks = load(blocks.into_disk().healed());
					if done {
						assert_is(&mut blocks, after);
						break;
					}
					failed += 1;
					let is_after = changed(&mut blocks, &model);
					assert_is(&mut blocks, if is_after { after } else { &model });
				}
				assert!(failed > 1, "{failed}");
			}
		}
	}

	#[test]
	fn nothing_is_allocated_after_opening() {
		let dir = temp_dir("blocks-allocations");
		let path = dir.join("blocks.dat");
		create(&path).unwrap();
		let mut blocks = open(&path).unwrap();
		let bytes = vec![7; 70_000];
		let mut buf = vec![0; 70_000];
		let allocations = allocations_during(|| {
			for height in 0..20 {
				for n in 0..3 {
					let header = header(height, n);
					blocks.put(&header).unwrap();
					blocks.put_block(height, &header.id(), &bytes).unwrap();
					blocks.get(height, &header.id()).unwrap();
					blocks.block(height, &header.id(), &mut buf).unwrap();
				}
				blocks.at(height, |_| {}).unwrap();
			}
			let run = 10..=9 + HEIGHTS as u32 / 2;
			assert!(blocks.put_run(run, |at| Ok(header(at, 4))).unwrap());
			blocks.prune(15).unwrap();
		});
		assert_eq!(allocations, 0);
		fs::remove_dir_all(&dir).unwrap();
	}
}
