//! A file of pages that are never changed once written, under a root record
//! that says which of them are the current state.
//!
//! It knows nothing of what the pages hold. The state tree and the store of
//! recent blocks are each built on one, which gives both the same guarantee:
//! a change, however large, is on disk whole or not at all, whenever the
//! power goes.
//!
//! # Layout
//!
//! The file is counted in units of `UNIT` bytes. The first `HEADER` bytes hold
//! two root records, and the rest is pages, each starting on a unit, and free
//! space. Which space is free is in the file too: see `space_map`.
//!
//! There are two root records so that one is always whole. Each commit writes
//! over the older one, with the next sequence number, and leaves the newer
//! alone. The one with the higher number is the state. If the power goes
//! during the write, the checksum shows that it wasn't finished, and the other
//! record still holds the state before. They're 4 KiB apart because a disk may
//! write that much at a time, whatever it's asked for: closer together, one
//! bad write could ruin both.
//!
//! ```text
//! root record (512 bytes, little-endian):
//!    0..8   magic, for the kind of file
//!    8..12  format version
//!   12..16  length of the payload
//!   16..24  sequence number, one more with each commit
//!   24..40  checksum: the first 16 bytes of BLAKE3 of the rest of the record
//!   40..56  reference to the top of the list of the map's pages (zeros
//!           before the first commit)
//!   56..512 payload, then zeros
//! ```
//!
//! A page is only its contents. Where it is, how long it is and its checksum
//! are in the `PageRef` that whatever points to it holds: another page, or
//! the root record. So everything is checked from the root down, and a page
//! that's intact but isn't the one meant (the disk lost a write, say, and an
//! older page is still there) is found out too.
//!
//! # A transaction
//!
//! There's one at a time (`PageFile::begin`). It writes new pages to free
//! space, and names the pages it replaces, which are left as they are. To
//! commit:
//!
//! 1. the pages of the free-space map that changed are written, and the list
//!    of where each is current, with its checksum: in pages of its own, each
//!    for `LIST_REGIONS` regions, of which only those that changed are
//!    written, each to the place of its two the state on disk doesn't use;
//!    and the top of the list, a page with a reference to each of those;
//! 2. everything written is synced to disk;
//! 3. the new root record is written over the older of the two, and synced.
//!
//! The record is the commit. Until it's whole on disk, the other one still
//! stands, and everything it reaches is untouched, its version of the map
//! included. Only then can the space of the pages replaced be used, by the
//! next transaction: or by a later one, if it's being read.
//!
//! # Reading while it's written
//!
//! Other threads can read the file meanwhile, each by a `Reader` of its own
//! (`PageFile::reader`). It takes a `View`: the last commit's root record, and
//! all that's reached from it, just as they were, whatever is committed after.
//! Nothing is copied. A view only keeps the space of the pages it can reach
//! from being used again until it's dropped (see `views` and `space_map`), so
//! the file grows by as much as is written meanwhile. Neither the one that
//! writes nor those that read wait for each other.
//!
//! After a sync fails, the OS may have dropped what it couldn't write and
//! report success the next time, so nothing more is written: every
//! transaction fails until the file is opened again.
//!
//! What this relies on: that a sync does what it says, and that a power cut
//! during a write harms nothing outside the bytes being written (SQLite
//! assumes the same).
//!
//! # Opening
//!
//! That takes reading the root records and the free-space map, however the
//! file was left: 3.3 MB for a file of 13 GB. The pages of a transaction that
//! was cut short are free, since the last commit's map says so.
//!
//! The map can only be wrong through a bug. `PageFile::check` compares it
//! with the pages the root really reaches, which takes reading all of them
//! that point to others.
//!
//! # Memory
//!
//! It's taken and used once at opening (see `touch`): four write buffers, four
//! bits for each unit of the file and of 1 GiB more, and the list of the map's
//! pages (8 bytes for each 16 MiB, with its top). A transaction allocates only
//! when the file has grown past that, for the next GiB. Errors allocate too.
//! A view takes none.

use crate::blake3;
use crate::error::{Code, Error, StoreFileProblem};
use crate::platform::{self, FILE_BLOCK};
use crate::read_ahead::ReadAhead;
use crate::space_map::{
	self, AREAS, Area, LIST_PAGE, LIST_REGIONS, MAP_ENTRY, MAP_PAGE, REGION, SpaceMap, Views,
};
use crate::touch;
use crate::views::{Seat, Versions};
use std::ffi::OsString;
use std::fs::{self, File};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;
#[cfg(any(test, feature = "dev"))]
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

pub use crate::space_map::UNIT;
/// How much of the file is kept for the two root records.
const HEADER: usize = space_map::HEADER as usize * UNIT;
/// Where the root record with an even sequence number goes, and an odd one.
const SLOTS: [u64; 2] = [0, 4096];

const VERSION: u32 = 1;
/// Where a root record's checksum is.
const CHECKSUM: std::ops::Range<usize> = 24..40;
/// Where it refers to the list of the map's pages.
const ROOT_MAP: std::ops::Range<usize> = 40..56;
const ROOT_HEAD: usize = 56;
/// The most units a page file can have: as many as a page's reference has
/// room for (512 TiB). The largest state there can be, with every output
/// ever made unspent, is about a quarter of that, and half while another is
/// taken beside it.
pub const MOST: u64 = 1 << 40;

/// Whether a page of `units` from `start` is within `most` units.
fn within(start: u64, units: u64, most: u64) -> bool {
	start.checked_add(units).is_some_and(|end| end <= most)
}

/// The longest payload of a root record.
pub const MAX_ROOT: usize = UNIT - ROOT_HEAD;
/// The longest page: 8 MiB, half a region.
pub const MAX_PAGE: usize = REGION as usize / 2 * UNIT;
/// How many bytes of pages wait to be written before the ones before them are
/// (see `Buffers`). Less in the unit tests, which open thousands of files.
const WRITE_BUFFER: usize = if cfg!(test) { 1 << 14 } else { 1 << 20 };

/// What a page file is stored on: a file, or in tests a simulated disk whose
/// power can be cut.
pub trait Disk: Sync {
	/// Fills `buf` from `offset`. `ErrorKind::UnexpectedEof` if the file ends
	/// first. Several threads may at once.
	fn read_at(&self, buf: &mut [u8], offset: u64) -> io::Result<()>;
	/// Writes all of `data` at `offset`, making the file longer if needed.
	fn write_at(&mut self, data: &[u8], offset: u64) -> io::Result<()>;
	/// Returns once everything written is on disk.
	fn sync(&mut self) -> io::Result<()>;
	/// The length of the file.
	fn size(&self) -> io::Result<u64>;
}

impl Disk for File {
	fn read_at(&self, buf: &mut [u8], offset: u64) -> io::Result<()> {
		platform::read_exact_at(self, buf, offset)
	}

	fn write_at(&mut self, data: &[u8], offset: u64) -> io::Result<()> {
		platform::write_all_at(self, data, offset)
	}

	fn sync(&mut self) -> io::Result<()> {
		#[cfg(any(test, feature = "dev"))]
		if UNSYNCED.load(Relaxed) > 0 {
			return Ok(());
		}
		// Data, and the file's length if it changed.
		platform::sync_data(self)
	}

	fn size(&self) -> io::Result<u64> {
		Ok(self.metadata()?.len())
	}
}

/// How many [`Unsynced`] there are.
#[cfg(any(test, feature = "dev"))]
static UNSYNCED: AtomicU32 = AtomicU32::new(0);

/// While there is one, no file is synced: what's written is on disk once its file
/// is synced after. For a dev network's blocks made as it starts (see `dev`).
#[cfg(any(test, feature = "dev"))]
pub(crate) struct Unsynced(());

#[cfg(any(test, feature = "dev"))]
pub(crate) fn unsynced() -> Unsynced {
	UNSYNCED.fetch_add(1, Relaxed);
	Unsynced(())
}

#[cfg(any(test, feature = "dev"))]
impl Drop for Unsynced {
	fn drop(&mut self) {
		UNSYNCED.fetch_sub(1, Relaxed);
	}
}

/// Where a page is, and what it must be.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PageRef {
	/// The unit it starts at.
	start: u64,
	/// Its length in bytes.
	len: u32,
	/// The first bytes of BLAKE3 of its contents.
	checksum: [u8; 8],
}

impl PageRef {
	/// Its size when stored.
	pub const SIZE: usize = 16;

	/// To store it: the start (5 bytes), the length (3), little-endian, and
	/// the checksum.
	pub fn to_bytes(&self) -> [u8; Self::SIZE] {
		let mut out = [0; Self::SIZE];
		out[..5].copy_from_slice(&self.start.to_le_bytes()[..5]);
		out[5..8].copy_from_slice(&self.len.to_le_bytes()[..3]);
		out[8..].copy_from_slice(&self.checksum);
		out
	}

	/// What `to_bytes` stored. Any bytes are accepted: a page that can't be
	/// is refused when it's read, marked or freed.
	pub fn from_bytes(bytes: &[u8; Self::SIZE]) -> Self {
		let mut start = [0; 8];
		start[..5].copy_from_slice(&bytes[..5]);
		let mut len = [0; 4];
		len[..3].copy_from_slice(&bytes[5..8]);
		let mut checksum = [0; 8];
		checksum.copy_from_slice(&bytes[8..]);
		Self {
			start: u64::from_le_bytes(start),
			len: u32::from_le_bytes(len),
			checksum,
		}
	}

	/// Its length in bytes: how large a buffer reading it takes.
	#[allow(clippy::len_without_is_empty)] // No page is empty.
	pub fn len(&self) -> usize {
		self.len as usize
	}

	/// Where in the file it is, in bytes: pages are read fastest in this order.
	pub fn offset(&self) -> u64 {
		self.start * UNIT as u64
	}

	fn units(&self) -> u64 {
		units(self.len())
	}
}

/// How many units a page of `len` bytes takes.
fn units(len: usize) -> u64 {
	len.div_ceil(UNIT) as u64
}

/// The checksum of a page of `contents`, as its reference has it.
pub fn page_checksum(contents: &[u8]) -> [u8; 8] {
	let mut sum = [0; 8];
	blake3::hash_parts(&[contents], &mut sum);
	sum
}

/// What a root record says.
#[derive(Clone, Copy)]
struct Root {
	sequence: u64,
	/// The list of the map's pages, once there is one.
	map: Option<PageRef>,
	len: usize,
	payload: [u8; MAX_ROOT],
}

impl Root {
	/// `payload` is at most `MAX_ROOT` bytes.
	fn new(sequence: u64, map: Option<PageRef>, payload: &[u8]) -> Self {
		let mut root = Self {
			sequence,
			map,
			len: payload.len(),
			payload: [0; MAX_ROOT],
		};
		root.payload[..payload.len()].copy_from_slice(payload);
		root
	}

	fn payload(&self) -> &[u8] {
		&self.payload[..self.len]
	}

	/// Where the record goes: the slots take turns, so it's always the older
	/// one that's written over.
	fn offset(&self) -> u64 {
		SLOTS[(self.sequence % 2) as usize]
	}

	fn encode(&self, magic: &[u8; 8]) -> [u8; UNIT] {
		let mut record = [0; UNIT];
		record[..8].copy_from_slice(magic);
		record[8..12].copy_from_slice(&VERSION.to_le_bytes());
		record[12..16].copy_from_slice(&(self.len as u32).to_le_bytes());
		record[16..24].copy_from_slice(&self.sequence.to_le_bytes());
		if let Some(map) = self.map {
			record[ROOT_MAP].copy_from_slice(&map.to_bytes());
		}
		record[ROOT_HEAD..].copy_from_slice(&self.payload);
		let sum = root_checksum(&record);
		record[CHECKSUM].copy_from_slice(&sum);
		record
	}

	/// The record in the slot at `offset`, or what's wrong with it.
	fn decode(record: &[u8; UNIT], offset: u64, magic: &[u8; 8]) -> Result<Self, StoreFileProblem> {
		let u32_at = |at: usize| u32::from_le_bytes(record[at..at + 4].try_into().unwrap());
		if record[..8] != magic[..] {
			return Err(StoreFileProblem::WrongKind);
		}
		if record[CHECKSUM] != root_checksum(record) {
			return Err(StoreFileProblem::NoRoot);
		}
		if u32_at(8) != VERSION {
			return Err(StoreFileProblem::UnsupportedVersion(u32_at(8)));
		}
		let len = u32_at(12) as usize;
		if len > MAX_ROOT {
			return Err(StoreFileProblem::NoRoot);
		}
		let sequence = u64::from_le_bytes(record[16..24].try_into().unwrap());
		let map = PageRef::from_bytes(record[ROOT_MAP].try_into().unwrap());
		let map = (map.len() > 0).then_some(map);
		let root = Self::new(sequence, map, &record[ROOT_HEAD..ROOT_HEAD + len]);
		if root.offset() != offset {
			return Err(StoreFileProblem::NoRoot);
		}
		Ok(root)
	}
}

fn root_checksum(record: &[u8; UNIT]) -> [u8; 16] {
	let mut sum = [0; 16];
	blake3::hash_parts(
		&[&record[..CHECKSUM.start], &record[CHECKSUM.end..]],
		&mut sum,
	);
	sum
}

/// Creates a page file at `path`, which must not exist, with an empty root
/// payload. `magic` says what kind of file it is. It's made under a temporary
/// name and then renamed, so there's never a half-made file at `path`.
pub fn create(path: &Path, magic: &[u8; 8]) -> Result<(), Error> {
	let fail = |e: io::Error| io_error(path, &e);
	if platform::exists(path) {
		return Err(fail(io::ErrorKind::AlreadyExists.into()));
	}
	let tmp = tmp_path(path);
	let result = platform::create(&tmp).and_then(|mut file| {
		init(&mut file, magic)?;
		drop(file);
		platform::rename(&tmp, path)?;
		platform::sync_name(path)
	});
	if result.is_err() {
		let _ = fs::remove_file(&tmp);
	}
	result.map_err(fail)
}

/// Opens the page file on `disk`. `path` is for errors.
pub fn open_on<D: Disk>(disk: D, path: &Path, magic: &[u8; 8]) -> Result<PageFile<D>, Error> {
	PageFile::open(disk, path, magic)
}

/// Opens the page file at `path`.
pub fn open(path: &Path, magic: &[u8; 8]) -> Result<PageFile<File>, Error> {
	// Checked first because OSes report opening a directory differently.
	if path.is_dir() {
		return Err(problem(path, StoreFileProblem::IsDirectory));
	}
	let file = platform::open_read_write(path).map_err(|e| io_error(path, &e))?;
	open_on(file, path, magic)
}

/// `<path>.tmp`.
fn tmp_path(path: &Path) -> PathBuf {
	let mut name: OsString = path.into();
	name.push(".tmp");
	name.into()
}

/// Writes the header of a new file: the first root record, and nothing in the
/// other slot.
fn init(disk: &mut impl Disk, magic: &[u8; 8]) -> io::Result<()> {
	let mut header = [0; HEADER];
	header[..UNIT].copy_from_slice(&Root::new(0, None, &[]).encode(magic));
	disk.write_at(&header, 0)?;
	disk.sync()
}

fn problem(path: &Path, problem: StoreFileProblem) -> Error {
	Error::new(Code::StoreFile {
		path: path.into(),
		problem,
	})
}

pub(crate) fn io_error(path: &Path, e: &io::Error) -> Error {
	let found = match e.kind() {
		io::ErrorKind::NotFound => StoreFileProblem::NotFound,
		io::ErrorKind::AlreadyExists => StoreFileProblem::AlreadyExists,
		io::ErrorKind::PermissionDenied => StoreFileProblem::PermissionDenied,
		io::ErrorKind::IsADirectory => StoreFileProblem::IsDirectory,
		io::ErrorKind::StorageFull => StoreFileProblem::DiskFull,
		kind => {
			return Error::new(Code::UnknownIOError {
				kind,
				errno: e.raw_os_error(),
			});
		}
	};
	problem(path, found)
}

/// The error for a page of the file at `path` that isn't as it should be.
fn bad_page(path: &Path, page: PageRef) -> Error {
	problem(path, StoreFileProblem::BadPage(page.offset()))
}

/// `contents`, if they're what `page` says.
fn verified<'b>(path: &Path, page: PageRef, contents: &'b [u8]) -> Result<&'b [u8], Error> {
	if contents.is_empty() || page_checksum(contents) != page.checksum {
		return Err(bad_page(path, page));
	}
	Ok(contents)
}

/// See `PageFile::read`.
fn read_page<'b>(
	disk: &impl Disk,
	path: &Path,
	page: PageRef,
	buf: &'b mut [u8],
) -> Result<&'b [u8], Error> {
	let buf = &mut buf[..page.len()];
	match disk.read_at(buf, page.offset()) {
		Ok(()) => {}
		Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return Err(bad_page(path, page)),
		Err(e) => return Err(io_error(path, &e)),
	}
	verified(path, page, buf)
}

pub struct PageFile<D> {
	disk: D,
	path: Box<Path>,
	magic: [u8; 8],
	/// The last commit's.
	root: Root,
	/// The same, for those that read the file meanwhile, and which each reads.
	versions: Arc<Versions<Root>>,
	space: SpaceMap,
	/// The list of the map's pages, as on disk: 8 bytes for each region, the
	/// page's checksum with the lowest bit replaced by which of the region's
	/// two places it's in, and the next replaced by its area.
	map_list: Vec<u8>,
	/// The pages of that list, each of `LIST_REGIONS` regions' entries.
	lists: Vec<PageRef>,
	/// The list, its pages, and the top of it with a reference to each, as
	/// the transaction being committed makes them.
	new_map_list: Vec<u8>,
	new_lists: Vec<PageRef>,
	top: Vec<u8>,
	/// Pages of this transaction not written yet, for each area.
	buffers: [Buffers; AREAS],
	/// Reads pages before they're needed, if it's set up.
	ahead: Option<ReadAhead>,
	/// Blocks to read ahead.
	blocks: Vec<PageRef>,
	/// A sync or a root record's write failed, so what's on disk isn't known.
	failed: bool,
	/// The most units it may have: `MOST`, or fewer in tests.
	most: u64,
}

/// Pages waiting to be written.
struct Buffer {
	bytes: Vec<u8>,
	/// Where in the file they go: neighbors there are one piece. Each is the
	/// first unit, and where in `bytes` it starts.
	pieces: Vec<(u64, usize)>,
}

impl Buffer {
	fn new() -> Self {
		let mut bytes = Vec::with_capacity(WRITE_BUFFER);
		touch::vec(&mut bytes, 1);
		let mut pieces = Vec::with_capacity(WRITE_BUFFER / UNIT);
		touch::vec(&mut pieces, (1, 1));
		Self { bytes, pieces }
	}

	/// Each piece's first unit, and its bytes: whole units.
	fn pieces(&self) -> impl Iterator<Item = (u64, &[u8])> {
		let ends = self.pieces.iter().skip(1).map(|next| next.1);
		let ends = ends.chain([self.bytes.len()]);
		let pieces = self.pieces.iter().zip(ends);
		pieces.map(|((start, at), end)| (*start, &self.bytes[*at..end]))
	}

	/// Adds a page that goes at unit `start`. There has to be room.
	fn add(&mut self, start: u64, contents: &[u8]) {
		let at = self.bytes.len();
		let next = self.pieces.last().map(|p| p.0 + ((at - p.1) / UNIT) as u64);
		if next != Some(start) {
			self.pieces.push((start, at));
		}
		self.bytes.extend_from_slice(contents);
		self.bytes
			.resize(at + units(contents.len()) as usize * UNIT, 0);
	}

	/// The contents of `page`, if it's here. Its space may have been another
	/// page's before, in the same transaction, so the last one counts.
	fn get(&self, page: PageRef) -> Option<&[u8]> {
		let found = self.pieces().filter_map(|(start, bytes)| {
			let units = page.start.checked_sub(start)?;
			bytes.get(units as usize * UNIT..)?.get(..page.len())
		});
		found.last()
	}

	fn clear(&mut self) {
		self.bytes.clear();
		self.pieces.clear();
	}
}

/// An area's pages waiting to be written.
///
/// The OS keeps files in memory in blocks. To write only part of one it
/// doesn't have, it first reads it, and the write waits for that. So when
/// `filling` is full, the blocks it will write in part are read ahead, and
/// what's written is `waiting`, for which that was done a buffer ago.
struct Buffers {
	filling: Buffer,
	waiting: Buffer,
}

impl Buffers {
	fn new() -> Self {
		Self {
			filling: Buffer::new(),
			waiting: Buffer::new(),
		}
	}
}

/// The entry for a page of the map in one of its region's two places.
fn map_entry(page: &[u8; MAP_PAGE], place: u8, area: Area) -> [u8; MAP_ENTRY] {
	let mut entry = page_checksum(page);
	entry[0] = entry[0] & !3 | place | (area as u8) << 1;
	entry
}

impl<D: Disk> PageFile<D> {
	fn open(disk: D, path: &Path, magic: &[u8; 8]) -> Result<Self, Error> {
		let size = disk.size().map_err(|e| io_error(path, &e))?;
		if size < HEADER as u64 {
			return Err(problem(path, StoreFileProblem::NoRoot));
		}
		let mut best: Option<Root> = None;
		let mut wrong = [StoreFileProblem::NoRoot; 2];
		for (slot, offset) in SLOTS.into_iter().enumerate() {
			let mut record = [0; UNIT];
			// A slot that can't be read stops us: it may be the newer.
			disk.read_at(&mut record, offset)
				.map_err(|e| io_error(path, &e))?;
			match Root::decode(&record, offset, magic) {
				Ok(root) if best.is_none_or(|b| root.sequence > b.sequence) => best = Some(root),
				Ok(_) => {}
				// Written by a newer version: the older record isn't the
				// state any more.
				Err(e @ StoreFileProblem::UnsupportedVersion(_)) => return Err(problem(path, e)),
				Err(e) => wrong[slot] = e,
			}
		}
		let Some(root) = best else {
			let kind = wrong.iter().all(|w| *w == StoreFileProblem::WrongKind);
			return Err(problem(
				path,
				if kind {
					StoreFileProblem::WrongKind
				} else {
					StoreFileProblem::NoRoot
				},
			));
		};
		let space = SpaceMap::new(size.div_ceil(UNIT as u64));
		// Room for all the regions the map has room for. (A clone wouldn't
		// have it.)
		let list = || {
			let mut list = Vec::with_capacity(space.room() as usize * MAP_ENTRY);
			touch::vec(&mut list, 1);
			list
		};
		let (map_list, new_map_list) = (list(), list());
		// A page of the list for each `LIST_REGIONS` of those, and one more.
		let pages = space.room().div_ceil(LIST_REGIONS) as usize + 1;
		let refs = || {
			let mut refs = Vec::with_capacity(pages);
			touch::vec(&mut refs, PageRef::from_bytes(&[1; PageRef::SIZE]));
			refs
		};
		let mut top = Vec::with_capacity(pages * PageRef::SIZE);
		touch::vec(&mut top, 1);
		let mut blocks = Vec::with_capacity(2 * WRITE_BUFFER / UNIT);
		touch::vec(&mut blocks, PageRef::from_bytes(&[1; PageRef::SIZE]));
		let mut file = Self {
			disk,
			path: path.into(),
			magic: *magic,
			root,
			versions: Versions::new(root, root.sequence),
			space,
			map_list,
			lists: refs(),
			new_map_list,
			new_lists: refs(),
			top,
			buffers: std::array::from_fn(|_| Buffers::new()),
			ahead: None,
			blocks: {
				let mut blocks = Vec::with_capacity(2 * WRITE_BUFFER / UNIT);
				touch::vec(&mut blocks, PageRef::from_bytes(&[1; PageRef::SIZE]));
				blocks
			},
			failed: false,
			most: MOST,
		};
		file.load_map()?;
		Ok(file)
	}

	/// Reads the map of the last commit.
	fn load_map(&mut self) -> Result<(), Error> {
		let Some(top) = self.root.map else {
			return Ok(());
		};
		// Lengths are checked before there's memory for them: the top's, and
		// each page of the list's, all but the last whole and that one not
		// empty, each in one of its places.
		let pages = top.len() / PageRef::SIZE;
		if !top.len().is_multiple_of(PageRef::SIZE) || pages > self.lists.capacity() {
			return Err(self.bad_page(top));
		}
		let mut bytes = std::mem::take(&mut self.top);
		bytes.resize(top.len(), 0);
		let read = self.read(top, &mut bytes).map(|_| ());
		self.top = bytes;
		read?;
		let mut entries = std::mem::take(&mut self.map_list);
		entries.clear();
		self.lists.clear();
		for (page, bytes) in self.top.chunks(PageRef::SIZE).enumerate() {
			let list = PageRef::from_bytes(bytes.try_into().unwrap());
			let first = page as u64 * LIST_REGIONS;
			let places = space_map::list_places(first);
			let whole = page + 1 == pages || list.len() == LIST_PAGE;
			if !places.contains(&list.start)
				|| !whole
				|| list.len() > LIST_PAGE
				|| !list.len().is_multiple_of(MAP_ENTRY)
			{
				self.map_list = entries;
				return Err(self.bad_page(list));
			}
			let at = entries.len();
			entries.resize(at + list.len(), 0);
			if let Err(e) = self.read(list, &mut entries[at..]) {
				self.map_list = entries;
				return Err(e);
			}
			self.lists.push(list);
		}
		let regions = (entries.len() / MAP_ENTRY) as u64;
		for (region, entry) in (0..regions).zip(entries.chunks(MAP_ENTRY)) {
			let place = entry[0] & 1;
			let area = if entry[0] & 2 == 0 {
				Area::Main
			} else {
				Area::Index
			};
			let offset = space_map::places(region)[usize::from(place)] * UNIT as u64;
			let bad = || problem(&self.path, StoreFileProblem::BadPage(offset));
			let mut page = [0; MAP_PAGE];
			match self.disk.read_at(&mut page, offset) {
				Ok(()) => {}
				Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return Err(bad()),
				Err(e) => return Err(io_error(&self.path, &e)),
			}
			if entry != map_entry(&page, place, area) || !self.space.load(region, &page, area) {
				return Err(bad());
			}
		}
		self.map_list = entries;
		self.space.finish_loading();
		if !self.space.is_used(top.start, top.units()) {
			return Err(problem(&self.path, StoreFileProblem::WrongMap));
		}
		Ok(())
	}

	/// Starts comparing the free-space map with the pages the last commit
	/// reaches.
	pub fn check(&self) -> Result<Check<'_, D>, Error> {
		let mut check = Check {
			file: self,
			size: self.disk.size().map_err(|e| io_error(&self.path, &e))?,
			found: SpaceMap::new(self.space.end()),
		};
		if let Some(list) = self.root.map {
			check.mark(list)?;
		}
		Ok(check)
	}

	/// The payload of the last commit's root record.
	pub fn root(&self) -> &[u8] {
		self.root.payload()
	}

	/// How many commits the file has had.
	pub fn sequence(&self) -> u64 {
		self.root.sequence
	}

	/// How many bytes are in use, and how long the file needs to be for them.
	pub fn space(&self) -> (u64, u64) {
		let unit = UNIT as u64;
		(self.space.used() * unit, self.space.end() * unit)
	}

	/// Reads a page into the front of `buf`, which must have room for it
	/// (`PageRef::len`), and returns it. Fails if it isn't the page that was
	/// written.
	pub fn read<'b>(&self, page: PageRef, buf: &'b mut [u8]) -> Result<&'b [u8], Error> {
		read_page(&self.disk, &self.path, page, buf)
	}

	/// What another thread reads this file by, while it's written here. `disk`
	/// is the same file, opened once more. There can be `views::READERS`.
	pub fn reader<R: Disk>(&self, disk: R) -> Reader<R> {
		Reader {
			disk,
			path: self.path.clone(),
			seat: self.versions.join(),
		}
	}

	/// Starts a transaction.
	pub fn begin(&mut self) -> Result<Transaction<'_, D>, Error> {
		if self.failed {
			return Err(problem(&self.path, StoreFileProblem::EarlierFailure));
		}
		let oldest = self.versions.oldest();
		self.space.release(self.views(oldest));
		Ok(Transaction {
			file: self,
			failed: false,
		})
	}

	/// The versions being read, of which the commit `oldest`'s is the oldest.
	fn views(&self, oldest: u64) -> Views {
		Views {
			oldest,
			last: self.root.sequence,
		}
	}

	/// The error for something wrong with the file.
	pub(crate) fn problem(&self, found: StoreFileProblem) -> Error {
		problem(&self.path, found)
	}

	#[cfg(test)]
	pub(crate) fn into_disk(self) -> D {
		self.disk
	}

	#[cfg(test)]
	pub(crate) fn disk(&self) -> &D {
		&self.disk
	}

	/// The error for a page that isn't as it should be.
	pub(crate) fn bad_page(&self, page: PageRef) -> Error {
		bad_page(&self.path, page)
	}

	/// Syncs, after which `failed` says whether the file can still be used.
	fn sync(&mut self) -> Result<(), Error> {
		self.disk.sync().map_err(|e| {
			self.failed = true;
			io_error(&self.path, &e)
		})
	}

	/// Writes what this transaction changed of the free-space map, and of the
	/// list of its pages, and the new top of the list. The state on disk keeps
	/// its own.
	fn write_map(&mut self) -> Result<PageRef, Error> {
		// The top is a page like any other, so first it gets its place. That
		// may be in a region that wasn't in use, hence the one more. (The
		// pages of the list have places of their own.)
		if let Some(old) = self.root.map
			&& !self.space.free(old.start, old.units())
		{
			return Err(self.bad_page(old));
		}
		let pages = |regions: u64| regions.div_ceil(LIST_REGIONS) as usize * PageRef::SIZE;
		let most = pages(self.space.regions() + 1);
		let start = self.space.take(Area::Index, units(most));
		if !within(start, units(most), self.most) {
			return Err(problem(&self.path, StoreFileProblem::TooLarge));
		}
		// If it wasn't, the top may be a unit shorter: that's given back.
		let len = pages(self.space.regions());
		let extra = units(most) - units(len);
		if extra > 0 {
			self.space.free(start + units(len), extra);
		}

		// From here on, nothing changes the map.
		self.new_map_list.clear();
		self.new_lists.clear();
		self.top.clear();
		let regions = self.space.regions();
		for first in (0..regions).step_by(LIST_REGIONS as usize) {
			let at = self.new_map_list.len();
			let mut changed = false;
			for region in first..regions.min(first + LIST_REGIONS) {
				let old = self.map_list.chunks(MAP_ENTRY).nth(region as usize);
				let entry = match old {
					Some(old) if !self.space.is_changed(region) => old.try_into().unwrap(),
					_ => {
						changed = true;
						let place = old.map_or(0, |old| 1 - (old[0] & 1));
						let offset = space_map::places(region)[usize::from(place)] * UNIT as u64;
						let page = self.space.page(region);
						self.disk
							.write_at(&page, offset)
							.map_err(|e| io_error(&self.path, &e))?;
						map_entry(&page, place, self.space.area(region))
					}
				};
				self.new_map_list.extend_from_slice(&entry);
			}
			let entries = &self.new_map_list[at..];
			let old = self.lists.get((first / LIST_REGIONS) as usize);
			let list = match old {
				Some(old) if !changed && old.len() == entries.len() => *old,
				_ => {
					// To the place of its two that the state on disk doesn't use.
					let places = space_map::list_places(first);
					let place = old.map_or(0, |old| usize::from(old.start == places[0]));
					let list = PageRef {
						start: places[place],
						len: entries.len() as u32,
						checksum: page_checksum(entries),
					};
					self.disk
						.write_at(entries, list.offset())
						.map_err(|e| io_error(&self.path, &e))?;
					list
				}
			};
			self.new_lists.push(list);
			self.top.extend_from_slice(&list.to_bytes());
		}
		let top = PageRef {
			start,
			len: self.top.len() as u32,
			checksum: page_checksum(&self.top),
		};
		self.disk
			.write_at(&self.top, top.offset())
			.map_err(|e| io_error(&self.path, &e))?;
		Ok(top)
	}

	/// Has the blocks read ahead that `filling` of `area` will write in part.
	fn read_blocks_ahead(&mut self, area: Area) {
		let Some(ahead) = &self.ahead else {
			return;
		};
		let per_block = (FILE_BLOCK / UNIT) as u64;
		self.blocks.clear();
		for (start, bytes) in self.buffers[area as usize].filling.pieces() {
			let end = start + (bytes.len() / UNIT) as u64;
			for edge in [start, end] {
				if !edge.is_multiple_of(per_block) {
					self.blocks.push(PageRef {
						start: edge / per_block * per_block,
						len: FILE_BLOCK as u32,
						checksum: [0; 8],
					});
				}
			}
		}
		self.blocks.sort_unstable_by_key(|block| block.start);
		self.blocks.dedup();
		ahead.fetch(&self.blocks);
	}

	/// Writes what's `waiting` in `area`; what was `filling` is now.
	fn write_waiting(&mut self, area: Area) -> Result<(), Error> {
		let Buffers { filling, waiting } = &mut self.buffers[area as usize];
		let mut result = Ok(());
		for (start, bytes) in waiting.pieces() {
			if result.is_ok() {
				result = self.disk.write_at(bytes, start * UNIT as u64);
			}
		}
		waiting.clear();
		std::mem::swap(filling, waiting);
		result.map_err(|e| io_error(&self.path, &e))
	}

	/// Writes all pages waiting.
	fn flush(&mut self) -> Result<(), Error> {
		for area in [Area::Main, Area::Index] {
			self.read_blocks_ahead(area);
		}
		for area in [Area::Main, Area::Index] {
			self.write_waiting(area)?;
			self.write_waiting(area)?;
		}
		Ok(())
	}

	/// Has `ahead`, which reads this file, read pages before they're needed.
	pub fn set_read_ahead(&mut self, ahead: ReadAhead) {
		self.ahead = Some(ahead);
	}
	/// All that's waiting to be read ahead, with nobody to read it.
	#[cfg(test)]
	pub(crate) fn to_read_ahead(&self) -> Vec<PageRef> {
		self.ahead.as_ref().map_or(Vec::new(), ReadAhead::queued)
	}
}

/// A comparison of the free-space map with the pages in use; see
/// `PageFile::check`.
pub struct Check<'a, D> {
	file: &'a PageFile<D>,
	/// The length of the file.
	size: u64,
	/// A map with only the pages marked.
	found: SpaceMap,
}

impl<D: Disk> Check<'_, D> {
	/// Marks a page the root reaches. Fails if it can't be one: it isn't
	/// within the file, or overlaps another.
	pub fn mark(&mut self, page: PageRef) -> Result<(), Error> {
		let ends = page.offset() + page.len() as u64;
		if ends > self.size || !self.found.mark(page.start, page.units()) {
			return Err(self.file.bad_page(page));
		}
		Ok(())
	}

	/// Every page the root reaches is marked. Fails if the map has others in
	/// use, or not all of these.
	pub fn finish(self) -> Result<(), Error> {
		if !self.found.agrees_with(&self.file.space) {
			return Err(problem(&self.file.path, StoreFileProblem::WrongMap));
		}
		Ok(())
	}
}

/// Changes to a page file, made all at once by `commit`, or not at all if
/// it's dropped before.
pub struct Transaction<'a, D: Disk> {
	file: &'a mut PageFile<D>,
	/// Something couldn't be done, so it can't be committed.
	failed: bool,
}

impl<D: Disk> Transaction<'_, D> {
	/// The payload of the root record this transaction started from.
	pub fn root(&self) -> &[u8] {
		self.file.root()
	}

	pub(crate) fn bad_page(&self, page: PageRef) -> Error {
		self.file.bad_page(page)
	}

	pub(crate) fn problem(&self, found: StoreFileProblem) -> Error {
		self.file.problem(found)
	}

	/// See `PageFile::read`. Pages this transaction wrote can be read too.
	pub fn read<'b>(&self, page: PageRef, buf: &'b mut [u8]) -> Result<&'b [u8], Error> {
		let file = &*self.file;
		// Nearly all are of the state on disk, so they aren't waiting.
		let mut waiting = None;
		if !file.space.is_on_disk(page.start) {
			let buffers = file.buffers.iter().flat_map(|b| [&b.filling, &b.waiting]);
			waiting = buffers.into_iter().find_map(|b| b.get(page));
		}
		match waiting {
			Some(contents) => {
				buf[..page.len()].copy_from_slice(contents);
				verified(&file.path, page, &buf[..page.len()])
			}
			None => file.read(page, buf),
		}
	}

	/// Has `pages` read ahead, in about this order, if that's set up.
	pub fn read_ahead(&self, pages: &[PageRef]) {
		if let Some(ahead) = &self.file.ahead {
			ahead.fetch(pages);
		}
	}

	/// Writes a new page, of 1 to `MAX_PAGE` bytes.
	pub fn write(&mut self, contents: &[u8]) -> Result<PageRef, Error> {
		self.write_summed(contents, page_checksum(contents))
	}

	/// The same for one whose checksum, `sum`, was worked out before. (If it
	/// wasn't, no one can read it.)
	pub fn write_summed(&mut self, contents: &[u8], sum: [u8; 8]) -> Result<PageRef, Error> {
		self.write_in(Area::Main, contents, sum)
	}

	/// The same for a small page that says where others are. They're kept
	/// together, so a hard disk can read many without going over the file.
	pub fn write_index(&mut self, contents: &[u8]) -> Result<PageRef, Error> {
		self.write_in(Area::Index, contents, page_checksum(contents))
	}

	fn write_in(&mut self, area: Area, contents: &[u8], sum: [u8; 8]) -> Result<PageRef, Error> {
		assert!(!contents.is_empty() && contents.len() <= MAX_PAGE);
		let result = self.write_page(area, contents, sum);
		self.failed |= result.is_err();
		result
	}

	fn write_page(
		&mut self,
		area: Area,
		contents: &[u8],
		checksum: [u8; 8],
	) -> Result<PageRef, Error> {
		let file = &mut *self.file;
		let units = units(contents.len());
		let start = file.space.take(area, units);
		if !within(start, units, file.most) {
			return Err(problem(&file.path, StoreFileProblem::TooLarge));
		}
		let page = PageRef {
			start,
			len: contents.len() as u32,
			checksum,
		};
		let size = units as usize * UNIT;
		if size > WRITE_BUFFER {
			// Those before it go first: one may have had this space.
			file.flush()?;
			file.disk
				.write_at(contents, page.offset())
				.map_err(|e| io_error(&file.path, &e))?;
			return Ok(page);
		}
		if file.buffers[area as usize].filling.bytes.len() + size > WRITE_BUFFER {
			file.read_blocks_ahead(area);
			file.write_waiting(area)?;
		}
		file.buffers[area as usize].filling.add(start, contents);
		Ok(page)
	}

	/// Names a page that the state after this transaction doesn't use. If the
	/// state on disk does, its space can be used only once this commits. Fails
	/// if it can't be a page in use, or was freed already.
	pub fn free(&mut self, page: PageRef) -> Result<(), Error> {
		if !self.file.space.free(page.start, page.units()) {
			self.failed = true;
			return Err(self.file.bad_page(page));
		}
		Ok(())
	}

	/// Makes the changes durable, with `root` (at most `MAX_ROOT` bytes) as
	/// the new root record's payload. If it fails, the file is as it was,
	/// unless a sync or the root record's write failed: then that's known only
	/// once the file is opened again, and it's either as it was or as changed.
	pub fn commit(mut self, root: &[u8]) -> Result<(), Error> {
		assert!(root.len() <= MAX_ROOT);
		if self.failed {
			return Err(problem(&self.file.path, StoreFileProblem::EarlierFailure));
		}
		let result = self.commit_pages(root);
		self.failed = result.is_err();
		result
	}

	fn commit_pages(&mut self, root: &[u8]) -> Result<(), Error> {
		let file = &mut *self.file;
		file.flush()?;
		let map = file.write_map()?;
		file.sync()?;
		let root = Root::new(file.root.sequence + 1, Some(map), root);
		if let Err(e) = file.disk.write_at(&root.encode(&file.magic), root.offset()) {
			file.failed = true;
			return Err(io_error(&file.path, &e));
		}
		file.sync()?;
		file.root = root;
		std::mem::swap(&mut file.map_list, &mut file.new_map_list);
		std::mem::swap(&mut file.lists, &mut file.new_lists);
		// From here on, whoever begins to read reads this.
		let oldest = file.versions.publish(root, root.sequence);
		file.space.commit(file.views(oldest));
		Ok(())
	}
}

/// Reads a page file that another thread writes: see `PageFile::reader`.
pub struct Reader<D> {
	disk: D,
	path: Box<Path>,
	seat: Seat<Root>,
}

impl<D: Disk> Reader<D> {
	/// The file as the last commit left it, until the view is dropped. For as
	/// long as that takes, the file grows by all that's written: so a view is
	/// for one piece of work, and the next takes another.
	pub fn view(&mut self) -> View<'_, D> {
		let (root, _) = self.seat.enter();
		View { reader: self, root }
	}
}

/// A page file as one commit left it, whatever is written since.
pub struct View<'a, D: Disk> {
	reader: &'a Reader<D>,
	root: Root,
}

impl<D: Disk> View<'_, D> {
	/// See `PageFile::root`.
	pub fn root(&self) -> &[u8] {
		self.root.payload()
	}

	/// See `PageFile::sequence`.
	pub fn sequence(&self) -> u64 {
		self.root.sequence
	}

	/// See `PageFile::read`: a page its root record reaches.
	pub fn read<'b>(&self, page: PageRef, buf: &'b mut [u8]) -> Result<&'b [u8], Error> {
		read_page(&self.reader.disk, &self.reader.path, page, buf)
	}

	/// The error for something wrong with the file.
	pub(crate) fn problem(&self, found: StoreFileProblem) -> Error {
		problem(&self.reader.path, found)
	}
}

impl<D: Disk> Drop for View<'_, D> {
	fn drop(&mut self) {
		self.reader.seat.leave();
	}
}

impl PageFile<File> {
	/// The same, of a file: opened once more, as Windows does the reads of one
	/// open file one at a time.
	pub fn file_reader(&self) -> Result<Reader<File>, Error> {
		let file = File::open(&self.path).map_err(|e| io_error(&self.path, &e))?;
		Ok(self.reader(file))
	}
}

impl<D: Disk> Drop for Transaction<'_, D> {
	fn drop(&mut self) {
		// After a commit there's nothing left to give back.
		for buffers in &mut self.file.buffers {
			buffers.filling.clear();
			buffers.waiting.clear();
		}
		self.file.space.abort();
	}
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::test_support::{FuzzRng, allocations_during, fuzz, temp_dir, wait_until};
	use std::collections::{BTreeMap, HashSet};
	use std::ops::Range;
	use std::sync::Mutex;
	use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::SeqCst};
	use std::sync::mpsc::{Receiver, Sender, channel};
	use std::thread;

	const MAGIC: &[u8; 8] = b"TABTESTS";

	/// What a simulated disk does wrong, and when: at which write or sync,
	/// counting from now.
	#[derive(Clone, Copy, PartialEq, Debug)]
	pub(crate) enum Fault {
		/// The power goes: this and everything after fails.
		PowerCut(usize),
		/// This one fails, and the ones after work.
		Fails(usize),
		/// This read fails, and the others work. Reads are counted apart.
		ReadFails(usize),
	}

	pub(crate) fn open_disk(disk: SimDisk) -> Result<PageFile<SimDisk>, Error> {
		PageFile::open(disk, Path::new("test"), MAGIC)
	}

	/// The page file at `path`, of a simulated disk's bytes.
	pub(crate) fn open_file(path: &Path) -> Result<PageFile<File>, Error> {
		open(path, MAGIC)
	}

	/// A disk that keeps what isn't synced apart, so a test can cut the power
	/// and choose how much of it got there.
	#[derive(Clone, Default)]
	pub(crate) struct SimDisk {
		/// What reads see.
		now: Vec<u8>,
		/// What's certain to be there after a power cut.
		synced: Vec<u8>,
		/// Written since the last sync.
		waiting: Vec<(usize, Vec<u8>)>,
		fault: Option<Fault>,
		/// Writes and syncs so far.
		operations: usize,
		/// Reads so far, which several threads may do at once.
		reads: Arc<AtomicUsize>,
		/// The size of each write.
		writes: Vec<usize>,
		/// Where, and how much.
		written: Vec<(u64, usize)>,
	}

	impl SimDisk {
		/// All that reads see.
		pub(crate) fn bytes(&self) -> &[u8] {
			&self.now
		}

		pub(crate) fn new() -> Self {
			let mut disk = Self::default();
			init(&mut disk, MAGIC).unwrap();
			disk.operations = 0;
			disk
		}

		/// The same disk, with nothing done yet, that will do this wrong.
		pub(crate) fn with(mut self, fault: Fault) -> Self {
			self.fault = Some(fault);
			self.operations = 0;
			self.reads = Arc::default();
			self
		}

		/// Whether the read that was to fail did.
		pub(crate) fn failed_a_read(&self) -> bool {
			matches!(self.fault, Some(Fault::ReadFails(at)) if self.reads.load(SeqCst) > at)
		}

		/// The same disk, that does nothing wrong from now on.
		pub(crate) fn healed(mut self) -> Self {
			self.fault = None;
			self
		}

		fn operation(&mut self) -> io::Result<()> {
			let n = self.operations;
			self.operations += 1;
			match self.fault {
				Some(Fault::PowerCut(at)) if n >= at => Err(io::ErrorKind::Other.into()),
				Some(Fault::Fails(at)) if n == at => Err(io::ErrorKind::StorageFull.into()),
				_ => Ok(()),
			}
		}

		/// The disk after the power comes back: each sector that wasn't synced
		/// is as before, as written, or (if `torn`) part one and part the
		/// other. Each is written with a chance of `odds` in 4.
		pub(crate) fn after_power_cut(&self, rng: &mut FuzzRng, odds: usize, torn: bool) -> Self {
			let mut left = self.synced.clone();
			for (offset, data) in &self.waiting {
				let mut at = 0;
				while at < data.len() {
					let sector = (UNIT - (offset + at) % UNIT).min(data.len() - at);
					if rng.below(4) < odds {
						let n = if torn && rng.one_in(2) {
							rng.below(sector + 1)
						} else {
							sector
						};
						put(&mut left, offset + at, &data[at..at + n]);
					}
					at += sector;
				}
			}
			Self {
				now: left.clone(),
				synced: left,
				..Self::default()
			}
		}
	}

	fn put(file: &mut Vec<u8>, offset: usize, data: &[u8]) {
		if data.is_empty() {
			return;
		}
		// What's past the end is appended, not filled with zeros first: a
		// test build fills byte by byte.
		let within = data.len().min(file.len().saturating_sub(offset));
		if offset > file.len() {
			file.resize(offset, 0);
		}
		file[offset..offset + within].copy_from_slice(&data[..within]);
		file.extend_from_slice(&data[within..]);
	}

	impl Disk for SimDisk {
		fn read_at(&self, buf: &mut [u8], offset: u64) -> io::Result<()> {
			let n = self.reads.fetch_add(1, SeqCst);
			if self.fault == Some(Fault::ReadFails(n)) {
				return Err(io::ErrorKind::Other.into());
			}
			let from = (offset as usize).min(self.now.len());
			let there = self.now[from..].get(..buf.len());
			buf.copy_from_slice(there.ok_or(io::ErrorKind::UnexpectedEof)?);
			Ok(())
		}

		fn write_at(&mut self, data: &[u8], offset: u64) -> io::Result<()> {
			self.waiting.push((offset as usize, data.to_vec()));
			let result = self.operation();
			// What fails here got there all the same, unless the power is off.
			if !matches!(self.fault, Some(Fault::PowerCut(_))) || result.is_ok() {
				put(&mut self.now, offset as usize, data);
				self.writes.push(data.len());
				self.written.push((offset, data.len()));
			}
			result
		}

		fn sync(&mut self) -> io::Result<()> {
			self.operation()?;
			// What was written since is all that differs.
			for (offset, data) in std::mem::take(&mut self.waiting) {
				let end = (offset + data.len()).min(self.now.len());
				if offset < end {
					put(&mut self.synced, offset, &self.now[offset..end]);
				}
			}
			debug_assert_eq!(self.synced.len(), self.now.len());
			Ok(())
		}

		fn size(&self) -> io::Result<u64> {
			Ok(self.now.len() as u64)
		}
	}

	/// What a test keeps in a page file: contents by number. The root record
	/// points to a page that lists the others, as a tree's root does.
	type Model = BTreeMap<u32, Vec<u8>>;

	/// New contents by number, or `None` to remove.
	type Changes = Vec<(u32, Option<Vec<u8>>)>;

	/// The test's store: a page file and what's in it.
	struct Store<D: Disk> {
		file: PageFile<D>,
		pages: BTreeMap<u32, PageRef>,
	}

	impl<D: Disk> Store<D> {
		/// Opens it, reads all of it, and checks the map of free space.
		fn open(disk: D) -> Result<(Self, Model), Error> {
			let file = PageFile::open(disk, Path::new("test"), MAGIC)?;
			let mut check = file.check()?;
			let mut pages = BTreeMap::new();
			let mut model = Model::new();
			if !file.root().is_empty() {
				let list = PageRef::from_bytes(file.root().try_into().unwrap());
				check.mark(list)?;
				let mut buf = vec![0; list.len()];
				for entry in file.read(list, &mut buf)?.chunks(4 + PageRef::SIZE) {
					let number = u32::from_le_bytes(entry[..4].try_into().unwrap());
					let page = PageRef::from_bytes(entry[4..].try_into().unwrap());
					check.mark(page)?;
					let mut buf = vec![0; page.len()];
					model.insert(number, file.read(page, &mut buf)?.to_vec());
					pages.insert(number, page);
				}
			}
			check.finish()?;
			Ok((Self { file, pages }, model))
		}

		/// Makes `changes` (`None` removes) in one transaction, and commits it
		/// or not.
		fn change(
			&mut self,
			changes: &[(u32, Option<Vec<u8>>)],
			commit: bool,
		) -> Result<(), Error> {
			let mut pages = self.pages.clone();
			let mut txn = self.file.begin()?;
			for (number, contents) in changes {
				if let Some(old) = pages.remove(number) {
					txn.free(old)?;
				}
				if let Some(contents) = contents {
					let page = txn.write(contents)?;
					let mut buf = vec![0; page.len()];
					assert_eq!(txn.read(page, &mut buf)?, contents);
					pages.insert(*number, page);
				}
			}
			if !txn.root().is_empty() {
				let list = PageRef::from_bytes(txn.root().try_into().unwrap());
				txn.free(list)?;
			}
			if pages.is_empty() {
				if commit {
					txn.commit(&[])?;
				}
			} else {
				let mut list = Vec::new();
				for (number, page) in &pages {
					list.extend_from_slice(&number.to_le_bytes());
					list.extend_from_slice(&page.to_bytes());
				}
				let list = txn.write_index(&list)?;
				if commit {
					txn.commit(&list.to_bytes())?;
				}
			}
			if commit {
				self.pages = pages;
			}
			Ok(())
		}

		fn contents(&self) -> Model {
			let read = |page: &PageRef| {
				let mut buf = vec![0; page.len()];
				self.file.read(*page, &mut buf).unwrap().to_vec()
			};
			self.pages
				.iter()
				.map(|(n, page)| (*n, read(page)))
				.collect()
		}
	}

	/// All that `view` reaches, and the pages it's in.
	fn seen(view: &View<'_, impl Disk>) -> (Model, Vec<PageRef>) {
		let (mut model, mut pages) = (Model::new(), Vec::new());
		if view.root().is_empty() {
			return (model, pages);
		}
		let read = |page: PageRef| {
			let mut buf = vec![0; page.len()];
			view.read(page, &mut buf).unwrap().to_vec()
		};
		let list = PageRef::from_bytes(view.root().try_into().unwrap());
		pages.push(list);
		for entry in read(list).chunks(4 + PageRef::SIZE) {
			let number = u32::from_le_bytes(entry[..4].try_into().unwrap());
			let page = PageRef::from_bytes(entry[4..].try_into().unwrap());
			model.insert(number, read(page));
			pages.push(page);
		}
		(model, pages)
	}

	/// A simulated disk that several have open, and that's never to be written
	/// where one of them reads.
	#[derive(Clone)]
	struct Watched {
		disk: Arc<Mutex<SimDisk>>,
		/// The units each reads.
		read: Arc<Mutex<Vec<Vec<Range<u64>>>>>,
	}

	impl Disk for Watched {
		fn read_at(&self, buf: &mut [u8], offset: u64) -> io::Result<()> {
			self.disk.lock().unwrap().read_at(buf, offset)
		}

		fn write_at(&mut self, data: &[u8], offset: u64) -> io::Result<()> {
			let start = offset / UNIT as u64;
			let end = start + units(data.len());
			for read in self.read.lock().unwrap().iter().flatten() {
				assert!(read.end <= start || end <= read.start, "{read:?} is read");
			}
			self.disk.lock().unwrap().write_at(data, offset)
		}

		fn sync(&mut self) -> io::Result<()> {
			self.disk.lock().unwrap().sync()
		}

		fn size(&self) -> io::Result<u64> {
			self.disk.lock().unwrap().size()
		}
	}

	/// A thread that reads the `n`th's: each time it's told, it lets go of its
	/// view, if it has one, or takes one; and all it sees goes to `sees`.
	/// Meanwhile it's always what it was.
	fn reads(
		mut reader: Reader<Watched>,
		n: usize,
		told: &Receiver<()>,
		sees: &Sender<Option<(u64, Model)>>,
	) {
		let watched = reader.disk.clone();
		while told.recv().is_ok() {
			let view = reader.view();
			let (model, pages) = seen(&view);
			let its = pages
				.iter()
				.map(|page| page.start..page.start + page.units());
			watched.read.lock().unwrap()[n] = its.collect();
			sees.send(Some((view.sequence(), model.clone()))).unwrap();
			if told.recv().is_err() {
				return;
			}
			assert!(seen(&view).0 == model);
			watched.read.lock().unwrap()[n].clear();
			drop(view);
			sees.send(None).unwrap();
		}
	}

	#[test]
	fn a_view_stays_as_it_was() {
		read_while_its_written(0..4, 60);
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_store_views_stay_as_they_were() {
		read_while_its_written(0..60, 300);
	}

	/// For each of `seeds`, `steps` of these: a transaction, or one of three
	/// threads takes a view or lets go of it.
	fn read_while_its_written(seeds: Range<u64>, steps: usize) {
		for seed in seeds {
			let mut rng = FuzzRng::new(seed);
			let disk = Watched {
				disk: Arc::new(Mutex::new(SimDisk::new())),
				read: Arc::new(Mutex::new(vec![Vec::new(); 3])),
			};
			let (mut store, mut model) = Store::open(disk.clone()).unwrap();
			thread::scope(|scope| {
				let readers: Vec<_> = (0..3)
					.map(|n| {
						let ((tell, told), (sees, seen)) = (channel(), channel());
						let reader = store.file.reader(disk.clone());
						scope.spawn(move || reads(reader, n, &told, &sees));
						(tell, seen)
					})
					.collect();
				for _ in 0..steps {
					if rng.one_in(2) {
						let (tell, seen) = &readers[rng.below(3)];
						tell.send(()).unwrap();
						if let Some((sequence, seen)) = seen.recv().unwrap() {
							assert_eq!(sequence, store.file.sequence());
							assert!(seen == model, "seed {seed}");
						}
						continue;
					}
					let (changes, commit) = (some_changes(&mut rng), !rng.one_in(5));
					store.change(&changes, commit).unwrap();
					if commit {
						apply(&mut model, &changes);
					}
				}
			});
			// The map on disk is right as it is.
			let (store, found) = Store::open(disk.clone()).unwrap();
			assert!(found == model && store.contents() == model);
		}
	}

	/// Tells others that it's over once it's dropped: also if a test fails.
	struct Over<'a>(&'a AtomicBool);

	impl Drop for Over<'_> {
		fn drop(&mut self) {
			self.0.store(true, SeqCst);
		}
	}

	/// What was held is there for the next transaction as soon as it's let go
	/// of, not for the one after.
	#[test]
	fn space_let_go_of_is_used_by_the_next_transaction() {
		let (mut store, _) = Store::open(SimDisk::new()).unwrap();
		let mut reader = store.file.reader(SimDisk::new());
		let all: Changes = (0..10).map(|i| (i, Some(vec![1; 900]))).collect();
		store.change(&all, true).unwrap();
		let view = reader.view();
		store.change(&all, true).unwrap();
		drop(view);
		let (_, length) = store.file.space();
		store.change(&all, true).unwrap();
		assert!(store.file.space().1 < length);
	}

	/// Each of these threads reads the file over and over, one of them for as
	/// long as three commits take, while another writes it: a file, and as fast
	/// as they can.
	#[test]
	fn others_read_a_file_while_it_s_written() {
		let dir = temp_dir("page_file_views");
		let path = dir.join("test.dat");
		create(&path, MAGIC).unwrap();
		let file = platform::open_read_write(&path).unwrap();
		let (mut store, _) = Store::open(file).unwrap();
		let commits = AtomicU64::new(0);
		let read = [const { AtomicUsize::new(0) }; 3];
		let over = AtomicBool::new(false);
		thread::scope(|scope| {
			let _over = Over(&over);
			let mut threads = Vec::new();
			for (longest, read) in [0, 1, 3].into_iter().zip(&read) {
				let mut reader = store.file.reader(File::open(&path).unwrap());
				let (commits, over) = (&commits, &over);
				threads.push(scope.spawn(move || {
					while !over.load(SeqCst) {
						let view = reader.view();
						let (model, _) = seen(&view);
						// (Each version says in all its pages which it is.)
						let own = view.sequence().to_le_bytes();
						assert!(model.values().all(|page| page.starts_with(&own)));
						wait_until("commits", || {
							let done = commits.load(SeqCst);
							done >= view.sequence() + longest || over.load(SeqCst)
						});
						assert!(seen(&view).0 == model);
						read.fetch_add(1, SeqCst);
					}
				}));
			}
			let mut rng = FuzzRng::new(1);
			wait_until("all to have read", || {
				let sequence = commits.load(SeqCst) + 1;
				let page = |number: u32| {
					let mut page = sequence.to_le_bytes().to_vec();
					page.resize(8 + rng.below(3000), number as u8);
					(number, Some(page))
				};
				let changes: Changes = (0..12).map(page).collect();
				store.change(&changes, true).unwrap();
				commits.store(sequence, SeqCst);
				let failed = threads.iter().any(|thread| thread.is_finished());
				failed || read.iter().all(|read| read.load(SeqCst) >= 10)
			});
		});
		drop(store);
		let (_, found) = Store::open(platform::open_read_write(&path).unwrap()).unwrap();
		assert_eq!(found.len(), 12);
		fs::remove_dir_all(&dir).unwrap();
	}

	/// Somebody always reads a version before the last. The file takes no more
	/// room than for a few of them all the same.
	#[test]
	fn a_file_that_s_always_read_doesn_t_grow() {
		/// Commits `left` times, each while the version before is read, by one
		/// who began before the one of the version before that was done.
		/// Returns how long the file was, at the most.
		fn go_on(
			store: &mut Store<SimDisk>,
			before: Option<View<'_, SimDisk>>,
			left: usize,
		) -> u64 {
			let mut reader = store.file.reader(SimDisk::new());
			let view = reader.view();
			let all: Changes = (0..10).map(|i| (i, Some(vec![left as u8; 900]))).collect();
			store.change(&all, true).unwrap();
			drop(before);
			let length = store.file.space().1;
			match left {
				1 => length,
				_ => length.max(go_on(store, Some(view), left - 1)),
			}
		}
		let (mut store, _) = Store::open(SimDisk::new()).unwrap();
		go_on(&mut store, None, 1);
		let used = store.file.space().0;
		let longest = go_on(&mut store, None, crate::views::READERS);
		assert!(longest <= 5 * used, "{longest} for {used}");
	}

	/// A few changes, mostly of small pages.
	fn some_changes(rng: &mut FuzzRng) -> Changes {
		(0..1 + rng.below(6))
			.map(|_| {
				let most = if rng.one_in(10) { 20_000 } else { 1500 };
				let contents = || {
					let len = 1 + rng.below(most);
					(0..len).map(|_| rng.next() as u8).collect()
				};
				let contents: Vec<u8> = { contents }();
				(rng.below(12) as u32, (!rng.one_in(4)).then_some(contents))
			})
			.collect()
	}

	fn apply(model: &mut Model, changes: &[(u32, Option<Vec<u8>>)]) {
		for (number, contents) in changes {
			match contents {
				Some(contents) => model.insert(*number, contents.clone()),
				None => model.remove(number),
			};
		}
	}

	fn store_problem(e: &Error) -> StoreFileProblem {
		match e.code() {
			Code::StoreFile { problem, .. } => *problem,
			other => panic!("{other}"),
		}
	}

	/// Runs `script` until the power is cut at its `at`th write or sync, and
	/// checks what's there when it comes back, in every way of `outcomes`:
	/// the state before the commit that was cut short, or after it, whole. If
	/// that commit had returned, it's after. False if the script ended first.
	fn cut_power_at(
		at: usize,
		start: &SimDisk,
		script: &[(Changes, bool)],
		rng: &mut FuzzRng,
	) -> bool {
		let mut disk = start.clone();
		disk.operations = 0;
		disk.fault = Some(Fault::PowerCut(at));
		let (mut store, mut model) = Store::open(disk).unwrap();
		let mut next = model.clone();
		let mut cut = false;
		// Some of them while versions before are read, which changes where the
		// pages go.
		let mut readers = [(); 2].map(|_| store.file.reader(SimDisk::new()));
		let [one, other] = &mut readers;
		let _always = at.is_multiple_of(3).then(|| one.view());
		for few in script.chunks(2) {
			let _view = (!at.is_multiple_of(2)).then(|| other.view());
			for (changes, commit) in few {
				next = model.clone();
				if *commit {
					apply(&mut next, changes);
				}
				match store.change(changes, *commit) {
					Ok(()) => model = next.clone(),
					Err(_) => {
						cut = true;
						break;
					}
				}
			}
			if cut {
				break;
			}
		}
		let disk = &store.file.disk;
		for (odds, torn) in [(0, false), (4, false), (2, false), (1, true), (3, true)] {
			let after = disk.after_power_cut(rng, odds, torn);
			let (mut store, found) = Store::open(after)
				.unwrap_or_else(|e| panic!("cut at {at}, {odds} in 4, torn {torn}: {e}"));
			assert!(
				found == model || (cut && found == next),
				"cut at {at}, {odds} in 4, torn {torn}: neither before nor after"
			);
			// And it goes on from there.
			let changes = some_changes(rng);
			let mut model = found;
			apply(&mut model, &changes);
			store.change(&changes, true).unwrap();
			let (store, found) = Store::open(store.file.disk).unwrap();
			assert!(found == model && store.contents() == model);
		}
		cut
	}

	fn script(rng: &mut FuzzRng, len: usize) -> Vec<(Changes, bool)> {
		(0..len)
			.map(|_| (some_changes(rng), !rng.one_in(5)))
			.collect()
	}

	#[test]
	fn a_power_cut_at_any_moment_leaves_a_whole_state() {
		cut_power_at_every_moment(1..2, 3);
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_store_power_cuts() {
		cut_power_at_every_moment(0..12, 6);
	}

	/// For each of `seeds`, with a script of `len` transactions.
	fn cut_power_at_every_moment(seeds: Range<u64>, len: usize) {
		for seed in seeds {
			let mut rng = FuzzRng::new(seed);
			// From an empty file, and from one with a history.
			let (mut store, _) = Store::open(SimDisk::new()).unwrap();
			for (changes, commit) in script(&mut rng, seed as usize % 3 * 6) {
				store.change(&changes, commit).unwrap();
			}
			let start = store.file.disk;
			let script = script(&mut rng, len);
			let mut at = 0;
			while cut_power_at(at, &start, &script, &mut rng) {
				at += 1;
			}
			assert!(at > 10, "seed {seed}: only {at} moments");
		}
	}

	#[test]
	fn failed_writes_and_syncs_do_no_harm() {
		fail_at_every_moment(0..1, 5);
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_store_failed_writes_and_syncs() {
		fail_at_every_moment(0..12, 8);
	}

	/// For each of `seeds`, with a script of `len` transactions.
	fn fail_at_every_moment(seeds: Range<u64>, len: usize) {
		for seed in seeds {
			let mut rng = FuzzRng::new(seed);
			let script = script(&mut rng, len);
			for at in 0.. {
				let mut disk = SimDisk::new();
				disk.fault = Some(Fault::Fails(at));
				let (mut store, mut model) = Store::open(disk).unwrap();
				let mut failed = false;
				for (changes, commit) in &script {
					let mut next = model.clone();
					if *commit {
						apply(&mut next, changes);
					}
					let before = store.file.sequence();
					let result = store.change(changes, *commit);
					if result.is_ok() {
						model = next;
						continue;
					}
					failed = true;
					assert_eq!(
						store_problem(&result.unwrap_err()),
						StoreFileProblem::DiskFull
					);
					// What was there still is, whatever failed.
					assert_eq!(store.file.sequence(), before);
					assert!(store.contents() == model);
					if store.file.failed {
						// After a failed sync or root record, no more.
						let e = store.change(changes, true).unwrap_err();
						assert_eq!(store_problem(&e), StoreFileProblem::EarlierFailure);
						let (again, found) = Store::open(store.file.disk).unwrap();
						assert!(found == model || (*commit && found == next));
						(store, model) = (again, found);
					}
				}
				assert!(store.contents() == model);
				let (_, found) = Store::open(store.file.disk).unwrap();
				assert!(found == model, "seed {seed}, failure at {at}");
				if !failed {
					assert!(at > 10);
					break;
				}
			}
		}
	}

	/// The root record's write reports a failure but got there, so its pages
	/// may be the state now: writing over them would ruin it. After a failed
	/// sync, what's on disk isn't known either.
	#[test]
	fn nothing_is_written_once_the_state_on_disk_is_unknown() {
		// The page, the map's pages for it and for the top of the list of them,
		// that list's one page, the top, their sync, the root record, its sync.
		for (at, usable) in [true, true, true, true, true, false, false, false]
			.into_iter()
			.enumerate()
		{
			let mut disk = SimDisk::new();
			disk.fault = Some(Fault::Fails(at));
			let (mut store, _) = Store::open(disk).unwrap();
			let mut reader = store.file.reader(SimDisk::new());
			let mut txn = store.file.begin().unwrap();
			txn.write(b"page").unwrap();
			assert!(txn.commit(b"root").is_err());
			// Nor is it read by others.
			let view = reader.view();
			assert_eq!((view.root(), view.sequence()), (&[][..], 0));
			drop(view);
			assert_eq!(store.file.begin().is_ok(), usable, "failure at {at}");
		}
	}

	#[test]
	fn a_dropped_transaction_leaves_nothing_to_write() {
		let (mut store, _) = Store::open(SimDisk::new()).unwrap();
		store.file.begin().unwrap().write(b"page").unwrap();
		let writes = store.file.disk.writes.len();
		store.file.begin().unwrap().commit(b"").unwrap();
		// The map, the list of its one page, its top, and the root record.
		assert_eq!(
			store.file.disk.writes[writes..],
			[MAP_PAGE, MAP_ENTRY, PageRef::SIZE, UNIT]
		);
	}

	#[test]
	fn a_transaction_that_failed_cannot_be_committed() {
		let mut disk = SimDisk::new();
		disk.fault = Some(Fault::Fails(0));
		let (mut store, _) = Store::open(disk).unwrap();
		let mut txn = store.file.begin().unwrap();
		// Longer than the buffer, so written at once.
		assert!(txn.write(&vec![1; WRITE_BUFFER + 1]).is_err());
		let e = txn.commit(b"broken").unwrap_err();
		assert_eq!(store_problem(&e), StoreFileProblem::EarlierFailure);
		// The next one is fine.
		store.file.begin().unwrap().commit(b"good").unwrap();
		assert_eq!(store.file.root(), b"good");
	}

	/// A disk image with some commits, the state after the last, and the
	/// state before it.
	fn image(rng: &mut FuzzRng) -> (Vec<u8>, Model, Model) {
		let (mut store, mut model) = Store::open(SimDisk::new()).unwrap();
		let mut before = model.clone();
		for _ in 0..8 {
			let mut changes = some_changes(rng);
			// So that no two states are the same.
			changes.push((99, Some(rng.next().to_le_bytes().to_vec())));
			before = model.clone();
			apply(&mut model, &changes);
			store.change(&changes, true).unwrap();
		}
		(store.file.disk.synced, model, before)
	}

	fn open_image(image: &[u8]) -> Result<Model, Error> {
		let disk = SimDisk {
			now: image.to_vec(),
			synced: image.to_vec(),
			..SimDisk::default()
		};
		Store::open(disk).map(|(_, model)| model)
	}

	/// (A byte of every field, and some of the rest.)
	#[test]
	fn a_damaged_root_record_falls_back_to_the_one_before() {
		damage_root_records((0..UNIT).step_by(7));
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_store_damaged_root_records() {
		damage_root_records(0..UNIT);
	}

	fn damage_root_records(bytes: impl Iterator<Item = usize>) {
		let (image, model, before) = image(&mut FuzzRng::new(1));
		assert!(open_image(&image).unwrap() == model);
		let sequence = |slot: u64| {
			let at = slot as usize + 16;
			u64::from_le_bytes(image[at..at + 8].try_into().unwrap())
		};
		let (newer, older) = if sequence(SLOTS[0]) > sequence(SLOTS[1]) {
			(SLOTS[0], SLOTS[1])
		} else {
			(SLOTS[1], SLOTS[0])
		};
		for byte in bytes {
			let mut damaged = image.clone();
			damaged[newer as usize + byte] ^= 0x10;
			// The pages of the state before weren't used again yet.
			assert!(open_image(&damaged).unwrap() == before, "byte {byte}");
			let mut damaged = image.clone();
			damaged[older as usize + byte] ^= 0x10;
			assert!(open_image(&damaged).unwrap() == model, "byte {byte}");
			// Both.
			damaged[newer as usize + byte] ^= 0x10;
			let e = open_image(&damaged).unwrap_err();
			let expected = if byte < 8 {
				StoreFileProblem::WrongKind
			} else {
				StoreFileProblem::NoRoot
			};
			assert_eq!(store_problem(&e), expected, "byte {byte}");
		}
	}

	#[test]
	fn any_damage_to_a_page_is_noticed() {
		let (image, model, _) = image(&mut FuzzRng::new(2));
		let (store, _) = Store::open(SimDisk {
			now: image.clone(),
			..SimDisk::default()
		})
		.unwrap();
		for page in store.pages.values() {
			let step = (page.len() / 50).max(1);
			for byte in (0..page.len()).step_by(step) {
				let mut damaged = image.clone();
				damaged[page.offset() as usize + byte] ^= 1;
				let e = open_image(&damaged).unwrap_err();
				assert_eq!(store_problem(&e), StoreFileProblem::BadPage(page.offset()));
			}
		}
		// Bytes past the contents of a page aren't part of it.
		let page = store.pages.values().find(|p| p.len() % UNIT != 0).unwrap();
		let mut changed = image.clone();
		changed[page.offset() as usize + page.len()] ^= 1;
		assert!(open_image(&changed).unwrap() == model);
		// Cut short.
		let e = open_image(&image[..HEADER + UNIT]).unwrap_err();
		assert!(matches!(store_problem(&e), StoreFileProblem::BadPage(_)));
		let e = open_image(&image[..HEADER - 1]).unwrap_err();
		assert_eq!(store_problem(&e), StoreFileProblem::NoRoot);
	}

	/// The disk said a page was written, and kept what was there: a page that
	/// was good once, in the same place and of the same length.
	#[test]
	fn a_lost_write_is_noticed() {
		let (mut store, _) = Store::open(SimDisk::new()).unwrap();
		store.change(&[(1, Some(vec![1; 700]))], true).unwrap();
		let first = store.pages[&1];
		let old = store.file.disk.now[first.offset() as usize..][..700].to_vec();
		// Until a new page goes to the same place.
		for i in 2..100u8 {
			store.change(&[(1, Some(vec![i; 700]))], true).unwrap();
			if store.pages[&1].start == first.start {
				break;
			}
		}
		assert_eq!(store.pages[&1].start, first.start);
		put(&mut store.file.disk.now, first.offset() as usize, &old);
		let mut buf = [0; 700];
		let e = store.file.read(store.pages[&1], &mut buf).unwrap_err();
		assert_eq!(store_problem(&e), StoreFileProblem::BadPage(first.offset()));
	}

	/// A page's reference has room for a start below `MOST`, so none is made
	/// past it: the file is too large, and isn't written to.
	#[test]
	fn no_page_is_past_the_most_units() {
		assert!(within(MOST - 1, 1, MOST) && within(0, MOST, MOST));
		assert!(!within(MOST - 1, 2, MOST) && !within(MOST, 1, MOST));
		assert!(!within(u64::MAX, 2, MOST));
		let page = PageRef {
			start: MOST - 1,
			len: UNIT as u32,
			checksum: [3; 8],
		};
		assert_eq!(PageRef::from_bytes(&page.to_bytes()), page);
		let past = PageRef {
			start: MOST,
			..page
		};
		assert_ne!(PageRef::from_bytes(&past.to_bytes()), past);
		// A file at its most: a page that would go past is refused, and
		// the commit with it; what was there stays. (So small a most only
		// here: a file can't be written to `MOST` in a test.)
		let mut file = PageFile::open(SimDisk::new(), Path::new("test"), MAGIC).unwrap();
		let mut txn = file.begin().unwrap();
		let kept = txn.write(b"kept").unwrap();
		txn.commit(b"").unwrap();
		file.most = kept.start;
		let mut txn = file.begin().unwrap();
		let e = txn.write(&[7; UNIT]).unwrap_err();
		assert_eq!(store_problem(&e), StoreFileProblem::TooLarge);
		drop(txn);
		let file = PageFile::open(file.disk, Path::new("test"), MAGIC).unwrap();
		let mut buf = vec![0; 4];
		assert_eq!(file.read(kept, &mut buf).unwrap(), b"kept");
		file.check().unwrap();
	}

	#[test]
	fn pages_that_cannot_be_are_refused() {
		let (mut store, _) = Store::open(SimDisk::new()).unwrap();
		store.change(&[(1, Some(vec![1; 700]))], true).unwrap();
		let page = store.pages[&1];
		let bad = [
			PageRef { start: 0, ..page },
			PageRef {
				start: (1 << 40) - 1,
				..page
			},
			PageRef { len: 0, ..page },
			PageRef {
				len: (1 << 24) - 1,
				..page
			},
		];
		let disk = store.file.disk.clone();
		let file = PageFile::open(disk, Path::new("test"), MAGIC).unwrap();
		let mut check = file.check().unwrap();
		for page in bad {
			let e = check.mark(page).unwrap_err();
			assert_eq!(store_problem(&e), StoreFileProblem::BadPage(page.offset()));
		}
		check.mark(page).unwrap();
		// Used twice.
		assert!(check.mark(page).is_err());
		assert!(
			check
				.mark(PageRef {
					start: page.start + 1,
					..page
				})
				.is_err()
		);

		for page in bad {
			let mut txn = store.file.begin().unwrap();
			assert!(txn.free(page).is_err());
			assert!(txn.commit(&[]).is_err());
		}
		let mut txn = store.file.begin().unwrap();
		txn.free(page).unwrap();
		assert!(txn.free(page).is_err());
		assert!(txn.commit(&[]).is_err());
		let mut buf = vec![0; 1 << 24];
		for page in bad {
			assert!(store.file.read(page, &mut buf).is_err());
		}
	}

	#[test]
	fn a_page_ref_is_stored_in_16_bytes() {
		let page = PageRef {
			start: 0x01_0203_0405,
			len: 0x0A_0B0C,
			checksum: *b"checksum",
		};
		let bytes = page.to_bytes();
		assert_eq!(bytes[..8], [5, 4, 3, 2, 1, 0x0C, 0x0B, 0x0A]);
		assert_eq!(&bytes[8..], b"checksum");
		assert_eq!(PageRef::from_bytes(&bytes), page);
	}

	/// A page written and freed in one transaction leaves room for another,
	/// even while it's still waiting in the buffer.
	#[test]
	fn a_page_can_take_the_place_of_one_never_committed() {
		let (mut store, _) = Store::open(SimDisk::new()).unwrap();
		let mut txn = store.file.begin().unwrap();
		let first = txn.write(b"first").unwrap();
		let other = txn.write(b"other").unwrap();
		txn.free(first).unwrap();
		txn.free(other).unwrap();
		// Two units: no search for that many has been past their place yet.
		let contents = [3; UNIT + 1];
		let page = txn.write(&contents).unwrap();
		assert_eq!(page.start, first.start);
		let mut buf = [0; UNIT + 1];
		assert!(txn.read(page, &mut buf).unwrap() == contents);
		txn.commit(&page.to_bytes()).unwrap();
		assert!(store.file.read(page, &mut buf).unwrap() == contents);
	}

	#[test]
	fn neighbors_are_written_together() {
		let mut file = PageFile::open(SimDisk::new(), Path::new("test"), MAGIC).unwrap();
		let mut txn = file.begin().unwrap();
		for i in 0..50u32 {
			txn.write(&i.to_le_bytes().repeat(200)).unwrap();
		}
		txn.commit(b"").unwrap();
		// The header, 50 pages of 1 KiB (all in one region) a buffer at a
		// time, the map (two pages), its list (one page), the top of the list,
		// and the root record.
		let full = (50 * 1024usize).div_ceil(WRITE_BUFFER);
		assert_eq!(file.disk.writes.len(), 1 + full + 5);
	}

	/// A commit writes only the pages of the map it changed, each over the
	/// older of its two.
	#[test]
	fn only_what_changed_of_the_map_is_written() {
		let mut file = PageFile::open(SimDisk::new(), Path::new("test"), MAGIC).unwrap();
		let mut txn = file.begin().unwrap();
		for _ in 0..100 {
			txn.write(&[1; 20 * UNIT]).unwrap();
		}
		txn.commit(b"").unwrap();
		let regions = file.space.regions() as usize;
		assert!(regions > 10);
		let pages = file.lists.len();
		assert_eq!(pages, regions.div_ceil(LIST_REGIONS as usize));
		let mut lists = vec![file.map_list.clone()];
		let mut firsts = vec![file.lists[0].start];
		for _ in 0..4 {
			let before = file.disk.writes.len();
			let mut txn = file.begin().unwrap();
			txn.write(b"small").unwrap();
			txn.commit(b"").unwrap();
			let maps = file.disk.writes[before..].iter();
			let maps = maps.filter(|n| **n == MAP_PAGE).count();
			assert!((1..=3).contains(&maps), "{maps}");
			// And of the list, only the pages of what changed, and the top.
			let writes = &file.disk.writes[before..];
			let listed = writes.iter().filter(|n| **n == LIST_PAGE).count();
			assert!((1..=3).contains(&listed), "{listed}");
			assert!(writes.contains(&(pages * PageRef::SIZE)));
			lists.push(file.map_list.clone());
			firsts.push(file.lists[0].start);
		}
		// The first region changed every time, and so its page of the list.
		let places: Vec<u8> = lists.iter().map(|l| l[0] & 1).collect();
		assert_eq!(places, [0, 1, 0, 1, 0]);
		let [one, two] = space_map::list_places(0);
		assert_eq!(firsts, [one, two, one, two, one]);
		// As it's read again.
		let (list, lists, used) = (file.map_list.clone(), file.lists.clone(), file.space.used());
		let file = PageFile::open(file.disk, Path::new("test"), MAGIC).unwrap();
		assert!(file.map_list == list && file.lists == lists);
		assert_eq!(file.space.used(), used);
	}

	/// The list of the map's pages grows by an entry for each region, so at
	/// some sizes it takes a unit more. No space is lost there, growing or
	/// shrinking.
	#[test]
	fn no_space_is_lost_as_the_list_of_the_map_grows() {
		grow_the_list(1);
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_store_list_of_the_map_grows() {
		grow_the_list(4);
	}

	/// The list of the map's pages was one page, of `MAX_PAGE` at most, so a
	/// file could have no more regions than that has entries: here 4,096,
	/// 256 MiB (16 TiB at the real sizes). Now it's in pages of its own.
	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_store_a_file_past_one_page_of_the_list() {
		let old_most = MAX_PAGE / MAP_ENTRY;
		let mut file = PageFile::open(SimDisk::new(), Path::new("test"), MAGIC).unwrap();
		let mut pages = Vec::new();
		// Each takes more than half of a region, so a region of its own.
		while (file.space.regions() as usize) <= old_most + 2 * LIST_REGIONS as usize {
			let mut txn = file.begin().unwrap();
			for _ in 0..256 {
				pages.push(txn.write(&[7; MAX_PAGE]).unwrap());
			}
			txn.commit(b"").unwrap();
		}
		let regions = file.space.regions();
		assert!(file.top.len() / PageRef::SIZE > MAX_PAGE / LIST_PAGE);
		let mut file = PageFile::open(file.disk, Path::new("test"), MAGIC).unwrap();
		assert_eq!(file.space.regions(), regions);
		let mut check = file.check().unwrap();
		for page in &pages {
			check.mark(*page).unwrap();
		}
		check.finish().unwrap();
		// And back: the end, then the beginning.
		let mut txn = file.begin().unwrap();
		for page in pages.drain(pages.len() - 300..) {
			txn.free(page).unwrap();
		}
		for page in pages.drain(..300) {
			txn.free(page).unwrap();
		}
		txn.commit(b"").unwrap();
		let file = PageFile::open(file.disk, Path::new("test"), MAGIC).unwrap();
		let mut check = file.check().unwrap();
		for page in &pages {
			check.mark(*page).unwrap();
		}
		check.finish().unwrap();
		assert!(file.space.regions() < regions);
	}

	/// Until it has taken a unit more `times` times.
	fn grow_the_list(times: usize) {
		let mut file = PageFile::open(SimDisk::new(), Path::new("test"), MAGIC).unwrap();
		let mut pages = Vec::new();
		let check = |file: &PageFile<SimDisk>, pages: &[PageRef]| {
			let mut check = file.check().unwrap();
			for page in pages {
				check.mark(*page).unwrap();
			}
			let regions = file.space.regions();
			assert!(check.finish().is_ok(), "{regions} regions");
		};
		// Each takes more than half of a region.
		let per_unit = UNIT / MAP_ENTRY;
		for _ in 0..times * per_unit + 5 {
			let mut txn = file.begin().unwrap();
			pages.push(txn.write(&[1; MAX_PAGE]).unwrap());
			txn.commit(b"").unwrap();
			check(&file, &pages);
		}
		assert!(file.space.regions() as usize > times * per_unit);
		while let Some(page) = pages.pop() {
			let mut txn = file.begin().unwrap();
			txn.free(page).unwrap();
			txn.commit(b"").unwrap();
			check(&file, &pages);
		}
	}

	/// Pages that say where others are go where the last ones did, also once
	/// the file is opened again.
	#[test]
	fn areas_are_kept_in_the_file() {
		let mut file = PageFile::open(SimDisk::new(), Path::new("test"), MAGIC).unwrap();
		let region = |page: PageRef| page.start / REGION;
		let mut areas = Vec::new();
		for _ in 0..3 {
			let mut txn = file.begin().unwrap();
			let main = txn.write(b"page").unwrap();
			let index = txn.write_index(b"index").unwrap();
			txn.commit(b"").unwrap();
			areas.push((region(main), region(index)));
			file = PageFile::open(file.disk, Path::new("test"), MAGIC).unwrap();
		}
		assert_eq!(areas, [(0, 1); 3]);
	}

	/// Whatever is wrong with the map or the list of its pages, the file
	/// isn't opened.
	#[test]
	fn a_bad_map_is_refused() {
		let mut file = PageFile::open(SimDisk::new(), Path::new("test"), MAGIC).unwrap();
		let mut txn = file.begin().unwrap();
		txn.write(b"page").unwrap();
		txn.commit(b"").unwrap();
		let list = file.root.map.unwrap();
		let good = file.disk.now.clone();
		// Opens the file with `data` written at `offset`, and a root record
		// that has `list`.
		let open = |data: &[u8], offset: u64, list: PageRef| {
			let mut now = good.clone();
			put(&mut now, offset as usize, data);
			let mut disk = SimDisk {
				synced: now.clone(),
				now,
				..SimDisk::default()
			};
			let root = Root::new(9, Some(list), b"");
			disk.write_at(&root.encode(MAGIC), root.offset()).unwrap();
			PageFile::open(disk, Path::new("test"), MAGIC)
				.map(|file| file.space.used())
				.map_err(|e| store_problem(&e))
		};
		assert_eq!(open(&[], 0, list), Ok(file.space.used()));

		// A page of the map with more in use than was written.
		let map = space_map::places(0)[usize::from(file.map_list[0] & 1)] * UNIT as u64;
		let last = map + MAP_PAGE as u64 - 1;
		let bad = Err(StoreFileProblem::BadPage(map));
		assert_eq!(open(&[0x80], last, list), bad);

		// A top with a piece of a reference at the end.
		let refer = |contents: &[u8], start| PageRef {
			start,
			len: contents.len() as u32,
			checksum: page_checksum(contents),
		};
		let top = file.top.clone();
		let mut longer = top.clone();
		longer.push(0);
		let bad = Err(StoreFileProblem::BadPage(list.offset()));
		let to = refer(&longer, list.start);
		assert_eq!(open(&longer, list.offset(), to), bad);

		// A top where the map says it's free.
		let free = file.space.end() + 1;
		let to = refer(&top, free);
		let wrong = Err(StoreFileProblem::WrongMap);
		assert_eq!(open(&top, to.offset(), to), wrong);

		// A page of the list: elsewhere than its places; with a piece of an
		// entry at the end; not the one written there; or short, but for the
		// last.
		let page = file.lists[0];
		let with = |page: PageRef| {
			let mut top = page.to_bytes().to_vec();
			top.extend_from_slice(&file.top[PageRef::SIZE..]);
			top
		};
		let named = |top: &[u8], data: &[u8], offset: u64| {
			let mut now = good.clone();
			put(&mut now, list.offset() as usize, top);
			let to = refer(top, list.start);
			let mut disk = SimDisk {
				synced: now.clone(),
				now,
				..SimDisk::default()
			};
			disk.write_at(data, offset).unwrap();
			let root = Root::new(9, Some(to), b"");
			disk.write_at(&root.encode(MAGIC), root.offset()).unwrap();
			PageFile::open(disk, Path::new("test"), MAGIC).map_err(|e| store_problem(&e))
		};
		let entries = &file.map_list[..page.len()];
		let elsewhere = refer(entries, free);
		let bad = |page: PageRef| Some(StoreFileProblem::BadPage(page.offset()));
		let refused = |top: &[u8], data: &[u8], offset: u64| named(top, data, offset).err();
		assert_eq!(
			refused(&with(elsewhere), entries, elsewhere.offset()),
			bad(elsewhere)
		);
		let mut longer = entries.to_vec();
		longer.push(0);
		let long = refer(&longer, page.start);
		assert_eq!(refused(&with(long), &longer, page.offset()), bad(long));
		assert_eq!(refused(&top, &[9; MAP_ENTRY], page.offset()), bad(page));
		assert!(page.len() < LIST_PAGE);
		let twice = [page.to_bytes(), page.to_bytes()].concat();
		assert_eq!(refused(&twice, &[], 0), bad(page));
		// Short, in its place, with another after it in that one's place.
		let next = refer(&[0; MAP_ENTRY], space_map::list_places(LIST_REGIONS)[0]);
		let then = [page.to_bytes(), next.to_bytes()].concat();
		assert_eq!(refused(&then, &[0; MAP_ENTRY], next.offset()), bad(page));
		// The last, in its place, but longer than a page of the list.
		let most = vec![0; LIST_PAGE + MAP_ENTRY];
		let over = refer(&most, page.start);
		assert_eq!(refused(&with(over), &most, over.offset()), bad(over));
		assert!(named(&top, &[], 0).is_ok());

		// A page past the end of the file, where the map has room.
		let past = refer(b"page", good.len() as u64 / UNIT as u64 + 1);
		assert!(file.check().unwrap().mark(past).is_err());
	}

	/// What only a bug could do: the map has a page in use that nothing
	/// reaches, or one free that something does.
	#[test]
	fn a_wrong_map_is_found() {
		let mut file = PageFile::open(SimDisk::new(), Path::new("test"), MAGIC).unwrap();
		let mut txn = file.begin().unwrap();
		let kept = txn.write(b"kept").unwrap();
		let other = txn.write(b"other").unwrap();
		txn.commit(b"").unwrap();
		let result = |file: &PageFile<SimDisk>, pages: &[PageRef]| {
			let mut check = file.check().unwrap();
			for page in pages {
				check.mark(*page).unwrap();
			}
			check.finish().map_err(|e| store_problem(&e))
		};
		assert_eq!(result(&file, &[kept, other]), Ok(()));
		let wrong = Err(StoreFileProblem::WrongMap);
		assert_eq!(result(&file, &[kept]), wrong);
		let mut txn = file.begin().unwrap();
		txn.free(other).unwrap();
		txn.commit(b"").unwrap();
		assert_eq!(result(&file, &[kept, other]), wrong);
		assert_eq!(result(&file, &[kept]), Ok(()));
	}

	/// Writes wait until the blocks they write in part were read ahead, and
	/// none is missed, whatever the sizes of the pages and of the free space.
	#[test]
	fn blocks_written_in_part_are_read_ahead() {
		let mut rng = FuzzRng::new(3);
		let mut file = open_disk(SimDisk::new()).unwrap();
		file.set_read_ahead(ReadAhead::without_threads());
		let mut pages: Vec<PageRef> = Vec::new();
		let mut checked = 0;
		for _ in 0..30 {
			let mut txn = file.begin().unwrap();
			for i in (0..pages.len()).rev() {
				if rng.one_in(4) {
					txn.free(pages.swap_remove(i)).unwrap();
				}
			}
			let mut asked = HashSet::new();
			for i in 0..=60 {
				let before = asked.clone();
				let writes = txn.file.disk.written.len();
				if i < 60 {
					pages.push(txn.write(&vec![1; 1 + rng.below(4000)]).unwrap());
				} else {
					txn.file.flush().unwrap();
				}
				let queued = txn.file.to_read_ahead();
				asked.extend(queued.iter().map(PageRef::offset));
				// Only the last ones are written as soon as they're asked for.
				let asked = if i < 60 { &before } else { &asked };
				for (offset, len) in &txn.file.disk.written[writes..] {
					let block = FILE_BLOCK as u64;
					for edge in [*offset, offset + *len as u64] {
						if !edge.is_multiple_of(block) {
							assert!(asked.contains(&(edge / block * block)), "{edge}");
							checked += 1;
						}
					}
				}
			}
			txn.commit(b"").unwrap();
		}
		assert!(checked > 500, "{checked}");
	}

	/// Any write that fails makes the commit fail, also if the ones after it
	/// work.
	#[test]
	fn a_failed_write_among_others_is_not_forgotten() {
		let mut file = open_disk(SimDisk::new()).unwrap();
		let mut txn = file.begin().unwrap();
		let pages = [(); 9].map(|_| txn.write(&[1; UNIT]).unwrap());
		txn.commit(b"").unwrap();
		// Every other one's space, so that nothing written is together.
		let mut txn = file.begin().unwrap();
		for page in pages.iter().step_by(2) {
			txn.free(*page).unwrap();
		}
		txn.commit(b"").unwrap();
		let mut disk = file.into_disk();
		for at in 0..5 {
			disk = disk.with(Fault::Fails(at));
			let mut file = open_disk(disk).unwrap();
			let mut txn = file.begin().unwrap();
			for _ in 0..5 {
				txn.write(&[2; UNIT]).unwrap();
			}
			let e = txn.commit(b"").unwrap_err();
			assert_eq!(store_problem(&e), StoreFileProblem::DiskFull);
			assert_eq!(file.sequence(), 2);
			disk = file.into_disk();
		}
	}

	/// What a dropped transaction had waiting, in both buffers, isn't written
	/// by the next.
	#[test]
	fn a_dropped_transaction_forgets_what_was_waiting() {
		let mut file = open_disk(SimDisk::new()).unwrap();
		let mut txn = file.begin().unwrap();
		for _ in 0..2 {
			txn.write(&[1; WRITE_BUFFER]).unwrap();
		}
		drop(txn);
		let buffers = &file.buffers[Area::Main as usize];
		for buffer in [&buffers.filling, &buffers.waiting] {
			assert!(buffer.bytes.is_empty() && buffer.pieces.is_empty());
		}
	}

	/// A page can take the space of one written and freed in the same
	/// transaction. Then it's the one that's there.
	#[test]
	fn space_can_be_used_twice_in_a_transaction() {
		// Pages that fill buffers in between, and the size of the last.
		for (fill, len) in [(0, 400), (1, 400), (2, 400), (0, WRITE_BUFFER + 1)] {
			let mut file = open_disk(SimDisk::new()).unwrap();
			let mut txn = file.begin().unwrap();
			let old = [WRITE_BUFFER, 2 * UNIT].map(|len| txn.write(&vec![1; len]).unwrap());
			for _ in 0..fill {
				txn.write(&[2; WRITE_BUFFER]).unwrap();
			}
			for old in old {
				txn.free(old).unwrap();
			}
			let new = txn.write(&vec![3; len]).unwrap();
			assert_eq!(new.start, old[0].start);
			let mut buf = vec![0; len];
			assert_eq!(txn.read(new, &mut buf).unwrap(), vec![3; len]);
			txn.commit(b"").unwrap();
			assert_eq!(file.read(new, &mut buf).unwrap(), vec![3; len]);
		}
	}

	#[test]
	fn space_is_used_again() {
		change_many_times(200);
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_store_space_is_used_again() {
		change_many_times(5000);
	}

	fn change_many_times(times: usize) {
		let mut rng = FuzzRng::new(5);
		let (mut store, _) = Store::open(SimDisk::new()).unwrap();
		let mut largest = 0;
		for round in 0..times {
			store.change(&some_changes(&mut rng), true).unwrap();
			if round == 100 {
				largest = store.file.disk.now.len();
			}
		}
		let size = store.file.disk.now.len();
		assert!(size < largest * 2, "from {largest} to {size}");
		// Nothing is lost: a file opened afresh has the same in use.
		let used = store.file.space().0;
		let (again, _) = Store::open(store.file.disk).unwrap();
		assert_eq!(again.file.space().0, used);
	}

	#[test]
	fn transactions_do_not_allocate() {
		let dir = temp_dir("page_file_allocations");
		let path = dir.join("test.dat");
		create(&path, MAGIC).unwrap();
		let mut file = open(&path, MAGIC).unwrap();
		let mut reader = file.file_reader().unwrap();
		let contents = vec![3; 5000];
		let mut buf = vec![0; 5000];
		let mut old: Option<PageRef> = None;
		for _ in 0..3 {
			let allocations = allocations_during(|| {
				let view = reader.view();
				let mut txn = file.begin().unwrap();
				if let Some(old) = old {
					txn.free(old).unwrap();
				}
				let page = txn.write(&contents).unwrap();
				txn.read(page, &mut buf).unwrap();
				txn.commit(&page.to_bytes()).unwrap();
				file.read(page, &mut buf).unwrap();
				assert_eq!(view.root().is_empty(), old.is_none());
				if let Some(old) = old {
					view.read(old, &mut buf).unwrap();
				}
				old = Some(page);
			});
			assert_eq!(allocations, 0);
		}
		drop((file, reader));
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_real_file_works_the_same() {
		let dir = temp_dir("page_file_real");
		let path = dir.join("test.dat");
		let problem_of =
			|result: Result<PageFile<File>, Error>| store_problem(&result.err().unwrap());
		assert_eq!(problem_of(open(&path, MAGIC)), StoreFileProblem::NotFound);
		// What's left of an earlier try doesn't matter.
		fs::write(dir.join("test.dat.tmp"), b"half a file").unwrap();
		create(&path, MAGIC).unwrap();
		assert!(!dir.join("test.dat.tmp").exists());
		let e = create(&path, MAGIC).unwrap_err();
		assert_eq!(store_problem(&e), StoreFileProblem::AlreadyExists);
		assert_eq!(
			problem_of(open(&path, b"TABOTHER")),
			StoreFileProblem::WrongKind
		);
		assert_eq!(problem_of(open(&dir, MAGIC)), StoreFileProblem::IsDirectory);

		let mut rng = FuzzRng::new(9);
		let mut model = Model::new();
		for _ in 0..5 {
			let file = platform::open_read_write(&path).unwrap();
			let (mut store, found) = Store::open(file).unwrap();
			assert!(found == model);
			for _ in 0..5 {
				let changes = some_changes(&mut rng);
				apply(&mut model, &changes);
				store.change(&changes, true).unwrap();
			}
			// One page longer than the buffer.
			let long = (50, Some(vec![rng.next() as u8; WRITE_BUFFER + 10]));
			apply(&mut model, std::slice::from_ref(&long));
			store.change(&[long], true).unwrap();
			assert!(store.contents() == model);
		}

		// A version this build doesn't know.
		let mut record = [0; UNIT];
		let mut file = platform::open_read_write(&path).unwrap();
		file.read_at(&mut record, 0).unwrap();
		record[8..12].copy_from_slice(&2u32.to_le_bytes());
		let sum = root_checksum(&record);
		record[CHECKSUM].copy_from_slice(&sum);
		file.write_at(&record, 0).unwrap();
		assert_eq!(
			problem_of(open(&path, MAGIC)),
			StoreFileProblem::UnsupportedVersion(2)
		);
		drop(file);
		fs::remove_dir_all(&dir).unwrap();
	}

	/// Random histories with power cuts one after another, and damage: what's
	/// opened is a state that was committed, or it's refused.
	#[test]
	#[ignore = "slow; CI runs it in a job of its own"]
	#[cfg(not(coverage))]
	fn fuzz_page_file() {
		fuzz("page file", |seed| {
			let mut rng = FuzzRng::new(seed);
			let mut start = SimDisk::new();
			for _ in 0..6 {
				let len = 1 + rng.below(8);
				let script = script(&mut rng, len);
				let at = rng.below(len * 5);
				cut_power_at(at, &start, &script, &mut rng);
				// On from what one such cut leaves.
				let mut disk = start.clone();
				disk.operations = 0;
				disk.fault = Some(Fault::PowerCut(at));
				let (mut store, _) = Store::open(disk).unwrap();
				for (changes, commit) in &script {
					if store.change(changes, *commit).is_err() {
						break;
					}
				}
				start = store.file.disk.after_power_cut(&mut rng, 2, true);
			}
			let (image, model, before) = image(&mut rng);
			for _ in 0..20 {
				let mut damaged = image.clone();
				for _ in 0..1 + rng.below(4) {
					let area = if rng.one_in(3) { HEADER } else { damaged.len() };
					let at = rng.below(area);
					damaged[at] ^= 1 << rng.below(8);
				}
				if rng.one_in(6) {
					damaged.truncate(rng.below(image.len()));
				}
				if let Ok(found) = open_image(&damaged) {
					assert!(found == model || found == before, "a state that never was");
				}
			}
		});
	}
}
