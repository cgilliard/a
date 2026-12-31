//! `sync.dat`: the headers of the chain being synced to, above where it
//! parts from the store's (see `header_sync`), kept while the blocks are
//! fetched along it. It goes once the store has caught up with it.
//!
//! ```text
//!   0..8    magic: TABSYNCH
//!   8..12   format version 1, little-endian
//!  12..16   the lowest height, `from`
//!  16..20   the height `turn`, `from` − 1 or above
//!  20..24   the tip's height
//!  24..56   the chain's work to the tip (`target::Work::to_bytes`)
//!  56..88   the tip's id
//!  88..96   the first 8 bytes of the BLAKE3 hash of bytes 0..88
//!  96..     the headers, 236 bytes each (see `header::Header::to_bytes`):
//!           those from `turn` down to `from`, then those from `turn` + 1
//!           up. So header N has the (`turn` − N)th place, counted from 0, if
//!           it's no higher than `turn`, and else the (N − `from`)th.
//! ```
//!
//! A chain's headers come from its tip down, and are kept in `sync.new` as they're
//! linked, the highest first. When they're the chain's, that's the file: the tip is put
//! after them, and the head before, and it's named `sync.dat`. What comes after its tip
//! goes at the end. So nothing is ever put in order again, however long the chain is. If
//! another chain parts from it higher up, the fewer are copied: the headers that are only
//! the new one's into this file, or those that both have into the new one's.
//!
//! Nothing here waits for the disk, but for [`Reader::settle`], before a state is
//! swapped in along the chain. (The chain thread does that, which reads the file then by
//! a reader of its own.) So if the power goes, what was written last may not be
//! there, whatever the head says. As the file's opened, each header is held to the one
//! above it, whose `before` is its id, and the tip to the head. The chain is as far as
//! that's so, and what's above is synced again. (A read of the file: for a node that was
//! stopped as it synced. The store's own headers are read as it opens too.) If the head
//! isn't whole, or nothing is, the file goes. `sync.new`, `sync.tmp` and `sync.old` go
//! whatever they have. The headers are cheap to sync again.
//!
//! A long file takes a while to remove, too: one that's to go is named `sync.old`, and
//! who has the time removes it ([`SyncFile::gone`]).
//!
//! A chain that goes on from the store's tip begins in memory: up to [`FEW`]
//! headers of it. For a node that has caught up that's all there ever is; and if it
//! stops before it has a block, it isn't left with a header whose block may be nowhere.
//!
//! [`Ours`] is the chain header sync goes by: the store's, and above
//! `from`, this file's.
//!
//! Nothing is allocated after opening.

use crate::blake3;
use crate::domain::Hash;
use crate::error::{Code, Error, StoreFileProblem};
use crate::header::{self, Header};
use crate::header_sync::Chain;
use crate::page_file::{Disk, io_error};
use crate::platform;
use crate::store::Known;
use crate::target::Work;
use crate::touch;
use std::fs::File;
use std::io;
use std::path::Path;
use std::sync::Arc;

pub const SYNC_FILE: &str = "sync.dat";
const NEW_FILE: &str = "sync.new";
const TMP_FILE: &str = "sync.tmp";
const OLD_FILE: &str = "sync.old";
/// Where each is among [`SyncFile::paths`].
const DAT: usize = 0;
const NEW: usize = 1;
const TMP: usize = 2;
const OLD: usize = 3;
const MAGIC: [u8; 8] = *b"TABSYNCH";
const VERSION: u32 = 1;
/// The bytes before the first header.
const HEAD: usize = 96;
/// Where the head's hash is.
const HASHED: usize = 88;
const BYTES: u64 = header::BYTES as u64;
/// How many headers are moved at once, on the stack.
const RUN: usize = 64;
/// A header's bytes.
type Line = [u8; header::BYTES];

/// The most headers of a chain that are kept in memory, before they go to
/// `sync.dat`.
pub const FEW: usize = 16;

/// Which place each header has in a file: see the module's doc.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Places {
	from: u32,
	turn: u32,
}

impl Places {
	/// Those of a file of headers from `from` up, the lowest first.
	fn rising(from: u32) -> Self {
		let turn = from.checked_sub(1).expect("above the chain's first");
		Self { from, turn }
	}

	/// Where the header at `height` is.
	fn of(&self, height: u32) -> u64 {
		let place = match height <= self.turn {
			true => self.turn - height,
			false => height - self.from,
		};
		HEAD as u64 + u64::from(place) * BYTES
	}

	/// How many of the `left` headers from `at` up are moved at once: side by side in
	/// the file.
	fn run(&self, at: u32, left: usize) -> usize {
		let most = match at <= self.turn {
			true => (self.turn - at) as usize + 1,
			false => RUN,
		};
		left.min(most).min(RUN)
	}

	/// Where the run of `n` headers from `at` up begins; and whether the highest is
	/// first.
	fn start(&self, at: u32, n: usize) -> (u64, bool) {
		match at <= self.turn {
			true => (self.of(at + n as u32 - 1), true),
			false => (self.of(at), false),
		}
	}

	/// Reads a run of the headers from `at` up into the front of `lines`, the lowest
	/// first: as many as it returns.
	fn read(&self, file: &File, at: u32, lines: &mut [Line]) -> io::Result<usize> {
		let n = self.run(at, lines.len());
		let (start, turned) = self.start(at, n);
		let run = &mut lines[..n];
		file.read_at(run.as_flattened_mut(), start)?;
		if turned {
			run.reverse();
		}
		Ok(n)
	}

	/// Writes `lines`, the headers from `at` up, the lowest first.
	fn write(&self, file: &mut File, mut at: u32, mut lines: &[Line]) -> io::Result<()> {
		let mut buf = [[0; header::BYTES]; RUN];
		while !lines.is_empty() {
			let n = self.run(at, lines.len());
			let (run, rest) = lines.split_at(n);
			let (start, turned) = self.start(at, n);
			let out = &mut buf[..n];
			out.copy_from_slice(run);
			if turned {
				out.reverse();
			}
			file.write_at(out.as_flattened(), start)?;
			(at, lines) = (at + n as u32, rest);
		}
		Ok(())
	}
}

/// The headers at `heights`, from the file `from` to the file `to`.
fn copy(
	from: (&File, Places),
	to: (&mut File, Places),
	heights: std::ops::Range<u32>,
) -> io::Result<()> {
	let mut buf = [[0; header::BYTES]; RUN];
	let mut at = heights.start;
	while at < heights.end {
		let left = ((heights.end - at) as usize).min(RUN);
		let n = from.1.read(from.0, at, &mut buf[..left])?;
		to.1.write(to.0, at, &buf[..n])?;
		at += n as u32;
	}
	Ok(())
}

/// The chain: in `sync.dat`, or in memory ([`SyncFile::few`]).
struct Synced {
	file: Option<(File, Places)>,
	from: u32,
	tip: u32,
	work: Work,
	/// It was longer as the file was written, so `work` isn't known: it's added up as it's
	/// checked against the store.
	short: bool,
}

/// `sync.new`: the headers of the chain to `tip` from `low` to `top`, kept the highest
/// first.
struct Keeping {
	file: File,
	tip: Hash,
	top: u32,
	low: u32,
}

/// `sync.dat`, if there's one, and a chain's headers being kept.
pub struct SyncFile {
	/// `sync.dat`, `sync.new`, `sync.tmp` and `sync.old`; and the directory they're in.
	paths: [Arc<Path>; 4],
	dir: Arc<Path>,
	chain: Option<Synced>,
	/// The chain's headers, if they aren't in the file: the lowest first.
	few: Vec<Header>,
	keeping: Option<Keeping>,
	/// There's a `sync.old` to be removed.
	old: bool,
	/// How many chains there have been, one after another.
	chains: u64,
	/// A write failed: nothing more is written until it's opened again, as
	/// for `headers.dat`.
	failed: bool,
}

/// Opens what's in `dir`: `sync.dat`, as far as it's whole. A file of that name
/// that isn't one is [`StoreFileProblem::WrongKind`], or of a version it
/// can't read; it isn't let go.
pub fn open(dir: &Path) -> Result<SyncFile, Error> {
	let paths = [SYNC_FILE, NEW_FILE, TMP_FILE, OLD_FILE];
	let paths: [Arc<Path>; 4] = paths.map(|name| dir.join(name).into());
	for path in &paths[NEW..] {
		remove(path)?;
	}
	let dat = &paths[DAT];
	let chain = match platform::exists(dat) {
		false => None,
		true => {
			if dat.is_dir() {
				return Err(problem(dat, StoreFileProblem::IsDirectory));
			}
			let file = platform::open_read_write(dat).map_err(|e| io_error(dat, &e))?;
			let synced = read(file, dat)?;
			if synced.is_none() {
				remove(dat)?;
			}
			synced
		}
	};
	let mut few = Vec::with_capacity(FEW);
	touch::vec(&mut few, Header::default());
	Ok(SyncFile {
		paths,
		dir: dir.into(),
		chain,
		few,
		keeping: None,
		old: false,
		chains: 0,
		failed: false,
	})
}

fn problem(path: &Path, problem: StoreFileProblem) -> Error {
	Error::new(Code::StoreFile {
		path: path.into(),
		problem,
	})
}

fn remove(path: &Path) -> Result<(), Error> {
	match platform::remove_file(path) {
		Err(e) if e.kind() != io::ErrorKind::NotFound => Err(io_error(path, &e)),
		_ => Ok(()),
	}
}

/// What a head says.
struct Head {
	places: Places,
	tip: u32,
	work: Work,
	id: Hash,
}

impl Head {
	fn to_bytes(&self) -> [u8; HEAD] {
		let mut head = [0; HEAD];
		head[..8].copy_from_slice(&MAGIC);
		head[8..12].copy_from_slice(&VERSION.to_le_bytes());
		head[12..16].copy_from_slice(&self.places.from.to_le_bytes());
		head[16..20].copy_from_slice(&self.places.turn.to_le_bytes());
		head[20..24].copy_from_slice(&self.tip.to_le_bytes());
		head[24..56].copy_from_slice(&self.work.to_bytes());
		head[56..HASHED].copy_from_slice(&self.id);
		let hash = blake3::hash(&head[..HASHED]);
		head[HASHED..].copy_from_slice(&hash[..8]);
		head
	}

	/// `None` if it isn't its hash, or says what can't be.
	fn from_bytes(head: &[u8; HEAD]) -> Option<Self> {
		let word = |at: usize| u32::from_le_bytes(head[at..at + 4].try_into().expect("4 bytes"));
		let bytes = |at: usize| head[at..at + 32].try_into().expect("32 bytes");
		let (from, turn, tip) = (word(12), word(16), word(20));
		let whole = head[HASHED..] == blake3::hash(&head[..HASHED])[..8];
		(whole && from > 0 && from <= tip && turn >= from - 1).then(|| Self {
			places: Places { from, turn },
			tip,
			work: Work::from_bytes(&bytes(24)),
			id: bytes(56),
		})
	}
}

/// The chain in `file`, as far as it's whole: `None` if its head isn't, or nothing is.
fn read(file: File, path: &Path) -> Result<Option<Synced>, Error> {
	let fail = |e: io::Error| io_error(path, &e);
	let size = file.size().map_err(fail)?;
	let mut head = [0; HEAD];
	file.read_at(&mut head[..size.min(HEAD as u64) as usize], 0)
		.map_err(fail)?;
	// What was never on the disk is zeros.
	if head == [0; HEAD] {
		return Ok(None);
	}
	if size < 12 || head[..8] != MAGIC {
		return Err(problem(path, StoreFileProblem::WrongKind));
	}
	let version = u32::from_le_bytes(head[8..12].try_into().expect("4 bytes"));
	if version != VERSION {
		return Err(problem(path, StoreFileProblem::UnsupportedVersion(version)));
	}
	let Some(head) = Head::from_bytes(&head) else {
		return Ok(None);
	};
	let whole = whole_to(&file, size, &head).map_err(fail)?;
	Ok(whole.map(|tip| Synced {
		file: Some((file, head.places)),
		from: head.places.from,
		tip,
		work: head.work,
		short: tip < head.tip,
	}))
}

/// How high the chain in `file`, of `size` bytes, is whole: each header at its place, and
/// held to by the one above it, or, if it's the tip, by `head`.
fn whole_to(file: &File, size: u64, head: &Head) -> io::Result<Option<u32>> {
	let Head { places, tip, .. } = *head;
	// (The lowest is the last of those that are the highest first.)
	let there = size.saturating_sub(HEAD as u64) / BYTES;
	let top = match u64::from(places.from) + there {
		above if above <= u64::from(places.turn) => return Ok(None),
		above => (above - 1).min(u64::from(tip)) as u32,
	};
	let mut lines = [[0; header::BYTES]; RUN];
	// The id of the one below; and the highest that's held to.
	let (mut below, mut held): (Option<Hash>, _) = (None, None);
	let mut at = places.from;
	while at <= top {
		let left = ((top - at) as usize + 1).min(RUN);
		let n = places.read(file, at, &mut lines[..left])?;
		for line in &lines[..n] {
			let header = Header::from_bytes(line);
			if header.height != at || below.is_some_and(|below| header.before != below) {
				return Ok(held);
			}
			held = below.map(|_| at - 1);
			below = Some(header.id());
			at += 1;
		}
	}
	Ok(match below == Some(head.id) {
		true => Some(tip),
		false => held,
	})
}

impl SyncFile {
	/// The tip's height, if there's a chain.
	pub fn tip(&self) -> Option<u32> {
		self.chain.as_ref().map(|c| c.tip)
	}

	/// The lowest height of the chain, if there's one: where it parts from
	/// the store's, or above.
	pub fn from(&self) -> Option<u32> {
		self.chain.as_ref().map(|c| c.from)
	}

	/// The chain's work to its tip, if there's one.
	pub fn work(&self) -> Option<Work> {
		self.chain.as_ref().map(|c| c.work)
	}

	/// Which chain it is: another number once another is synced, or begun; the same
	/// while more headers come after its tip.
	pub fn which(&self) -> u64 {
		self.chains
	}

	/// The chain's header at `height`, if it has it.
	pub fn header(&self, height: u32) -> Result<Option<Header>, Error> {
		let Some(c) = &self.chain else {
			return Ok(None);
		};
		if height < c.from || height > c.tip {
			return Ok(None);
		}
		match &c.file {
			Some((file, places)) => header_in(file, *places, &self.paths[DAT], height).map(Some),
			None => Ok(Some(self.few[(height - c.from) as usize])),
		}
	}

	/// What another thread reads the chain by, if it's in the file ([`SyncFile::write`]):
	/// for as long as nothing's written there. Allocates nothing.
	pub fn reader(&self) -> Result<Option<Reader>, Error> {
		let Some(c) = &self.chain else {
			return Ok(None);
		};
		let Some((file, places)) = &c.file else {
			return Ok(None);
		};
		let path = &self.paths[DAT];
		Ok(Some(Reader {
			file: file.try_clone().map_err(|e| io_error(path, &e))?,
			places: *places,
			from: c.from,
			tip: c.tip,
			path: Arc::clone(path),
			dir: Arc::clone(&self.dir),
		}))
	}

	fn writable(&self) -> Result<(), Error> {
		match self.failed {
			true => Err(problem(&self.paths[DAT], StoreFileProblem::EarlierFailure)),
			false => Ok(()),
		}
	}

	/// What a write did: a failure is the file's, and nothing more is
	/// written.
	fn written<T>(&mut self, path: usize, result: io::Result<T>) -> Result<T, Error> {
		result.map_err(|e| {
			self.failed = true;
			io_error(&self.paths[path], &e)
		})
	}

	/// The file `path`, which nothing here has open, is to go, if it's there.
	fn go(&mut self, path: usize) -> Result<(), Error> {
		match platform::rename(&self.paths[path], &self.paths[OLD]) {
			Ok(()) => self.old = true,
			Err(e) if e.kind() == io::ErrorKind::NotFound => {}
			Err(e) => return self.written(path, Err(e)),
		}
		Ok(())
	}

	/// The file that's to be removed, if there's one since this was last asked. (If
	/// another's to go before it is, that one takes its place, and its name.)
	pub fn gone(&mut self) -> Option<Arc<Path>> {
		std::mem::take(&mut self.old).then(|| Arc::clone(&self.paths[OLD]))
	}

	/// `header`, after the tip, and the chain's work with it, `work`. With
	/// no chain, `header` is after the store's tip: a chain of it alone, in
	/// memory.
	pub fn extend(&mut self, header: &Header, work: Work) -> Result<(), Error> {
		self.writable()?;
		let Some(c) = &mut self.chain else {
			self.few.clear();
			self.few.push(*header);
			self.chains += 1;
			self.chain = Some(Synced {
				file: None,
				from: header.height,
				tip: header.height,
				work,
				short: false,
			});
			return Ok(());
		};
		assert_eq!(header.height, c.tip + 1, "the header after the tip");
		if c.file.is_none() && self.few.len() == FEW {
			self.write()?;
		}
		let c = self.chain.as_mut().expect("a chain");
		let result = match &mut c.file {
			Some((file, places)) => put_tip(file, *places, header, work),
			None => {
				self.few.push(*header);
				Ok(())
			}
		};
		self.written(DAT, result)?;
		let c = self.chain.as_mut().expect("a chain");
		(c.tip, c.work) = (header.height, work);
		Ok(())
	}

	/// The chain ends at `height`, one of its own, from now on: its work to there is
	/// `work`.
	pub fn cut(&mut self, height: u32, work: Work) -> Result<(), Error> {
		self.writable()?;
		let tip = self.header(height)?.expect("a height of the chain");
		let c = self.chain.as_mut().expect("a chain");
		let result = match &mut c.file {
			None => {
				self.few.truncate((height - c.from) as usize + 1);
				Ok(())
			}
			Some((file, places)) => put_head(file, *places, &tip, work),
		};
		self.written(DAT, result)?;
		let c = self.chain.as_mut().expect("a chain");
		(c.tip, c.work) = (height, work);
		self.chains += 1;
		Ok(())
	}

	/// The chain is in the file, if there's one, and not in memory alone: a node that's
	/// started again has it, to go on with a state that's taken along it.
	pub fn write(&mut self) -> Result<(), Error> {
		let Some(c) = self.chain.as_ref().filter(|c| c.file.is_none()) else {
			return Ok(());
		};
		let (places, work) = (Places::rising(c.from), c.work);
		self.writable()?;
		let mut lines = [[0; header::BYTES]; FEW];
		for (line, header) in lines.iter_mut().zip(&self.few) {
			*line = header.to_bytes();
		}
		let (lines, tip) = (&lines[..self.few.len()], self.few.last().expect("a chain"));
		// (Under another name till it's whole, as a node that's stopped now may be
		// started again.)
		let made = made(&self.paths[TMP]).and_then(|mut file| {
			places.write(&mut file, places.from, lines)?;
			put_head(&mut file, places, tip, work)?;
			platform::rename(&self.paths[TMP], &self.paths[DAT])?;
			Ok(file)
		});
		let file = self.written(TMP, made)?;
		self.chain.as_mut().expect("a chain").file = Some((file, places));
		Ok(())
	}

	/// Headers of the chain to `tip` that link down to it: `headers`, from
	/// the height `first`, the lowest first, are below those kept of it. A
	/// chain that isn't the one being kept begins again.
	pub fn keep(&mut self, tip: &Hash, first: u32, headers: &[u8]) -> Result<(), Error> {
		let (lines, rest) = headers.as_chunks::<{ header::BYTES }>();
		assert!(rest.is_empty(), "whole headers");
		self.writable()?;
		if lines.is_empty() {
			return Ok(());
		}
		let top = first + lines.len() as u32 - 1;
		if self.keeping.as_ref().is_none_or(|k| k.tip != *tip) {
			if self.keeping.take().is_some() {
				self.go(NEW)?;
			}
			let file = made(&self.paths[NEW]);
			let file = self.written(NEW, file)?;
			self.keeping = Some(Keeping {
				file,
				tip: *tip,
				top,
				low: top + 1,
			});
		}
		let k = self.keeping.as_mut().expect("a chain kept");
		assert_eq!(top + 1, k.low, "the headers below those kept");
		let places = Places {
			from: first,
			turn: k.top,
		};
		let result = places.write(&mut k.file, first, lines);
		self.written(NEW, result)?;
		self.keeping.as_mut().expect("a chain kept").low = first;
		Ok(())
	}

	/// The chain to `tip`, its work `work`, is the one to sync to: its
	/// headers from `from` up are those kept, and below, ours.
	pub fn synced(&mut self, tip: &Header, from: u32, work: Work) -> Result<(), Error> {
		self.writable()?;
		let ours = self.from().map_or(0, |low| from.saturating_sub(low));
		let Some(mut k) = self.keeping.take() else {
			assert_eq!(from, tip.height, "the chain kept");
			// Its tip alone, after ours below it.
			match self.chain.as_mut().filter(|_| ours > 0) {
				Some(c) => {
					c.tip = from - 1;
					self.few.truncate(ours as usize);
					self.chains += 1;
				}
				None => self.forget()?,
			}
			return self.extend(tip, work);
		};
		assert!(
			k.tip == tip.id() && k.low == from && k.top + 1 == tip.height,
			"the chain kept"
		);
		let mut chain = self.chain.take();
		self.chains += 1;
		let kept = Places { from, turn: k.top };
		if let Some(Synced {
			file: Some((file, places)),
			from: low,
			..
		}) = &mut chain
			&& ours > tip.height - from
		{
			// Fewer are its own than ours too: after those, in ours.
			let result = copy((&k.file, kept), (file, *places), from..tip.height)
				.and_then(|()| put_tip(file, *places, tip, work));
			let (low, places) = (*low, *places);
			self.written(DAT, result)?;
			drop(k);
			self.go(NEW)?;
			let file = chain.and_then(|c| c.file).map(|(file, _)| (file, places));
			self.chain = Some(Synced {
				file,
				from: low,
				tip: tip.height,
				work,
				short: false,
			});
			return Ok(());
		}
		// Ours below its own, in its file, which is the chain's from now on.
		let places = Places {
			from: from - ours,
			turn: k.top,
		};
		let to = (&mut k.file, places);
		let result = match &chain {
			Some(Synced {
				file: Some((file, old)),
				..
			}) => copy((file, *old), to, places.from..from),
			_ => (self.few.iter().take(ours as usize))
				.try_for_each(|h| places.write(to.0, h.height, &[h.to_bytes()])),
		};
		let result = result.and_then(|()| put_tip(&mut k.file, places, tip, work));
		self.written(NEW, result)?;
		if chain.take().is_some_and(|c| c.file.is_some()) {
			self.go(DAT)?;
		}
		let named = platform::rename(&self.paths[NEW], &self.paths[DAT]);
		self.written(DAT, named)?;
		self.chain = Some(Synced {
			file: Some((k.file, places)),
			from: places.from,
			tip: tip.height,
			work,
			short: false,
		});
		Ok(())
	}

	/// What was kept of the chain to `tip` goes.
	pub fn dropped(&mut self, tip: &Hash) -> Result<(), Error> {
		match self.keeping.take_if(|k| k.tip == *tip) {
			Some(k) => {
				drop(k);
				self.go(NEW)
			}
			None => Ok(()),
		}
	}

	/// The chain synced goes, if there's one: it's refused.
	pub fn forget(&mut self) -> Result<(), Error> {
		match self.chain.take().is_some_and(|c| c.file.is_some()) {
			true => self.go(DAT),
			false => Ok(()),
		}
	}

	/// Lets the chain go if the store's has caught up with it, or doesn't go
	/// on to it: for after the store's tip moves, and as it's opened.
	pub fn check<D: Disk>(&mut self, store: &Known<D>) -> Result<(), Error> {
		let Some(c) = &self.chain else {
			return Ok(());
		};
		let (from, tip) = (c.from, c.tip);
		let ours = *store.tip();
		let goes_on = match ours.height {
			// Its tip is one of the chain's, below the chain's tip.
			height if height >= from => height < tip && self.header(height)? == Some(ours),
			// The chain is after its tip.
			height if height + 1 == from => {
				self.header(from)?.map(|first| first.before) == Some(ours.id())
			}
			_ => false,
		};
		match goes_on {
			true => self.count(store),
			false => self.forget(),
		}
	}

	/// The chain's work, if it isn't known: added up from the store's.
	fn count<D: Disk>(&mut self, store: &Known<D>) -> Result<(), Error> {
		let Some(c) = self.chain.as_ref().filter(|c| c.short) else {
			return Ok(());
		};
		let (from, tip) = (c.from, c.tip);
		let below = (store.work_to(from - 1)?).zip(store.header(from - 1)?);
		let (mut work, mut before) = below.expect("the store's below it");
		for height in from..=tip {
			work = work.with(&store.adds(&before));
			before = self.header(height)?.expect("one of the chain's");
		}
		let c = self.chain.as_mut().expect("a chain");
		(c.work, c.short) = (work, false);
		Ok(())
	}
}

/// The chain that's in `sync.dat`, for another thread ([`SyncFile::reader`]).
pub struct Reader {
	file: File,
	places: Places,
	from: u32,
	tip: u32,
	path: Arc<Path>,
	dir: Arc<Path>,
}

impl Reader {
	/// The lowest height of the chain.
	pub fn from(&self) -> u32 {
		self.from
	}

	/// The chain's header at `height`, if it has it.
	pub fn header(&self, height: u32) -> Result<Option<Header>, Error> {
		if height < self.from || height > self.tip {
			return Ok(None);
		}
		header_in(&self.file, self.places, &self.path, height).map(Some)
	}

	/// What's in the file is there for good when this returns, though the power goes: for
	/// before a state is swapped in along it, as the store is made from it then. It waits
	/// for the disk. Nothing's to be written between this and the end of the swap: headers
	/// that came last might be all that shows those below to be the chain's.
	pub fn settle(&self) -> Result<(), Error> {
		(platform::sync(&self.file))
			.and_then(|()| platform::sync_dir(&self.dir))
			.map_err(|e| io_error(&self.path, &e))
	}
}

/// The header at `height` in `file`, at `path`, which has it where `places` says.
fn header_in(file: &File, places: Places, path: &Path, height: u32) -> Result<Header, Error> {
	let mut bytes = [0; header::BYTES];
	let at = places.of(height);
	(file.read_at(&mut bytes, at)).map_err(|e| io_error(path, &e))?;
	let header = Header::from_bytes(&bytes);
	match header.height == height {
		true => Ok(header),
		false => Err(problem(path, StoreFileProblem::BadPage(at))),
	}
}

/// A file made at `path`, empty, to be written and read.
fn made(path: &Path) -> io::Result<File> {
	platform::create(path).and_then(|_| platform::open_read_write(path))
}

/// The head of the chain to `tip`, its work `work`.
fn put_head(file: &mut File, places: Places, tip: &Header, work: Work) -> io::Result<()> {
	let head = Head {
		places,
		tip: tip.height,
		work,
		id: tip.id(),
	};
	file.write_at(&head.to_bytes(), 0)
}

/// `tip` at its place, and the head.
fn put_tip(file: &mut File, places: Places, tip: &Header, work: Work) -> io::Result<()> {
	places.write(file, tip.height, &[tip.to_bytes()])?;
	put_head(file, places, tip, work)
}

/// The chain header sync goes by: the store's, and above `sync`'s `from`,
/// `sync`'s. `proof` checks a chain's proof, for
/// [`Chain::proof`]. A read or write that fails is kept, and seen by
/// [`Ours::failed`]: the store's files can't be gone on with then.
///
/// Or, while the blocks of `sync`'s chain don't come, only as far as there are
/// blocks ([`Ours::here`]).
pub struct Ours<'a, D: Disk, P> {
	pub known: &'a Known<D>,
	pub sync: &'a mut SyncFile,
	pub proof: P,
	here: Option<u32>,
	beside: Option<Header>,
	failed: Option<Error>,
}

impl<'a, D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool> Ours<'a, D, P> {
	pub fn new(known: &'a Known<D>, sync: &'a mut SyncFile, proof: P) -> Self {
		Self {
			known,
			sync,
			proof,
			here: None,
			beside: None,
			failed: None,
		}
	}

	/// By the blocks there are: if `here` says a height, it's the chain to there, where
	/// that's the store's tip, or above it, of blocks of `sync`'s chain that go on from
	/// it. Nothing's put after `sync`'s chain then: a header after the last block is
	/// [`Ours::beside`] it. And a chain is synced in its place if it has more than
	/// half the work that it would add: so what's cheap to make, after an old tip,
	/// doesn't put an end to a chain that's slow to come.
	pub fn here(mut self, here: Option<u32>) -> Self {
		self.here = here;
		self
	}

	/// The first read or write that failed, if one did.
	pub fn failed(&mut self) -> Option<Error> {
		self.failed.take()
	}

	/// The header told of after the last block there is, checked, if one was.
	pub fn beside(&mut self) -> Option<Header> {
		self.beside.take()
	}

	fn kept<T>(&mut self, result: Result<T, Error>, or: T) -> T {
		result.unwrap_or_else(|e| {
			self.failed.get_or_insert(e);
			or
		})
	}

	/// Whether our header at `height` is one of `sync`'s.
	fn above(&self, height: u32) -> bool {
		match self.here {
			Some(_) => height > self.known.tip().height,
			None => self.sync.from().is_some_and(|from| height >= from),
		}
	}
}

impl<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool> Chain for Ours<'_, D, P> {
	fn height(&mut self) -> u32 {
		let headers = || self.sync.tip().unwrap_or(self.known.tip().height);
		self.here.unwrap_or_else(headers)
	}

	fn ours(&mut self, height: u32) -> Option<Header> {
		if self.here.is_some_and(|here| height > here) {
			return None;
		}
		let header = match self.above(height) {
			true => self.sync.header(height),
			false => self.known.header(height),
		};
		self.kept(header, None)
	}

	fn work_to(&mut self, height: u32) -> Work {
		if !self.above(height) {
			let work = self.known.work_to(height).map(Option::unwrap_or_default);
			return self.kept(work, Work::default());
		}
		if self.here.is_some() {
			// Up from the store's tip: there are few.
			let mut work = self.known.work();
			for before in self.known.tip().height..height {
				let Some(before) = self.ours(before) else {
					return Work::default();
				};
				work = work.with(&self.known.adds(&before));
			}
			return work;
		}
		// Down from the tip, each header's work taken off.
		let (Some(top), Some(mut work)) = (self.sync.tip(), self.sync.work()) else {
			unreachable!("a chain");
		};
		for above in (height + 1..=top).rev() {
			let Some(before) = self.ours(above - 1) else {
				return Work::default();
			};
			work = work.without(&self.known.adds(&before));
		}
		work
	}

	fn enough(&mut self) -> Work {
		let top = self.height();
		let ours = self.work_to(top);
		match (self.here, self.sync.work()) {
			(Some(_), Some(theirs)) if theirs > ours => ours.with(&theirs.without(&ours).half()),
			_ => ours,
		}
	}

	fn extend(&mut self, header: &Header, work: Work) {
		if self.here.is_some() {
			self.beside = Some(*header);
			return;
		}
		let result = self.sync.extend(header, work);
		self.kept(result, ());
	}

	fn keep(&mut self, tip: &Hash, first: u32, headers: &[u8]) {
		let result = self.sync.keep(tip, first, headers);
		self.kept(result, ());
	}

	fn synced(&mut self, tip: &Header, from: u32, work: Work) {
		if self.here.is_some() {
			// (Its headers below `from` may not be ours.)
			let forgot = self.sync.forget();
			self.kept(forgot, ());
		}
		let result = self.sync.synced(tip, from, work);
		self.kept(result, ());
	}

	fn dropped(&mut self, tip: &Hash) {
		let result = self.sync.dropped(tip);
		self.kept(result, ());
	}

	fn proof(&mut self, proof: &[u8], begin: &Hash, statement: &Hash) -> bool {
		(self.proof)(proof, begin, statement)
	}

	fn horizon(&mut self) -> u32 {
		self.known.horizon()
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::block_check::Rules;
	use crate::fetch::{Batch, Fetch};
	use crate::header_sync::tests::{
		GOOD, NOW, SIZES, batch_bytes, block_of, chain_of, easy, genesis, grow, tip_of, work_of,
	};
	use crate::header_sync::{HeaderSync, Told};
	use crate::packet::BATCH;
	use crate::store::{self, Store, tests as stored};
	use crate::test_support::{allocations_during, temp_dir};
	use std::fs;
	use std::path::PathBuf;

	/// A store with only the first header of header sync's tests' chains,
	/// and what's by it.
	fn fresh(name: &str) -> (PathBuf, Store<File>, SyncFile) {
		let dir = temp_dir(name);
		let store = store::open(&dir, &genesis(), &easy()).unwrap();
		let sync = open(&dir).unwrap();
		(dir, store, sync)
	}

	/// What a chain's proof is, in these tests: `GOOD`, of `proven`.
	fn proof_of(proven: Hash) -> impl FnMut(&[u8], &Hash, &Hash) -> bool {
		move |proof, begin, statement| {
			proof == GOOD && *begin == easy().begin && *statement == proven
		}
	}

	/// Syncs to `theirs`'s tip by header sync, through [`Ours`], with no
	/// network: each batch handed over as it's wanted. How many times
	/// handing them over allocated.
	fn sync_to(store: &Store<File>, file: &mut SyncFile, theirs: &[Header]) -> usize {
		let rules = easy();
		let mut sync = HeaderSync::new(SIZES.peers, rules, 4);
		let mut fetch = Fetch::new(SIZES, [1; 32]);
		let top = theirs.len() as u32 - 1;
		let tip = theirs[top as usize];
		let known = store.known().unwrap();
		let mut ours = Ours::new(&known, file, proof_of(tip.statement));
		let told = tip_of(theirs, top, work_of(theirs, top, &rules));
		assert_eq!(sync.tip(1, &told, NOW, &mut ours), Told::Synced);
		sync.poll((0, NOW), &mut fetch, &mut ours);
		let id = tip.id();
		assert!(fetch.wanted(&id));
		assert_eq!(
			sync.block(&id, &block_of(&tip, GOOD), &mut ours),
			Some(true)
		);
		fetch.forget(&id);
		let mut allocations = 0;
		loop {
			sync.poll((0, NOW), &mut fetch, &mut ours);
			let wanted = (0..=top / BATCH)
				.rev()
				.map(|k| k * BATCH)
				.find(|&first| fetch.wanted_headers(&id, first));
			let Some(first) = wanted else {
				break;
			};
			let bytes = batch_bytes(theirs, top, first);
			let mut held = Batch::Wait;
			allocations += allocations_during(|| held = sync.batch(&id, first, &bytes, &mut ours));
			assert_eq!(held, Batch::Held);
			fetch.forget_headers(&id);
		}
		assert_eq!(sync.syncing(), None);
		if let Some(e) = ours.failed() {
			panic!("{e}");
		}
		allocations
	}

	impl SyncFile {
		fn is_written(&self) -> bool {
			self.chain.as_ref().is_some_and(|c| c.file.is_some())
		}
	}

	/// `file` has `theirs` from `from` up, to its tip.
	fn assert_has(file: &SyncFile, theirs: &[Header], from: u32, rules: &Rules) {
		let top = theirs.len() as u32 - 1;
		assert_eq!((file.from(), file.tip()), (Some(from), Some(top)));
		assert_eq!(file.work(), Some(work_of(theirs, top, rules)));
		assert_eq!(file.header(from - 1).unwrap(), None);
		assert_eq!(file.header(top + 1).unwrap(), None);
		for height in from..=top {
			let header = file.header(height).unwrap();
			assert_eq!(header, Some(theirs[height as usize]), "{height}");
		}
	}

	/// Another thread reads the chain by itself, once it's in the file: allocating
	/// nothing.
	#[test]
	fn another_thread_reads_the_chain_thats_in_the_file() {
		let rules = easy();
		let (dir, store, mut file) = fresh("sync-reader");
		assert!(file.reader().unwrap().is_none());
		// A few after the store's tip, not written yet.
		let theirs = chain_of(3_000, 1, &rules);
		let known = store.known().unwrap();
		let work = |height| work_of(&theirs, height, &rules);
		let mut ours = Ours::new(&known, &mut file, |_: &[u8], _: &_, _: &_| true);
		ours.extend(&theirs[1], work(1));
		assert_eq!(file.tip(), Some(1));
		assert!(file.reader().unwrap().is_none());
		file.write().unwrap();
		assert_eq!(file.reader().unwrap().unwrap().from(), 1);
		// And one synced.
		assert_eq!(sync_to(&store, &mut file, &theirs), 0);
		let mut reader = None;
		let allocated = allocations_during(|| reader = file.reader().unwrap());
		assert_eq!(allocated, 0);
		let reader = reader.unwrap();
		std::thread::spawn(move || {
			let allocated = allocations_during(|| {
				reader.settle().unwrap();
				assert_eq!(reader.from(), 1);
				for height in [0, 3_001, u32::MAX] {
					assert_eq!(reader.header(height).unwrap(), None);
				}
				for height in 1..=3_000 {
					let header = reader.header(height).unwrap().unwrap();
					assert_eq!(header, theirs[height as usize]);
				}
			});
			assert_eq!(allocated, 0);
		})
		.join()
		.unwrap();
		drop(file);
		drop(store);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_chain_synced_from_the_first_header_and_another_after_it() {
		let rules = easy();
		let (dir, store, mut file) = fresh("sync-chain");
		let theirs = chain_of(5_000, 1, &rules);
		assert_eq!(sync_to(&store, &mut file, &theirs), 0, "syncing allocated");
		assert_has(&file, &theirs, 1, &rules);
		assert_eq!(files_in(&dir), [SYNC_FILE]);
		assert_eq!(file.gone(), None);
		// As it was, opened again, and going on from the store's tip.
		drop(file);
		let mut file = open(&dir).unwrap();
		file.check(&store.known().unwrap()).unwrap();
		assert_has(&file, &theirs, 1, &rules);
		// A chain of more work parting from it at 4,000: ours to there is
		// kept below it.
		let mut more = theirs[..=4_000].to_vec();
		grow(&mut more, 1_500, 2, &rules);
		assert_eq!(sync_to(&store, &mut file, &more), 0, "syncing allocated");
		assert_has(&file, &more, 1, &rules);
		assert_eq!(files_in(&dir), [SYNC_FILE, OLD_FILE]);
		assert_eq!(file.gone().as_deref(), Some(&*dir.join(OLD_FILE)));
		assert_eq!(file.gone(), None);
		// A header after its tip, told of: taken onto it.
		grow(&mut more, 1, 2, &rules);
		let top = more.len() as u32 - 1;
		let told = tip_of(&more, top, work_of(&more, top, &rules));
		let known = store.known().unwrap();
		let mut ours = Ours::new(&known, &mut file, proof_of([0; 32]));
		let mut sync = HeaderSync::new(SIZES.peers, rules, 4);
		assert_eq!(sync.tip(2, &told, NOW, &mut ours), Told::Extended);
		assert!(ours.failed().is_none());
		assert_has(&open(&dir).unwrap(), &more, 1, &rules);
		// In the file they're as they came: from the first chain's last but one down to
		// the store's, each in the place of one that isn't the chain's any more; then
		// those above.
		let bytes = fs::read(dir.join(SYNC_FILE)).unwrap();
		assert_eq!(bytes.len() as u64, HEAD as u64 + u64::from(top) * BYTES);
		assert_eq!(&bytes[..12], b"TABSYNCH\x01\0\0\0");
		let heights = (1..5_000).rev().chain(5_000..=top);
		for (line, height) in bytes[HEAD..].chunks(header::BYTES).zip(heights) {
			assert_eq!(line, more[height as usize].to_bytes(), "{height}");
		}
		// One that parts from it lower down has more of its own than they both have: those
		// go to its file, which takes the place of this one.
		let mut most = theirs[..=2_000].to_vec();
		grow(&mut most, 4_000, 3, &rules);
		assert_eq!(sync_to(&store, &mut file, &most), 0, "syncing allocated");
		assert_has(&file, &most, 1, &rules);
		// (That's for who has the time to remove, not gone as it's named.)
		assert_eq!(file.gone().as_deref(), Some(&*dir.join(OLD_FILE)));
		assert_has(&open(&dir).unwrap(), &most, 1, &rules);
		let bytes = fs::read(dir.join(SYNC_FILE)).unwrap();
		assert_eq!(bytes.len() as u64, HEAD as u64 + 6_000 * BYTES);
		assert_eq!(bytes[HEAD..][..header::BYTES], most[5_999].to_bytes());
		fs::remove_dir_all(&dir).unwrap();
	}

	/// The names of the files of a chain that are in `dir`.
	fn files_in(dir: &Path) -> Vec<&'static str> {
		let mut names = vec![SYNC_FILE, NEW_FILE, TMP_FILE, OLD_FILE];
		names.retain(|name| platform::exists(&dir.join(name)));
		names
	}

	/// Each header has a place of its own, side by side, whatever the lowest and the
	/// one where they turn are; and runs of any length are read as they were written.
	#[test]
	fn each_header_has_its_place() {
		let dir = temp_dir("sync-places");
		let path = dir.join("places");
		let line = |height: u32| [height as u8; header::BYTES];
		for (from, turn, top) in [
			(1, 0, 150),
			(7, 6, 7),
			(5, 5, 90),
			(3, 80, 70),
			(9, 130, 200),
		] {
			let places = Places { from, turn };
			let mut offsets: Vec<u64> = (from..=top.max(turn)).map(|h| places.of(h)).collect();
			offsets.sort_unstable();
			let expected = (0..offsets.len() as u64).map(|n| HEAD as u64 + n * BYTES);
			assert!(offsets.into_iter().eq(expected), "{places:?}");
			for each in [1, 5, RUN, 200] {
				let mut file = made(&path).unwrap();
				let lines: Vec<Line> = (from..=top).map(line).collect();
				// From the top down, as they come.
				for (n, run) in lines.chunks(each).enumerate().rev() {
					places
						.write(&mut file, from + (n * each) as u32, run)
						.unwrap();
				}
				let mut at = from;
				let mut read = vec![[0; header::BYTES]; each];
				while at <= top {
					let left = ((top - at) as usize + 1).min(each);
					let n = places.read(&file, at, &mut read[..left]).unwrap();
					assert!(n > 0 && read[..n].iter().copied().eq((at..).take(n).map(line)));
					at += n as u32;
				}
			}
		}
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn the_header_after_the_store_s_tip_is_a_chain_of_its_own() {
		let rules = easy();
		let (dir, store, mut file) = fresh("sync-one");
		let theirs = chain_of(1, 1, &rules);
		let told = tip_of(&theirs, 1, work_of(&theirs, 1, &rules));
		let known = store.known().unwrap();
		let mut ours = Ours::new(&known, &mut file, proof_of([0; 32]));
		let mut sync = HeaderSync::new(SIZES.peers, rules, 4);
		assert_eq!(sync.tip(1, &told, NOW, &mut ours), Told::Extended);
		assert!(ours.failed().is_none());
		assert_has(&file, &theirs, 1, &rules);
		// In memory: it isn't there when it's opened again.
		assert_eq!(open(&dir).unwrap().tip(), None);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_few_headers_after_the_store_s_tip_are_in_memory_and_more_in_the_file() {
		let rules = easy();
		let (dir, store, mut file) = fresh("sync-few");
		let few = FEW as u32;
		let theirs = chain_of(few + 3, 1, &rules);
		let written = |file: &SyncFile| {
			assert_eq!(files_in(&dir).contains(&SYNC_FILE), file.is_written());
			file.is_written()
		};
		let extend = |file: &mut SyncFile, height: u32| {
			let work = work_of(&theirs, height, &rules);
			let header = &theirs[height as usize];
			assert_eq!(allocations_during(|| file.extend(header, work).unwrap()), 0);
			assert_has(file, &theirs[..=height as usize], 1, &rules);
		};
		for height in 1..=few {
			extend(&mut file, height);
			assert!(!written(&file));
		}
		// The next takes them all there, and those after it are added.
		extend(&mut file, few + 1);
		assert!(written(&file));
		assert_has(&open(&dir).unwrap(), &theirs[..=FEW + 1], 1, &rules);
		extend(&mut file, few + 2);
		assert_has(&open(&dir).unwrap(), &theirs[..=FEW + 2], 1, &rules);
		file.write().unwrap();
		assert_has(&file, &theirs[..=FEW + 2], 1, &rules);
		// Let go, it begins in memory again: where it goes as it is, if it's to.
		file.forget().unwrap();
		assert!(!written(&file));
		file.write().unwrap();
		assert_eq!(file.tip(), None);
		(1..=3).for_each(|height| extend(&mut file, height));
		assert!(!written(&file));
		file.write().unwrap();
		assert!(written(&file));
		assert_has(&file, &theirs[..=3], 1, &rules);
		assert_has(&open(&dir).unwrap(), &theirs[..=3], 1, &rules);
		// A chain synced that parts above where the one in memory begins has that
		// one's headers below it.
		file.forget().unwrap();
		(1..=3).for_each(|height| extend(&mut file, height));
		let mut more = theirs[..=2].to_vec();
		grow(&mut more, 100, 2, &rules);
		sync_to(&store, &mut file, &more);
		assert_has(&file, &more, 1, &rules);
		fs::remove_dir_all(&dir).unwrap();
	}

	/// Cut, a chain ends lower, and goes on from there: in memory and in the file.
	#[test]
	fn a_chain_is_cut_short() {
		let rules = easy();
		let (dir, _store, mut file) = fresh("sync-cut");
		let theirs = chain_of(6, 1, &rules);
		let extend = |file: &mut SyncFile, height: u32| {
			let work = work_of(&theirs, height, &rules);
			file.extend(&theirs[height as usize], work).unwrap();
		};
		for written in [false, true] {
			(1..=6).for_each(|height| extend(&mut file, height));
			if written {
				file.write().unwrap();
			}
			let which = file.which();
			file.cut(4, work_of(&theirs, 4, &rules)).unwrap();
			assert_has(&file, &theirs[..=4], 1, &rules);
			assert_ne!(file.which(), which);
			if written {
				assert_has(&open(&dir).unwrap(), &theirs[..=4], 1, &rules);
			}
			// (It's the same chain as it grows.)
			let which = file.which();
			extend(&mut file, 5);
			assert_has(&file, &theirs[..=5], 1, &rules);
			assert_eq!(file.which(), which);
			file.forget().unwrap();
			extend(&mut file, 1);
			assert_ne!(file.which(), which);
			file.forget().unwrap();
		}
		fs::remove_dir_all(&dir).unwrap();
	}

	/// By the blocks there are, ours is the store's chain, whatever headers another has:
	/// what's told of after it is beside that one, and a chain synced takes its place.
	#[test]
	fn by_the_blocks_here_the_chain_is_the_store_s() {
		let dir = temp_dir("sync-here");
		let mut store = store::open(&dir, &stored::first(), &stored::rules()).unwrap();
		let mut file = open(&dir).unwrap();
		let mut chain = stored::Chain::new();
		(0..4).for_each(|_| chain.extend(&mut store, 0).unwrap());
		let known = store.known().unwrap();
		// The work of a chain to `height`.
		let work = |chain: &stored::Chain, height: usize| {
			let adds = chain.headers[..height].iter().map(|h| known.adds(h));
			adds.fold(Work::default(), |work, adds| work.with(&adds))
		};
		assert_eq!(work(&chain, 4), known.work());
		// One of more work, that parts from the store's after its second; and one that
		// goes on from the store's last.
		let mut parts = chain.clone();
		parts.undo();
		parts.undo();
		(0..6).for_each(|_| parts = parts.after(1));
		let on = (0..4).fold(chain.clone(), |on, _| on.after(2));
		let header = |chain: &stored::Chain, height: usize| Some(chain.headers[height]);
		for (theirs, from) in [(&parts, 3), (&on, 5)] {
			for height in from..=8 {
				(file.extend(&theirs.headers[height], work(theirs, height))).unwrap();
			}
			let (which, most) = (file.which(), work(theirs, 8));
			// By the headers, it's theirs.
			let mut ours = Ours::new(&known, &mut file, |_: &[u8], _: &Hash, _: &Hash| true);
			assert_eq!((ours.height(), ours.enough()), (8, most));
			assert_eq!(ours.ours(from as u32), header(theirs, from));
			// By the blocks, it isn't; but half what it would add is to be beaten.
			let mut ours = ours.here(Some(4));
			assert_eq!((ours.height(), ours.work_to(4)), (4, known.work()));
			assert_eq!((ours.ours(3), ours.ours(5)), (header(&chain, 3), None));
			assert_eq!(ours.ours(4), header(&chain, 4));
			let enough = known.work().with(&most.without(&known.work()).half());
			assert!(enough > known.work() && enough < most);
			assert_eq!(ours.enough(), enough);
			// What's told of after our last is beside it.
			let other = chain.after(3);
			ours.extend(&other.headers[5], work(&other, 5));
			assert_eq!(ours.beside(), header(&other, 5));
			assert_eq!(ours.beside(), None);
			assert!(ours.failed().is_none());
			assert_eq!((file.which(), file.tip()), (which, Some(8)));
			if from == 5 {
				// With its first block here, ours is that much longer.
				let mut ours = Ours::new(&known, &mut file, |_: &[u8], _: &Hash, _: &Hash| true);
				ours = ours.here(Some(5));
				assert_eq!((ours.height(), ours.work_to(5)), (5, work(&on, 5)));
				assert_eq!((ours.ours(5), ours.ours(6)), (header(&on, 5), None));
			}
			// One synced has none of its headers.
			let mut ours = Ours::new(&known, &mut file, |_: &[u8], _: &Hash, _: &Hash| true);
			ours = ours.here(Some(4));
			ours.synced(&other.headers[5], 5, work(&other, 5));
			assert!(ours.failed().is_none());
			assert_eq!((file.from(), file.tip()), (Some(5), Some(5)));
			assert_eq!(file.header(4).unwrap(), None);
			assert_ne!(file.which(), which);
			file.forget().unwrap();
		}
		drop(store);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_chain_of_less_work_isn_t_kept() {
		let rules = easy();
		let (dir, store, mut file) = fresh("sync-less");
		let theirs = chain_of(3_000, 1, &rules);
		sync_to(&store, &mut file, &theirs);
		// One that parts from it and claims more, but has less.
		let mut less = theirs[..=100].to_vec();
		grow(&mut less, 2_000, 3, &rules);
		let top = less.len() as u32 - 1;
		let known = store.known().unwrap();
		let mut ours = Ours::new(&known, &mut file, proof_of(less[top as usize].statement));
		let mut sync = HeaderSync::new(SIZES.peers, rules, 4);
		let mut fetch = Fetch::new(SIZES, [1; 32]);
		let claimed = work_of(&theirs, 3_000, &rules).with(&Work::from_bytes(&[1; 32]));
		let told = tip_of(&less, top, claimed);
		assert_eq!(sync.tip(1, &told, NOW, &mut ours), Told::Synced);
		sync.poll((0, NOW), &mut fetch, &mut ours);
		let id = less[top as usize].id();
		let block = block_of(&less[top as usize], GOOD);
		assert_eq!(sync.block(&id, &block, &mut ours), Some(true));
		fetch.forget(&id);
		// Below our tip, one batch at a time: where it parts is in the second.
		for first in [BATCH, 0] {
			sync.poll((0, NOW), &mut fetch, &mut ours);
			assert!(fetch.wanted_headers(&id, first), "{first}");
			assert!(!fetch.wanted_headers(&id, BATCH - first), "{first}");
			let bytes = batch_bytes(&less, top, first);
			assert_eq!(sync.batch(&id, first, &bytes, &mut ours), Batch::Held);
			fetch.forget_headers(&id);
		}
		assert_eq!(sync.bans().collect::<Vec<_>>(), [1]);
		assert!(ours.failed().is_none());
		assert_has(&file, &theirs, 1, &rules);
		assert!(!platform::exists(&dir.join(NEW_FILE)));
		fs::remove_dir_all(&dir).unwrap();
	}

	/// `n` headers kept of a chain to `tip`, from `first`: header N's
	/// height N.
	fn some_headers(first: u32, n: u32) -> Vec<u8> {
		(first..first + n)
			.flat_map(|height| {
				Header {
					height,
					..Header::default()
				}
				.to_bytes()
			})
			.collect()
	}

	#[test]
	fn what_was_kept_of_a_chain_dropped_goes() {
		let (dir, store, mut file) = fresh("sync-dropped");
		// With no chain, there's nothing to read or let go.
		assert_eq!(file.header(1).unwrap(), None);
		file.check(&store.known().unwrap()).unwrap();
		file.keep(&[1; 32], 100, &some_headers(100, 5)).unwrap();
		file.keep(&[1; 32], 90, &some_headers(90, 10)).unwrap();
		assert!(platform::exists(&dir.join(NEW_FILE)));
		// Another's is kept anew.
		file.keep(&[2; 32], 50, &some_headers(50, 3)).unwrap();
		file.keep(&[2; 32], 50, &[]).unwrap();
		file.dropped(&[1; 32]).unwrap();
		assert!(platform::exists(&dir.join(NEW_FILE)));
		file.dropped(&[2; 32]).unwrap();
		assert!(!platform::exists(&dir.join(NEW_FILE)));
		assert_eq!(file.tip(), None);
		// A chain synced with nothing kept: its tip alone.
		let tip = Header {
			height: 7,
			..Header::default()
		};
		file.synced(&tip, 7, Work::from_bytes(&[3; 32])).unwrap();
		assert_eq!((file.from(), file.tip()), (Some(7), Some(7)));
		assert_eq!(file.header(7).unwrap(), Some(tip));
		assert_eq!(file.work(), Some(Work::from_bytes(&[3; 32])));
		assert!(!file.is_written());
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	#[should_panic(expected = "the headers below those kept")]
	fn headers_kept_are_below_those_kept() {
		let (_dir, _store, mut file) = fresh("sync-below");
		file.keep(&[1; 32], 100, &some_headers(100, 5)).unwrap();
		file.keep(&[1; 32], 90, &some_headers(90, 9)).unwrap();
	}

	#[test]
	#[should_panic(expected = "the chain kept")]
	fn a_chain_synced_is_the_one_kept() {
		let (_dir, _store, mut file) = fresh("sync-kept");
		file.keep(&[1; 32], 100, &some_headers(100, 5)).unwrap();
		let tip = Header {
			height: 105,
			..Header::default()
		};
		file.synced(&tip, 100, Work::default()).unwrap();
	}

	/// A chain synced that's refused goes, file and all; and the horizon is
	/// the store's tip less what it can undo.
	#[test]
	fn a_chain_synced_is_forgotten() {
		let rules = easy();
		let (dir, store, mut file) = fresh("sync-forget");
		file.forget().unwrap();
		let theirs = chain_of(100, 1, &rules);
		assert_eq!(sync_to(&store, &mut file, &theirs), 0, "syncing allocated");
		assert_eq!(file.tip(), Some(100));
		assert!(platform::exists(&dir.join(SYNC_FILE)));
		let known = store.known().unwrap();
		let mut ours = Ours::new(&known, &mut file, proof_of([0; 32]));
		assert_eq!(ours.horizon(), 0);
		file.forget().unwrap();
		assert_eq!((file.tip(), file.from()), (None, None));
		assert!(!platform::exists(&dir.join(SYNC_FILE)));
		assert_eq!(open(&dir).unwrap().tip(), None);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn what_isn_t_whole_goes_as_it_s_opened() {
		let rules = easy();
		let (dir, _store, mut file) = fresh("sync-whole");
		let theirs = chain_of(3, 1, &rules);
		for header in &theirs[1..] {
			let work = work_of(&theirs, header.height, &rules);
			file.extend(header, work).unwrap();
		}
		file.write().unwrap();
		drop(file);
		let path = dir.join(SYNC_FILE);
		let whole = fs::read(&path).unwrap();
		// What was being kept, and made, as a sync was cut short; and what was to go.
		for name in [NEW_FILE, TMP_FILE, OLD_FILE] {
			fs::write(dir.join(name), b"cut short").unwrap();
		}
		assert_has(&open(&dir).unwrap(), &theirs, 1, &rules);
		assert_eq!(files_in(&dir), [SYNC_FILE]);
		// A head half written, or never.
		let mut heads: Vec<Vec<u8>> = (12..HEAD).map(|at| whole[..at].to_vec()).collect();
		heads.extend([vec![], vec![0; 5], vec![0; whole.len()]]);
		for at in 12..HEAD {
			let mut bytes = whole.clone();
			bytes[at] ^= 1;
			heads.push(bytes);
		}
		// One that's its hash, and says what can't be; or of no headers.
		let head = |from: u32, turn: u32, tip: u32| {
			let head = Head {
				places: Places { from, turn },
				tip,
				work: Work::default(),
				id: theirs[3].id(),
			};
			[&head.to_bytes(), &whole[HEAD..]].concat()
		};
		assert_eq!(head(1, 0, 3)[..24], whole[..24]);
		heads.extend([head(3, 2, 1), head(0, 0, 2), head(2, 0, 3), head(1, 4, 3)]);
		heads.push(whole[..HEAD].to_vec());
		for (k, bytes) in heads.iter().enumerate() {
			fs::write(&path, bytes).unwrap();
			assert_eq!(open(&dir).unwrap().tip(), None, "{k}");
			assert_eq!(files_in(&dir), [""; 0], "{k}");
		}
		// A header that isn't the one that was there as it was opened.
		fs::write(&path, &whole).unwrap();
		let file = open(&dir).unwrap();
		let at = Places::rising(1).of(2);
		let mut bytes = whole;
		bytes[at as usize + 32] ^= 1;
		fs::write(&path, &bytes).unwrap();
		match file.header(2).unwrap_err().code() {
			Code::StoreFile { problem, .. } => assert_eq!(*problem, StoreFileProblem::BadPage(at)),
			code => panic!("{code:?}"),
		}
		drop(file);
		fs::remove_dir_all(&dir).unwrap();
	}

	/// If the power goes, what was written last may not be there, or be what was there
	/// before. The chain is as far as it's linked then, its work is added up, and it goes on
	/// from there.
	#[test]
	fn a_chain_is_as_far_as_it_s_linked_after_a_power_cut() {
		let rules = easy();
		let (dir, store, mut file) = fresh("sync-power");
		let known = store.known().unwrap();
		let theirs = chain_of(212, 1, &rules);
		// As it was synced, from the 199th down; and more told of one by one.
		sync_to(&store, &mut file, &theirs[..=200]);
		for header in &theirs[201..=210] {
			let work = work_of(&theirs, header.height, &rules);
			file.extend(header, work).unwrap();
		}
		let places = file.chain.as_ref().unwrap().file.as_ref().unwrap().1;
		assert_eq!(places, Places { from: 1, turn: 199 });
		drop(file);
		let path = dir.join(SYNC_FILE);
		let whole = fs::read(&path).unwrap();
		// Opened with `bytes`, it's `chain` to `tip`, or none.
		let opened = |bytes: &[u8], chain: &[Header], tip: Option<u32>| {
			fs::write(&path, bytes).unwrap();
			let mut file = open(&dir).unwrap();
			assert_eq!(file.tip(), tip);
			file.check(&known).unwrap();
			let Some(tip) = tip else {
				assert_eq!(files_in(&dir), [""; 0]);
				return;
			};
			assert_has(&file, &chain[..=tip as usize], 1, &rules);
			let next = &chain[tip as usize + 1];
			(file.extend(next, work_of(chain, tip + 1, &rules))).unwrap();
			drop(file);
			let file = open(&dir).unwrap();
			assert_has(&file, &chain[..=tip as usize + 1], 1, &rules);
		};
		let above = |height: u32, least: u32| (height > least).then(|| height - least);
		opened(&whole, &theirs, Some(210));
		for height in 1..=210 {
			let at = places.of(height) as usize;
			// Never there: the one below it may not be what it was either.
			let mut bytes = whole.clone();
			bytes[at..][..header::BYTES].fill(0);
			opened(&bytes, &theirs, above(height, 2));
			// Half of it there: it's the one that isn't.
			let mut bytes = whole.clone();
			bytes[at + header::BYTES - 1] ^= 1;
			opened(&bytes, &theirs, above(height, 1));
		}
		// Shorter than the head says.
		for lost in [1, 235, 236, 237, 10 * 236, 11 * 236 - 1] {
			let there = (whole.len() - lost - HEAD) / header::BYTES;
			let tip = above(there as u32, 1);
			opened(&whole[..whole.len() - lost], &theirs, tip);
		}
		// (With its lowest not there, nothing is.)
		for lost in [11 * 236 + 1, 12 * 236, whole.len() - HEAD] {
			opened(&whole[..whole.len() - lost], &theirs, None);
		}
		// Another's headers in the place of its own, and the head as it was; and the other
		// way round.
		let mut more = theirs[..=150].to_vec();
		grow(&mut more, 100, 2, &rules);
		fs::write(&path, &whole).unwrap();
		let mut file = open(&dir).unwrap();
		sync_to(&store, &mut file, &more);
		drop(file);
		let after = fs::read(&path).unwrap();
		assert_eq!(after.len(), HEAD + 250 * header::BYTES);
		let both = |head: &[u8], rest: &[u8]| [&head[..HEAD], &rest[HEAD..]].concat();
		opened(&both(&whole, &after), &more, Some(209));
		opened(&both(&after, &whole), &theirs, Some(209));
		// Some of them there: those both have, and those after them that are linked.
		let mut bytes = after.clone();
		let at = places.of(170) as usize..places.of(160) as usize;
		bytes[at.clone()].copy_from_slice(&whole[at]);
		opened(&bytes, &more, Some(159));
		drop(store);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_file_that_isn_t_one_stays() {
		let dir = temp_dir("sync-other");
		let path = dir.join(SYNC_FILE);
		let problem_of = |dir: &Path| match open(dir).err().unwrap().code() {
			Code::StoreFile { problem, .. } => *problem,
			code => panic!("{code:?}"),
		};
		let one = Header {
			height: 1,
			..Header::default()
		};
		let mut file = open(&dir).unwrap();
		file.extend(&one, Work::default()).unwrap();
		file.write().unwrap();
		drop(file);
		let head = fs::read(&path).unwrap();
		assert_eq!(open(&dir).unwrap().tip(), Some(1));
		for (at, problem) in [
			(0, StoreFileProblem::WrongKind),
			(7, StoreFileProblem::WrongKind),
			(8, StoreFileProblem::UnsupportedVersion(0)),
		] {
			let mut bytes = head.clone();
			bytes[at] ^= 1;
			fs::write(&path, &bytes).unwrap();
			assert_eq!(problem_of(&dir), problem, "byte {at}");
			assert!(platform::exists(&path));
		}
		fs::write(&path, &head[..11]).unwrap();
		assert_eq!(problem_of(&dir), StoreFileProblem::WrongKind);
		fs::remove_file(&path).unwrap();
		fs::create_dir(&path).unwrap();
		assert_eq!(problem_of(&dir), StoreFileProblem::IsDirectory);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn the_chain_goes_once_the_store_has_caught_up() {
		let dir = temp_dir("sync-caught-up");
		let mut store = store::open(&dir, &stored::first(), &stored::rules()).unwrap();
		let mut chain = stored::Chain::new();
		for _ in 0..3 {
			chain.extend(&mut store, 0).unwrap();
		}
		let mut file = open(&dir).unwrap();
		// Three headers after the store's tip.
		let ahead = chain.after(0).after(0).after(0);
		for header in &ahead.headers[4..] {
			file.extend(header, Work::default()).unwrap();
		}
		file.check(&store.known().unwrap()).unwrap();
		assert_eq!((file.from(), file.tip()), (Some(4), Some(6)));
		// The store goes on along it.
		for height in 4..=5 {
			chain.extend(&mut store, 0).unwrap();
			file.check(&store.known().unwrap()).unwrap();
			assert_eq!(file.tip(), Some(6), "{height}");
		}
		chain.extend(&mut store, 0).unwrap();
		file.check(&store.known().unwrap()).unwrap();
		assert_eq!(file.tip(), None);
		assert!(!platform::exists(&dir.join(SYNC_FILE)));
		// Another branch, taken instead: it doesn't go on to it.
		for header in &chain.after(1).headers[7..] {
			file.extend(header, Work::default()).unwrap();
		}
		chain.extend(&mut store, 2).unwrap();
		file.check(&store.known().unwrap()).unwrap();
		assert_eq!(file.tip(), None);
		// One after the tip, and the store goes back below where it parts.
		for header in &chain.after(0).headers[8..] {
			file.extend(header, Work::default()).unwrap();
		}
		store.undo().unwrap();
		file.check(&store.known().unwrap()).unwrap();
		assert_eq!(file.tip(), None);
		// The store's tip just below it, but not the one it goes on from.
		chain.undo();
		for header in &chain.after(0).headers[7..] {
			file.extend(header, Work::default()).unwrap();
		}
		file.check(&store.known().unwrap()).unwrap();
		assert_eq!(file.from(), Some(7));
		store.undo().unwrap();
		chain.undo();
		chain.extend(&mut store, 3).unwrap();
		assert_eq!(store.tip().height, 6);
		file.check(&store.known().unwrap()).unwrap();
		assert_eq!(file.tip(), None);
		drop(store);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_write_that_fails_is_kept_and_nothing_more_is_written() {
		let rules = easy();
		let (dir, store, mut file) = fresh("sync-failed");
		// Where the file is made, a directory.
		fs::create_dir(dir.join(TMP_FILE)).unwrap();
		let top = FEW as u32 + 1;
		let theirs = chain_of(top, 1, &rules);
		for height in 1..top {
			let work = work_of(&theirs, height, &rules);
			file.extend(&theirs[height as usize], work).unwrap();
		}
		let told = tip_of(&theirs, top, work_of(&theirs, top, &rules));
		let known = store.known().unwrap();
		let mut ours = Ours::new(&known, &mut file, proof_of([0; 32]));
		let mut sync = HeaderSync::new(SIZES.peers, rules, 4);
		assert_eq!(sync.tip(1, &told, NOW, &mut ours), Told::Extended);
		assert!(ours.failed().is_some());
		fs::remove_dir(dir.join(TMP_FILE)).unwrap();
		let e = file.extend(&theirs[1], Work::default()).unwrap_err();
		match e.code() {
			Code::StoreFile { problem, .. } => {
				assert_eq!(*problem, StoreFileProblem::EarlierFailure)
			}
			code => panic!("{code:?}"),
		}
		assert!(file.keep(&[1; 32], 1, &some_headers(1, 1)).is_err());
		assert!(file.synced(&theirs[1], 1, Work::default()).is_err());
		fs::remove_dir_all(&dir).unwrap();
	}
}
