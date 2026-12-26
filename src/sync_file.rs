//! `sync.dat`: the headers of the chain being synced to, above where it
//! parts from the store's (see `header_sync`), kept while the blocks are
//! fetched along it. It goes once the store has caught up with it.
//!
//! ```text
//!   0..8    magic: TABSYNCH
//!   8..12   format version 1, little-endian
//!  12..16   the lowest height, `from`
//!  16..20   the tip's height
//!  20..52   the chain's work to the tip (`target::Work::to_bytes`)
//!  52..60   the first 8 bytes of the BLAKE3 hash of bytes 0..52
//!  60..64   zeros
//!  64..     the headers from `from` to the tip, 236 bytes each (see
//!           `header::Header::to_bytes`): header N at 64 + (N − from) × 236
//! ```
//!
//! A chain's headers come from its tip down, and are kept in `sync.new`
//! as they're linked, the highest first. When they're the chain's,
//! `sync.tmp` is written with them in order, the head, and those of the
//! `sync.dat` before that are below them; synced; and renamed over
//! `sync.dat`. So `sync.dat` is always a whole chain. A header after its
//! tip is appended and synced, and then the head is written again and
//! synced: a power cut between leaves the head as it was, and one as the
//! head is written leaves one that isn't its hash, and the file is let go.
//! So is a sync cut short: `sync.new` and `sync.tmp` go when it's opened.
//! The headers are cheap to sync again.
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
use crate::store::Store;
use crate::target::Work;
use std::fs::File;
use std::io;
use std::path::{Path, PathBuf};

pub const SYNC_FILE: &str = "sync.dat";
const NEW_FILE: &str = "sync.new";
const TMP_FILE: &str = "sync.tmp";
const MAGIC: [u8; 8] = *b"TABSYNCH";
const VERSION: u32 = 1;
/// The bytes before the first header.
const HEAD: usize = 64;
/// Where the head's hash is.
const HASHED: usize = 52;
const BYTES: u64 = header::BYTES as u64;
/// How many headers are moved at once, on the stack.
const RUN: usize = 64;

/// `sync.dat`, as its head says.
struct Synced {
	file: File,
	from: u32,
	tip: u32,
	work: Work,
}

/// `sync.new`: the headers of the chain to `tip` from `low` to `top`,
/// kept the highest first.
struct Keeping {
	file: File,
	tip: Hash,
	top: u32,
	low: u32,
}

/// `sync.dat`, if there's one, and a chain's headers being kept.
pub struct SyncFile {
	/// `sync.dat`, `sync.new`, `sync.tmp`, and the directory they're in.
	paths: [PathBuf; 4],
	chain: Option<Synced>,
	keeping: Option<Keeping>,
	/// A write failed: nothing more is written until it's opened again, as
	/// for `headers.dat`.
	failed: bool,
}

/// Opens what's in `dir`: `sync.dat`, if it's whole. A file of that name
/// that isn't one is [`StoreFileProblem::WrongKind`], or of a version it
/// can't read; it isn't let go.
pub fn open(dir: &Path) -> Result<SyncFile, Error> {
	let paths = [SYNC_FILE, NEW_FILE, TMP_FILE].map(|name| dir.join(name));
	let [dat, new, tmp] = paths;
	for path in [&new, &tmp] {
		remove(path)?;
	}
	let chain = match platform::exists(&dat) {
		false => None,
		true => {
			if dat.is_dir() {
				return Err(problem(&dat, StoreFileProblem::IsDirectory));
			}
			let file = platform::open_read_write(&dat).map_err(|e| io_error(&dat, &e))?;
			let synced = read_head(file, &dat)?;
			if synced.is_none() {
				remove(&dat)?;
			}
			synced
		}
	};
	Ok(SyncFile {
		paths: [dat, new, tmp, dir.into()],
		chain,
		keeping: None,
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

/// What the head of `file` says: `None` if it isn't whole, or its headers
/// aren't.
fn read_head(file: File, path: &Path) -> Result<Option<Synced>, Error> {
	let fail = |e: io::Error| io_error(path, &e);
	let size = file.size().map_err(fail)?;
	let mut head = [0; HEAD];
	if size < 12 {
		return Err(problem(path, StoreFileProblem::WrongKind));
	}
	file.read_at(&mut head[..size.min(HEAD as u64) as usize], 0)
		.map_err(fail)?;
	if head[..8] != MAGIC {
		return Err(problem(path, StoreFileProblem::WrongKind));
	}
	let word = |at: usize| u32::from_le_bytes(head[at..at + 4].try_into().expect("4 bytes"));
	if word(8) != VERSION {
		return Err(problem(path, StoreFileProblem::UnsupportedVersion(word(8))));
	}
	let (from, tip) = (word(12), word(16));
	let work = Work::from_bytes(head[20..HASHED].try_into().expect("32 bytes"));
	let whole = size >= HEAD as u64
		&& head[HASHED..HASHED + 8] == blake3::hash(&head[..HASHED])[..8]
		&& from <= tip
		&& size >= HEAD as u64 + (u64::from(tip - from) + 1) * BYTES;
	Ok(whole.then_some(Synced {
		file,
		from,
		tip,
		work,
	}))
}

/// The head of a `sync.dat` of the headers from `from` to `tip`.
fn head_of(from: u32, tip: u32, work: &Work) -> [u8; HEAD] {
	let mut head = [0; HEAD];
	head[..8].copy_from_slice(&MAGIC);
	head[8..12].copy_from_slice(&VERSION.to_le_bytes());
	head[12..16].copy_from_slice(&from.to_le_bytes());
	head[16..20].copy_from_slice(&tip.to_le_bytes());
	head[20..HASHED].copy_from_slice(&work.to_bytes());
	let hash = blake3::hash(&head[..HASHED]);
	head[HASHED..HASHED + 8].copy_from_slice(&hash[..8]);
	head
}

/// Where the header at `height` is in a `sync.dat` from `from`.
fn offset(from: u32, height: u32) -> u64 {
	HEAD as u64 + u64::from(height - from) * BYTES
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

	/// The chain's header at `height`, if it has it.
	pub fn header(&self, height: u32) -> Result<Option<Header>, Error> {
		let Some(c) = &self.chain else {
			return Ok(None);
		};
		if height < c.from || height > c.tip {
			return Ok(None);
		}
		let mut bytes = [0; header::BYTES];
		let at = offset(c.from, height);
		(c.file.read_at(&mut bytes, at)).map_err(|e| io_error(&self.paths[0], &e))?;
		let header = Header::from_bytes(&bytes);
		if header.height != height {
			return Err(problem(&self.paths[0], StoreFileProblem::BadPage(at)));
		}
		Ok(Some(header))
	}

	fn writable(&self) -> Result<(), Error> {
		match self.failed {
			true => Err(problem(&self.paths[0], StoreFileProblem::EarlierFailure)),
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

	/// `header`, after the tip, and the chain's work with it, `work`. With
	/// no chain, `header` is after the store's tip: a chain of it alone.
	/// There for good when this returns.
	pub fn extend(&mut self, header: &Header, work: Work) -> Result<(), Error> {
		self.writable()?;
		let Some(c) = &mut self.chain else {
			return self.replace(header, header.height, work, false);
		};
		assert_eq!(header.height, c.tip + 1, "the header after the tip");
		let at = offset(c.from, header.height);
		let head = head_of(c.from, header.height, &work);
		let file = &mut c.file;
		let result = (file.write_at(&header.to_bytes(), at))
			.and_then(|()| file.sync())
			.and_then(|()| file.write_at(&head, 0))
			.and_then(|()| file.sync());
		self.written(0, result)?;
		let c = self.chain.as_mut().expect("a chain");
		(c.tip, c.work) = (header.height, work);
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
			self.keeping = None;
			// Made empty, and then opened to be read too.
			let path = &self.paths[1];
			let file = platform::create(path).and_then(|_| platform::open_read_write(path));
			let file = self.written(1, file)?;
			self.keeping = Some(Keeping {
				file,
				tip: *tip,
				top,
				low: top + 1,
			});
		}
		let k = self.keeping.as_mut().expect("a chain kept");
		assert_eq!(top + 1, k.low, "the headers below those kept");
		// The highest first: each run turned around.
		let mut buf = [0; RUN * header::BYTES];
		let mut result = Ok(());
		for (n, run) in lines.rchunks(RUN).enumerate() {
			let high = top - (n * RUN) as u32;
			let out = buf[..run.len() * header::BYTES].as_chunks_mut().0;
			out.copy_from_slice(run);
			out.reverse();
			let at = u64::from(k.top - high) * BYTES;
			result = k.file.write_at(out.as_flattened(), at);
			if result.is_err() {
				break;
			}
		}
		self.written(1, result)?;
		self.keeping.as_mut().expect("a chain kept").low = first;
		Ok(())
	}

	/// The chain to `tip`, its work `work`, is the one to sync to: its
	/// headers from `from` up are those kept, and below, ours. There for
	/// good when this returns.
	pub fn synced(&mut self, tip: &Header, from: u32, work: Work) -> Result<(), Error> {
		self.writable()?;
		match &self.keeping {
			Some(k) => assert!(
				k.tip == tip.id() && k.low == from && k.top + 1 == tip.height,
				"the chain kept"
			),
			None => assert_eq!(from, tip.height, "the chain kept"),
		}
		self.replace(tip, from, work, true)
	}

	/// What was kept of the chain to `tip` goes.
	pub fn dropped(&mut self, tip: &Hash) -> Result<(), Error> {
		if self.keeping.as_ref().is_some_and(|k| k.tip == *tip) {
			self.keeping = None;
			remove(&self.paths[1])?;
		}
		Ok(())
	}

	/// `sync.dat` made anew, of the chain to `tip`: its headers from `from`
	/// up those kept (if `kept`), and those of the chain before below,
	/// where it has them.
	fn replace(&mut self, tip: &Header, from: u32, work: Work, kept: bool) -> Result<(), Error> {
		let keeping = if kept { self.keeping.take() } else { None };
		let low = match &self.chain {
			Some(c) if c.from < from => c.from,
			_ => from,
		};
		let mut buf = [0; RUN * header::BYTES];
		let result = (|| -> io::Result<()> {
			let mut tmp = platform::create(&self.paths[2])?;
			tmp.write_at(&head_of(low, tip.height, &work), 0)?;
			// Ours below `from`, from the chain before.
			if let Some(c) = &self.chain {
				let mut at = low;
				while at < from {
					let n = ((from - at) as usize).min(RUN);
					let run = &mut buf[..n * header::BYTES];
					c.file.read_at(run, offset(c.from, at))?;
					tmp.write_at(run, offset(low, at))?;
					at += n as u32;
				}
			}
			// Those kept, the highest first: each run turned around.
			if let Some(k) = &keeping {
				let mut at = from;
				while at <= k.top {
					let n = ((k.top + 1 - at) as usize).min(RUN);
					let high = at + n as u32 - 1;
					let run = &mut buf[..n * header::BYTES];
					k.file.read_at(run, u64::from(k.top - high) * BYTES)?;
					run.as_chunks_mut::<{ header::BYTES }>().0.reverse();
					tmp.write_at(run, offset(low, at))?;
					at += n as u32;
				}
			}
			tmp.write_at(&tip.to_bytes(), offset(low, tip.height))?;
			tmp.sync()
		})();
		self.written(2, result)?;
		// Closed before they're replaced or removed, as Windows may refuse
		// it otherwise.
		self.chain = None;
		drop(keeping);
		let [dat, _, tmp, dir] = &self.paths;
		let renamed = (platform::rename(tmp, dat))
			.and_then(|()| platform::sync_dir(dir))
			.and_then(|()| platform::open_read_write(dat));
		let file = self.written(0, renamed)?;
		self.chain = Some(Synced {
			file,
			from: low,
			tip: tip.height,
			work,
		});
		if kept {
			remove(&self.paths[1])?;
		}
		Ok(())
	}

	/// The chain synced goes, if there's one: it's refused.
	pub fn forget(&mut self) -> Result<(), Error> {
		if self.chain.take().is_some() {
			remove(&self.paths[0])?;
		}
		Ok(())
	}

	/// Lets the chain go if `store`'s has caught up with it, or doesn't go
	/// on to it: for after the store's tip moves, and as it's opened.
	pub fn check<D: Disk>(&mut self, store: &Store<D>) -> Result<(), Error> {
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
		if !goes_on {
			self.chain = None;
			remove(&self.paths[0])?;
		}
		Ok(())
	}
}

/// The chain header sync goes by: `store`'s, and above `sync`'s `from`,
/// `sync`'s. `proof` checks a chain's proof, for
/// [`Chain::proof`]. A read or write that fails is kept, and seen by
/// [`Ours::failed`]: the store's files can't be gone on with then.
pub struct Ours<'a, D: Disk, P> {
	pub store: &'a Store<D>,
	pub sync: &'a mut SyncFile,
	pub proof: P,
	failed: Option<Error>,
}

impl<'a, D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool> Ours<'a, D, P> {
	pub fn new(store: &'a Store<D>, sync: &'a mut SyncFile, proof: P) -> Self {
		Self {
			store,
			sync,
			proof,
			failed: None,
		}
	}

	/// The first read or write that failed, if one did.
	pub fn failed(self) -> Option<Error> {
		self.failed
	}

	fn kept<T>(&mut self, result: Result<T, Error>, or: T) -> T {
		result.unwrap_or_else(|e| {
			self.failed.get_or_insert(e);
			or
		})
	}

	fn above(&self, height: u32) -> bool {
		self.sync.from().is_some_and(|from| height >= from)
	}
}

impl<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool> Chain for Ours<'_, D, P> {
	fn height(&mut self) -> u32 {
		self.sync.tip().unwrap_or(self.store.tip().height)
	}

	fn ours(&mut self, height: u32) -> Option<Header> {
		let header = match self.above(height) {
			true => self.sync.header(height),
			false => self.store.header(height),
		};
		self.kept(header, None)
	}

	fn work_to(&mut self, height: u32) -> Work {
		if !self.above(height) {
			let work = self.store.work_to(height).map(Option::unwrap_or_default);
			return self.kept(work, Work::default());
		}
		// Down from the tip, each header's work taken off.
		let (Some(top), Some(mut work)) = (self.sync.tip(), self.sync.work()) else {
			unreachable!("a chain");
		};
		for above in (height + 1..=top).rev() {
			let Some(before) = self.ours(above - 1) else {
				return Work::default();
			};
			work = work.without(&self.store.adds(&before));
		}
		work
	}

	fn extend(&mut self, header: &Header, work: Work) {
		let result = self.sync.extend(header, work);
		self.kept(result, ());
	}

	fn keep(&mut self, tip: &Hash, first: u32, headers: &[u8]) {
		let result = self.sync.keep(tip, first, headers);
		self.kept(result, ());
	}

	fn synced(&mut self, tip: &Header, from: u32, work: Work) {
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
		self.store.horizon()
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
	use crate::store::{self, tests as stored};
	use crate::test_support::{allocations_during, temp_dir};
	use std::fs;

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
		let mut ours = Ours::new(store, file, proof_of(tip.statement));
		let told = tip_of(theirs, top, work_of(theirs, top, &rules));
		assert_eq!(sync.tip(1, &told, NOW, &mut ours), Told::Synced);
		sync.poll(NOW, &mut fetch, &mut ours);
		let id = tip.id();
		assert!(fetch.wanted(&id));
		assert_eq!(
			sync.block(&id, &block_of(&tip, GOOD), &mut ours),
			Some(true)
		);
		fetch.forget(&id);
		let mut allocations = 0;
		loop {
			sync.poll(NOW, &mut fetch, &mut ours);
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

	#[test]
	fn a_chain_synced_from_the_first_header_and_another_after_it() {
		let rules = easy();
		let (dir, store, mut file) = fresh("sync-chain");
		let theirs = chain_of(5_000, 1, &rules);
		assert_eq!(sync_to(&store, &mut file, &theirs), 0, "syncing allocated");
		assert_has(&file, &theirs, 1, &rules);
		assert!(!platform::exists(&dir.join(NEW_FILE)));
		assert!(!platform::exists(&dir.join(TMP_FILE)));
		// As it was, opened again, and going on from the store's tip. (The
		// first closed: Windows won't replace a file that's open, as the
		// chain of more work below does.)
		drop(file);
		let mut file = open(&dir).unwrap();
		file.check(&store).unwrap();
		assert_has(&file, &theirs, 1, &rules);
		// A chain of more work parting from it at 4,000: ours to there is
		// kept below it.
		let mut more = theirs[..=4_000].to_vec();
		grow(&mut more, 1_500, 2, &rules);
		assert_eq!(sync_to(&store, &mut file, &more), 0, "syncing allocated");
		assert_has(&file, &more, 1, &rules);
		// A header after its tip, told of: taken onto it.
		grow(&mut more, 1, 2, &rules);
		let top = more.len() as u32 - 1;
		let told = tip_of(&more, top, work_of(&more, top, &rules));
		let mut ours = Ours::new(&store, &mut file, proof_of([0; 32]));
		let mut sync = HeaderSync::new(SIZES.peers, rules, 4);
		assert_eq!(sync.tip(2, &told, NOW, &mut ours), Told::Extended);
		assert!(ours.failed().is_none());
		assert_has(&open(&dir).unwrap(), &more, 1, &rules);
		// Made anew, the file is ours from its tip down to the store's.
		let bytes = fs::read(dir.join(SYNC_FILE)).unwrap();
		assert_eq!(bytes.len() as u64, HEAD as u64 + u64::from(top) * BYTES);
		assert_eq!(&bytes[..12], b"TABSYNCH\x01\0\0\0");
		assert_eq!(bytes[HEAD..][..header::BYTES], more[1].to_bytes());
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn the_header_after_the_store_s_tip_is_a_chain_of_its_own() {
		let rules = easy();
		let (dir, store, mut file) = fresh("sync-one");
		let theirs = chain_of(1, 1, &rules);
		let told = tip_of(&theirs, 1, work_of(&theirs, 1, &rules));
		let mut ours = Ours::new(&store, &mut file, proof_of([0; 32]));
		let mut sync = HeaderSync::new(SIZES.peers, rules, 4);
		assert_eq!(sync.tip(1, &told, NOW, &mut ours), Told::Extended);
		assert!(ours.failed().is_none());
		assert_has(&file, &theirs, 1, &rules);
		assert_has(&open(&dir).unwrap(), &theirs, 1, &rules);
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
		let mut ours = Ours::new(&store, &mut file, proof_of(less[top as usize].statement));
		let mut sync = HeaderSync::new(SIZES.peers, rules, 4);
		let mut fetch = Fetch::new(SIZES, [1; 32]);
		let claimed = work_of(&theirs, 3_000, &rules).with(&Work::from_bytes(&[1; 32]));
		let told = tip_of(&less, top, claimed);
		assert_eq!(sync.tip(1, &told, NOW, &mut ours), Told::Synced);
		sync.poll(NOW, &mut fetch, &mut ours);
		let id = less[top as usize].id();
		let block = block_of(&less[top as usize], GOOD);
		assert_eq!(sync.block(&id, &block, &mut ours), Some(true));
		fetch.forget(&id);
		// Below our tip, one batch at a time: where it parts is in the second.
		for first in [BATCH, 0] {
			sync.poll(NOW, &mut fetch, &mut ours);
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
		file.check(&store).unwrap();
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
		let mut ours = Ours::new(&store, &mut file, proof_of([0; 32]));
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
		let (dir, store, mut file) = fresh("sync-whole");
		let theirs = chain_of(3, 1, &rules);
		for header in &theirs[1..] {
			file.extend(header, Work::default()).unwrap();
		}
		drop(file);
		let path = dir.join(SYNC_FILE);
		let whole = fs::read(&path).unwrap();
		// What was being kept, and made, as a sync was cut short.
		for name in [NEW_FILE, TMP_FILE] {
			fs::write(dir.join(name), b"cut short").unwrap();
		}
		let file = open(&dir).unwrap();
		assert_eq!(file.tip(), Some(3));
		assert!(!platform::exists(&dir.join(NEW_FILE)));
		assert!(!platform::exists(&dir.join(TMP_FILE)));
		// A head half written, or headers cut short: let go.
		for at in [12, 16, 20, 51, 52, 59] {
			let mut bytes = whole.clone();
			bytes[at] ^= 1;
			fs::write(&path, &bytes).unwrap();
			assert_eq!(open(&dir).unwrap().tip(), None, "byte {at}");
			assert!(!platform::exists(&path));
		}
		for len in [12, HEAD, whole.len() - 1] {
			fs::write(&path, &whole[..len]).unwrap();
			assert_eq!(open(&dir).unwrap().tip(), None, "{len} bytes");
		}
		// A head whose heights are the wrong way round.
		let mut bytes = whole.clone();
		bytes[..HEAD].copy_from_slice(&head_of(3, 1, &Work::default()));
		fs::write(&path, &bytes).unwrap();
		assert_eq!(open(&dir).unwrap().tip(), None);
		// The bytes after the hash aren't read.
		let mut bytes = whole.clone();
		bytes[60] = 1;
		fs::write(&path, &bytes).unwrap();
		assert_eq!(open(&dir).unwrap().tip(), Some(3));
		// A header that isn't at its place.
		let mut bytes = whole.clone();
		bytes[HEAD + header::BYTES + 32] ^= 1;
		fs::write(&path, &bytes).unwrap();
		let file = open(&dir).unwrap();
		let at = offset(1, 2);
		match file.header(2).unwrap_err().code() {
			Code::StoreFile { problem, .. } => assert_eq!(*problem, StoreFileProblem::BadPage(at)),
			code => panic!("{code:?}"),
		}
		drop((store, file));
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
		let mut head = head_of(1, 1, &Work::default()).to_vec();
		head.extend_from_slice(&[0; header::BYTES]);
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
		file.check(&store).unwrap();
		assert_eq!((file.from(), file.tip()), (Some(4), Some(6)));
		// The store goes on along it.
		for height in 4..=5 {
			chain.extend(&mut store, 0).unwrap();
			file.check(&store).unwrap();
			assert_eq!(file.tip(), Some(6), "{height}");
		}
		chain.extend(&mut store, 0).unwrap();
		file.check(&store).unwrap();
		assert_eq!(file.tip(), None);
		assert!(!platform::exists(&dir.join(SYNC_FILE)));
		// Another branch, taken instead: it doesn't go on to it.
		for header in &chain.after(1).headers[7..] {
			file.extend(header, Work::default()).unwrap();
		}
		chain.extend(&mut store, 2).unwrap();
		file.check(&store).unwrap();
		assert_eq!(file.tip(), None);
		// One after the tip, and the store goes back below where it parts.
		for header in &chain.after(0).headers[8..] {
			file.extend(header, Work::default()).unwrap();
		}
		store.undo().unwrap();
		file.check(&store).unwrap();
		assert_eq!(file.tip(), None);
		// The store's tip just below it, but not the one it goes on from.
		chain.undo();
		for header in &chain.after(0).headers[7..] {
			file.extend(header, Work::default()).unwrap();
		}
		file.check(&store).unwrap();
		assert_eq!(file.from(), Some(7));
		store.undo().unwrap();
		chain.undo();
		chain.extend(&mut store, 3).unwrap();
		assert_eq!(store.tip().height, 6);
		file.check(&store).unwrap();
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
		let theirs = chain_of(1, 1, &rules);
		let told = tip_of(&theirs, 1, work_of(&theirs, 1, &rules));
		let mut ours = Ours::new(&store, &mut file, proof_of([0; 32]));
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
