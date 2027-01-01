//! The answers for blocks' aux trees that a node holds, to serve
//! (`GET_LEAVES`) and to show: those of the blocks its miner made, all of
//! them; and those it fetched, by `aux get` or under a follow rule. An
//! answer may be held for each of those at once: it's let go of when none
//! holds it any more. See `docs/aux-leaves.md`.
//!
//! # A block's file
//!
//! What's held of a block is one file, in the data dir's `leaves/`, named by
//! the block's id in hex, with `.leaves`. Numbers are little-endian.
//!
//! ```text
//! version (1) | height (4) | its stamps held to the height (4) |
//! answers (4) | the file's bytes (4)
//! for each answer, by position:   depth (1) | index (4) | its hash (32) |
//!                                 why it's held (1) | held to the height
//!                                 (4) | leaves (4) | where its bytes are
//!                                 (4) | how many (4)
//! check (8, of all before it)
//! then each answer's:             check (8, of the rest) | the answer
//! ```
//!
//! An answer is up to 2,048 leaves ([`aux_tree::LIST`]), so the fullest
//! block's stamps, 28,000, are some 18 of them. One's served with one read. The
//! files are written whole beside, and renamed; not synced: one a crash cut
//! short, or damaged, is let go of as the node starts, or as it's read.
//! Nothing here is the chain's, and what's lost can be fetched again.
//!
//! # In memory
//!
//! Each answer's position, hash and place. So what there is to serve is
//! known without reading; and an answer is found by its position and hash,
//! whatever the block: a subtree held of one block is never fetched again
//! for another ([`Kept::answer_like`]).

use crate::aux_get::Taken;
use crate::aux_tree::{self, ANSWER_BYTES, Answer, Leaf, Position, STEP};
use crate::blake3;
use crate::domain::Hash;
use crate::error::{Code, Error};
use crate::mining::Hex;
use crate::platform;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

/// The directory's name, in the data dir.
pub const DIR: &str = "leaves";
const END: &str = ".leaves";
const VERSION: u8 = 1;
const CHECK: usize = 8;
const HEAD: usize = 1 + 4 * 4;
const ENTRY: usize = 1 + 4 + 32 + 1 + 4 * 4;

/// Why a block's answers are held: each a bit of an answer's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Why {
	/// Its block is ours: held as long as the block is.
	Mined = 1,
	/// Fetched, by `aux get`: held until let go of (`aux drop`).
	Fetched = 2,
	/// Fetched under a follow rule: held to a height, the block's and the
	/// rule's `keep` ([`FOREVER`] if that's 0).
	Followed = 4,
}

/// Every reason's bit.
const WHYS: u8 = 7;
/// Held under a follow rule for good.
pub const FOREVER: u32 = u32::MAX;

/// An answer held.
#[derive(Clone, Copy, Debug)]
struct Entry {
	at: Position,
	/// The hash of what's at `at`.
	hash: Hash,
	/// A bit for each [`Why`] it's held for.
	whys: u8,
	/// Followed: the height it's held to.
	until: u32,
	leaves: u32,
	/// Where its bytes are in the file, after their check, and how many.
	from: u32,
	len: u32,
}

impl Entry {
	/// Whether it's of leaves alone, not of hashes: all that's under it.
	fn is_list(&self) -> bool {
		self.len as usize == Answer::list_bytes(self.leaves as usize)
	}
}

/// What's held of a block.
#[derive(Clone, Debug, Default)]
struct Block {
	height: u32,
	/// The height its stamps are held to, once all of them that are ever to
	/// be are here: 0 till then.
	stamps: u32,
	/// By position.
	entries: Vec<Entry>,
	/// The file's.
	bytes: u32,
}

impl Block {
	fn find(&self, at: Position) -> Option<&Entry> {
		let k = self.entries.binary_search_by_key(&at, |entry| entry.at);
		Some(&self.entries[k.ok()?])
	}

	/// What there is to answer for `at` with: the answer held for it; or a
	/// list held above it.
	fn over(&self, at: Position) -> Option<&Entry> {
		self.find(at).or_else(|| {
			let above = (0..at.depth).rev().filter(|d| d.is_multiple_of(STEP));
			let mut held = above.filter_map(|depth| self.find(at.above(depth)));
			held.next().filter(|entry| entry.is_list())
		})
	}
}

/// What's held of a block: for `aux list`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Held {
	pub id: Hash,
	pub height: u32,
	/// A bit for each [`Why`] any answer is held for.
	pub whys: u8,
	/// Followed: the height the last is held to.
	pub until: u32,
	pub answers: usize,
	pub leaves: usize,
	/// On disk.
	pub bytes: usize,
}

impl Held {
	/// Whether any answer is held for `why`.
	pub fn is(&self, why: Why) -> bool {
		self.whys & why as u8 != 0
	}
}

/// What's held of each block, by its id, for who serves it.
#[derive(Default)]
struct Served {
	blocks: Mutex<BTreeMap<Hash, Arc<Block>>>,
	/// Held as a block's file is put in the place of the one before, until
	/// `blocks` says so too.
	renaming: Mutex<()>,
}

impl Served {
	fn get(&self, id: &Hash) -> Option<Arc<Block>> {
		self.blocks.lock().unwrap().get(id).cloned()
	}

	fn remove(&self, id: &Hash) {
		self.blocks.lock().unwrap().remove(id);
	}
}

/// What any thread reads the answers held by, to serve them, while they come
/// and go. Allocates to open a block's file (its path), and to make an answer
/// of a list held above it.
#[derive(Clone)]
pub struct Reader {
	dir: PathBuf,
	served: Arc<Served>,
}

impl Reader {
	/// Whether there's an answer for `at` of the block `id`.
	pub fn serves(&self, id: &Hash, at: Position) -> bool {
		(self.served.get(id)).is_some_and(|block| block.over(at).is_some())
	}

	/// The bytes of the answer for `at` of the block `id`, into `out` (room
	/// for a piece): how many. Those held as they are go straight there.
	pub fn answer(&self, id: &Hash, at: Position, out: &mut [u8]) -> Result<Option<usize>, Error> {
		let path = path(&self.dir, id);
		let mut block = self.served.get(id);
		loop {
			let Some(held) = block else {
				return Ok(None);
			};
			let read = match held.find(at) {
				Some(entry) => read_bytes(&path, entry, out).map_err(|e| io_error(&e)),
				None => answer(&path, &held, at).map(|made| made.map(|made| made.write(out))),
			};
			if let Ok(Some(_)) = read {
				return read;
			}
			// Its file may have been written again meanwhile, or let go of. If so,
			// it's as it is now.
			drop(self.served.renaming.lock().unwrap());
			let now = self.served.get(id);
			if now.as_ref().is_some_and(|now| Arc::ptr_eq(now, &held)) {
				return read;
			}
			block = now;
		}
	}
}

/// Where the block `id`'s file is in `dir`.
fn path(dir: &Path, id: &Hash) -> PathBuf {
	dir.join(format!("{}{END}", Hex(id)))
}

/// The answer `entry` is of the file at `path`, read.
fn read_answer(path: &Path, entry: &Entry) -> Result<Option<Answer>, Error> {
	let mut bytes = vec![0; entry.len as usize];
	let read = read_bytes(path, entry, &mut bytes).map_err(|e| io_error(&e))?;
	Ok(read.and_then(|_| Answer::read(&bytes)))
}

/// The answer for `at` of `block`, whose file is at `path`: held as it is, or
/// made of a list held above it.
fn answer(path: &Path, block: &Block, at: Position) -> Result<Option<Answer>, Error> {
	let Some(entry) = block.over(at) else {
		return Ok(None);
	};
	let answer = read_answer(path, entry)?;
	Ok(answer.map(|answer| match entry.at == at {
		true => answer,
		false => Answer::of(answer.leaves(), at),
	}))
}

/// The answers held. Allocates as answers are put, read and let go of.
pub struct Kept {
	dir: PathBuf,
	blocks: BTreeMap<Hash, Arc<Block>>,
	/// The same, as others serve it: each block's as its file is.
	served: Arc<Served>,
	/// Each answer's position, hash and block.
	like: BTreeSet<(Position, Hash, Hash)>,
}

fn io_error(e: &io::Error) -> Error {
	Error::new(Code::UnknownIOError {
		kind: e.kind(),
		errno: e.raw_os_error(),
	})
}

fn check_of(bytes: &[u8]) -> [u8; CHECK] {
	*blake3::hash(bytes).first_chunk().expect("32")
}

fn number(bytes: &[u8], at: usize) -> u32 {
	u32::from_le_bytes(bytes[at..at + 4].try_into().expect("4"))
}

fn read_entry(bytes: &[u8; ENTRY]) -> Option<Entry> {
	let entry = Entry {
		at: Position::new(bytes[0], number(bytes, 1))?,
		hash: bytes[5..37].try_into().expect("32"),
		whys: bytes[37],
		until: number(bytes, 38),
		leaves: number(bytes, 42),
		from: number(bytes, 46),
		len: number(bytes, 50),
	};
	let holds = entry.whys != 0 && entry.whys & !WHYS == 0 && entry.len as usize <= ANSWER_BYTES;
	holds.then_some(entry)
}

/// What the file at `path` says it holds, if it's whole.
fn read_block(path: &Path) -> io::Result<Option<Block>> {
	let file = File::open(path)?;
	let len = file.metadata()?.len();
	if len < (HEAD + CHECK) as u64 {
		return Ok(None);
	}
	let mut head = [0; HEAD];
	platform::read_exact_at(&file, &mut head, 0)?;
	let (count, bytes) = (number(&head, 9), number(&head, 13));
	let begin = HEAD as u64 + u64::from(count) * ENTRY as u64 + CHECK as u64;
	if head[0] != VERSION || u64::from(bytes) != len || begin > len {
		return Ok(None);
	}
	let mut all = vec![0; begin as usize];
	platform::read_exact_at(&file, &mut all, 0)?;
	let (all, check) = all.split_at(begin as usize - CHECK);
	if check != check_of(all) {
		return Ok(None);
	}
	let (entries, _) = all[HEAD..].as_chunks::<ENTRY>();
	let entries: Option<Vec<Entry>> = entries.iter().map(read_entry).collect();
	Ok(entries.map(|entries| Block {
		height: number(&head, 1),
		stamps: number(&head, 5),
		entries,
		bytes,
	}))
}

/// The bytes of the answer `entry` of the file at `path`, into `out`: how
/// many, or `None` if they aren't as they were written.
fn read_bytes(path: &Path, entry: &Entry, out: &mut [u8]) -> io::Result<Option<usize>> {
	let file = File::open(path)?;
	let mut check = [0; CHECK];
	platform::read_exact_at(&file, &mut check, u64::from(entry.from) - CHECK as u64)?;
	let out = &mut out[..entry.len as usize];
	platform::read_exact_at(&file, out, u64::from(entry.from))?;
	Ok((check == check_of(out)).then_some(out.len()))
}

impl Kept {
	/// What's held in the data dir `data`. What a crash left half written is
	/// let go of, and what's damaged; anything else there isn't ours to
	/// touch. Allocates: made once.
	pub fn open(data: &Path) -> Result<Self, Error> {
		let dir = data.join(DIR);
		let io = |e: io::Error| io_error(&e);
		fs::create_dir_all(&dir).map_err(io)?;
		let mut kept = Self {
			dir,
			blocks: BTreeMap::new(),
			served: Arc::default(),
			like: BTreeSet::new(),
		};
		for entry in fs::read_dir(&kept.dir).map_err(io)? {
			let entry = entry.map_err(io)?;
			let name = entry.file_name();
			let name = name.to_string_lossy();
			if name.ends_with(".leaves.tmp") {
				let _ = platform::remove_file(&entry.path());
				continue;
			}
			let Some(id) = name.strip_suffix(END).and_then(crate::aux_console::hex) else {
				continue;
			};
			match read_block(&entry.path()).map_err(io)? {
				Some(block) => kept.remember(&id, block),
				None => platform::remove_file(&entry.path()).map_err(io)?,
			}
		}
		Ok(kept)
	}

	/// What any thread serves the answers by.
	pub fn reader(&self) -> Reader {
		Reader {
			dir: self.dir.clone(),
			served: Arc::clone(&self.served),
		}
	}

	fn path(&self, id: &Hash) -> PathBuf {
		path(&self.dir, id)
	}

	/// The answer for `at` of the block `id` held as it is, read.
	fn read(&self, id: &Hash, at: Position) -> Result<Option<Answer>, Error> {
		match self.blocks.get(id).and_then(|block| block.find(at)) {
			Some(entry) => read_answer(&self.path(id), entry),
			None => Ok(None),
		}
	}

	/// The answer for `at` of the block `id`: held as it is, or made of a
	/// list held above it.
	pub fn answer(&self, id: &Hash, at: Position) -> Result<Option<Answer>, Error> {
		match self.blocks.get(id) {
			Some(block) => answer(&self.path(id), block, at),
			None => Ok(None),
		}
	}

	/// The answer for `at` whose hash is `hash`, of any block it's held of:
	/// the same, whatever the block.
	pub fn answer_like(&self, at: Position, hash: &Hash) -> Result<Option<Answer>, Error> {
		let from = (at, *hash, [0; 32]);
		match self.like.range(from..).next() {
			Some((pos, like, id)) if *pos == at && like == hash => self.read(id, at),
			_ => Ok(None),
		}
	}

	/// Whether the stamps of the block `id` are held to `until`, all of them
	/// that are ever to be.
	pub fn has_stamps(&self, id: &Hash, until: u32) -> bool {
		let block = self.blocks.get(id);
		block.is_some_and(|block| block.stamps != 0 && block.stamps >= until)
	}

	/// Holds `taken`, checked, of the block `id` at `height`, for `why`: if
	/// that's [`Why::Followed`], to the height `until`; and if they're all
	/// of its stamps there are to be, as `stamps` says, they're held to that.
	/// Those held already are held for this too. Allocates.
	pub fn put(
		&mut self,
		(id, height): (&Hash, u32),
		(why, until): (Why, u32),
		taken: &[Taken],
		stamps: bool,
	) -> Result<(), Error> {
		let until = match why {
			Why::Followed => until,
			_ => 0,
		};
		let stamps = if stamps { until } else { 0 };
		self.put_to((id, height), why, |_| Some(until), taken, stamps)
	}

	/// The same, each answer to the height `until` says for its position, if it
	/// does: others aren't held. And the block's stamps to `stamps`, if that isn't
	/// 0. Allocates.
	pub fn put_to(
		&mut self,
		(id, height): (&Hash, u32),
		why: Why,
		until: impl Fn(Position) -> Option<u32>,
		taken: &[Taken],
		stamps: u32,
	) -> Result<(), Error> {
		let block = self.blocks.get(id);
		let mut block = block.map_or_else(Block::default, |block| Block::clone(block));
		let before = (block.stamps, block.entries.len());
		block.height = height;
		block.stamps = block.stamps.max(stamps);
		let mut changed = before.0 != block.stamps;
		let mut new: Vec<(Position, &Answer)> = Vec::new();
		for (at, hash, answer) in taken {
			let Some(until) = until(*at) else {
				continue;
			};
			match block.entries.binary_search_by_key(at, |entry| entry.at) {
				Ok(k) => {
					let entry = &mut block.entries[k];
					let was = (entry.whys, entry.until);
					entry.whys |= why as u8;
					entry.until = entry.until.max(until);
					changed |= was != (entry.whys, entry.until);
				}
				Err(k) => {
					let entry = Entry {
						at: *at,
						hash: *hash,
						whys: why as u8,
						until,
						leaves: answer.leaves().len() as u32,
						from: 0,
						len: 0,
					};
					block.entries.insert(k, entry);
					new.push((*at, answer));
				}
			}
		}
		if !changed && new.is_empty() {
			return Ok(());
		}
		new.sort_unstable_by_key(|(at, _)| *at);
		self.write(id, block, &new)
	}

	/// Holds every answer of `leaves`, a tree, as those of the block `id` at
	/// `height` that our miner made. Allocates.
	pub fn put_tree(&mut self, of: (&Hash, u32), leaves: &[Leaf]) -> Result<(), Error> {
		let mut next = vec![(Position::ROOT, aux_tree::root(leaves))];
		let mut taken = Vec::new();
		while let Some((at, hash)) = next.pop() {
			let answer = Answer::of(leaves, at);
			next.extend(answer.below(at));
			taken.push((at, hash, answer));
		}
		self.put(of, (Why::Mined, 0), &taken, false)
	}

	/// The block `id`'s file, written with `block`'s entries: the answers of
	/// `new` (by position), and the rest from the file as it is; or gone,
	/// if there are none. Allocates.
	fn write(
		&mut self,
		id: &Hash,
		mut block: Block,
		new: &[(Position, &Answer)],
	) -> Result<(), Error> {
		let path = self.path(id);
		let io = |e: io::Error| io_error(&e);
		let mut bodies: Vec<u8> = Vec::new();
		let mut kept = Vec::with_capacity(block.entries.len());
		let mut body = vec![0; ANSWER_BYTES];
		for entry in &block.entries {
			let k = new.binary_search_by_key(&entry.at, |(at, _)| *at);
			let len = match k {
				Ok(k) => new[k].1.write(&mut body),
				Err(_) => match read_bytes(&path, entry, &mut body).map_err(io)? {
					Some(len) => len,
					// Damaged: let go of.
					None => continue,
				},
			};
			bodies.extend(check_of(&body[..len]));
			let from = bodies.len() as u32;
			bodies.extend(&body[..len]);
			let len = len as u32;
			kept.push(Entry {
				from,
				len,
				..*entry
			});
		}
		if kept.len() < block.entries.len() {
			// Its stamps aren't all here any more.
			block.stamps = 0;
		}
		self.forget(id);
		if kept.is_empty() {
			self.served.remove(id);
			return match platform::remove_file(&path) {
				Err(e) if e.kind() != io::ErrorKind::NotFound => Err(io_error(&e)),
				_ => Ok(()),
			};
		}
		let begin = HEAD + kept.len() * ENTRY + CHECK;
		block.bytes = (begin + bodies.len()) as u32;
		let mut head = Vec::with_capacity(begin);
		head.push(VERSION);
		for n in [block.height, block.stamps, kept.len() as u32, block.bytes] {
			head.extend(n.to_le_bytes());
		}
		for entry in &mut kept {
			entry.from += begin as u32;
			head.push(entry.at.depth);
			head.extend(entry.at.index.to_le_bytes());
			head.extend(entry.hash);
			head.push(entry.whys);
			for n in [entry.until, entry.leaves, entry.from, entry.len] {
				head.extend(n.to_le_bytes());
			}
		}
		let check = check_of(&head);
		head.extend(check);
		let tmp = path.with_extension("leaves.tmp");
		let written = platform::create(&tmp)
			.and_then(|mut file| file.write_all(&head).and_then(|()| file.write_all(&bodies)));
		let served = Arc::clone(&self.served);
		let _renaming = served.renaming.lock().unwrap();
		let written = written.and_then(|()| platform::rename(&tmp, &path));
		if let Err(e) = written {
			let _ = platform::remove_file(&tmp);
			// (What the file held before is there still.)
			match read_block(&path) {
				Ok(Some(block)) => self.remember(id, block),
				_ => self.served.remove(id),
			}
			return Err(io_error(&e));
		}
		block.entries = kept;
		self.remember(id, block);
		Ok(())
	}

	fn remember(&mut self, id: &Hash, block: Block) {
		let like = block
			.entries
			.iter()
			.map(|entry| (entry.at, entry.hash, *id));
		self.like.extend(like);
		let block = Arc::new(block);
		self.blocks.insert(*id, Arc::clone(&block));
		self.served.blocks.lock().unwrap().insert(*id, block);
	}

	/// (It's served as it was until its file is written again, or gone.)
	fn forget(&mut self, id: &Hash) {
		for entry in self
			.blocks
			.remove(id)
			.iter()
			.flat_map(|block| &block.entries)
		{
			self.like.remove(&(entry.at, entry.hash, *id));
		}
	}

	/// Holds the answers of the block `id` no longer for `why`: how many
	/// were. Those held for nothing else are let go of.
	pub fn drop_block(&mut self, id: &Hash, why: Why) -> Result<usize, Error> {
		if !self.blocks.contains_key(id) {
			return Ok(0);
		}
		self.clear(id, |entry| entry.whys & why as u8)
	}

	/// Holds no longer those of the blocks our miner made below `horizon`,
	/// whose blocks are gone from the store; nor those followed to a height
	/// below `tip`. How many are let go of.
	pub fn expire(&mut self, horizon: u32, tip: u32) -> Result<usize, Error> {
		let gone = |height: u32, entry: &Entry| {
			let mined = if height < horizon {
				Why::Mined as u8
			} else {
				0
			};
			let followed = if entry.until < tip {
				Why::Followed as u8
			} else {
				0
			};
			entry.whys & (mined | followed)
		};
		let some: Vec<(Hash, u32)> = (self.blocks.iter())
			.filter(|(_, block)| block.entries.iter().any(|e| gone(block.height, e) != 0))
			.map(|(id, block)| (*id, block.height))
			.collect();
		let count = |kept: &Self| kept.like.len();
		let before = count(self);
		for (id, height) in some {
			self.clear(&id, |entry| gone(height, entry))?;
		}
		Ok(before - count(self))
	}

	/// The answers of the block `id` are held no longer for those reasons of
	/// theirs `gone` says: how many were for any.
	fn clear(&mut self, id: &Hash, gone: impl Fn(&Entry) -> u8) -> Result<usize, Error> {
		let mut block = Block::clone(&self.blocks[id]);
		let mut cleared = 0;
		for entry in &mut block.entries {
			let whys = gone(entry);
			cleared += usize::from(whys != 0);
			entry.whys &= !whys;
			if entry.whys & Why::Followed as u8 == 0 {
				entry.until = 0;
			}
		}
		if cleared == 0 {
			return Ok(0);
		}
		block.entries.retain(|entry| entry.whys != 0);
		let followed = |entry: &Entry| entry.whys & Why::Followed as u8 != 0;
		if !block.entries.iter().any(followed) {
			block.stamps = 0;
		}
		self.write(id, block, &[])?;
		Ok(cleared)
	}

	/// Whether anything is held of the block `id`.
	pub fn holds(&self, id: &Hash) -> bool {
		self.blocks.contains_key(id)
	}

	/// What's held, block by block, the lowest first: for `aux list`.
	/// Allocates.
	pub fn held(&self) -> Vec<Held> {
		let of = |(id, block): (&Hash, &Arc<Block>)| Held {
			id: *id,
			height: block.height,
			whys: block
				.entries
				.iter()
				.fold(0, |whys, entry| whys | entry.whys),
			until: block
				.entries
				.iter()
				.map(|entry| entry.until)
				.max()
				.unwrap_or(0),
			answers: block.entries.len(),
			leaves: block
				.entries
				.iter()
				.map(|entry| entry.leaves as usize)
				.sum(),
			bytes: block.bytes as usize,
		};
		let mut held: Vec<Held> = self.blocks.iter().map(of).collect();
		held.sort_by_key(|held| (held.height, held.id));
		held
	}

	/// The leaves held of the block `id`, in order. Allocates.
	pub fn leaves(&self, id: &Hash) -> Result<Vec<Leaf>, Error> {
		self.leaves_under(id, &[Position::ROOT])
	}

	/// Those of its leaves that are under one of `ats`, and others read with them, in
	/// order: a block's stamps are many. Allocates.
	pub fn leaves_under(&self, id: &Hash, ats: &[Position]) -> Result<Vec<Leaf>, Error> {
		let mut leaves = Vec::new();
		for entry in self.blocks.get(id).iter().flat_map(|block| &block.entries) {
			if entry.leaves > 0
				&& ats.iter().any(|at| at.overlaps(entry.at))
				&& let Some(answer) = self.read(id, entry.at)?
			{
				leaves.extend_from_slice(answer.leaves());
			}
		}
		aux_tree::sort(&mut leaves);
		leaves.dedup();
		Ok(leaves)
	}

	/// Where the leaf of `value` under [`crate::stamp::BRANCH`] is in the
	/// block `id`, if it's held. Allocates.
	pub fn leaf_of(&self, id: &Hash, value: &Hash) -> Result<Option<Position>, Error> {
		let leaves = self.leaves(id)?;
		let branch = crate::stamp::BRANCH;
		let mut under = leaves.iter().filter(|leaf| branch.contains(leaf.at));
		Ok(under.find(|leaf| leaf.value == *value).map(|leaf| leaf.at))
	}

	/// The hash of `pos` of the block `id`, if an answer held has it.
	pub fn hash_of(&self, id: &Hash, pos: Position) -> Result<Option<Hash>, Error> {
		for depth in (0..=pos.depth).rev().filter(|d| d.is_multiple_of(STEP)) {
			let at = pos.above(depth);
			if let Some(answer) = self.read(id, at)?
				&& let Some(hash) = answer.hash_at(at, pos)
			{
				return Ok(Some(hash));
			}
		}
		Ok(None)
	}

	/// The value at `at` of the block `id`, and the hashes beside its path
	/// from its level up: its proof, if what's held has it. Allocates.
	pub fn proof(&self, id: &Hash, at: Position) -> Result<Option<(Hash, Vec<Hash>)>, Error> {
		let mut value = None;
		let mut beside = Vec::with_capacity(usize::from(at.depth));
		// From the deepest answer up, each read once.
		for depth in (0..=at.depth).rev().filter(|d| d.is_multiple_of(STEP)) {
			let of = at.above(depth);
			let Some(answer) = self.read(id, of)? else {
				continue;
			};
			if value.is_none() {
				let leaf = answer.leaves().iter().find(|leaf| leaf.at == at);
				value = leaf.map(|leaf| leaf.value);
				if value.is_none() {
					return Ok(None);
				}
			}
			while at.depth as usize - beside.len() > usize::from(depth) {
				let level = at.depth - beside.len() as u8;
				let Some(hash) = answer.hash_at(of, at.above(level).sibling()) else {
					return Ok(None);
				};
				beside.push(hash);
			}
		}
		let whole = beside.len() == usize::from(at.depth);
		Ok(value.filter(|_| whole).map(|value| (value, beside)))
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::aux_tree::{LIST, root, verify};
	use crate::stamp::BRANCH;
	use crate::test_support::temp_dir;

	fn leaf(depth: u8, index: u32, value: u8) -> Leaf {
		Leaf {
			at: Position::new(depth, index).unwrap(),
			value: [value; 32],
		}
	}

	/// `count` stamps, one leaf each, and `more`.
	fn stamps(count: u32, more: &[Leaf]) -> Vec<Leaf> {
		let levels = count.next_power_of_two().ilog2() as u8;
		let stamp = |k: u32| {
			let mut value = [7; 32];
			value[..4].copy_from_slice(&k.to_le_bytes());
			let index = (BRANCH.index << levels) | k;
			let at = Position::new(BRANCH.depth + levels, index).unwrap();
			Leaf { at, value }
		};
		let mut leaves: Vec<Leaf> = (0..count).map(stamp).chain(more.iter().copied()).collect();
		aux_tree::sort(&mut leaves);
		assert!(aux_tree::is_tree(&leaves));
		leaves
	}

	/// The answers a fetch of `at` of `leaves` takes.
	fn taken(leaves: &[Leaf], target: Position) -> Vec<Taken> {
		let mut next = vec![(Position::ROOT, root(leaves))];
		let mut taken = Vec::new();
		while let Some((at, hash)) = next.pop() {
			let answer = Answer::of(leaves, at);
			next.extend(answer.below(at).filter(|(at, _)| at.overlaps(target)));
			taken.push((at, hash, answer));
		}
		taken
	}

	#[test]
	fn a_miners_tree_is_held_and_served_from_any_position() {
		let dir = temp_dir("aux-kept-tree");
		let more = [leaf(2, 0, 250), leaf(8, 100, 251)];
		let leaves = stamps(5000, &more);
		let top = root(&leaves);
		let id = [7; 32];
		let mut kept = Kept::open(&dir).unwrap();
		kept.put_tree((&id, 5), &leaves).unwrap();
		// And after a restart.
		for restarted in [false, true] {
			if restarted {
				kept = Kept::open(&dir).unwrap();
			}
			assert!(kept.holds(&id) && !kept.holds(&[6; 32]));
			let mut next = vec![(Position::ROOT, top)];
			let (mut lists, mut answers) = (0, 0);
			while let Some((at, hash)) = next.pop() {
				assert!(kept.reader().serves(&id, at));
				let answer = kept.answer(&id, at).unwrap().unwrap();
				assert!(answer.check(at, &hash));
				let mut bytes = vec![0; ANSWER_BYTES];
				let len = kept.reader().answer(&id, at, &mut bytes).unwrap().unwrap();
				assert_eq!(Answer::read(&bytes[..len]).as_ref(), Some(&answer));
				assert_eq!(kept.answer_like(at, &hash).unwrap().as_ref(), Some(&answer));
				lists += usize::from(answer.hashes.is_none());
				answers += 1;
				next.extend(answer.below(at));
			}
			assert!(lists >= 3 && answers < 20, "{answers}");
			// Under a list: made of it. Beside what's there: nothing.
			let deep = leaves[3000].at.above(16);
			assert!(kept.read(&id, deep).unwrap().is_none() && kept.reader().serves(&id, deep));
			let expected = Answer::of(&leaves, deep);
			assert_eq!(kept.answer(&id, deep).unwrap(), Some(expected.clone()));
			let mut bytes = vec![0; ANSWER_BYTES];
			let len = kept
				.reader()
				.answer(&id, deep, &mut bytes)
				.unwrap()
				.unwrap();
			assert_eq!(Answer::read(&bytes[..len]), Some(expected));
			let empty = Position::new(4, 9).unwrap();
			assert!(
				!kept.reader().serves(&id, empty)
					&& !kept.reader().serves(&[6; 32], Position::ROOT)
			);
			assert_eq!(kept.answer(&id, empty).unwrap(), None);
			assert_eq!(kept.reader().answer(&id, empty, &mut bytes).unwrap(), None);
			// Its leaves, and each one's proof.
			assert_eq!(kept.leaves(&id).unwrap(), leaves);
			for leaf in [leaves[0], leaves[1], leaves[2], leaves[4000]] {
				let (value, beside) = kept.proof(&id, leaf.at).unwrap().unwrap();
				assert_eq!(value, leaf.value);
				assert!(verify(&value, leaf.at, &beside, &top));
			}
			for at in [(3, 0), (4, 9), (17, 5)] {
				let at = Position::new(at.0, at.1).unwrap();
				assert_eq!(kept.proof(&id, at).unwrap(), None);
			}
			assert_eq!(
				kept.leaf_of(&id, &leaves[9].value).unwrap(),
				Some(leaves[9].at)
			);
			assert_eq!(kept.leaf_of(&id, &[250; 32]).unwrap(), None);
			let held = kept.held();
			let len = fs::metadata(kept.path(&id)).unwrap().len();
			assert_eq!(
				held,
				[Held {
					id,
					height: 5,
					whys: Why::Mined as u8,
					until: 0,
					answers,
					leaves: 5002,
					bytes: len as usize,
				}]
			);
		}
		// Let go of once its block is gone.
		let answers = kept.held()[0].answers;
		assert_eq!(kept.drop_block(&id, Why::Fetched).unwrap(), 0);
		assert_eq!(kept.expire(5, 100).unwrap(), 0);
		assert_eq!(kept.expire(6, 100).unwrap(), answers);
		assert!(kept.held().is_empty() && kept.like.is_empty());
		assert!(!kept.path(&id).exists());
		fs::remove_dir_all(&dir).unwrap();
	}

	/// What's under a place is read without the block's stamps, that are many, if it's held
	/// by itself.
	#[test]
	fn the_leaves_under_a_place_are_read_without_the_others() {
		let dir = temp_dir("aux-kept-under");
		let mut kept = Kept::open(&dir).unwrap();
		let at = |index| Position::new(4, index).unwrap();
		let files = [leaf(4, 3, 1), leaf(6, 20, 2), leaf(4, 9, 3)];
		let leaves = stamps(LIST as u32 + 1, &files);
		kept.put_tree((&[1; 32], 1), &leaves).unwrap();
		assert_eq!(kept.leaves(&[1; 32]).unwrap(), leaves);
		let under = |ats: &[Position]| kept.leaves_under(&[1; 32], ats).unwrap();
		assert_eq!(under(&[at(3)]), [files[0]]);
		let both = under(&[at(9), at(5)]);
		assert_eq!(both, [files[1], files[2]]);
		assert_eq!(under(&[at(7)]), []);
		// In one list with them, they're read with them.
		kept.put_tree((&[2; 32], 2), &files).unwrap();
		assert_eq!(kept.leaves_under(&[2; 32], &[at(3)]).unwrap().len(), 3);
		std::fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_proof_needs_every_answer_on_its_way() {
		let dir = temp_dir("aux-kept-proof");
		let other = leaf(4, 2, 9);
		let leaves = stamps(3000, &[other]);
		let mut kept = Kept::open(&dir).unwrap();
		// Only the root's, that lists the one at (4, 2): it's proven, and no
		// stamp is.
		let all = taken(&leaves, Position::ROOT);
		let of = (&[1; 32], 3);
		kept.put(of, (Why::Fetched, 0), &all[..1], false).unwrap();
		let (_, beside) = match kept.proof(&[1; 32], other.at).unwrap() {
			Some(proof) => proof,
			// (It's a leaf at a depth asked for: an answer of its own.)
			None => {
				let own = taken(&leaves, other.at);
				kept.put(of, (Why::Fetched, 0), &own, false).unwrap();
				kept.proof(&[1; 32], other.at).unwrap().unwrap()
			}
		};
		assert!(verify(&other.value, other.at, &beside, &root(&leaves)));
		assert_eq!(kept.proof(&[1; 32], leaves[9].at).unwrap(), None);
		let hash = |at| kept.hash_of(&[1; 32], at).unwrap();
		assert_eq!(hash(Position::new(4, 3).unwrap()), Some([0; 32]));
		assert!(hash(BRANCH).is_some_and(|hash| hash != [0; 32]));
		assert_eq!(hash(leaves[9].at), None);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn stamps_are_held_once_all_are_here_and_to_their_height() {
		let dir = temp_dir("aux-kept-stamps");
		let mut kept = Kept::open(&dir).unwrap();
		let (id, leaves) = ([1; 32], stamps(40, &[]));
		let all = taken(&leaves, BRANCH);
		let hold = |until| (Why::Followed, until);
		kept.put((&id, 7), hold(9), &all, false).unwrap();
		assert!(!kept.has_stamps(&id, 1));
		kept.put((&id, 7), hold(9), &all, true).unwrap();
		assert!(kept.has_stamps(&id, 1) && kept.has_stamps(&id, 9));
		assert!(!kept.has_stamps(&id, 10) && !kept.has_stamps(&[2; 32], 1));
		// For longer; and it's so after a restart. For less: as it was.
		kept.put((&id, 7), hold(10), &all, true).unwrap();
		kept.put((&id, 7), hold(8), &all, true).unwrap();
		kept.put((&id, 7), (Why::Fetched, 0), &all, false).unwrap();
		let mut kept = Kept::open(&dir).unwrap();
		assert!(kept.has_stamps(&id, 10));
		assert_eq!((kept.held()[0].until, kept.held()[0].leaves), (10, 40));
		assert_eq!(kept.expire(0, 10).unwrap(), 0);
		assert!(kept.has_stamps(&id, 10));
		// Past it they're not held as stamps; what's held otherwise is.
		kept.expire(0, 11).unwrap();
		assert!(!kept.has_stamps(&id, 1) && kept.holds(&id));
		assert_eq!(
			(kept.held()[0].until, kept.held()[0].whys),
			(0, Why::Fetched as u8)
		);
		// None at all in a block is all there are.
		kept.put((&[2; 32], 8), hold(9), &[], true).unwrap();
		assert!(!kept.holds(&[2; 32]));
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn an_answer_is_held_for_each_reason_till_none_is_left() {
		let dir = temp_dir("aux-kept-fetched");
		let leaves = [leaf(4, 2, 1), leaf(8, 200, 2)];
		let all = taken(&leaves, Position::ROOT);
		let mut kept = Kept::open(&dir).unwrap();
		for (id, why) in [(1, Why::Fetched), (2, Why::Fetched), (2, Why::Mined)] {
			kept.put((&[id; 32], 3), (why, 0), &all, false).unwrap();
		}
		assert_eq!(kept.held()[1].whys, Why::Mined as u8 | Why::Fetched as u8);
		// Held already: nothing's written.
		let path = kept.path(&[2; 32]);
		let bytes = fs::read(&path).unwrap();
		fs::remove_file(&path).unwrap();
		kept.put((&[2; 32], 3), (Why::Mined, 0), &all, false)
			.unwrap();
		assert!(!path.exists());
		fs::write(&path, bytes).unwrap();
		// No longer fetched: still mined, so still held.
		assert_eq!(kept.drop_block(&[2; 32], Why::Fetched).unwrap(), 1);
		assert!(kept.holds(&[2; 32]) && kept.held()[1].whys == Why::Mined as u8);
		assert_eq!(kept.leaves(&[2; 32]).unwrap(), leaves);
		assert_eq!(kept.drop_block(&[2; 32], Why::Fetched).unwrap(), 0);
		assert_eq!(kept.drop_block(&[2; 32], Why::Mined).unwrap(), 1);
		assert_eq!(kept.drop_block(&[2; 32], Why::Mined).unwrap(), 0);
		assert!(!kept.holds(&[2; 32]) && kept.holds(&[1; 32]));
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_damaged_answer_isnt_one_and_a_damaged_file_goes() {
		let dir = temp_dir("aux-kept-damaged");
		let leaves = stamps(3000, &[]);
		let all = taken(&leaves, BRANCH);
		let mut kept = Kept::open(&dir).unwrap();
		for id in 1..=4 {
			kept.put((&[id; 32], 1), (Why::Followed, 9), &all, true)
				.unwrap();
		}
		let spoil = |kept: &Kept, id: u8, f: &dyn Fn(&mut Vec<u8>)| {
			let path = kept.path(&[id; 32]);
			let mut bytes = fs::read(&path).unwrap();
			f(&mut bytes);
			fs::write(path, bytes).unwrap();
		};
		// An answer's last byte; a file cut short; its head's height.
		spoil(&kept, 2, &|bytes| *bytes.last_mut().unwrap() ^= 1);
		spoil(&kept, 3, &|bytes| bytes.truncate(bytes.len() - 1));
		spoil(&kept, 4, &|bytes| bytes[1] ^= 1);
		let tmp = kept.path(&[5; 32]).with_extension("leaves.tmp");
		fs::write(&tmp, b"half").unwrap();
		let other = kept.dir.join("notes.txt");
		fs::write(&other, b"mine").unwrap();
		let mut kept = Kept::open(&dir).unwrap();
		let ids: Vec<Hash> = kept.held().iter().map(|held| held.id).collect();
		assert_eq!(ids, [[1; 32], [2; 32]]);
		assert!(!kept.path(&[3; 32]).exists() && !tmp.exists() && other.exists());
		// The damaged one is let go of as the file's next written, and with
		// it that all its stamps are here.
		let last = kept.blocks[&[2; 32]].entries.last().unwrap().at;
		assert!(kept.answer(&[2; 32], last).unwrap().is_none());
		let mut out = vec![0; ANSWER_BYTES];
		assert!(
			kept.reader()
				.answer(&[2; 32], last, &mut out)
				.unwrap()
				.is_none()
		);
		let mine = [(Position::ROOT, all[0].1, all[0].2.clone())];
		kept.put((&[2; 32], 1), (Why::Mined, 0), &mine, false)
			.unwrap();
		assert!(!kept.reader().serves(&[2; 32], last) && !kept.has_stamps(&[2; 32], 1));
		assert!(kept.has_stamps(&[1; 32], 9));
		// Fetched again, it's whole.
		kept.put((&[2; 32], 1), (Why::Followed, 9), &all, true)
			.unwrap();
		assert_eq!(kept.leaves(&[2; 32]).unwrap(), leaves);
		// If its file can't be written, what it held is held still.
		let tmp = kept.path(&[2; 32]).with_extension("leaves.tmp");
		fs::create_dir(&tmp).unwrap();
		let refused = kept.put((&[2; 32], 1), (Why::Followed, 10), &all, true);
		assert!(refused.is_err());
		assert_eq!(kept.leaves(&[2; 32]).unwrap(), leaves);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn another_thread_reads_answers_as_their_files_are_written_again() {
		use std::sync::atomic::{AtomicUsize, Ordering};
		const BLOCKS: usize = 12;
		let dir = temp_dir("aux-kept-read");
		// All the answers of a tree.
		let leaves = stamps(3000, &[]);
		let mut whole = Kept::open(&dir.join("whole")).unwrap();
		whole.put_tree((&[0; 32], 5), &leaves).unwrap();
		let mut taken = Vec::new();
		let mut next = vec![(Position::ROOT, root(&leaves))];
		while let Some((at, hash)) = next.pop() {
			let answer = whole.answer(&[0; 32], at).unwrap().unwrap();
			next.extend(answer.below(at));
			taken.push((at, hash, answer));
		}
		assert!(taken.len() > 5);
		// Each block's file is written once more for each, and then goes: and
		// from its first on, the root is there to be read, until it goes.
		let mut kept = Kept::open(&dir.join("read")).unwrap();
		let reader = kept.reader();
		let [going, gone, reads] = [(); 3].map(|()| AtomicUsize::new(0));
		std::thread::scope(|scope| {
			let reading = scope.spawn(|| {
				let mut out = vec![0; ANSWER_BYTES];
				let (at, hash, answer) = &taken[0];
				for block in 0..BLOCKS {
					let id = [block as u8 + 1; 32];
					let mut had = false;
					loop {
						// (Known before it's read: what's there then is there.)
						let gone = gone.load(Ordering::Acquire) > block;
						match reader.answer(&id, *at, &mut out).unwrap() {
							Some(len) => {
								had = true;
								let read = Answer::read(&out[..len]).expect("whole");
								assert!(read == *answer && read.check(*at, hash));
								reads.fetch_add(1, Ordering::Relaxed);
							}
							None if gone => break,
							None => {
								let going = going.load(Ordering::Acquire) > block;
								assert!(!had || going, "it's there");
							}
						}
					}
				}
			});
			for block in 0..BLOCKS {
				let id = [block as u8 + 1; 32];
				for n in 1..=taken.len() {
					kept.put((&id, 1), (Why::Followed, 9), &taken[..n], false)
						.unwrap();
				}
				// Read as it is, before it goes.
				let before = reads.load(Ordering::Relaxed);
				crate::test_support::wait_until("the root to be read", || {
					reads.load(Ordering::Relaxed) > before || reading.is_finished()
				});
				going.store(block + 1, Ordering::Release);
				assert_eq!(kept.expire(10, 10).unwrap(), taken.len());
				gone.store(block + 1, Ordering::Release);
			}
			reading.join().unwrap();
		});
		drop((kept, whole));
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn an_answer_held_of_one_block_is_had_for_another_by_its_hash() {
		let dir = temp_dir("aux-kept-like");
		let leaves = [leaf(4, 2, 1), leaf(8, 200, 2)];
		let at = Position::new(4, 2).unwrap();
		let answer = Answer::of(&leaves, at);
		let hash = answer.hash_at(at, at).unwrap();
		let one = [(at, hash, answer.clone())];
		let mut kept = Kept::open(&dir).unwrap();
		assert_eq!(kept.answer_like(at, &hash).unwrap(), None);
		kept.put((&[1; 32], 3), (Why::Fetched, 0), &one, false)
			.unwrap();
		assert_eq!(kept.answer_like(at, &hash).unwrap().as_ref(), Some(&answer));
		// Not at another position, nor of another hash.
		assert_eq!(kept.answer_like(Position::ROOT, &hash).unwrap(), None);
		assert_eq!(kept.answer_like(at, &[0; 32]).unwrap(), None);
		assert_eq!(kept.answer_like(at, &[255; 32]).unwrap(), None);
		// As the files are opened again; held of two blocks, as long as
		// either is; and gone with the last.
		let mut kept = Kept::open(&dir).unwrap();
		kept.put((&[2; 32], 4), (Why::Fetched, 0), &one, false)
			.unwrap();
		kept.drop_block(&[1; 32], Why::Fetched).unwrap();
		assert_eq!(kept.answer_like(at, &hash).unwrap().as_ref(), Some(&answer));
		kept.drop_block(&[2; 32], Why::Fetched).unwrap();
		assert_eq!(kept.answer_like(at, &hash).unwrap(), None);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_followed_answer_is_held_to_its_height_and_the_furthest_wins() {
		let dir = temp_dir("aux-kept-followed");
		let all = taken(&[leaf(4, 2, 1)], Position::ROOT);
		let mut kept = Kept::open(&dir).unwrap();
		for (id, why, until) in [
			(1, Why::Followed, 20),
			(1, Why::Followed, 15),
			(2, Why::Followed, FOREVER),
			(3, Why::Followed, 12),
			(3, Why::Fetched, 0),
		] {
			kept.put((&[id; 32], 10), (why, until), &all, false)
				.unwrap();
		}
		// Kept as the files are opened again.
		let mut kept = Kept::open(&dir).unwrap();
		assert_eq!(kept.held()[0].until, 20);
		assert!(kept.held()[0].is(Why::Followed) && !kept.held()[0].is(Why::Fetched));
		// Held through the tip at 20; let go of past it. The one fetched too
		// stays, no longer followed; the one followed for good stays.
		assert_eq!(kept.expire(0, 20).unwrap(), 0);
		assert_eq!(kept.expire(0, 21).unwrap(), 1);
		assert!(!kept.holds(&[1; 32]) && kept.holds(&[2; 32]));
		let held = kept.held();
		let third = held.iter().find(|held| held.id == [3; 32]).unwrap();
		assert_eq!((third.whys, third.until), (Why::Fetched as u8, 0));
		fs::remove_dir_all(&dir).unwrap();
	}

	/// Fetched at once for some rules, each answer is held as long as its own says; and
	/// one that none of them has isn't held.
	#[test]
	fn answers_put_at_once_are_held_each_to_its_own_height() {
		let dir = temp_dir("aux-kept-each");
		let mut kept = Kept::open(&dir).unwrap();
		let at = |index| Position::new(4, index).unwrap();
		let all: Vec<Taken> = (0..3)
			.map(|index| {
				let answer = Answer::of(&[leaf(4, index, 1)], at(index));
				let hash = answer.hash_at(at(index), at(index)).unwrap();
				(at(index), hash, answer)
			})
			.collect();
		let until = |pos: Position| [Some(20), Some(30), None][pos.index as usize];
		let of = (&[1; 32], 10);
		kept.put_to(of, Why::Followed, until, &all, 30).unwrap();
		let held = |kept: &Kept| {
			[0, 1, 2].map(|index| kept.answer(&[1; 32], at(index)).unwrap().is_some())
		};
		assert_eq!(held(&kept), [true, true, false]);
		assert!(kept.has_stamps(&[1; 32], 30));
		kept.expire(0, 21).unwrap();
		assert_eq!(held(&kept), [false, true, false]);
		kept.expire(0, 31).unwrap();
		assert!(!kept.holds(&[1; 32]));
		fs::remove_dir_all(&dir).unwrap();
	}

	/// The most stamps nodes pass on of a block, for as long as they're
	/// kept: what they take on disk, to open, to take one more, and to
	/// serve.
	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_a_week_of_the_fullest_blocks_is_held() {
		let dir = temp_dir("aux-kept-week");
		let mut kept = Kept::open(&dir).unwrap();
		let leaves = stamps((1 << 20) / aux_tree::LEAF_BYTES as u32, &[]);
		let of = |k: u32| {
			let mut id = [0; 32];
			id[..4].copy_from_slice(&k.to_le_bytes());
			id
		};
		// One is taken whole; the rest are its answers again, of others.
		let all = taken(&leaves, BRANCH);
		let hold = (Why::Followed, 1008);
		kept.put((&of(0), 0), hold, &all, true).unwrap();
		let bytes = fs::read(kept.path(&of(0))).unwrap();
		for k in 1..1008 {
			fs::write(kept.path(&of(k)), &bytes).unwrap();
		}
		eprintln!("{} answers, {} bytes a block", all.len(), bytes.len());
		assert!(all.len() < 32 && bytes.len() < (1 << 20) + 4096);
		let took = std::time::Instant::now();
		let mut kept = Kept::open(&dir).unwrap();
		eprintln!("{:?} to open", took.elapsed());
		assert_eq!(kept.held().len(), 1008);
		let took = std::time::Instant::now();
		kept.put((&of(1008), 0), hold, &all, true).unwrap();
		eprintln!("{:?} to take one more", took.elapsed());
		let took = std::time::Instant::now();
		assert_eq!(kept.expire(0, 1008).unwrap(), 0);
		eprintln!("{:?} to look for those to let go of", took.elapsed());
		let list = leaves[12_345].at.above(8);
		let mut out = vec![0; ANSWER_BYTES];
		let took = std::time::Instant::now();
		for k in 0..1008 {
			let len = kept
				.reader()
				.answer(&of(k), list, &mut out)
				.unwrap()
				.unwrap();
			assert!(len > LIST / 2 * aux_tree::LEAF_BYTES);
		}
		eprintln!("{:?} an answer", took.elapsed() / 1008);
		fs::remove_dir_all(&dir).unwrap();
	}
}
