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
//! whatever the block: a subtree held of one block isn't fetched again for
//! another ([`Kept::take`]). That's in rooms made as the node starts, for more
//! than the default rules ever have of blocks as full as they let them be
//! ([`BLOCKS`], [`ENTRIES`]); so is what a block's file is written by. They're
//! made larger only for what the operator has held beyond that, or for blocks
//! made on purpose of very many small answers.
//!
//! The network thread puts answers there, and the threads that serve them look
//! them up: a lock is held for as long as either takes, never while a file is
//! read or written.

use crate::aux_tree::{self, ANSWER_BYTES, Answer, Leaf, Position, STEP};
use crate::blake3::{self, Hasher};
use crate::domain::Hash;
use crate::error::{Code, Error};
use crate::mining::Hex;
use crate::paths::Paths;
use crate::platform;
use crate::table::Table;
use crate::touch;
use std::fs::{self, File};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard};

/// The directory's name, in the data dir.
pub const DIR: &str = "leaves";
const END: &str = ".leaves";
/// What a file's name ends in while it's written.
const TMP: &str = ".leaves.tmp";
const VERSION: u8 = 1;
const CHECK: usize = 8;
const HEAD: usize = 1 + 4 * 4;
const ENTRY: usize = 1 + 4 + 32 + 1 + 4 * 4;

/// The blocks and the answers there's room for from the start. The default rules hold the
/// stamps of 1,008 blocks, 18 answers each if they're as many as the rule takes, and a few
/// answers of 100 blocks; and our miner's own are of 1,008 blocks at the most.
const BLOCKS: usize = if cfg!(test) { 64 } else { 4096 };
const ENTRIES: usize = if cfg!(test) { 2048 } else { 32_768 };
/// The answers of one block there's room for, to fetch and to write them; and their bytes:
/// as many stamps as the default rule takes, and what's beside them.
const ANSWERS: usize = 1024;
const BYTES: usize = (1 << 20) + (1 << 18);
/// Room for what's to be written at once.
const LOT: usize = 2 * (CHECK + ANSWER_BYTES);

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

impl Entry {
	const NONE: Self = Self {
		at: Position::ROOT,
		hash: [0; 32],
		whys: 0,
		until: 0,
		leaves: 0,
		from: 0,
		len: 0,
	};
}

/// Answers taken, one after another in one room: as a fetch takes them, and as a block's
/// file has them.
#[derive(Debug, Default)]
pub struct Answers {
	each: Vec<One>,
	bytes: Vec<u8>,
}

/// One of them: its position, the hash of what's there, its leaves, and where its bytes are.
#[derive(Clone, Copy, Debug)]
struct One {
	at: Position,
	hash: Hash,
	leaves: u32,
	from: usize,
	len: usize,
}

impl Answers {
	/// None, with room for a block's ([`ANSWERS`], [`BYTES`]).
	pub fn with_room() -> Self {
		let none = One {
			at: Position::ROOT,
			hash: [0; 32],
			leaves: 0,
			from: 0,
			len: 0,
		};
		Self {
			each: touch::room(ANSWERS, none),
			bytes: touch::room(BYTES, 0),
		}
	}

	/// `answer`, checked, for the position `at`, whose hash is `hash`.
	pub fn push(&mut self, at: Position, hash: Hash, answer: &Answer) {
		let (from, len) = (self.bytes.len(), answer.bytes());
		self.bytes.resize(from + len, 0);
		answer.write(&mut self.bytes[from..]);
		self.each.push(One {
			at,
			hash,
			leaves: answer.leaves().len() as u32,
			from,
			len,
		});
	}

	pub fn len(&self) -> usize {
		self.each.len()
	}

	pub fn is_empty(&self) -> bool {
		self.each.is_empty()
	}

	/// None again. Room beyond what it's made with isn't kept: it was for one block.
	pub fn clear(&mut self) {
		self.each.clear();
		self.each.shrink_to(ANSWERS);
		self.bytes.clear();
		self.bytes.shrink_to(BYTES);
	}

	/// Each as it was given.
	#[cfg(test)]
	pub fn all(&self) -> Vec<(Position, Hash, Answer)> {
		let bytes = |one: &One| &self.bytes[one.from..one.from + one.len];
		let all = self.each.iter();
		all.map(|one| (one.at, one.hash, Answer::read(bytes(one)).unwrap()))
			.collect()
	}
}

/// What's held of a block.
#[derive(Clone, Copy, Debug)]
struct Block {
	id: Hash,
	height: u32,
	/// The height its stamps are held to, once all of them that are ever to
	/// be are here: 0 till then.
	stamps: u32,
	/// The file's.
	bytes: u32,
	/// Where its answers are in [`Index::entries`], by position, and how many: none, and
	/// it's free for another block.
	from: usize,
	count: usize,
	/// Which of the files written its file is ([`Index::writes`]).
	written: u64,
}

/// What's held of each block.
struct Index {
	/// Each block's place in `blocks`, by its id.
	numbers: Table<Hash, u32>,
	blocks: Vec<Block>,
	free: Vec<u32>,
	/// Every block's answers, each block's together.
	entries: Vec<Entry>,
	/// How many times a block's file was.
	writes: u64,
}

impl Index {
	/// With nothing held. Allocates: made once.
	fn new() -> Self {
		let none = Block {
			id: [0; 32],
			height: 0,
			stamps: 0,
			bytes: 0,
			from: 0,
			count: 0,
			written: 0,
		};
		Self {
			numbers: Table::new(BLOCKS, ([0; 32], 0)),
			blocks: touch::room(BLOCKS, none),
			free: touch::room(BLOCKS, 0),
			entries: touch::room(ENTRIES, Entry::NONE),
			writes: 0,
		}
	}

	fn get(&self, id: &Hash) -> Option<&Block> {
		self.numbers.get(id).map(|k| &self.blocks[k as usize])
	}

	/// The answers of `block`, by position.
	fn of(&self, block: &Block) -> &[Entry] {
		&self.entries[block.from..block.from + block.count]
	}

	fn held(&self) -> impl Iterator<Item = &Block> {
		self.blocks.iter().filter(|block| block.count > 0)
	}

	/// The answer held for `at` of `block`.
	fn find(&self, block: &Block, at: Position) -> Option<&Entry> {
		let its = self.of(block);
		let k = its.binary_search_by_key(&at, |entry| entry.at);
		Some(&its[k.ok()?])
	}

	/// What there is to answer for `at` of the block `id` with: the answer held for it; or
	/// a list held above it. And which file has it.
	fn over(&self, id: &Hash, at: Position) -> Option<(Entry, u64)> {
		let block = self.get(id)?;
		let found = self.find(block, at).or_else(|| {
			let above = (0..at.depth).rev().filter(|d| d.is_multiple_of(STEP));
			let mut held = above.filter_map(|depth| self.find(block, at.above(depth)));
			held.next().filter(|entry| entry.is_list())
		});
		found.map(|entry| (*entry, block.written))
	}

	/// Nothing's held of the block `id` any more.
	fn remove(&mut self, id: &Hash, like: &mut Like) {
		if let Some(number) = self.numbers.remove(id) {
			self.free.push(number);
			self.cut(number, like);
		}
	}

	/// The block at `number` has no answers, and isn't known to by `like`.
	fn cut(&mut self, number: u32, like: &mut Like) {
		let block = &mut self.blocks[number as usize];
		let Block { from, count, .. } = *block;
		(block.from, block.count) = (0, 0);
		for entry in self.entries.drain(from..from + count) {
			let key = (entry.at, first_of(&entry.hash));
			if like.get(&key) == Some(number) {
				like.remove(&key);
			}
		}
		let after = |block: &&mut Block| block.count > 0 && block.from > from;
		for block in self.blocks.iter_mut().filter(after) {
			block.from -= count;
		}
	}

	/// What `planned` has, one answer at the least, is held of `block` (its `from`, `count`
	/// and `written` aren't said yet), and no others: its place.
	fn set(&mut self, block: Block, planned: &[Planned], like: &mut Like) -> u32 {
		let number = self.numbers.get(&block.id);
		if let Some(number) = number {
			self.cut(number, like);
		}
		let number = number.or_else(|| self.free.pop()).unwrap_or_else(|| {
			self.blocks.push(block);
			self.blocks.len() as u32 - 1
		});
		put(&mut self.numbers, block.id, number);
		let from = self.entries.len();
		self.entries.extend(planned.iter().map(|(entry, _)| *entry));
		self.writes += 1;
		self.blocks[number as usize] = Block {
			from,
			count: self.entries.len() - from,
			written: self.writes,
			..block
		};
		number
	}
}

/// By each answer's position, and the first bytes of its hash: a block it's held of, the last
/// that it was put of.
type Like = Table<(Position, u64), u32>;

/// An answer a block's file is to have; and which of those taken it is, if it isn't in the
/// file there is.
type Planned = (Entry, Option<u32>);

/// `value` at `key` of `table`, which is made larger if it's full.
fn put<K: Copy + Eq + std::hash::Hash>(table: &mut Table<K, u32>, key: K, value: u32) {
	if !table.insert(key, value) {
		table.grow();
		table.insert(key, value);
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

/// What's held, for who serves it too.
struct Served {
	index: Mutex<Index>,
	/// Held as a block's file is put in the place of the one before, until
	/// `index` says so too.
	renaming: Mutex<()>,
}

impl Served {
	fn index(&self) -> MutexGuard<'_, Index> {
		self.index.lock().unwrap()
	}
}

/// What a thread reads the answers held by, to serve them, while they come and go.
/// Allocates nothing as it does.
pub struct Reader {
	paths: Paths,
	served: Arc<Served>,
	/// Room for a list an answer's made of.
	list: Vec<u8>,
}

impl Reader {
	/// Whether there's an answer for `at` of the block `id`.
	pub fn serves(&self, id: &Hash, at: Position) -> bool {
		self.served.index().over(id, at).is_some()
	}

	/// The bytes of the answer for `at` of the block `id`, into `out` (room
	/// for a piece): how many. Those held as they are go straight there.
	pub fn answer(
		&mut self,
		id: &Hash,
		at: Position,
		out: &mut [u8],
	) -> Result<Option<usize>, Error> {
		let path = self.paths.of(id, END);
		let mut found = self.served.index().over(id, at);
		loop {
			let Some((entry, written)) = found else {
				return Ok(None);
			};
			let read = match entry.at == at {
				true => read_bytes(path, &entry, out),
				false => {
					let list = &mut self.list;
					let read = read_bytes(path, &entry, list);
					read.map(|len| aux_tree::narrow(&list[..len?], at, out))
				}
			};
			if let Ok(Some(_)) = read {
				return read.map_err(|e| io_error(&e));
			}
			// Its file may have been written again meanwhile, or let go of. If so,
			// it's as it is now.
			drop(self.served.renaming.lock().unwrap());
			found = self.served.index().over(id, at);
			if found.is_some_and(|(_, now)| now == written) {
				return read.map_err(|e| io_error(&e));
			}
		}
	}
}

/// The answers held. Nothing allocates as they're fetched, put, and let go of, as long as
/// there's room; but what shows them to the operator does, and so does [`Kept::put_tree`].
pub struct Kept {
	dir: PathBuf,
	/// What's held, as others serve it too.
	served: Arc<Served>,
	like: Like,
	reader: Reader,
	/// A block's file, and it while it's written.
	paths: Paths,
	tmp: Paths,
	/// What a block's file is to have.
	plan: Vec<Planned>,
	/// Room for an answer, and for what's to be written at once.
	body: Vec<u8>,
	lot: Vec<u8>,
}

/// What [`Kept::like`] has the answer whose hash is `hash` by.
fn first_of(hash: &Hash) -> u64 {
	u64::from_le_bytes(*hash.first_chunk().expect("32"))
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

/// What the file of the block `id`, at `path`, says it holds, if it's whole.
fn read_block(path: &Path, id: &Hash) -> io::Result<Option<(Block, Vec<Planned>)>> {
	let file = platform::open_read(path)?;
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
	let entries = entries.iter().map(|bytes| Some((read_entry(bytes)?, None)));
	let entries: Option<Vec<Planned>> = entries.collect();
	let block = Block {
		id: *id,
		height: number(&head, 1),
		stamps: number(&head, 5),
		bytes,
		from: 0,
		count: 0,
		written: 0,
	};
	Ok(entries.map(|entries| (block, entries)))
}

/// The bytes of the answer `entry` of the file at `path`, into `out`: how
/// many, or `None` if they aren't as they were written.
fn read_bytes(path: &Path, entry: &Entry, out: &mut [u8]) -> io::Result<Option<usize>> {
	let mut check = [0; CHECK];
	read_from(&platform::open_read(path)?, entry, &mut check, out)
}

/// The same of `file`, and their check too.
fn read_from(
	file: &File,
	entry: &Entry,
	check: &mut [u8; CHECK],
	out: &mut [u8],
) -> io::Result<Option<usize>> {
	platform::read_exact_at(file, check, u64::from(entry.from) - CHECK as u64)?;
	let out = &mut out[..entry.len as usize];
	platform::read_exact_at(file, out, u64::from(entry.from))?;
	Ok((*check == check_of(out)).then_some(out.len()))
}

/// What's written to a file one after another, gathered so that it's a few large writes.
struct Lot<'a> {
	file: &'a File,
	room: &'a mut [u8],
	len: usize,
	/// Where what's gathered goes.
	at: u64,
}

impl Lot<'_> {
	/// Room for the next `bytes`, no more than a lot is.
	fn next(&mut self, bytes: usize) -> io::Result<&mut [u8]> {
		if self.room.len() - self.len < bytes {
			self.write()?;
		}
		Ok(&mut self.room[self.len..self.len + bytes])
	}

	/// `bytes` come next.
	fn add(&mut self, bytes: &[u8]) -> io::Result<()> {
		self.next(bytes.len())?.copy_from_slice(bytes);
		self.len += bytes.len();
		Ok(())
	}

	/// What's gathered, written.
	fn write(&mut self) -> io::Result<()> {
		platform::write_all_at(self.file, &self.room[..self.len], self.at)?;
		self.at += self.len as u64;
		self.len = 0;
		Ok(())
	}
}

impl Kept {
	/// What's held in the data dir `data`. What a crash left half written is
	/// let go of, and what's damaged; anything else there isn't ours to
	/// touch. Allocates: made once.
	pub fn open(data: &Path) -> Result<Self, Error> {
		let dir = data.join(DIR);
		let io = |e: io::Error| io_error(&e);
		fs::create_dir_all(&dir).map_err(io)?;
		let served = Arc::new(Served {
			index: Mutex::new(Index::new()),
			renaming: Mutex::new(()),
		});
		// (Used once, so that what it takes the first time, on some systems, is there.)
		drop((served.index(), served.renaming.lock().unwrap()));
		let mut kept = Self {
			like: Table::new(ENTRIES, ((Position::ROOT, 0), 0)),
			reader: reader(&dir, &served),
			paths: Paths::new(&dir),
			tmp: Paths::new(&dir),
			plan: touch::room(ANSWERS, (Entry::NONE, None)),
			body: touch::zeros(ANSWER_BYTES),
			lot: touch::zeros(LOT),
			dir,
			served,
		};
		for entry in fs::read_dir(&kept.dir).map_err(io)? {
			let entry = entry.map_err(io)?;
			let name = entry.file_name();
			let name = name.to_string_lossy();
			if name.ends_with(TMP) {
				let _ = platform::remove_file(&entry.path());
				continue;
			}
			let Some(id) = name.strip_suffix(END).and_then(crate::aux_console::hex) else {
				continue;
			};
			match read_block(&entry.path(), &id).map_err(io)? {
				Some((block, planned)) if !planned.is_empty() => {
					let like = &mut kept.like;
					let number = kept.served.index().set(block, &planned, like);
					known(like, number, &planned);
				}
				_ => platform::remove_file(&entry.path()).map_err(io)?,
			}
		}
		Ok(kept)
	}

	/// What any thread serves the answers by. Allocates: made once for each.
	pub fn reader(&self) -> Reader {
		reader(&self.dir, &self.served)
	}

	fn path(&self, id: &Hash) -> PathBuf {
		self.dir.join(format!("{}{END}", Hex(id)))
	}

	/// The `k`th answer held of the block `id`, by position.
	fn nth(&self, id: &Hash, k: usize) -> Option<Entry> {
		let index = self.served.index();
		index.of(index.get(id)?).get(k).copied()
	}

	/// The answer for `at` of the block `id` held as it is, read. Allocates.
	fn read(&self, id: &Hash, at: Position) -> Result<Option<Answer>, Error> {
		let found = self.served.index().over(id, at);
		match found.filter(|(entry, _)| entry.at == at) {
			Some((entry, _)) => read_answer(&self.path(id), &entry),
			None => Ok(None),
		}
	}

	/// The answer for `at` of the block `id`: held as it is, or made of a
	/// list held above it. Allocates.
	pub fn answer(&self, id: &Hash, at: Position) -> Result<Option<Answer>, Error> {
		let Some((entry, _)) = self.served.index().over(id, at) else {
			return Ok(None);
		};
		let answer = read_answer(&self.path(id), &entry)?;
		Ok(answer.map(|answer| match entry.at == at {
			true => answer,
			false => Answer::of(answer.leaves(), at),
		}))
	}

	/// The answer for `at`, whose hash is `hash`, into `out`, if it's held: of the block
	/// `id`; or else of any other, as it's the same then. It's to be checked. (Of any other,
	/// it may not be found if the last that had it was let go of.)
	pub fn take(
		&mut self,
		id: &Hash,
		at: Position,
		hash: &Hash,
		out: &mut Answer,
	) -> Result<bool, Error> {
		let body = &mut self.body;
		if let Some(len) = self.reader.answer(id, at, body)? {
			return Ok(out.take(&body[..len]));
		}
		let Some(number) = self.like.get(&(at, first_of(hash))) else {
			return Ok(false);
		};
		let (id, entry) = {
			let index = self.served.index();
			let block = &index.blocks[number as usize];
			match index.find(block, at) {
				Some(entry) if entry.hash == *hash => (block.id, *entry),
				_ => return Ok(false),
			}
		};
		let read = read_bytes(self.paths.of(&id, END), &entry, body);
		let len = read.map_err(|e| io_error(&e))?;
		Ok(len.is_some_and(|len| out.take(&body[..len])))
	}

	/// Whether the stamps of the block `id` are held to `until`, all of them
	/// that are ever to be.
	pub fn has_stamps(&self, id: &Hash, until: u32) -> bool {
		let index = self.served.index();
		(index.get(id)).is_some_and(|block| block.stamps != 0 && block.stamps >= until)
	}

	/// Holds `taken`, checked, of the block `id` at `height`, for `why`: if
	/// that's [`Why::Followed`], to the height `until`; and if they're all
	/// of its stamps there are to be, as `stamps` says, they're held to that.
	/// Those held already are held for this too.
	pub fn put(
		&mut self,
		(id, height): (&Hash, u32),
		(why, until): (Why, u32),
		taken: &Answers,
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
	/// 0.
	pub fn put_to(
		&mut self,
		(id, height): (&Hash, u32),
		why: Why,
		until: impl Fn(Position) -> Option<u32>,
		taken: &Answers,
		stamps: u32,
	) -> Result<(), Error> {
		let before = self.plan_as_held(id);
		let plan = &mut self.plan;
		let held = plan.len();
		let stamps = before.max(stamps);
		let mut changed = stamps != before;
		for (k, one) in taken.each.iter().enumerate() {
			let Some(until) = until(one.at) else {
				continue;
			};
			match plan[..held].binary_search_by_key(&one.at, |(entry, _)| entry.at) {
				Ok(k) => {
					let (entry, _) = &mut plan[k];
					let was = (entry.whys, entry.until);
					entry.whys |= why as u8;
					entry.until = entry.until.max(until);
					changed |= was != (entry.whys, entry.until);
				}
				Err(_) => {
					let entry = Entry {
						at: one.at,
						hash: one.hash,
						whys: why as u8,
						until,
						leaves: one.leaves,
						from: 0,
						len: one.len as u32,
					};
					plan.push((entry, Some(k as u32)));
				}
			}
		}
		if !changed && plan.len() == held {
			return Ok(());
		}
		// (All the new ones at once: one put in its place at a time takes long, if they're
		// many.)
		plan.sort_unstable_by_key(|(entry, _)| entry.at);
		self.write((id, height), stamps, taken)
	}

	/// The plan is what's held of the block `id`: the height its stamps are held to.
	fn plan_as_held(&mut self, id: &Hash) -> u32 {
		let index = self.served.index();
		self.plan.clear();
		self.plan.shrink_to(ANSWERS);
		let Some(block) = index.get(id) else {
			return 0;
		};
		let its = index.of(block).iter();
		self.plan.extend(its.map(|entry| (*entry, None)));
		block.stamps
	}

	/// Holds every answer of `leaves`, a tree, as those of the block `id` at
	/// `height` that our miner made. Allocates.
	pub fn put_tree(&mut self, of: (&Hash, u32), leaves: &[Leaf]) -> Result<(), Error> {
		let mut next = vec![(Position::ROOT, aux_tree::root(leaves))];
		let mut taken = Answers::default();
		while let Some((at, hash)) = next.pop() {
			let answer = Answer::of(leaves, at);
			next.extend(answer.below(at));
			taken.push(at, hash, &answer);
		}
		self.put(of, (Why::Mined, 0), &taken, false)
	}

	/// The file of the block `id` at `height`, written with what the plan has: of `taken`,
	/// and the rest from the file as it is; or gone, if that's nothing. Its stamps are held
	/// to `stamps`. If it can't be written, what was held is held still.
	fn write(
		&mut self,
		(id, height): (&Hash, u32),
		mut stamps: u32,
		taken: &Answers,
	) -> Result<(), Error> {
		let Self {
			plan,
			lot,
			paths,
			tmp,
			served,
			like,
			..
		} = self;
		let (path, tmp) = (paths.of(id, END), tmp.of(id, TMP));
		let old = match plan.iter().any(|(_, new)| new.is_none()) {
			true => Some(platform::open_read(path).map_err(|e| io_error(&e))?),
			false => None,
		};
		let mut bytes = 0;
		let planned = plan.len();
		let made = platform::create(tmp).and_then(|file| {
			bytes = write_answers((&file, lot), plan, (old.as_ref(), taken))?;
			if plan.len() < planned {
				// Its stamps aren't all here any more.
				stamps = 0;
			}
			let head = [height, stamps, plan.len() as u32, bytes];
			write_head((&file, lot), head, plan)
		});
		drop(old);
		let renaming = served.renaming.lock().unwrap();
		if let Err(e) = made.and_then(|()| match plan.is_empty() {
			true => platform::remove_file(tmp),
			false => platform::rename(tmp, path),
		}) {
			let _ = platform::remove_file(tmp);
			return Err(io_error(&e));
		}
		if plan.is_empty() {
			served.index().remove(id, like);
			drop(renaming);
			return match platform::remove_file(path) {
				Err(e) if e.kind() != io::ErrorKind::NotFound => Err(io_error(&e)),
				_ => Ok(()),
			};
		}
		let block = Block {
			id: *id,
			height,
			stamps,
			bytes,
			from: 0,
			count: 0,
			written: 0,
		};
		let number = served.index().set(block, plan, like);
		drop(renaming);
		known(like, number, plan);
		Ok(())
	}

	/// Holds the answers of the block `id` no longer for `why`: how many
	/// were. Those held for nothing else are let go of.
	pub fn drop_block(&mut self, id: &Hash, why: Why) -> Result<usize, Error> {
		let Some(height) = self.height(id) else {
			return Ok(0);
		};
		self.clear((id, height), |entry| entry.whys & why as u8)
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
		let held = |kept: &Self| kept.served.index().entries.len();
		let before = held(self);
		let mut number = 0;
		// (One at a time, as each may be let go of.)
		loop {
			let index = self.served.index();
			let Some(block) = index.blocks.get(number) else {
				break;
			};
			let (id, height) = (block.id, block.height);
			let any = (index.of(block).iter()).any(|entry| gone(height, entry) != 0);
			drop(index);
			if any {
				self.clear((&id, height), |entry| gone(height, entry))?;
			}
			number += 1;
		}
		Ok(before - held(self))
	}

	/// The answers of the block `id` at `height` are held no longer for those reasons of
	/// theirs `gone` says: how many were for any.
	fn clear(
		&mut self,
		(id, height): (&Hash, u32),
		gone: impl Fn(&Entry) -> u8,
	) -> Result<usize, Error> {
		let mut stamps = self.plan_as_held(id);
		let mut cleared = 0;
		for (entry, _) in &mut self.plan {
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
		self.plan.retain(|(entry, _)| entry.whys != 0);
		let followed = |(entry, _): &Planned| entry.whys & Why::Followed as u8 != 0;
		if !self.plan.iter().any(followed) {
			stamps = 0;
		}
		self.write((id, height), stamps, &Answers::default())?;
		Ok(cleared)
	}

	/// The height of the block `id`, if anything is held of it.
	fn height(&self, id: &Hash) -> Option<u32> {
		self.served.index().get(id).map(|block| block.height)
	}

	/// Whether anything is held of the block `id`.
	pub fn holds(&self, id: &Hash) -> bool {
		self.height(id).is_some()
	}

	/// What's held, block by block, the lowest first: for `aux list`.
	/// Allocates.
	pub fn held(&self) -> Vec<Held> {
		let index = self.served.index();
		let of = |block: &Block| {
			let its = index.of(block).iter();
			Held {
				id: block.id,
				height: block.height,
				whys: its.clone().fold(0, |whys, entry| whys | entry.whys),
				until: its.clone().map(|entry| entry.until).max().unwrap_or(0),
				answers: block.count,
				leaves: its.map(|entry| entry.leaves as usize).sum(),
				bytes: block.bytes as usize,
			}
		};
		let mut held: Vec<Held> = index.held().map(of).collect();
		held.sort_by_key(|held| (held.height, held.id));
		held
	}

	/// The leaves held of the block `id`, in order. Allocates.
	pub fn leaves(&self, id: &Hash) -> Result<Vec<Leaf>, Error> {
		let mut leaves = Vec::new();
		let all = (0..).map_while(|k| self.nth(id, k));
		for entry in all.filter(|entry| entry.leaves > 0) {
			if let Some(answer) = read_answer(&self.path(id), &entry)? {
				leaves.extend_from_slice(answer.leaves());
			}
		}
		aux_tree::sort(&mut leaves);
		leaves.dedup();
		Ok(leaves)
	}

	/// The first of the block `id`'s leaves under `at` that have a value, in order, into
	/// `out`, as many as it has room for: how many. What's held elsewhere in the block, as
	/// its stamps are, which are many, isn't read for them.
	pub fn first_leaves(
		&mut self,
		id: &Hash,
		at: Position,
		out: &mut [Leaf],
	) -> Result<usize, Error> {
		let mut count = 0;
		let path = self.paths.of(id, END);
		for k in 0.. {
			let entry = {
				let index = self.served.index();
				index
					.get(id)
					.and_then(|block| index.of(block).get(k))
					.copied()
			};
			let Some(entry) = entry else {
				break;
			};
			if entry.leaves == 0 || !at.overlaps(entry.at) {
				continue;
			}
			let body = &mut self.body;
			let read = read_bytes(path, &entry, body).map_err(|e| io_error(&e))?;
			let leaves = read.map_or(&[][..], |len| aux_tree::leaves_of(&body[..len]));
			for leaf in leaves.iter().filter_map(Leaf::from_bytes) {
				if at.contains(leaf.at) && leaf.value != [0; 32] {
					keep_first(out, &mut count, leaf);
				}
			}
		}
		Ok(count)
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

/// What a thread serves by what's in `dir`, which `served` says.
fn reader(dir: &Path, served: &Arc<Served>) -> Reader {
	Reader {
		paths: Paths::new(dir),
		served: Arc::clone(served),
		list: touch::zeros(ANSWER_BYTES),
	}
}

/// The answer `entry` is of the file at `path`, read. Allocates.
fn read_answer(path: &Path, entry: &Entry) -> Result<Option<Answer>, Error> {
	let mut bytes = vec![0; entry.len as usize];
	let read = read_bytes(path, entry, &mut bytes).map_err(|e| io_error(&e))?;
	Ok(read.and_then(|_| Answer::read(&bytes)))
}

/// The answers of `planned` are known by `like` to be held of the block at `number`.
fn known(like: &mut Like, number: u32, planned: &[Planned]) {
	for (entry, _) in planned {
		put(like, (entry.at, first_of(&entry.hash)), number);
	}
}

/// The answers of `plan` into `file`, by the room `lot`: those of `taken`, and the rest from
/// `old`. Each is where its entry says then; those that are damaged are left out. How long
/// the file is.
fn write_answers(
	(file, room): (&File, &mut [u8]),
	plan: &mut Vec<Planned>,
	(old, taken): (Option<&File>, &Answers),
) -> io::Result<u32> {
	// (If one's left out, there are some bytes between the entries and the first.)
	let begin = HEAD + plan.len() * ENTRY + CHECK;
	let mut lot = Lot {
		file,
		room,
		len: 0,
		at: begin as u64,
	};
	let mut kept = 0;
	for k in 0..plan.len() {
		let (mut entry, new) = plan[k];
		let len = entry.len as usize;
		let (check, body) = (lot.next(CHECK + len)?)
			.split_first_chunk_mut()
			.expect("room");
		match (new, old) {
			(Some(new), _) => {
				let from = taken.each[new as usize].from;
				body.copy_from_slice(&taken.bytes[from..from + len]);
				*check = check_of(body);
			}
			(None, Some(old)) => {
				if read_from(old, &entry, check, body)?.is_none() {
					continue;
				}
			}
			(None, None) => unreachable!("opened if it's in the file there is"),
		}
		entry.from = (lot.at + (lot.len + CHECK) as u64) as u32;
		lot.len += CHECK + len;
		plan[kept] = (entry, new);
		kept += 1;
	}
	plan.truncate(kept);
	lot.write()?;
	Ok(lot.at as u32)
}

/// What a block's file begins with: its `head` (see the module's docs), each of `plan`'s
/// entries, and the check of both.
fn write_head(
	(file, room): (&File, &mut [u8]),
	head: [u32; 4],
	plan: &[Planned],
) -> io::Result<()> {
	let mut lot = Lot {
		file,
		room,
		len: 0,
		at: 0,
	};
	let mut check = Hasher::new();
	let mut bytes = [0; HEAD];
	bytes[0] = VERSION;
	for (to, n) in bytes[1..].as_chunks_mut().0.iter_mut().zip(head) {
		*to = n.to_le_bytes();
	}
	lot.add(&bytes)?;
	check.update(&bytes);
	for (entry, _) in plan {
		let bytes = entry_bytes(entry);
		lot.add(&bytes)?;
		check.update(&bytes);
	}
	lot.add(&check.finalize()[..CHECK])?;
	lot.write()
}

fn entry_bytes(entry: &Entry) -> [u8; ENTRY] {
	let mut bytes = [0; ENTRY];
	bytes[0] = entry.at.depth;
	bytes[1..5].copy_from_slice(&entry.at.index.to_le_bytes());
	bytes[5..37].copy_from_slice(&entry.hash);
	bytes[37] = entry.whys;
	let numbers = [entry.until, entry.leaves, entry.from, entry.len];
	for (to, n) in bytes[38..].as_chunks_mut().0.iter_mut().zip(numbers) {
		*to = n.to_le_bytes();
	}
	bytes
}

/// `leaf` is one of the first `count` of `out`, in order, if it's among as many as there's
/// room for.
fn keep_first(out: &mut [Leaf], count: &mut usize, leaf: Leaf) {
	let order = |leaf: &Leaf| aux_tree::order(leaf.at);
	let at = out[..*count].partition_point(|other| order(other) < order(&leaf));
	let is_there = out[..*count].get(at).is_some_and(|other| *other == leaf);
	if is_there || at == out.len() {
		return;
	}
	let last = (*count).min(out.len() - 1);
	out.copy_within(at..last, at + 1);
	out[at] = leaf;
	*count = last + 1;
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::aux_tree::{LIST, root, verify};
	use crate::stamp::BRANCH;
	use crate::test_support::{FuzzRng, allocations_during, temp_dir};

	/// An answer, for the position, whose hash is this.
	type Taken = (Position, Hash, Answer);

	fn of_all(taken: &[Taken]) -> Answers {
		let mut all = Answers::default();
		for (at, hash, answer) in taken {
			all.push(*at, *hash, answer);
		}
		all
	}

	impl Kept {
		fn put_all(
			&mut self,
			of: (&Hash, u32),
			why: (Why, u32),
			taken: &[Taken],
			stamps: bool,
		) -> Result<(), Error> {
			self.put(of, why, &of_all(taken), stamps)
		}

		/// The answer for `at` whose hash is `hash`, of any block that has it.
		fn answer_like(&mut self, at: Position, hash: &Hash) -> Option<Answer> {
			let mut answer = Answer::with_room();
			// (Of a block nothing's held of: the tests' are each of one byte, over and over.)
			let none = std::array::from_fn(|k| k as u8);
			let held = self.take(&none, at, hash, &mut answer).unwrap();
			held.then_some(answer)
		}
	}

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

	/// How long the answer is that's served for `at` of the block `id`, into `out`. It
	/// takes no memory to make.
	fn served(kept: &Kept, id: &Hash, at: Position, out: &mut [u8]) -> usize {
		let mut reader = kept.reader();
		let mut len = None;
		let used = allocations_during(|| len = reader.answer(id, at, out).unwrap());
		assert_eq!(used, 0, "{at:?}");
		len.expect("held")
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
				let len = served(&kept, &id, at, &mut bytes);
				assert_eq!(Answer::read(&bytes[..len]).as_ref(), Some(&answer));
				assert_eq!(kept.answer_like(at, &hash).as_ref(), Some(&answer));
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
			let len = served(&kept, &id, deep, &mut bytes);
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

	/// Answers of `count` lone leaves, and of the value `value`.
	fn lone(count: u32, value: u8) -> Vec<Taken> {
		let one = |k: u32| {
			let leaf = leaf(12, k, value);
			let answer = Answer::of(&[leaf], leaf.at);
			(leaf.at, answer.hash_at(leaf.at, leaf.at).unwrap(), answer)
		};
		(0..count).map(one).collect()
	}

	/// Blocks' leaves come and go, and are looked for, with nothing allocated: the stamps of
	/// each, the same as the last's or not, and a few leaves beside them.
	#[test]
	fn what_comes_and_goes_allocates_nothing() {
		let dir = temp_dir("aux-kept-room");
		let mut kept = Kept::open(&dir).unwrap();
		let mut sets = Vec::new();
		for value in [1, 2] {
			let leaves = stamps(5000, &[leaf(4, 2, value), leaf(8, 100, 9)]);
			let taken = taken(&leaves, Position::ROOT);
			sets.push((of_all(&taken), taken));
		}
		let mut answer = Answer::with_room();
		let mut first = [Leaf::NONE; 4];
		let mut out = vec![0; ANSWER_BYTES];
		let mut reader = kept.reader();
		for height in 0..40u32 {
			let (all, each) = &sets[height as usize / 3 % 2];
			let id = [height as u8 + 1; 32];
			let used = allocations_during(|| {
				let hold = (Why::Followed, height + 10);
				kept.put((&id, height), hold, all, true).unwrap();
				kept.put((&id, height), (Why::Fetched, 0), all, false)
					.unwrap();
				for (at, hash, right) in each {
					assert!(kept.take(&id, *at, hash, &mut answer).unwrap() && answer == *right);
					assert!(kept.take(&[0; 32], *at, hash, &mut answer).unwrap());
					assert!(reader.answer(&id, *at, &mut out).unwrap().is_some());
				}
				let at = Position::new(4, 2).unwrap();
				assert_eq!(kept.first_leaves(&id, at, &mut first).unwrap(), 1);
				kept.drop_block(&id, Why::Fetched).unwrap();
				kept.expire(0, height).unwrap();
			});
			assert_eq!(used, 0, "{height}");
			assert_eq!(kept.held().len() as u32, height.min(10) + 1);
		}
		drop(reader);
		fs::remove_dir_all(&dir).unwrap();
	}

	/// Blocks are let go of in any order, and others take their places: what's left is as it
	/// was each time, and what's gone isn't there.
	#[test]
	fn blocks_are_let_go_of_in_any_order() {
		let dir = temp_dir("aux-kept-order");
		let mut kept = Kept::open(&dir).unwrap();
		let mut rng = FuzzRng::new(7);
		let mut held: Vec<(u8, u32)> = Vec::new();
		for step in 1..=200u8 {
			// (Each of as many answers as its number says, and its leaves its own.)
			let count = 1 + u32::from(step % 5);
			let all = lone(count, step);
			let hold = (Why::Fetched, 0);
			kept.put_all((&[step; 32], u32::from(step)), hold, &all, false)
				.unwrap();
			held.push((step, count));
			while held.len() > 6 || (rng.one_in(2) && !held.is_empty()) {
				let (gone, count) = held.swap_remove(rng.below(held.len()));
				let went = kept.drop_block(&[gone; 32], Why::Fetched).unwrap();
				assert_eq!(went, count as usize);
				assert!(!kept.holds(&[gone; 32]));
			}
			assert_eq!(kept.expire(0, 0).unwrap(), 0);
			assert_eq!(kept.held().len(), held.len());
			for &(step, count) in &held {
				for (at, hash, answer) in lone(count, step) {
					assert_eq!(
						kept.answer(&[step; 32], at).unwrap().as_ref(),
						Some(&answer)
					);
					assert_eq!(kept.answer_like(at, &hash), Some(answer));
				}
			}
		}
		fs::remove_dir_all(&dir).unwrap();
	}

	/// More blocks and more answers than there's room for from the start are held as well,
	/// and read again as the node starts; and what's let go of makes room.
	#[test]
	fn more_than_theres_room_for_is_held_all_the_same() {
		let dir = temp_dir("aux-kept-more");
		let mut kept = Kept::open(&dir).unwrap();
		let (blocks, each) = (BLOCKS as u32 + 6, 40);
		assert!(blocks * each > ENTRIES as u32);
		let of = |k: u32| [k as u8 + 1; 32];
		for k in 0..blocks {
			let all = lone(each, k as u8);
			kept.put_all((&of(k), k), (Why::Followed, k + 1), &all, false)
				.unwrap();
		}
		for restarted in [false, true] {
			if restarted {
				kept = Kept::open(&dir).unwrap();
			}
			assert_eq!(kept.held().len() as u32, blocks);
			for k in 0..blocks {
				for (at, hash, answer) in lone(each, k as u8) {
					assert_eq!(kept.answer(&of(k), at).unwrap().as_ref(), Some(&answer));
					assert_eq!(kept.answer_like(at, &hash), Some(answer));
				}
			}
		}
		// One that has more than there's room for of one block's.
		let many = lone(ANSWERS as u32 + 10, 200);
		kept.put_all((&[255; 32], 500), (Why::Followed, 600), &many, false)
			.unwrap();
		assert_eq!(kept.held().last().unwrap().answers, many.len());
		let gone = kept.expire(0, 100).unwrap() as u32;
		assert_eq!((gone, kept.held().len()), (blocks * each, 1));
		for (at, _, answer) in many {
			assert_eq!(kept.answer(&[255; 32], at).unwrap(), Some(answer));
		}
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
		// The same if they're in one list with the others.
		kept.put_tree((&[2; 32], 2), &files).unwrap();
		for id in [[1; 32], [2; 32]] {
			let mut under = |at, room: usize| {
				let mut leaves = vec![Leaf::NONE; room];
				let count = kept.first_leaves(&id, at, &mut leaves).unwrap();
				leaves.truncate(count);
				leaves
			};
			assert_eq!(under(at(3), 4), [files[0]]);
			assert_eq!(under(at(5), 4), [files[1]]);
			assert_eq!(under(at(9), 1), [files[2]]);
			assert_eq!(under(at(7), 4), []);
			assert_eq!(under(Position::ROOT, 2), files[..2]);
			assert_eq!(under(at(3), 0), []);
		}
		// Of many, the first; and none of zeros.
		let first = kept.leaves(&[1; 32]).unwrap();
		let first: Vec<Leaf> = first
			.into_iter()
			.filter(|leaf| BRANCH.contains(leaf.at))
			.collect();
		let mut leaves = [Leaf::NONE; 32];
		assert_eq!(
			kept.first_leaves(&[1; 32], BRANCH, &mut leaves).unwrap(),
			32
		);
		assert_eq!(leaves, first[..32]);
		let zeros = [leaf(4, 3, 0), leaf(5, 8, 0), leaf(5, 9, 4)];
		kept.put_tree((&[3; 32], 2), &zeros).unwrap();
		assert_eq!(kept.first_leaves(&[3; 32], at(3), &mut leaves).unwrap(), 0);
		assert_eq!(kept.first_leaves(&[3; 32], at(4), &mut leaves).unwrap(), 1);
		assert_eq!(leaves[0], zeros[2]);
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
		kept.put_all(of, (Why::Fetched, 0), &all[..1], false)
			.unwrap();
		let (_, beside) = match kept.proof(&[1; 32], other.at).unwrap() {
			Some(proof) => proof,
			// (It's a leaf at a depth asked for: an answer of its own.)
			None => {
				let own = taken(&leaves, other.at);
				kept.put_all(of, (Why::Fetched, 0), &own, false).unwrap();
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
		kept.put_all((&id, 7), hold(9), &all, false).unwrap();
		assert!(!kept.has_stamps(&id, 1));
		kept.put_all((&id, 7), hold(9), &all, true).unwrap();
		assert!(kept.has_stamps(&id, 1) && kept.has_stamps(&id, 9));
		assert!(!kept.has_stamps(&id, 10) && !kept.has_stamps(&[2; 32], 1));
		// For longer; and it's so after a restart. For less: as it was.
		kept.put_all((&id, 7), hold(10), &all, true).unwrap();
		kept.put_all((&id, 7), hold(8), &all, true).unwrap();
		kept.put_all((&id, 7), (Why::Fetched, 0), &all, false)
			.unwrap();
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
		kept.put_all((&[2; 32], 8), hold(9), &[], true).unwrap();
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
			kept.put_all((&[id; 32], 3), (why, 0), &all, false).unwrap();
		}
		assert_eq!(kept.held()[1].whys, Why::Mined as u8 | Why::Fetched as u8);
		// Held already: nothing's written.
		let path = kept.path(&[2; 32]);
		let bytes = fs::read(&path).unwrap();
		fs::remove_file(&path).unwrap();
		kept.put_all((&[2; 32], 3), (Why::Mined, 0), &all, false)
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
			kept.put_all((&[id; 32], 1), (Why::Followed, 9), &all, true)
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
		let last = (0..)
			.map_while(|k| kept.nth(&[2; 32], k))
			.last()
			.unwrap()
			.at;
		assert!(kept.answer(&[2; 32], last).unwrap().is_none());
		let mut out = vec![0; ANSWER_BYTES];
		assert!(
			kept.reader()
				.answer(&[2; 32], last, &mut out)
				.unwrap()
				.is_none()
		);
		let mine = [(Position::ROOT, all[0].1, all[0].2.clone())];
		kept.put_all((&[2; 32], 1), (Why::Mined, 0), &mine, false)
			.unwrap();
		assert!(!kept.reader().serves(&[2; 32], last) && !kept.has_stamps(&[2; 32], 1));
		assert!(kept.has_stamps(&[1; 32], 9));
		// Fetched again, it's whole.
		kept.put_all((&[2; 32], 1), (Why::Followed, 9), &all, true)
			.unwrap();
		assert_eq!(kept.leaves(&[2; 32]).unwrap(), leaves);
		// If its file can't be written, what it held is held still.
		let tmp = kept.path(&[2; 32]).with_extension("leaves.tmp");
		fs::create_dir(&tmp).unwrap();
		let refused = kept.put_all((&[2; 32], 1), (Why::Followed, 10), &all, true);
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
		let mut reader = kept.reader();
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
					kept.put_all((&id, 1), (Why::Followed, 9), &taken[..n], false)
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
		assert_eq!(kept.answer_like(at, &hash), None);
		kept.put_all((&[1; 32], 3), (Why::Fetched, 0), &one, false)
			.unwrap();
		assert_eq!(kept.answer_like(at, &hash).as_ref(), Some(&answer));
		// Not at another position, nor of another hash.
		assert_eq!(kept.answer_like(Position::ROOT, &hash), None);
		assert_eq!(kept.answer_like(at, &[0; 32]), None);
		assert_eq!(kept.answer_like(at, &[255; 32]), None);
		// As the files are opened again; held of two blocks, as long as
		// either is; and gone with the last.
		let mut kept = Kept::open(&dir).unwrap();
		kept.put_all((&[2; 32], 4), (Why::Fetched, 0), &one, false)
			.unwrap();
		kept.drop_block(&[1; 32], Why::Fetched).unwrap();
		assert_eq!(kept.answer_like(at, &hash).as_ref(), Some(&answer));
		kept.drop_block(&[2; 32], Why::Fetched).unwrap();
		assert_eq!(kept.answer_like(at, &hash), None);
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
			kept.put_all((&[id; 32], 10), (why, until), &all, false)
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
		kept.put_to(of, Why::Followed, until, &of_all(&all), 30)
			.unwrap();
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
		kept.put_all((&of(0), 0), hold, &all, true).unwrap();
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
		kept.put_all((&of(1008), 0), hold, &all, true).unwrap();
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
