//! Files named by aux leaves (see `docs/aux-leaves.md`, "Files"): held in the
//! data dir's `files/` and served (`GET_FILE`), fetched by hash
//! ([`FileGet`]), checked piece by piece as they come.
//!
//! # The tree
//!
//! A file's hash is its plain BLAKE3 hash, so its tree is BLAKE3's: 1 KiB
//! chunks, each node's left subtree the largest power of two of chunks
//! below its count. A [`Part`] is a node: its first chunk and how many.
//!
//! # Answers
//!
//! Each is a piece the block downloader takes whole ([`crate::fetch`]):
//!
//! - for a part of at most [`SECTION`] chunks (a section), its bytes;
//! - for a larger one, the chaining values of the parts below it of at most
//!   64 * 1024^k chunks, the largest such below its own count: at most
//!   [`VALUES`]. So those of a file of 64 MiB or less are all in one, and of
//!   a larger one, all but the first few answers are full.
//!
//! The first ask is for the root, whatever it is ([`Part::ROOT`]). Its answer
//! begins with the file's length (8), and shows that it's so: a small file's
//! bytes are all there, and with a larger one's values come the values beside
//! the path down to its last chunk, and that chunk. (A chunk's value depends
//! on where it is in the file.) Else a peer could say another length, and who
//! says the true one would seem to lie.
//!
//! # Held
//!
//! A file `HASH` (64 hex digits) is held with `HASH.tree`: the chaining
//! values of its whole, aligned subtrees of a section or more (2^L sections,
//! at a multiple of that), level by level, the sections' first ([`slot`]):
//! 0.1% beside the file. The nodes on the right edge that aren't whole are
//! made of their children, or of the file's bytes, at most a section. Why
//! each file is held is in `files.dat` ([`Files`]).

use crate::aux_get::{Pieces, Step};
use crate::aux_refused::Refused;
use crate::blake3::{chunk_value, parent_value};
use crate::domain::Hash;
use crate::error::{Code, Error};
use crate::fetch::{Fetch, Micros};
use crate::filing::{Gone, Page, Small, io_error};
use crate::mining::Hex;
use crate::packet::Asked;
use crate::paths::Paths;
use crate::platform;
use crate::touch;
use std::fs::{self, File};
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

/// The directory of held files, in the data dir.
pub const DIR: &str = "files";
/// Why each is held: in the data dir.
pub const INDEX: &str = "files.dat";
const VERSION: u8 = 1;
const ENTRY: usize = 32 + 8 + 1 + 4 + 4;
/// What's after the hash in the name of a held file, and of its tree.
const DATA: &str = "";
const TREE: &str = ".tree";
/// And while it's fetched.
const PART: &str = ".part";
const TREE_PART: &str = ".tree.part";

/// The files there's room for from the start: the default rules hold at most 15 of a block,
/// of some 100 blocks.
const FILES: usize = if cfg!(test) { 32 } else { 4096 };

pub const CHUNK: usize = crate::blake3::CHUNK_LEN;
/// The chunks of a section: what's fetched, and checked, at once.
pub const SECTION: u64 = 64;
/// A section's bytes, but for the last's, which may be fewer.
pub const SECTION_BYTES: usize = SECTION as usize * CHUNK;
/// The most values an answer has.
pub const VALUES: usize = 1024;
/// The most levels a tree has: a file has fewer than 2^64 chunks.
const LEVELS: usize = 64;
/// (There's a value beside the path down to the last chunk for each.)
const _: () = assert!(8 + (VALUES + LEVELS) * 32 + CHUNK <= crate::state_unit::MOST);
const _: () = assert!(8 + SECTION_BYTES <= crate::state_unit::MOST);

/// How many pieces of a file are fetched at once.
pub const FLIGHT: usize = 32;

/// Why a file is held: each a bit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Why {
	/// `file add`: until `file remove`.
	Added = 1,
	/// `file get`: until `file remove`.
	Fetched = 2,
	/// Named by a leaf fetched under a follow rule: to a height.
	Followed = 4,
	/// `aux keep` or `aux once` was given it: while a leaf of ours that's
	/// yet to be in a block for the last time names it, and for so many
	/// blocks after ([`Files::keep_ours`]).
	Ours = 8,
}
const WHYS: u8 = 15;

/// A node of a file's tree: its first chunk, and how many.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Part {
	pub start: u64,
	pub count: u64,
}

/// A file's chunks: at least one, for an empty file.
pub fn chunks(len: u64) -> u64 {
	len.div_ceil(CHUNK as u64).max(1)
}

impl Part {
	/// The root of any file: as asked, before its length is known.
	pub const ROOT: Part = Part { start: 0, count: 0 };

	/// The root of a file of `len` bytes.
	pub fn root(len: u64) -> Part {
		Part {
			start: 0,
			count: chunks(len),
		}
	}

	/// Its children: none for a chunk.
	pub fn children(self) -> Option<(Part, Part)> {
		if self.count < 2 {
			return None;
		}
		let left = 1u64 << (63 - (self.count - 1).leading_zeros());
		Some((
			Part {
				start: self.start,
				count: left,
			},
			Part {
				start: self.start + left,
				count: self.count - left,
			},
		))
	}

	/// Whether it's a node of the tree of a file of `len` bytes, or the
	/// root as asked.
	pub fn is_of(self, len: u64) -> bool {
		if self == Part::ROOT {
			return true;
		}
		let mut node = Part::root(len);
		loop {
			if node == self {
				return true;
			}
			let Some((left, right)) = node.children() else {
				return false;
			};
			node = if self.start < right.start {
				left
			} else {
				right
			};
		}
	}

	/// Whether an answer for it is its bytes.
	pub fn is_section(self) -> bool {
		self.count <= SECTION
	}

	/// The most chunks of the parts an answer for it gives the values of.
	fn grain(self) -> u64 {
		let mut grain = SECTION;
		while grain.saturating_mul(VALUES as u64) < self.count {
			grain *= VALUES as u64;
		}
		grain
	}

	/// The parts an answer for it gives the values of, left to right.
	pub fn below(self) -> Below {
		Below::of(self, false)
	}

	/// The same, right to left.
	fn below_back(self) -> Below {
		Below::of(self, true)
	}

	/// The parts beside the path from it, on a file's right edge, down to the file's last
	/// chunk, from the top.
	fn beside(self) -> impl Iterator<Item = Part> {
		let mut at = self;
		std::iter::from_fn(move || {
			let (left, right) = at.children()?;
			at = right;
			Some(left)
		})
	}

	/// That chunk.
	fn last_chunk(self) -> Part {
		Part {
			start: self.start + self.count - 1,
			count: 1,
		}
	}

	/// Its bytes, of a file of `len` bytes: from where, and how many.
	pub fn bytes(self, len: u64) -> (u64, u64) {
		let begin = self.start.saturating_mul(CHUNK as u64);
		let most = self.count.saturating_mul(CHUNK as u64);
		(begin, len.saturating_sub(begin).min(most))
	}
}

/// The parts below one ([`Part::below`]).
pub struct Below {
	grain: u64,
	back: bool,
	/// Those yet to be gone through, the next last: one for each level at the most.
	rest: [Part; LEVELS],
	len: usize,
}

impl Below {
	fn of(part: Part, back: bool) -> Self {
		let mut rest = [Part::ROOT; LEVELS];
		rest[0] = part;
		Self {
			grain: part.grain(),
			back,
			rest,
			len: 1,
		}
	}
}

impl Iterator for Below {
	type Item = Part;

	fn next(&mut self) -> Option<Part> {
		self.len = self.len.checked_sub(1)?;
		let mut part = self.rest[self.len];
		while part.count > self.grain
			&& let Some((left, right)) = part.children()
		{
			let (first, then) = match self.back {
				true => (right, left),
				false => (left, right),
			};
			self.rest[self.len] = then;
			self.len += 1;
			part = first;
		}
		Some(part)
	}
}

/// Where in a tree file of a file of `len` bytes the value of `part` is:
/// `None` if it isn't whole and aligned, of a section or more, or it's the
/// root. Counted in values.
pub fn slot(len: u64, part: Part) -> Option<u64> {
	let n = chunks(len);
	let whole = part.count.is_power_of_two() && part.start.is_multiple_of(part.count);
	if !whole || part.count < SECTION || part.start + part.count > n || part == Part::root(len) {
		return None;
	}
	let level = (part.count / SECTION).trailing_zeros();
	let before: u64 = (0..level).map(|l| (n / SECTION) >> l).sum();
	Some(before + (part.start / part.count))
}

/// A tree file's bytes, for a file of `len` bytes.
pub fn tree_bytes(len: u64) -> u64 {
	let sections = chunks(len) / SECTION;
	32 * (0..64).map(|l| sections >> l).sum::<u64>()
}

/// The value of `part`, whose bytes are `bytes`, all of them; or, if it's a
/// whole file (`root`), its hash.
pub fn value_of_bytes(part: Part, bytes: &[u8], root: bool) -> Hash {
	let Some((left, right)) = part.children() else {
		return chunk_value(bytes, part.start, root);
	};
	let (first, rest) = bytes.split_at(left.count as usize * CHUNK);
	parent_value(
		&value_of_bytes(left, first, false),
		&value_of_bytes(right, rest, false),
		root,
	)
}

/// The nodes `values`, of the parts below `part` of a file of `len` bytes,
/// make on the way up, those given too, but not the root: if they make
/// `expected`, `part`'s value or, at the root, the file's hash.
/// They're put in `nodes`, which is emptied first.
pub fn check_values(
	part: Part,
	len: u64,
	values: &[Hash],
	expected: &Hash,
	nodes: &mut Vec<(Part, Hash)>,
) -> bool {
	fn up(
		(part, grain, root): (Part, u64, bool),
		values: &mut std::slice::Iter<Hash>,
		nodes: &mut Vec<(Part, Hash)>,
	) -> Option<Hash> {
		let value = match part.children() {
			Some((left, right)) if part.count > grain => {
				let left = up((left, grain, false), values, nodes)?;
				let right = up((right, grain, false), values, nodes)?;
				parent_value(&left, &right, root)
			}
			_ => *values.next()?,
		};
		if !root {
			nodes.push((part, value));
		}
		Some(value)
	}
	nodes.clear();
	if part.is_section() {
		return false;
	}
	let mut values = values.iter();
	let root = part == Part::root(len);
	let made = up((part, part.grain(), root), &mut values, nodes);
	values.next().is_none() && made == Some(*expected)
}

/// What the answer for the root says: the file's length, shown to be so by
/// `expected`, its hash; and all its bytes, if it's a section, or else the
/// values below, which make `nodes`.
enum Root<'a> {
	Bytes(&'a [u8]),
	Values(&'a [Hash]),
}

fn read_root<'a>(
	answer: &'a [u8],
	expected: &Hash,
	nodes: &mut Vec<(Part, Hash)>,
) -> Option<(u64, Root<'a>)> {
	let (len, rest) = answer.split_first_chunk::<8>()?;
	let len = u64::from_le_bytes(*len);
	let root = Part::root(len);
	if root.is_section() {
		let holds = rest.len() as u64 == len && value_of_bytes(root, rest, true) == *expected;
		return holds.then_some((len, Root::Bytes(rest)));
	}
	let below = root.below().count();
	let last = root.below_back().next().expect("one");
	let chunk = last.last_chunk();
	let (hashes, bytes) = rest.split_at_checked(32 * (below + last.beside().count()))?;
	if bytes.len() as u64 != chunk.bytes(len).1 {
		return None;
	}
	let (hashes, _) = hashes.as_chunks::<32>();
	let (values, beside) = hashes.split_at(below);
	if !check_values(root, len, values, expected, nodes) {
		return None;
	}
	let up = beside
		.iter()
		.rev()
		.fold(chunk_value(bytes, chunk.start, false), |value, left| {
			parent_value(left, &value, false)
		});
	(up == values[below - 1]).then_some((len, Root::Values(values)))
}

fn name(hash: &Hash) -> String {
	Hex(hash).to_string()
}

/// Makes the tree file at `tree` of the file at `data`, of `len` bytes: the
/// file's hash.
fn make_tree(data: &Path, tree: &Path, len: u64) -> io::Result<Hash> {
	fn value(
		(data, tree, len): (&mut File, &File, u64),
		part: Part,
		buffer: &mut [u8],
	) -> io::Result<Hash> {
		let root = part == Part::root(len);
		let value = match part.children() {
			Some((left, right)) if !part.is_section() => {
				let left = value((data, tree, len), left, buffer)?;
				let right = value((data, tree, len), right, buffer)?;
				parent_value(&left, &right, root)
			}
			_ => {
				let bytes = &mut buffer[..part.bytes(len).1 as usize];
				data.read_exact(bytes)?;
				value_of_bytes(part, bytes, root)
			}
		};
		if let Some(at) = slot(len, part) {
			platform::write_all_at(tree, &value, at * 32)?;
		}
		Ok(value)
	}
	let made = platform::create(tree)?;
	made.set_len(tree_bytes(len))?;
	let mut buffer = vec![0; SECTION_BYTES];
	let of = (&mut platform::open_read(data)?, &made, len);
	let hash = value(of, Part::root(len), &mut buffer)?;
	platform::sync(&made)?;
	Ok(hash)
}

/// Copies the file at `from` into `dir` as a held file, with its tree:
/// its hash and length. On the prompt's thread, so the network thread never
/// waits on it. Allocates.
pub fn import(dir: &Path, from: &Path) -> Result<(Hash, u64), Error> {
	let mut source = platform::open_read(from).map_err(|e| io_error(&e))?;
	let len = source.metadata().map_err(|e| io_error(&e))?.len();
	let stem = format!(
		"import-{}-{}",
		std::process::id(),
		name(&crate::blake3::hash(from.as_os_str().as_encoded_bytes()))
	);
	let (data_path, tree_path) = (dir.join(&stem), dir.join(format!("{stem}.tree")));
	let made = (|| {
		let mut data = platform::create(&data_path)?;
		let copied = io::copy(&mut source, &mut data)?;
		if copied != len {
			return Err(io::Error::other("the file changed as it was read"));
		}
		platform::sync(&data)?;
		drop(data);
		let root = make_tree(&data_path, &tree_path, len)?;
		let named = name(&root);
		platform::rename(&data_path, &dir.join(&named))?;
		platform::rename(&tree_path, &dir.join(format!("{named}.tree")))?;
		Ok(root)
	})();
	match made {
		Ok(hash) => Ok((hash, len)),
		Err(e) => {
			let _ = platform::remove_file(&data_path);
			let _ = platform::remove_file(&tree_path);
			Err(io_error(&e))
		}
	}
}

/// How many files the default rules let go of at once, at the most: those of a block.
const FILES_AT_ONCE: usize = 32;

/// A file held, and why.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Held {
	pub hash: Hash,
	pub len: u64,
	/// A bit for each [`Why`].
	pub whys: u8,
	/// Followed: the height it's held to.
	pub until: u32,
	/// Ours: the height it's held to, once no leaf of ours names it; 0
	/// while one does.
	pub ours_until: u32,
}

impl Held {
	const NONE: Self = Self {
		hash: [0; 32],
		len: 0,
		whys: 0,
		until: 0,
		ours_until: 0,
	};

	pub fn is(&self, why: Why) -> bool {
		self.whys & why as u8 != 0
	}
}

/// The files held. Nothing allocates as they come and go, as long as there's room for them
/// ([`FILES`]); but what the operator asks for does.
pub struct Files {
	dir: Arc<Path>,
	names: Names,
	/// Those that aren't to be held.
	pub refused: Refused,
	page: Page,
	held: Vec<Held>,
	/// Those there are to serve.
	served: Served,
	/// Those that are to be removed, each by a name of its own; and how many there have
	/// been.
	gone: Vec<Gone>,
	went: u64,
}

/// Room for two paths in the files' directory: a file's, and the one it's given.
pub struct Names {
	from: Paths,
	to: Paths,
}

impl Names {
	fn new(dir: &Path) -> Self {
		Self {
			from: Paths::new(dir),
			to: Paths::new(dir),
		}
	}
}

/// Each file held, in order, and how long it is: for who serves them.
type Served = Arc<Mutex<Vec<(Hash, u64)>>>;

/// What a thread reads the files held by, to serve them, while they come and go.
/// Allocates nothing as it does.
pub struct Reader {
	paths: Paths,
	served: Served,
	/// Room for a section.
	section: Vec<u8>,
}

impl Reader {
	/// How long the file `hash` is, if it's held.
	fn len_of(&self, hash: &Hash) -> Option<u64> {
		let served = self.served.lock().unwrap();
		let k = served.binary_search_by(|(held, _)| held.cmp(hash));
		Some(served[k.ok()?].1)
	}

	/// Whether there's an answer for `part` of the file `hash`.
	pub fn serves(&self, hash: &Hash, part: Part) -> bool {
		self.len_of(hash).is_some_and(|len| part.is_of(len))
	}

	/// The answer for `part` of the file `hash`, into `out` (room for a
	/// piece): how many bytes; `None` if it isn't held, or `part` isn't one
	/// of its.
	pub fn answer(
		&mut self,
		hash: &Hash,
		part: Part,
		out: &mut [u8],
	) -> Result<Option<usize>, Error> {
		let Some(len) = self.len_of(hash).filter(|len| part.is_of(*len)) else {
			return Ok(None);
		};
		let (paths, section) = (&mut self.paths, &mut self.section);
		let made = platform::open_read(paths.of(hash, DATA))
			.and_then(|data| Ok((data, platform::open_read(paths.of(hash, TREE))?)))
			.and_then(|(data, tree)| write_answer((&data, &tree, len), part, section, out));
		match made {
			// It was let go of meanwhile.
			Err(_) if self.len_of(hash).is_none() => Ok(None),
			made => made.map(Some).map_err(|e| io_error(&e)),
		}
	}
}

/// Where the file `hash` is in `dir`, and its tree.
fn paths(dir: &Path, hash: &Hash) -> (PathBuf, PathBuf) {
	let named = name(hash);
	(dir.join(&named), dir.join(format!("{named}{TREE}")))
}

impl Files {
	/// The files held in `data_dir`'s `files/`, made if there's none. What
	/// a crash left half done (fetches, imports, removals) is let go of, and files
	/// nothing holds. Allocates: made once.
	pub fn open(data_dir: &Path) -> Result<Self, Error> {
		let dir = data_dir.join(DIR);
		fs::create_dir_all(&dir).map_err(|e| io_error(&e))?;
		let mut files = Self {
			page: Page::with_room(&data_dir.join(INDEX), 1 + 4 + FILES * ENTRY),
			refused: Refused::open(data_dir)?,
			names: Names::new(&dir),
			dir: dir.into(),
			held: touch::room(FILES, Held::NONE),
			served: Arc::new(Mutex::new(touch::room(FILES, ([0; 32], 0)))),
			gone: Vec::with_capacity(2 * FILES_AT_ONCE),
			went: 0,
		};
		let index = data_dir.join(INDEX);
		if platform::exists(&index) {
			let bytes = fs::read(&index).map_err(|e| io_error(&e))?;
			let held = decode(&bytes).ok_or(Error::new(Code::FilesIndexCorrupt))?;
			files.held.extend(held);
		}
		let whole = |held: &Held| {
			// (The node stopped as it was being let go of.)
			if files.refused.has(&held.hash) {
				return false;
			}
			let (data, tree) = files.paths(&held.hash);
			let len = |path: &Path| fs::metadata(path).map(|m| m.len()).ok();
			if len(&data) != Some(held.len) {
				return false;
			}
			// Its tree is made again if it isn't as it should be.
			len(&tree) == Some(tree_bytes(held.len))
				|| make_tree(&data, &tree, held.len).is_ok_and(|hash| hash == held.hash)
		};
		let before = files.held.len();
		let kept: Vec<Held> = files.held.iter().copied().filter(whole).collect();
		files.held.clear();
		files.held.extend(kept);
		for entry in fs::read_dir(&files.dir).map_err(|e| io_error(&e))? {
			let entry = entry.map_err(|e| io_error(&e))?;
			let file_name = entry.file_name();
			let text = file_name.to_string_lossy();
			let stem = text.strip_suffix(".tree").unwrap_or(&text);
			let held = crate::aux_console::hex(stem).is_some_and(|hash| files.find(&hash).is_ok());
			if !held {
				let _ = platform::remove_file(&entry.path());
			}
		}
		if files.held.len() != before {
			files.save()?;
		}
		files.tell();
		Ok(files)
	}

	/// What any thread serves the files by.
	pub fn reader(&self) -> Reader {
		Reader {
			paths: Paths::new(&self.dir),
			served: Arc::clone(&self.served),
			section: touch::zeros(SECTION_BYTES),
		}
	}

	/// Tells who serves the files of those held now: for anything.
	fn tell(&self) {
		let mut served = self.served.lock().unwrap();
		served.clear();
		let held = self.held.iter().filter(|held| held.whys != 0);
		served.extend(held.map(|held| (held.hash, held.len)));
	}

	pub fn dir(&self) -> &Path {
		&self.dir
	}

	fn paths(&self, hash: &Hash) -> (PathBuf, PathBuf) {
		paths(&self.dir, hash)
	}

	fn find(&self, hash: &Hash) -> Result<usize, usize> {
		self.held.binary_search_by(|held| held.hash.cmp(hash))
	}

	/// The file `hash`, if it's held.
	pub fn get(&self, hash: &Hash) -> Option<&Held> {
		self.find(hash).ok().map(|k| &self.held[k])
	}

	pub fn held(&self) -> &[Held] {
		&self.held
	}

	/// Holds the file `hash`, if it's held, for `why` too (to `until`, if
	/// followed): whether it is.
	pub fn hold(&mut self, hash: &Hash, why: Why, until: u32) -> bool {
		let Ok(k) = self.find(hash) else {
			return false;
		};
		let was = self.held[k];
		let until = match why {
			Why::Followed => was.until.max(until),
			_ => was.until,
		};
		let whys = was.whys | why as u8;
		let held = Held { whys, until, ..was };
		if held != was {
			self.held[k] = held;
			self.page.change();
		}
		true
	}

	/// The file `hash`, now whole in `files/` with its tree, held for
	/// `why`; or removed, if it's refused.
	pub fn adopt(&mut self, hash: &Hash, why: Why, until: u32) -> Result<(), Error> {
		if self.refused.has(hash) {
			self.remove(hash);
			return Err(Error::new(Code::FileRefused));
		}
		if self.hold(hash, why, until) {
			return Ok(());
		}
		let mut len_of = |end| {
			let there = platform::open_read(self.names.from.of(hash, end))?;
			there.metadata().map(|there| there.len())
		};
		let len = len_of(DATA).map_err(|e| io_error(&e))?;
		let tree_len = len_of(TREE).map_err(|e| io_error(&e))?;
		if tree_len != tree_bytes(len) {
			return Err(Error::new(Code::FilesIndexCorrupt));
		}
		let k = self.find(hash).unwrap_err();
		let until = if why == Why::Followed { until } else { 0 };
		self.held.insert(
			k,
			Held {
				hash: *hash,
				len,
				whys: why as u8,
				until,
				ours_until: 0,
			},
		);
		self.page.change();
		self.tell();
		Ok(())
	}

	/// The file `hash` isn't to be held any more, whatever it was held for: how long it was,
	/// if it was held. Allocates.
	pub fn refuse(&mut self, hash: &Hash) -> Option<u64> {
		self.refused.add(hash);
		let held = self.held.remove(self.find(hash).ok()?);
		self.page.change();
		self.tell();
		self.remove(hash);
		Some(held.len)
	}

	/// Holds the file `hash` no longer for `why`: whether it was. If
	/// nothing else holds it, it's let go of.
	pub fn release(&mut self, hash: &Hash, why: Why) -> bool {
		self.clear_where(why, |held| held.hash == *hash) > 0
	}

	/// Holds no longer the files followed to below `tip`: how many are let
	/// go of.
	pub fn expire(&mut self, tip: u32) -> usize {
		let before = self.held.len();
		self.clear_where(Why::Followed, |held| held.until < tip);
		before - self.held.len()
	}

	/// At the tip `tip`: those of our leaves' files that none of them names
	/// (`named`) are held for `more` blocks from when that's first seen,
	/// then no longer. Allocates only if something changes.
	pub fn keep_ours(&mut self, tip: u32, more: u32, named: impl Fn(&Hash) -> bool) {
		let mut changed = false;
		for held in self.held.iter_mut().filter(|held| held.is(Why::Ours)) {
			let until = match (named(&held.hash), held.ours_until) {
				(true, _) => 0,
				(false, 0) => tip.saturating_add(more),
				(false, until) => until,
			};
			changed |= until != held.ours_until;
			held.ours_until = until;
		}
		let over = |held: &Held| held.ours_until != 0 && held.ours_until < tip;
		self.page.change_if(changed);
		self.clear_where(Why::Ours, over);
	}

	fn clear_where(&mut self, why: Why, gone: impl Fn(&Held) -> bool) -> usize {
		let is = |held: &Held| held.is(why) && gone(held);
		if !self.held.iter().any(is) {
			return 0;
		}
		let mut cleared = 0;
		for held in self.held.iter_mut().filter(|held| is(held)) {
			cleared += 1;
			held.whys &= !(why as u8);
			match why {
				Why::Followed => held.until = 0,
				Why::Ours => held.ours_until = 0,
				Why::Added | Why::Fetched => {}
			}
		}
		self.page.change();
		// (They're served no more, and then they go.)
		self.tell();
		for k in 0..self.held.len() {
			let Held { hash, whys, .. } = self.held[k];
			if whys == 0 {
				self.remove(&hash);
			}
		}
		self.held.retain(|held| held.whys != 0);
		cleared
	}

	/// The file `hash`, that isn't held, is to be removed, and its tree.
	fn remove(&mut self, hash: &Hash) {
		self.go(hash, DATA);
		self.go(hash, TREE);
	}

	/// What came of the file `hash`, that isn't fetched any more, is to be removed.
	pub fn remove_part(&mut self, hash: &Hash) {
		self.go(hash, PART);
		self.go(hash, TREE_PART);
	}

	/// The file named so, in `files/`, is to be removed ([`Files::gone`]). At once it
	/// has another name, so its own is free for one that comes. (One that can't be named
	/// so goes as the node starts again.)
	fn go(&mut self, hash: &Hash, end: &str) {
		self.went += 1;
		let Names { from, to } = &mut self.names;
		let gone = to.named(format_args!("{}", Gone::name(self.went)));
		if platform::rename(from.of(hash, end), gone).is_ok() {
			self.gone.push(Gone::In(Arc::clone(&self.dir), self.went));
		}
	}

	/// What's to be removed that wasn't given out yet, onto `out`.
	pub fn gone(&mut self, out: &mut Vec<Gone>) {
		out.append(&mut self.gone);
	}
}

impl Small for Files {
	fn page(&self) -> &Page {
		&self.page
	}

	fn page_mut(&mut self) -> &mut Page {
		&mut self.page
	}

	fn write_out(&mut self, out: &mut Vec<u8>) {
		encode(&self.held, out);
	}
}

/// The answer for `part` of a file of `len` bytes, with its tree file, into
/// `out`: how many bytes. `section` is room for one.
fn write_answer(
	(data, tree, len): (&File, &File, u64),
	part: Part,
	section: &mut [u8],
	out: &mut [u8],
) -> io::Result<usize> {
	let (first, part) = match part == Part::ROOT {
		true => (true, Part::root(len)),
		false => (false, part),
	};
	let mut at = 0;
	if first {
		out[..8].copy_from_slice(&len.to_le_bytes());
		at = 8;
	}
	let bytes_of = |part: Part, at: usize, out: &mut [u8]| {
		let (from, count) = part.bytes(len);
		let to = at + count as usize;
		platform::read_exact_at(data, &mut out[at..to], from).map(|()| to)
	};
	if part.is_section() {
		return bytes_of(part, at, out);
	}
	let last = part.below_back().next().filter(|_| first);
	let beside = last.into_iter().flat_map(Part::beside);
	for part in part.below().chain(beside) {
		out[at..at + 32].copy_from_slice(&value_of((data, tree, len), part, section)?);
		at += 32;
	}
	match last {
		Some(last) => bytes_of(last.last_chunk(), at, out),
		None => Ok(at),
	}
}

/// The value of `part`, not the root, of a file of `len` bytes: from its tree
/// file; or, if it's on the right edge, made of its children, or its bytes, which
/// `section` is room for.
fn value_of(
	(data, tree, len): (&File, &File, u64),
	part: Part,
	section: &mut [u8],
) -> io::Result<Hash> {
	if let Some(at) = slot(len, part) {
		let mut value = [0; 32];
		platform::read_exact_at(tree, &mut value, at * 32)?;
		return Ok(value);
	}
	match part.children() {
		Some((left, right)) if !part.is_section() => Ok(parent_value(
			&value_of((data, tree, len), left, section)?,
			&value_of((data, tree, len), right, section)?,
			false,
		)),
		_ => {
			let (from, count) = part.bytes(len);
			let bytes = &mut section[..count as usize];
			platform::read_exact_at(data, bytes, from)?;
			Ok(value_of_bytes(part, bytes, false))
		}
	}
}

fn encode(held: &[Held], out: &mut Vec<u8>) {
	out.push(VERSION);
	out.extend((held.len() as u32).to_le_bytes());
	for held in held {
		out.extend(held.hash);
		out.extend(held.len.to_le_bytes());
		out.push(held.whys);
		out.extend(held.until.to_le_bytes());
		out.extend(held.ours_until.to_le_bytes());
	}
}

fn decode(bytes: &[u8]) -> Option<Vec<Held>> {
	let (&version, rest) = bytes.split_first()?;
	let (count, rest) = rest.split_first_chunk::<4>()?;
	let count = u32::from_le_bytes(*count) as usize;
	if version != VERSION || rest.len() != count.checked_mul(ENTRY)? {
		return None;
	}
	let mut held: Vec<Held> = Vec::with_capacity(count);
	for entry in rest.as_chunks::<ENTRY>().0 {
		let one = Held {
			hash: entry[..32].try_into().ok()?,
			len: u64::from_le_bytes(entry[32..40].try_into().ok()?),
			whys: entry[40],
			until: u32::from_le_bytes(entry[41..45].try_into().ok()?),
			ours_until: u32::from_le_bytes(entry[45..49].try_into().ok()?),
		};
		if one.whys == 0
			|| one.whys & !WHYS != 0
			|| held.last().is_some_and(|last| last.hash >= one.hash)
		{
			return None;
		}
		held.push(one);
	}
	Some(held)
}

/// What a fetch does next.
#[derive(Debug, PartialEq, Eq)]
pub enum Next {
	/// Nothing until then, or a piece comes.
	Wait(Micros),
	/// It's all here: to be named as held ([`FileGet::whole`]), and then taken
	/// ([`Files::adopt`]).
	Done,
	/// No peer has it.
	GivenUp,
	/// It's more bytes than it may be: so many.
	TooBig(u64),
}

/// A fetch of the file `hash`, into `HASH.part` and `HASH.tree.part` in
/// the files' directory, renamed as it's whole.
pub struct FileGet {
	pub hash: Hash,
	/// The most bytes it may be.
	pub max: u64,
	pub len: Option<u64>,
	room: Room,
	too_big: Option<u64>,
	files: Option<(File, File)>,
	/// It's all here, and being named.
	naming: bool,
	/// The bytes taken.
	pub got: u64,
}

/// A file that was fetched, and its tree, to be on the disk for good and then named as
/// held.
pub struct Whole {
	pub hash: Hash,
	files: (File, File),
	names: Names,
}

impl Whole {
	/// Does it; and what it was named by. If that fails, nothing's left of them. Waits for
	/// the disk: a long file's bytes may take a while to get there.
	pub fn name_it(self) -> (Names, Result<(), Error>) {
		let Self {
			hash,
			files: (data, tree),
			mut names,
		} = self;
		let done = (|| {
			platform::sync(&data)?;
			platform::sync(&tree)?;
			drop((data, tree));
			let Names { from, to } = &mut names;
			for (part, whole) in [(PART, DATA), (TREE_PART, TREE)] {
				platform::rename(from.of(&hash, part), to.of(&hash, whole))?;
			}
			platform::sync_name(to.of(&hash, DATA))
		})();
		let done = done.map_err(|e| {
			names.remove_part(&hash);
			io_error(&e)
		});
		(names, done)
	}
}

impl Names {
	/// Nothing's left of what came of the file `hash`.
	fn remove_part(&mut self, hash: &Hash) {
		for end in [PART, TREE_PART] {
			let _ = platform::remove_file(self.from.of(hash, end));
		}
	}
}

/// What a fetch has its pieces in and names its files by, one after another.
pub struct Room {
	pieces: Pieces,
	/// The nodes the last answer's values make.
	nodes: Vec<(Part, Hash)>,
	/// None while it's with the files thread ([`Whole`]).
	names: Option<Names>,
}

impl Room {
	/// For a file of up to 16 MiB, fetched into `dir`. Allocates: made once.
	pub fn new(dir: &Path) -> Self {
		Self {
			pieces: Pieces::with_room(FLIGHT),
			nodes: touch::room(2 * VALUES, (Part::ROOT, [0; 32])),
			names: Some(Names::new(dir)),
		}
	}

	/// It has its names again.
	pub fn named(&mut self, names: Names) {
		self.names = Some(names);
	}
}

impl FileGet {
	/// A fetch of the file `hash`, of at most `max` bytes, into `dir`, every
	/// peer asked `rounds` times before it's given up. Allocates.
	pub fn new(dir: &Path, hash: &Hash, max: u64, rounds: u32) -> Self {
		Self::within(Room::new(dir), hash, max, rounds)
	}

	/// The same in `room`, and its directory. Allocates nothing, unless the file's larger
	/// than there's room for.
	pub fn within(mut room: Room, hash: &Hash, max: u64, rounds: u32) -> Self {
		room.pieces.begin(hash, FLIGHT, rounds);
		room.pieces.want(Asked::File(Part::ROOT), 0, *hash);
		Self {
			hash: *hash,
			max,
			len: None,
			room,
			too_big: None,
			files: None,
			naming: false,
			got: 0,
		}
	}

	/// Given up as soon as none of `most` peers has it ([`Pieces::brief`]), if nothing
	/// of it came: it's for whoever began it to begin it again. Once some has, it's
	/// waited for as any is.
	pub fn brief(mut self, most: usize) -> Self {
		self.room.pieces.brief(Some(most));
		self
	}

	/// `peer` says it has it: it's asked, at once.
	pub fn hint(&mut self, peer: usize, fetch: &mut Fetch) {
		self.room.pieces.hint(peer, fetch);
	}

	/// The parts being fetched.
	#[cfg(test)]
	fn out(&self) -> Vec<Part> {
		let part = |asked: &Asked| match asked {
			Asked::File(part) => *part,
			_ => panic!("{asked:?}"),
		};
		self.room.pieces.out().iter().map(part).collect()
	}

	/// Whether it's all here, and being named: until that's done, or can't be.
	pub fn is_naming(&self) -> bool {
		self.naming
	}

	/// It's done: its files, to be named as held. It stays, so that no other's begun
	/// in its place, till that's done.
	pub fn whole(&mut self) -> Whole {
		self.naming = true;
		Whole {
			hash: self.hash,
			files: self.files.take().expect("begun"),
			names: self.room.names.take().expect("not being named"),
		}
	}

	/// It's over: what it was in, for the next; and whether something came of it that's
	/// there, to be removed ([`Files::remove_part`]).
	pub fn over(mut self) -> (Room, bool) {
		let some = self.files.take().is_some();
		let none = Room {
			pieces: Pieces::default(),
			nodes: Vec::new(),
			names: None,
		};
		(std::mem::replace(&mut self.room, none), some)
	}

	/// What to do at `now`.
	pub fn next(&mut self, now: Micros, fetch: &mut Fetch) -> Next {
		if self.naming {
			return Next::Wait(Micros::MAX);
		}
		if let Some(len) = self.too_big.take() {
			return Next::TooBig(len);
		}
		match self.room.pieces.step(now, fetch) {
			Step::Wait(at) => Next::Wait(at),
			Step::Done if self.len.is_some() => Next::Done,
			Step::Done | Step::GivenUp => Next::GivenUp,
		}
	}

	/// `answer` came for `part`: whether it holds, and then it's written;
	/// `None` if it isn't being fetched.
	pub fn came(&mut self, part: Part, answer: &[u8]) -> Result<Option<bool>, Error> {
		let asked = Asked::File(part);
		let Room { pieces, nodes, .. } = &mut self.room;
		let Some(expected) = pieces.expects(asked) else {
			return Ok(None);
		};
		let Some(len) = self.len else {
			let Some((len, root)) = read_root(answer, &expected, nodes) else {
				return Ok(Some(false));
			};
			pieces.took(asked);
			pieces.brief(None);
			if len > self.max {
				self.too_big = Some(len);
				return Ok(Some(true));
			}
			self.len = Some(len);
			self.begin(len)?;
			match root {
				Root::Bytes(bytes) => self.write(Part::root(len), bytes)?,
				Root::Values(values) => self.take(Part::root(len), values)?,
			}
			return Ok(Some(true));
		};
		if part.is_section() {
			let holds = answer.len() as u64 == part.bytes(len).1
				&& value_of_bytes(part, answer, false) == expected;
			if holds {
				pieces.took(asked);
				self.write(part, answer)?;
			}
			return Ok(Some(holds));
		}
		let (values, rest) = answer.as_chunks::<32>();
		let holds = rest.is_empty() && check_values(part, len, values, &expected, nodes);
		if holds {
			pieces.took(asked);
			self.take(part, values)?;
		}
		Ok(Some(holds))
	}

	/// The bytes of the section `part`, written.
	fn write(&mut self, part: Part, bytes: &[u8]) -> Result<(), Error> {
		let (data, _) = self.files.as_ref().expect("begun");
		platform::write_all_at(data, bytes, part.start * CHUNK as u64).map_err(|e| io_error(&e))?;
		self.got += bytes.len() as u64;
		Ok(())
	}

	/// The values below `part`, checked: those parts are wanted, and the
	/// nodes they made written.
	fn take(&mut self, part: Part, values: &[Hash]) -> Result<(), Error> {
		let len = self.len.expect("known");
		let Room { pieces, nodes, .. } = &mut self.room;
		for (part, value) in part.below_back().zip(values.iter().rev()) {
			let bytes = match part.is_section() {
				true => part.bytes(len).1 as usize,
				false => 0,
			};
			pieces.want(Asked::File(part), bytes, *value);
		}
		let (_, tree) = self.files.as_ref().expect("begun");
		for (part, value) in nodes.iter() {
			if let Some(at) = slot(len, *part) {
				platform::write_all_at(tree, value, at * 32).map_err(|e| io_error(&e))?;
			}
		}
		Ok(())
	}

	fn begin(&mut self, len: u64) -> Result<(), Error> {
		let names = self.room.names.as_mut().expect("not being named");
		let made = (|| {
			let data = platform::create(names.from.of(&self.hash, PART))?;
			data.set_len(len)?;
			let tree = platform::create(names.from.of(&self.hash, TREE_PART))?;
			tree.set_len(tree_bytes(len))?;
			Ok((data, tree))
		})();
		self.files = Some(made.map_err(|e: io::Error| io_error(&e))?);
		Ok(())
	}
}

impl Drop for FileGet {
	/// One not finished leaves nothing behind.
	fn drop(&mut self) {
		if let Some(files) = self.files.take() {
			drop(files);
			if let Some(names) = &mut self.room.names {
				names.remove_part(&self.hash);
			}
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::allocations_during;

	fn encoded(held: &[Held]) -> Vec<u8> {
		let mut out = Vec::new();
		encode(held, &mut out);
		out
	}

	fn dir(name: &str) -> PathBuf {
		let dir = std::env::temp_dir().join(format!("tabminer-{name}-{}", std::process::id()));
		let _ = fs::remove_dir_all(&dir);
		fs::create_dir_all(&dir).unwrap();
		dir
	}

	fn bytes(len: usize) -> Vec<u8> {
		(0..len).map(|k| (k % 251) as u8).collect()
	}

	fn fetch(peers: usize) -> Fetch {
		let sizes = crate::fetch::Sizes {
			rooms: 1,
			peers: 4,
			crew: 1,
			wants: 2 * FLIGHT,
		};
		let mut fetch = Fetch::new(sizes, [5; 32]);
		for peer in 0..peers {
			fetch.connect(peer, [1; 16], true, 1);
		}
		fetch
	}

	/// What a node that holds the file `hash` answers for `part`.
	fn answer(files: &mut Files, hash: &Hash, part: Part) -> Vec<u8> {
		let mut out = vec![0; crate::state_unit::MOST];
		assert!(files.reader().serves(hash, part));
		let len = files
			.reader()
			.answer(hash, part, &mut out)
			.unwrap()
			.unwrap();
		out.truncate(len);
		out
	}

	#[test]
	fn serving_a_file_allocates_nothing() {
		for len in [0, 1_000, 65 * 1024, 200 * 1024 + 1, 3_000_005] {
			let dir = dir("aux-file-serving");
			let (files, hash) = holding(&dir, &bytes(len));
			let mut reader = files.reader();
			let mut out = vec![0; crate::state_unit::MOST];
			let root = Part::root(len as u64);
			let below = root.below().filter(|_| !root.is_section());
			for part in [Part::ROOT, root].into_iter().chain(below) {
				let mut size = None;
				let used = allocations_during(|| {
					assert!(reader.serves(&hash, part));
					size = reader.answer(&hash, part, &mut out).unwrap();
				});
				assert!(size.is_some() && used == 0, "{len} {part:?}: {used}");
			}
			fs::remove_dir_all(&dir).unwrap();
		}
	}

	#[test]
	fn another_thread_reads_a_file_until_it_s_let_go_of() {
		use std::sync::atomic::{AtomicUsize, Ordering};
		// (It goes just as it's opened in some of them.)
		const ROUNDS: usize = 200;
		let dir = dir("aux-file-read");
		let bytes = bytes(3_000);
		let (mut files, hash) = holding(&dir, &bytes);
		let whole = Part::root(bytes.len() as u64);
		let expected = answer(&mut files, &hash, whole);
		let mut reader = files.reader();
		// Goes as it's read, and is there again.
		let [going, gone, seen, back, reads] = [(); 5].map(|()| AtomicUsize::new(0));
		std::thread::scope(|scope| {
			let reading = scope.spawn(|| {
				let mut out = vec![0; crate::state_unit::MOST];
				for round in 1..=ROUNDS {
					while back.load(Ordering::Acquire) + 1 < round {
						std::thread::yield_now();
					}
					loop {
						// (Known before it's read.)
						let gone = gone.load(Ordering::Acquire) >= round;
						match reader.answer(&hash, whole, &mut out).unwrap() {
							Some(len) => {
								assert!(!gone && out[..len] == expected[..]);
								reads.fetch_add(1, Ordering::Relaxed);
							}
							None if gone => break,
							None => assert!(going.load(Ordering::Acquire) >= round, "it's there"),
						}
					}
					seen.store(round, Ordering::Relaxed);
				}
			});
			for round in 1..=ROUNDS {
				let before = reads.load(Ordering::Relaxed);
				crate::test_support::wait_until("the file to be read", || {
					reads.load(Ordering::Relaxed) > before || reading.is_finished()
				});
				going.store(round, Ordering::Release);
				assert!(files.release(&hash, Why::Added));
				gone.store(round, Ordering::Release);
				crate::test_support::wait_until("it to be seen gone", || {
					seen.load(Ordering::Relaxed) == round || reading.is_finished()
				});
				if round < ROUNDS {
					let source = dir.join("source");
					import(files.dir(), &source).unwrap();
					files.adopt(&hash, Why::Added, 0).unwrap();
					back.store(round, Ordering::Release);
				}
			}
			reading.join().unwrap();
		});
		drop((files, reader));
		fs::remove_dir_all(&dir).unwrap();
	}

	/// A node's files at `dir`, holding one of `bytes`: and its hash.
	fn holding(dir: &Path, bytes: &[u8]) -> (Files, Hash) {
		fs::create_dir_all(dir).unwrap();
		let source = dir.join("source");
		fs::write(&source, bytes).unwrap();
		let mut files = Files::open(dir).unwrap();
		let (hash, len) = import(files.dir(), &source).unwrap();
		assert_eq!(
			(hash, len),
			(crate::blake3::hash(bytes), bytes.len() as u64)
		);
		files.adopt(&hash, Why::Added, 0).unwrap();
		files.save().unwrap();
		(files, hash)
	}

	#[test]
	fn a_files_tree_is_blake3s() {
		// 5 chunks: 4 on the left, 1 on the right.
		let root = Part::root(4 * 1024 + 1);
		let part = |start, count| Part { start, count };
		assert_eq!(root, part(0, 5));
		let (left, right) = root.children().unwrap();
		assert_eq!((left, right), (part(0, 4), part(4, 1)));
		assert!(right.children().is_none());
		assert_eq!(right.bytes(4 * 1024 + 1), (4096, 1));
		assert_eq!((chunks(0), Part::root(0).bytes(0)), (1, (0, 0)));
		assert!(part(2, 2).is_of(5000) && Part::ROOT.is_of(5000));
		assert!(!part(1, 2).is_of(5000) && !part(4, 2).is_of(5000));
		assert!(!part(u64::MAX, u64::MAX).is_of(5000));
		// Below: to sections, or parts whose own are 1,024 sections each.
		let file = 200 * 1024 + 1;
		let sections = [part(0, 64), part(64, 64), part(128, 64), part(192, 9)];
		let below = |len| {
			let below: Vec<Part> = Part::root(len).below().collect();
			let mut back: Vec<Part> = Part::root(len).below_back().collect();
			back.reverse();
			assert_eq!(below, back);
			below
		};
		assert_eq!(below(file), sections);
		assert_eq!(below(65 * 1024), [part(0, 64), part(64, 1)]);
		let big = below(1 << 30);
		assert_eq!((big.len(), big[1]), (16, part(65_536, 65_536)));
		let over = below((1 << 26) + 1);
		assert_eq!(over, [part(0, 65_536), part(65_536, 1)]);
		// However long a file's said to be.
		assert!((1..=VALUES).contains(&below(u64::MAX).len()));
		assert_eq!(below(1 << 26)[1023], part(65_536 - 64, 64));
		// Beside the way down to the last chunk, and that.
		let beside: Vec<Part> = sections[3].beside().collect();
		assert_eq!(beside, [part(192, 8)]);
		assert_eq!(sections[3].last_chunk(), part(200, 1));
		assert!(Part::root(u64::MAX).beside().count() < LEVELS);
		// Slots: whole and aligned, of a section or more, and not the root.
		assert_eq!(slot(file, sections[2]), Some(2));
		assert_eq!(slot(file, part(0, 128)), Some(3));
		assert_eq!(slot(file, sections[3]), None);
		assert_eq!(slot(file, part(0, 32)), None);
		assert_eq!(slot(file, part(128, 73)), None);
		assert_eq!(slot(1 << 17, Part::root(1 << 17)), None);
		assert_eq!(tree_bytes(file), 32 * (3 + 1));
		assert_eq!(tree_bytes(63 * 1024), 0);
	}

	/// Files of about each size that's another shape.
	const SIZES: [usize; 9] = [
		0,
		1,
		CHUNK,
		CHUNK + 1,
		SECTION_BYTES,
		SECTION_BYTES + 1,
		2 * SECTION_BYTES,
		3 * SECTION_BYTES + 5 * CHUNK + 7,
		1_000_000,
	];

	#[test]
	fn a_file_added_is_held_and_served_and_fetched_from_that_whole() {
		held_served_and_fetched("aux-file", &SIZES);
	}

	/// Those with parts whose values are of values, which are 64 MB at the
	/// least. (`a_lie_is_caught_…` asks for some of one.)
	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_large_files_are_held_and_served_and_fetched() {
		let one_more = (VALUES + 1) * SECTION_BYTES + 9;
		let three = VALUES * SECTION_BYTES * 2 + 3 * SECTION_BYTES;
		held_served_and_fetched("aux-file-large", &[one_more, three]);
	}

	/// A file of each of `sizes` is held, served, and fetched from that; in a
	/// directory by `name`.
	fn held_served_and_fetched(name: &str, sizes: &[usize]) {
		let dir = dir(name);
		for &len in sizes {
			let file = bytes(len);
			let (mut files, hash) = holding(&dir.join(format!("ours-{len}")), &file);
			// Fetched, by another, from these answers alone.
			let mut theirs = Files::open(&dir.join(format!("theirs-{len}"))).unwrap();
			fs::create_dir_all(theirs.dir()).unwrap();
			let mut fetch = fetch(1);
			let mut get = FileGet::new(theirs.dir(), &hash, u64::MAX, 3);
			let (mut rounds, mut asked) = (0, 0);
			loop {
				match get.next(rounds, &mut fetch) {
					Next::Wait(_) => {}
					Next::Done => break,
					next => panic!("{next:?}"),
				}
				for part in get.out() {
					let bytes = answer(&mut files, &hash, part);
					assert_eq!(
						get.came(part, &bytes).unwrap(),
						Some(true),
						"{len} {part:?}"
					);
					assert_eq!(get.came(part, &bytes).unwrap(), None);
					asked += 1;
				}
				rounds += 1;
			}
			let sections = (len as u64).div_ceil(SECTION_BYTES as u64);
			assert!(asked <= sections + 4, "{len}: {asked}");
			assert_eq!(get.got, len as u64);
			let whole = get.whole();
			assert!(get.is_naming());
			assert_eq!(get.next(rounds, &mut fetch), Next::Wait(Micros::MAX));
			// (What comes again meanwhile is no more taken than before.)
			let again = answer(&mut files, &hash, Part::ROOT);
			assert_eq!(get.came(Part::ROOT, &again).unwrap(), None);
			let (_, named) = whole.name_it();
			named.unwrap();
			assert!(!get.over().1);
			theirs.adopt(&hash, Why::Fetched, 0).unwrap();
			// The same bytes, and the same tree; and served as well.
			let (_, tree) = files.paths(&hash);
			let (their_data, their_tree) = theirs.paths(&hash);
			assert_eq!(fs::read(&their_data).unwrap(), file);
			assert_eq!(
				fs::read(&tree).unwrap(),
				fs::read(&their_tree).unwrap(),
				"{len}"
			);
			let ours = answer(&mut files, &hash, Part::ROOT);
			assert_eq!(answer(&mut theirs, &hash, Part::ROOT), ours);
			assert!(!files.reader().serves(&[9; 32], Part::ROOT));
			let none = Part { start: 1, count: 2 };
			assert!(!files.reader().serves(&hash, none));
			let mut out = vec![0; crate::state_unit::MOST];
			assert_eq!(files.reader().answer(&hash, none, &mut out).unwrap(), None);
			drop((files, theirs));
			fs::remove_dir_all(dir.join(format!("ours-{len}"))).unwrap();
			fs::remove_dir_all(dir.join(format!("theirs-{len}"))).unwrap();
		}
		fs::remove_dir_all(&dir).unwrap();
	}

	/// The root's answer shows the file's length: one that says another isn't
	/// taken, however little it differs; nor one with anything else wrong.
	#[test]
	fn a_files_length_is_shown_and_not_just_said() {
		let dir = dir("aux-file-length");
		let mut nodes = Vec::new();
		for len in [
			100,
			CHUNK,
			SECTION_BYTES + 700,
			5 * SECTION_BYTES + 9 * CHUNK + 1,
		] {
			let (mut files, hash) = holding(&dir.join(len.to_string()), &bytes(len));
			let truth = answer(&mut files, &hash, Part::ROOT);
			assert!(
				read_root(&truth, &hash, &mut nodes).is_some_and(|(said, _)| said == len as u64)
			);
			for other in [
				0,
				len - 1,
				len + 1,
				len + CHUNK,
				len + SECTION_BYTES,
				2 * len,
				usize::MAX,
			] {
				let mut lie = truth.clone();
				lie[..8].copy_from_slice(&(other as u64).to_le_bytes());
				assert!(
					read_root(&lie, &hash, &mut nodes).is_none(),
					"{len} as {other}"
				);
				// Nor with as many bytes as that would have.
				for size in [lie.len() - 1, lie.len() + 1, lie.len() + 32] {
					lie.resize(size, 0);
					assert!(read_root(&lie, &hash, &mut nodes).is_none());
				}
			}
			for at in (8..truth.len()).step_by(31).chain([truth.len() - 1]) {
				let mut lie = truth.clone();
				lie[at] ^= 1;
				assert!(
					read_root(&lie, &hash, &mut nodes).is_none(),
					"{len} at {at}"
				);
			}
			assert!(read_root(&truth[..7], &hash, &mut nodes).is_none());
			assert!(read_root(&truth, &[1; 32], &mut nodes).is_none());
		}
		// The two chunks a file's hash is made of, said to be deeper nodes:
		// the last chunk's place shows it isn't so.
		let file = bytes(2 * CHUNK);
		let hash = crate::blake3::hash(&file);
		let values = [
			chunk_value(&file[..CHUNK], 0, false),
			chunk_value(&file[CHUNK..], 1, false),
		];
		let mut lie = ((SECTION_BYTES + CHUNK) as u64).to_le_bytes().to_vec();
		lie.extend(values.as_flattened());
		lie.extend(&file[CHUNK..]);
		let said = Part::root((SECTION_BYTES + CHUNK) as u64);
		assert!(check_values(
			said,
			(SECTION_BYTES + CHUNK) as u64,
			&values,
			&hash,
			&mut nodes
		));
		assert!(read_root(&lie, &hash, &mut nodes).is_none());
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_lie_is_caught_and_a_file_too_big_is_skipped_as_its_length_is_known() {
		let dir = dir("aux-file-lie");
		let len = VALUES * SECTION_BYTES + 5;
		let (mut files, hash) = holding(&dir.join("ours"), &bytes(len));
		let other = dir.join("other");
		fs::create_dir_all(&other).unwrap();
		// Too big: skipped, with nothing written.
		let mut fetch = fetch(1);
		let mut get = FileGet::new(&other, &hash, len as u64 - 1, 3);
		get.next(0, &mut fetch);
		let truth = answer(&mut files, &hash, Part::ROOT);
		assert_eq!(get.came(Part::ROOT, &truth).unwrap(), Some(true));
		assert_eq!(get.next(1, &mut fetch), Next::TooBig(len as u64));
		assert_eq!(fs::read_dir(&other).unwrap().count(), 0);
		// A false answer at each level isn't taken, and is still wanted: the
		// root's, one of values, one of bytes.
		let mut get = FileGet::new(&other, &hash, len as u64, 3);
		let mut seen = [false; 3];
		for now in 0..4 {
			assert!(matches!(get.next(now, &mut fetch), Next::Wait(_)));
			for part in get.out() {
				let truth = answer(&mut files, &hash, part);
				for at in [0, truth.len() / 2, truth.len() - 1] {
					let mut lie = truth.clone();
					lie[at] ^= 1;
					assert_eq!(get.came(part, &lie).unwrap(), Some(false));
				}
				let mut long = truth.clone();
				long.push(0);
				assert_eq!(get.came(part, &long).unwrap(), Some(false));
				let short = &truth[..truth.len() - 1];
				assert_eq!(get.came(part, short).unwrap(), Some(false));
				let kind = usize::from(part != Part::ROOT) + usize::from(part.count == SECTION);
				seen[kind] = true;
				assert_eq!(get.came(part, &truth).unwrap(), Some(true));
			}
		}
		assert_eq!(seen, [true; 3]);
		assert!(fs::read_dir(&other).unwrap().count() > 0);
		// Over, it says what's to be removed; and let go of, it leaves nothing.
		let (mut room, some) = get.over();
		assert!(some && fs::read_dir(&other).unwrap().count() == 2);
		room.names.as_mut().unwrap().remove_part(&hash);
		assert_eq!(fs::read_dir(&other).unwrap().count(), 0);
		let mut get = FileGet::new(&other, &hash, len as u64, 3);
		assert!(matches!(get.next(0, &mut fetch), Next::Wait(_)));
		let first = answer(&mut files, &hash, Part::ROOT);
		assert_eq!(get.came(Part::ROOT, &first).unwrap(), Some(true));
		assert_eq!(fs::read_dir(&other).unwrap().count(), 2);
		drop(get);
		assert_eq!(fs::read_dir(&other).unwrap().count(), 0);
		// Nobody there has it: given up.
		let mut none = super::tests::fetch(0);
		let mut get = FileGet::new(&other, &hash, u64::MAX, 2);
		assert_eq!(get.next(0, &mut none), Next::Wait(crate::aux_get::LATER));
		let later = crate::aux_get::LATER;
		assert_eq!(get.next(later, &mut none), Next::GivenUp);
		// A rule's at once, for it to go to the side; but not once it began to come.
		let mut get = FileGet::new(&other, &hash, u64::MAX, 3).brief(8);
		assert_eq!(get.next(0, &mut none), Next::GivenUp);
		let mut get = FileGet::new(&other, &hash, u64::MAX, 3).brief(8);
		get.next(0, &mut fetch);
		assert_eq!(get.came(Part::ROOT, &first).unwrap(), Some(true));
		assert_eq!(get.next(1, &mut none), Next::Wait(1 + later));
		assert_eq!(get.next(1 + later, &mut none), Next::Wait(1 + 2 * later));
		assert_eq!(get.next(1 + 2 * later, &mut none), Next::GivenUp);
		drop(get);
		fs::remove_dir_all(&dir).unwrap();
	}

	/// A held file whose tree isn't as it should be (made by a node before
	/// this, or cut short) is held on, its tree made again; not if its bytes
	/// aren't its own.
	#[test]
	fn a_tree_not_as_it_should_be_is_made_again() {
		let dir = dir("aux-file-tree");
		let (files, hash) = holding(&dir, &bytes(5 * SECTION_BYTES + 9));
		let (data, tree) = files.paths(&hash);
		let good = fs::read(&tree).unwrap();
		assert_eq!(good.len(), 32 * (5 + 2 + 1));
		for bad in [None, Some(vec![1; 9000])] {
			match bad {
				Some(bad) => fs::write(&tree, bad).unwrap(),
				None => fs::remove_file(&tree).unwrap(),
			}
			let files = Files::open(&dir).unwrap();
			assert!(files.get(&hash).is_some());
			assert_eq!(fs::read(&tree).unwrap(), good);
		}
		let mut wrong = fs::read(&data).unwrap();
		wrong[70_000] ^= 1;
		fs::write(&data, wrong).unwrap();
		fs::write(&tree, b"").unwrap();
		assert!(Files::open(&dir).unwrap().get(&hash).is_none());
		assert!(!data.exists());
		fs::remove_dir_all(&dir).unwrap();
	}

	/// What's refused is let go of, whatever it's held for, and isn't taken again. Nor if
	/// the node stopped once that was on the disk, and nothing else.
	#[test]
	fn a_file_refused_isnt_held_for_anything() {
		let dir = dir("aux-file-refused");
		let (mut files, hash) = holding(&dir, &bytes(5_000));
		let (data, tree) = files.paths(&hash);
		files.hold(&hash, Why::Followed, 9);
		files.save().unwrap();
		let index = fs::read(dir.join(INDEX)).unwrap();
		let source = dir.join("again");
		fs::copy(&data, &source).unwrap();
		let is_there = || data.exists() || tree.exists();
		let reader = files.reader();
		assert!(reader.serves(&hash, Part::root(5_000)) && is_there());
		assert_eq!(files.refuse(&hash), Some(5_000));
		assert!(files.page().is_changed() && files.refused.page().is_changed());
		assert!(files.get(&hash).is_none() && !is_there());
		assert!(!reader.serves(&hash, Part::root(5_000)));
		assert_eq!(files.refuse(&hash), None);
		import(files.dir(), &source).unwrap();
		assert!(is_there());
		let code = files.adopt(&hash, Why::Added, 0).err();
		assert_eq!(code.map(|e| e.code().clone()), Some(Code::FileRefused));
		assert!(files.held().is_empty() && !is_there());
		files.refused.save().unwrap();
		import(files.dir(), &source).unwrap();
		fs::write(dir.join(INDEX), index).unwrap();
		let mut files = Files::open(&dir).unwrap();
		assert!(files.held().is_empty() && !is_there());
		// Allowed again, it's as any other.
		assert!(files.refused.remove(&hash));
		import(files.dir(), &source).unwrap();
		files.adopt(&hash, Why::Added, 0).unwrap();
		assert!(files.get(&hash).is_some() && is_there());
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn files_are_let_go_of_when_nothing_holds_them_and_crashes_cleaned_up() {
		let dir = dir("aux-file-hold");
		let mut hashes = Vec::new();
		for len in [10, 20] {
			let source = dir.join(format!("source-{len}"));
			fs::write(&source, bytes(len)).unwrap();
			let files = Files::open(&dir).unwrap();
			hashes.push(import(files.dir(), &source).unwrap().0);
		}
		let mut files = Files::open(&dir).unwrap();
		// Not adopted before the restart: let go of.
		assert!(!files.dir().join(name(&hashes[0])).exists());
		let source = dir.join("source-10");
		let (a, _) = import(files.dir(), &source).unwrap();
		let (b, _) = import(files.dir(), &dir.join("source-20")).unwrap();
		files.adopt(&a, Why::Added, 0).unwrap();
		files.adopt(&a, Why::Followed, 10).unwrap();
		files.adopt(&b, Why::Followed, 5).unwrap();
		assert!(files.hold(&b, Why::Followed, 8));
		assert!(!files.hold(&[9; 32], Why::Fetched, 0));
		fs::write(files.dir().join("stray.part"), b"x").unwrap();
		files.save().unwrap();
		drop(files);
		let mut files = Files::open(&dir).unwrap();
		assert!(!files.dir().join("stray.part").exists());
		assert_eq!(files.get(&b).unwrap().until, 8);
		assert_eq!(files.expire(8), 0);
		assert_eq!(files.expire(9), 1);
		assert!(files.get(&b).is_none() && !files.dir().join(name(&b)).exists());
		// What's to be removed has other names: with its own, one that comes again isn't
		// taken for it.
		let mut gone = Vec::new();
		files.gone(&mut gone);
		assert_eq!(gone.len(), 2);
		let (again, _) = import(files.dir(), &dir.join("source-20")).unwrap();
		files.adopt(&again, Why::Followed, 9).unwrap();
		assert_eq!(files.expire(10), 1);
		files.gone(&mut gone);
		assert_eq!(gone.len(), 4);
		for (k, file) in gone.iter().enumerate() {
			let Gone::In(at, n) = file else {
				panic!("{file:?}");
			};
			let path = at.join(Gone::name(*n).to_string());
			assert!(path.exists() && !gone[..k].contains(file));
		}
		let there = || fs::read_dir(dir.join(DIR)).unwrap().count();
		assert_eq!(there(), 2 + 4);
		// The node stopped before they were, they go as it starts.
		files.save().unwrap();
		drop(files);
		let mut files = Files::open(&dir).unwrap();
		assert_eq!(there(), 2);
		// Ours, it's held for a while once no leaf names it, and the index says till when:
		// as that's first seen, and not again.
		files.adopt(&a, Why::Ours, 0).unwrap();
		files.save().unwrap();
		files.keep_ours(9, 100, |_| true);
		assert!(!files.page().is_changed());
		for tip in [9, 10] {
			files.keep_ours(tip, 100, |_| false);
			assert_eq!(files.page().is_changed(), tip == 9);
			files.save().unwrap();
			let index = fs::read(dir.join(INDEX)).unwrap();
			assert_eq!(decode(&index).unwrap()[0].ours_until, 109);
		}
		files.keep_ours(110, 100, |_| false);
		assert!(files.page().is_changed());
		files.save().unwrap();
		// Followed no more, but added: kept.
		assert_eq!(files.expire(11), 0);
		assert_eq!(files.get(&a).unwrap().whys, Why::Added as u8);
		assert!(files.release(&a, Why::Added));
		assert!(!files.release(&a, Why::Added));
		assert!(files.held().is_empty());
		let one = Held {
			hash: [1; 32],
			len: 5,
			whys: Why::Added as u8,
			until: 0,
			ours_until: 0,
		};
		let ours = Held {
			whys: 8,
			ours_until: 77,
			..one
		};
		assert_eq!(decode(&encoded(&[ours])), Some(vec![ours]));
		// A damaged index is said to be: another version, or cut short; or an
		// entry held for nothing, or for what there isn't, or twice.
		let bad = |whys| encoded(&[Held { whys, ..one }]);
		let good = bad(1);
		let mut other = good.clone();
		other[0] = 9;
		assert!(decode(&good).is_some());
		for bad in [other, bad(0), bad(16), encoded(&[one, one])] {
			assert_eq!(decode(&bad), None);
		}
		for len in 0..good.len() {
			assert_eq!(decode(&good[..len]), None, "{len}");
		}
		let code = || Files::open(&dir).err().unwrap().code().clone();
		fs::write(dir.join(INDEX), [VERSION, 1, 0, 0, 0, 1]).unwrap();
		assert_eq!(code(), Code::FilesIndexCorrupt);
		fs::remove_file(dir.join(INDEX)).unwrap();
		fs::create_dir(dir.join(INDEX)).unwrap();
		assert!(matches!(code(), Code::UnknownIOError { .. }));
		fs::remove_dir_all(&dir).unwrap();
	}
}
