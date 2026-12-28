//! Files named by aux leaves (see `docs/aux-leaves.md`, "Files"): held in the
//! data dir's `files/` and served (`GET_FILE`), fetched by hash
//! ([`FileGet`]), checked part by part as they come.
//!
//! # The tree
//!
//! A file's hash is its plain BLAKE3 hash, so its tree is BLAKE3's: 1 KiB
//! chunks, each node's left subtree the largest power of two of chunks
//! below its count. A [`Part`] is a node: its first chunk and how many.
//! The answer for a part is the chaining values of the parts [`LEVELS`]
//! down (or as far as chunks go), at most [`VALUES`]; or, for a chunk, its
//! bytes. The first ask is for the root, whatever it is ([`Part::ROOT`]),
//! and every answer gives the file's length.
//!
//! # Held
//!
//! A file `HASH` (64 hex digits) is held with `HASH.tree`: the chaining
//! values of its whole, aligned subtrees (of 2^L chunks, at a multiple of
//! that), level by level, the chunks' first ([`slot`]). That's about two a
//! chunk, 6% beside the file, so an answer is read, never hashed. The
//! nodes on the right edge that aren't whole are made of their children.
//! Why each file is held is in `files.dat` ([`Files`]).

use crate::blake3::{chunk_value, parent_value};
use crate::domain::Hash;
use crate::error::{Code, Error};
use crate::fetch::Micros;
use crate::mining::Hex;
use crate::platform;
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};

/// The directory of held files, in the data dir.
pub const DIR: &str = "files";
/// Why each is held: in the data dir.
pub const INDEX: &str = "files.dat";
const VERSION: u8 = 2;
const ENTRY: usize = 32 + 8 + 1 + 4 + 4;
/// Version 1's, read still: it had no files held as ours.
const ENTRY_1: usize = 32 + 8 + 1 + 4;

pub const CHUNK: usize = crate::blake3::CHUNK_LEN;
/// How far down an answer of values goes, and so how many it has at most.
pub const LEVELS: u32 = 5;
pub const VALUES: usize = 1 << LEVELS;
/// An answer's bytes at the most: a chunk, or the values.
pub const ANSWER_MOST: usize = CHUNK;
const _: () = assert!(VALUES * 32 == ANSWER_MOST);

/// How long an asked peer has to answer, how long after every peer was
/// asked they're asked again, and how many parts are asked at once.
pub const WAIT: Micros = 2_000_000;
pub const LATER: Micros = 10_000_000;
pub const FLIGHT: usize = 8;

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

fn io_error(e: &io::Error) -> Error {
	Error::new(Code::UnknownIOError {
		kind: e.kind(),
		errno: e.raw_os_error(),
	})
}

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

	pub fn is_chunk(self) -> bool {
		self.count == 1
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

	/// The parts an answer for it gives the values of, left to right, into
	/// `out`: [`LEVELS`] down, or to chunks. How many.
	pub fn below(self, out: &mut [Part; VALUES]) -> usize {
		fn into(part: Part, depth: u32, out: &mut [Part; VALUES], n: &mut usize) {
			match part.children() {
				Some((left, right)) if depth < LEVELS => {
					into(left, depth + 1, out, n);
					into(right, depth + 1, out, n);
				}
				_ => {
					out[*n] = part;
					*n += 1;
				}
			}
		}
		let mut n = 0;
		into(self, 0, out, &mut n);
		n
	}

	/// A chunk's bytes, of a file of `len` bytes.
	pub fn bytes(self, len: u64) -> usize {
		let begin = self.start * CHUNK as u64;
		len.saturating_sub(begin).min(CHUNK as u64) as usize
	}
}

/// Where in a tree file of a file of `len` bytes the value of `part` is:
/// `None` if it isn't whole and aligned, or it's the root. Counted in
/// values.
pub fn slot(len: u64, part: Part) -> Option<u64> {
	let n = chunks(len);
	let whole = part.count.is_power_of_two() && part.start.is_multiple_of(part.count);
	if !whole || part.start + part.count > n || part == Part::root(len) {
		return None;
	}
	let level = part.count.trailing_zeros();
	let before: u64 = (0..level).map(|l| n >> l).sum();
	Some(before + (part.start >> level))
}

/// A tree file's bytes, for a file of `len` bytes.
pub fn tree_bytes(len: u64) -> u64 {
	let n = chunks(len);
	32 * (0..64).map(|l| n >> l).sum::<u64>()
}

/// The values of the nodes `values` of the parts below `part` make on the
/// way up, of a file of `len` bytes, into `nodes` (those given too, but
/// not the root's): whether they make `expected`, `part`'s value or, at the
/// root, the file's hash. How many nodes went in.
pub fn check_values(
	part: Part,
	len: u64,
	values: &[Hash],
	expected: &Hash,
	nodes: &mut [(Part, Hash); 2 * VALUES],
) -> Option<usize> {
	fn up(
		part: Part,
		depth: u32,
		root: bool,
		values: &[Hash],
		k: &mut usize,
		nodes: &mut [(Part, Hash); 2 * VALUES],
		n: &mut usize,
	) -> Option<Hash> {
		let value = match part.children() {
			Some((left, right)) if depth < LEVELS => {
				let left = up(left, depth + 1, false, values, k, nodes, n)?;
				let right = up(right, depth + 1, false, values, k, nodes, n)?;
				parent_value(&left, &right, root)
			}
			_ => {
				let value = *values.get(*k)?;
				*k += 1;
				value
			}
		};
		if !root {
			nodes[*n] = (part, value);
			*n += 1;
		}
		Some(value)
	}
	if part.is_chunk() {
		return None;
	}
	let root = part == Part::root(len);
	let (mut k, mut n) = (0, 0);
	let made = up(part, 0, root, values, &mut k, nodes, &mut n)?;
	(k == values.len() && made == *expected).then_some(n)
}

/// Whether `bytes` are the chunk `part` of a file of `len` bytes whose
/// value (or, if it's the whole file, hash) is `expected`.
pub fn check_chunk(part: Part, len: u64, bytes: &[u8], expected: &Hash) -> bool {
	part.is_chunk()
		&& bytes.len() == part.bytes(len)
		&& chunk_value(bytes, part.start, part == Part::root(len)) == *expected
}

fn name(hash: &Hash) -> String {
	Hex(hash).to_string()
}

/// Copies the file at `from` into `dir` as a held file, with its tree:
/// its hash and length. On the prompt's thread, so the chain thread never
/// waits on it. Allocates.
pub fn import(dir: &Path, from: &Path) -> Result<(Hash, u64), Error> {
	let mut source = File::open(from).map_err(|e| io_error(&e))?;
	let len = source.metadata().map_err(|e| io_error(&e))?.len();
	let stem = format!(
		"import-{}-{}",
		std::process::id(),
		name(&crate::blake3::hash(from.as_os_str().as_encoded_bytes()))
	);
	let (data_path, tree_path) = (dir.join(&stem), dir.join(format!("{stem}.tree")));
	let made = (|| {
		let mut data = platform::create(&data_path)?;
		let tree = platform::create(&tree_path)?;
		tree.set_len(tree_bytes(len))?;
		let n = chunks(len);
		let write_value = |part: Part, value: &Hash| match slot(len, part) {
			Some(at) => platform::write_all_at(&tree, value, at * 32),
			None => Ok(()),
		};
		let mut stack: Vec<(Part, Hash)> = Vec::with_capacity(64);
		let mut buffer = vec![0; 64 * CHUNK];
		let mut read = 0u64;
		let mut root = [0; 32];
		for k in 0..n {
			let part = Part { start: k, count: 1 };
			let want = part.bytes(len);
			if (k as usize).is_multiple_of(64) {
				let take = ((len - read).min(buffer.len() as u64)) as usize;
				source.read_exact(&mut buffer[..take])?;
				data.write_all(&buffer[..take])?;
				read += take as u64;
			}
			let at = (k as usize % 64) * CHUNK;
			let bytes = &buffer[at..at + want];
			if n == 1 {
				root = chunk_value(bytes, 0, true);
				write_value(part, &chunk_value(bytes, 0, false))?;
				break;
			}
			let mut node = (part, chunk_value(bytes, k, false));
			write_value(node.0, &node.1)?;
			if k + 1 == n {
				// The right edge, folded: the last at the root.
				while let Some((left, value)) = stack.pop() {
					let part = Part {
						start: left.start,
						count: left.count + node.0.count,
					};
					let value = parent_value(&value, &node.1, stack.is_empty());
					if !stack.is_empty() {
						write_value(part, &value)?;
					}
					node = (part, value);
				}
				root = node.1;
				break;
			}
			// Whole subtrees merged as they're made, as BLAKE3 does.
			let mut total = k + 1;
			while total & 1 == 0 {
				let (left, value) = stack.pop().expect("a left");
				let part = Part {
					start: left.start,
					count: left.count * 2,
				};
				node = (part, parent_value(&value, &node.1, false));
				write_value(node.0, &node.1)?;
				total >>= 1;
			}
			stack.push(node);
		}
		let mut more = [0; 1];
		if read != len || source.read(&mut more)? != 0 {
			return Err(io::Error::other("the file changed as it was read"));
		}
		data.sync_all()?;
		tree.sync_all()?;
		let named = name(&root);
		platform::rename(&data_path, &dir.join(&named))?;
		platform::rename(&tree_path, &dir.join(format!("{named}.tree")))?;
		Ok(root)
	})();
	match made {
		Ok(hash) => Ok((hash, len)),
		Err(e) => {
			let _ = fs::remove_file(&data_path);
			let _ = fs::remove_file(&tree_path);
			Err(io_error(&e))
		}
	}
}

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
	pub fn is(&self, why: Why) -> bool {
		self.whys & why as u8 != 0
	}
}

/// What an answer is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
	/// Values, of so many bytes of `out`.
	Values(usize),
	/// A chunk, of so many bytes.
	Chunk(usize),
}

/// Files kept open to serve, at most.
const OPEN: usize = 8;

/// The files held. Allocates as files come and go, and as one not open
/// is served (its path): up to [`OPEN`] are kept open.
pub struct Files {
	dir: PathBuf,
	index: PathBuf,
	tmp: PathBuf,
	held: Vec<Held>,
	open: Vec<(Hash, File, File)>,
}

impl Files {
	/// The files held in `data_dir`'s `files/`, made if there's none. What
	/// a crash left half done (fetches, imports) is let go of, and files
	/// nothing holds. Allocates: made once.
	pub fn open(data_dir: &Path) -> Result<Self, Error> {
		let dir = data_dir.join(DIR);
		fs::create_dir_all(&dir).map_err(|e| io_error(&e))?;
		let mut files = Self {
			index: data_dir.join(INDEX),
			tmp: data_dir.join(format!("{INDEX}.tmp")),
			dir,
			held: Vec::new(),
			open: Vec::with_capacity(OPEN),
		};
		if platform::exists(&files.index) {
			let bytes = fs::read(&files.index).map_err(|e| io_error(&e))?;
			files.held = decode(&bytes).ok_or(Error::new(Code::FilesIndexCorrupt))?;
		}
		let whole = |held: &Held| {
			let (data, tree) = files.paths(&held.hash);
			let len = |path: &Path| fs::metadata(path).map(|m| m.len()).ok();
			len(&data) == Some(held.len) && len(&tree) == Some(tree_bytes(held.len))
		};
		let before = files.held.len();
		let kept: Vec<Held> = files.held.iter().copied().filter(whole).collect();
		files.held = kept;
		for entry in fs::read_dir(&files.dir).map_err(|e| io_error(&e))? {
			let entry = entry.map_err(|e| io_error(&e))?;
			let file_name = entry.file_name();
			let text = file_name.to_string_lossy();
			let stem = text.strip_suffix(".tree").unwrap_or(&text);
			let held = crate::aux_console::hex(stem).is_some_and(|hash| files.find(&hash).is_ok());
			if !held {
				let _ = fs::remove_file(entry.path());
			}
		}
		if files.held.len() != before {
			files.save()?;
		}
		Ok(files)
	}

	pub fn dir(&self) -> &Path {
		&self.dir
	}

	fn paths(&self, hash: &Hash) -> (PathBuf, PathBuf) {
		let named = name(hash);
		(
			self.dir.join(&named),
			self.dir.join(format!("{named}.tree")),
		)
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
	pub fn hold(&mut self, hash: &Hash, why: Why, until: u32) -> Result<bool, Error> {
		let Ok(k) = self.find(hash) else {
			return Ok(false);
		};
		let held = &mut self.held[k];
		let until = if why == Why::Followed {
			held.until.max(until)
		} else {
			held.until
		};
		let whys = held.whys | why as u8;
		if (whys, until) != (held.whys, held.until) {
			(held.whys, held.until) = (whys, until);
			self.save()?;
		}
		Ok(true)
	}

	/// The file `hash`, now whole in `files/` with its tree, held for
	/// `why`. Allocates.
	pub fn adopt(&mut self, hash: &Hash, why: Why, until: u32) -> Result<(), Error> {
		if self.hold(hash, why, until)? {
			return Ok(());
		}
		let (data, tree) = self.paths(hash);
		let len = fs::metadata(&data).map_err(|e| io_error(&e))?.len();
		let tree_len = fs::metadata(&tree).map_err(|e| io_error(&e))?.len();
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
		self.save()
	}

	/// Holds the file `hash` no longer for `why`: whether it was. If
	/// nothing else holds it, it's let go of.
	pub fn release(&mut self, hash: &Hash, why: Why) -> Result<bool, Error> {
		self.clear_where(why, |held| held.hash == *hash)
			.map(|n| n > 0)
	}

	/// Holds no longer the files followed to below `tip`: how many are let
	/// go of.
	pub fn expire(&mut self, tip: u32) -> Result<usize, Error> {
		let before = self.held.len();
		self.clear_where(Why::Followed, |held| held.until < tip)?;
		Ok(before - self.held.len())
	}

	/// At the tip `tip`: those of our leaves' files that none of them names
	/// (`named`) are held for `more` blocks from when that's first seen,
	/// then no longer. Allocates only if something changes.
	pub fn keep_ours(
		&mut self,
		tip: u32,
		more: u32,
		named: impl Fn(&Hash) -> bool,
	) -> Result<(), Error> {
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
		if self.clear_where(Why::Ours, over)? == 0 && changed {
			self.save()?;
		}
		Ok(())
	}

	fn clear_where(&mut self, why: Why, gone: impl Fn(&Held) -> bool) -> Result<usize, Error> {
		let bit = why as u8;
		let mut cleared = 0;
		let mut k = 0;
		while k < self.held.len() {
			let held = self.held[k];
			if held.whys & bit == 0 || !gone(&held) {
				k += 1;
				continue;
			}
			cleared += 1;
			self.held[k].whys &= !bit;
			if why == Why::Followed {
				self.held[k].until = 0;
			}
			if why == Why::Ours {
				self.held[k].ours_until = 0;
			}
			if self.held[k].whys != 0 {
				k += 1;
				continue;
			}
			self.held.remove(k);
			// Closed first: some systems won't remove an open file.
			self.open.retain(|(hash, ..)| *hash != held.hash);
			let (data, tree) = self.paths(&held.hash);
			let _ = fs::remove_file(data);
			let _ = fs::remove_file(tree);
		}
		if cleared > 0 {
			self.save()?;
		}
		Ok(cleared)
	}

	/// The answer for `part` of the file `hash`, into `out`: its length,
	/// and what it is; `None` if it isn't held, or `part` isn't one of its.
	pub fn answer(
		&mut self,
		hash: &Hash,
		part: Part,
		out: &mut [u8; ANSWER_MOST],
	) -> Result<Option<(u64, Answer)>, Error> {
		let Some(&Held { len, .. }) = self.get(hash) else {
			return Ok(None);
		};
		if !part.is_of(len) {
			return Ok(None);
		}
		let part = if part == Part::ROOT {
			Part::root(len)
		} else {
			part
		};
		let k = match self.open.iter().position(|(open, ..)| open == hash) {
			Some(k) => k,
			None => {
				let (data, tree) = self.paths(hash);
				let data = File::open(&data).map_err(|e| io_error(&e))?;
				let tree = File::open(&tree).map_err(|e| io_error(&e))?;
				if self.open.len() == OPEN {
					self.open.remove(0);
				}
				self.open.push((*hash, data, tree));
				self.open.len() - 1
			}
		};
		let (_, data, tree) = &self.open[k];
		if part.is_chunk() {
			let bytes = part.bytes(len);
			platform::read_exact_at(data, &mut out[..bytes], part.start * CHUNK as u64)
				.map_err(|e| io_error(&e))?;
			return Ok(Some((len, Answer::Chunk(bytes))));
		}
		let mut below = [Part::ROOT; VALUES];
		let n = part.below(&mut below);
		for (k, part) in below[..n].iter().enumerate() {
			let value = value_of(tree, len, *part).map_err(|e| io_error(&e))?;
			out[32 * k..32 * k + 32].copy_from_slice(&value);
		}
		Ok(Some((len, Answer::Values(32 * n))))
	}

	fn save(&self) -> Result<(), Error> {
		let bytes = encode(&self.held);
		let written = platform::create(&self.tmp)
			.and_then(|mut file| file.write_all(&bytes).and_then(|()| file.sync_all()))
			.and_then(|()| platform::rename(&self.tmp, &self.index));
		written.map_err(|e| {
			let _ = fs::remove_file(&self.tmp);
			io_error(&e)
		})
	}
}

/// The value of `part`, not the root, of a file of `len` bytes, from its
/// tree file: read, or made of its children if it's on the right edge.
fn value_of(tree: &File, len: u64, part: Part) -> io::Result<Hash> {
	if let Some(at) = slot(len, part) {
		let mut value = [0; 32];
		platform::read_exact_at(tree, &mut value, at * 32)?;
		return Ok(value);
	}
	let (left, right) = part
		.children()
		.ok_or_else(|| io::Error::other("a chunk has a slot"))?;
	Ok(parent_value(
		&value_of(tree, len, left)?,
		&value_of(tree, len, right)?,
		false,
	))
}

fn encode(held: &[Held]) -> Vec<u8> {
	let mut out = vec![VERSION];
	out.extend((held.len() as u32).to_le_bytes());
	for held in held {
		out.extend(held.hash);
		out.extend(held.len.to_le_bytes());
		out.push(held.whys);
		out.extend(held.until.to_le_bytes());
		out.extend(held.ours_until.to_le_bytes());
	}
	out
}

fn decode(bytes: &[u8]) -> Option<Vec<Held>> {
	let (&version, rest) = bytes.split_first()?;
	let (count, rest) = rest.split_first_chunk::<4>()?;
	let size = match version {
		1 => ENTRY_1,
		VERSION => ENTRY,
		_ => return None,
	};
	let count = u32::from_le_bytes(*count) as usize;
	if rest.len() != count.checked_mul(size)? {
		return None;
	}
	let mut held: Vec<Held> = Vec::with_capacity(count);
	for entry in rest.chunks_exact(size) {
		let one = Held {
			hash: entry[..32].try_into().ok()?,
			len: u64::from_le_bytes(entry[32..40].try_into().ok()?),
			whys: entry[40],
			until: u32::from_le_bytes(entry[41..45].try_into().ok()?),
			ours_until: match entry.get(45..49) {
				Some(bytes) => u32::from_le_bytes(bytes.try_into().ok()?),
				None => 0,
			},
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

/// What an answer from a peer was.
#[derive(Clone, Copy, Debug)]
pub enum Reply<'a> {
	/// `NO_FILE`.
	No,
	/// `FILE`: the file's length, and the answer's bytes.
	File(u64, &'a [u8]),
}

/// What a fetch does next.
#[derive(Debug, PartialEq, Eq)]
pub enum Next {
	/// Ask `peer` for `part`.
	Ask(usize, Part),
	/// Nothing until then.
	Wait(Micros),
	/// It's all here: to be taken ([`Files::adopt`]).
	Done,
	/// No peer has it.
	GivenUp,
	/// It's more bytes than it may be: so many.
	TooBig(u64),
}

/// What came of an answer.
#[derive(Debug, PartialEq, Eq)]
pub enum Came {
	Unasked,
	/// The peer hasn't the file: it's asked no more this round.
	No,
	Took,
	/// It doesn't hold: the peer's to be banned.
	Ban,
}

#[derive(Clone, Copy, Debug)]
struct Ask {
	part: Part,
	value: Hash,
	peer: usize,
	since: Micros,
}

#[derive(Clone, Copy, Debug, Default)]
struct Peer {
	/// It said it hasn't the file, or didn't answer, this round.
	lacks: bool,
	/// It answered with a part.
	has: bool,
	asked: u8,
}

/// A fetch of the file `hash`, into `HASH.part` and `HASH.tree.part` in
/// the files' directory, renamed as it's whole.
pub struct FileGet {
	pub hash: Hash,
	/// The most bytes it may be.
	pub max: u64,
	pub len: Option<u64>,
	/// Parts to ask for, and the values they're to have (the file's hash at
	/// the root).
	wants: Vec<(Part, Hash)>,
	asks: Vec<Ask>,
	peers: Vec<Peer>,
	rounds: u32,
	most_rounds: u32,
	later: Option<Micros>,
	too_big: Option<u64>,
	dir: PathBuf,
	files: Option<(File, File)>,
	/// The chunks' bytes taken.
	pub got: u64,
}

impl FileGet {
	/// A fetch of the file `hash`, of at most `max` bytes, into `dir`, from
	/// among `peers` peer slots, every peer asked `rounds` times before
	/// it's given up. Allocates.
	pub fn new(dir: &Path, hash: &Hash, max: u64, peers: usize, rounds: u32) -> Self {
		Self {
			hash: *hash,
			max,
			len: None,
			wants: vec![(Part::ROOT, *hash)],
			asks: Vec::with_capacity(FLIGHT),
			peers: vec![Peer::default(); peers],
			rounds: 0,
			most_rounds: rounds,
			later: None,
			too_big: None,
			dir: dir.to_path_buf(),
			files: None,
			got: 0,
		}
	}

	fn part_paths(&self) -> (PathBuf, PathBuf) {
		let named = name(&self.hash);
		(
			self.dir.join(format!("{named}.part")),
			self.dir.join(format!("{named}.tree.part")),
		)
	}

	/// What to do at `now`, with `on` telling which peers are connected.
	pub fn next(&mut self, now: Micros, on: impl Fn(usize) -> bool) -> Next {
		if let Some(len) = self.too_big.take() {
			return Next::TooBig(len);
		}
		// Not answered in time: asked again, of another.
		let mut k = 0;
		while k < self.asks.len() {
			let ask = self.asks[k];
			if now < ask.since + WAIT {
				k += 1;
				continue;
			}
			self.asks.swap_remove(k);
			self.wants.push((ask.part, ask.value));
			let peer = &mut self.peers[ask.peer];
			peer.asked -= 1;
			peer.lacks = true;
		}
		if self.wants.is_empty() && self.asks.is_empty() {
			return match self.len {
				Some(_) => Next::Done,
				None => Next::GivenUp,
			};
		}
		if let Some(later) = self.later {
			if now < later {
				return Next::Wait(later);
			}
			self.later = None;
		}
		let flight = if self.len.is_some() { FLIGHT } else { 1 };
		if self.asks.len() < flight && !self.wants.is_empty() {
			let pick = (0..self.peers.len())
				.filter(|&peer| {
					on(peer)
						&& !self.peers[peer].lacks
						&& usize::from(self.peers[peer].asked) < FLIGHT
				})
				.min_by_key(|&peer| (self.peers[peer].asked, !self.peers[peer].has));
			if let Some(peer) = pick {
				let (part, value) = self.wants.pop().expect("a want");
				self.asks.push(Ask {
					part,
					value,
					peer,
					since: now,
				});
				self.peers[peer].asked += 1;
				return Next::Ask(peer, part);
			}
		}
		if self.asks.is_empty() {
			// Every peer asked, this round.
			self.rounds += 1;
			for peer in &mut self.peers {
				peer.lacks = false;
			}
			if self.rounds >= self.most_rounds {
				self.wants.clear();
				return Next::GivenUp;
			}
			self.later = Some(now + LATER);
			return Next::Wait(now + LATER);
		}
		let first = self
			.asks
			.iter()
			.map(|ask| ask.since + WAIT)
			.min()
			.expect("one");
		Next::Wait(first)
	}

	/// Whether `peer` is asked for `part`.
	pub fn asks(&self, peer: usize, part: Part) -> bool {
		self.asks
			.iter()
			.any(|ask| ask.peer == peer && ask.part == part)
	}

	/// The answer from `peer` for `part`: what came of it. What holds is
	/// written.
	pub fn answered(&mut self, peer: usize, part: Part, reply: Reply) -> Result<Came, Error> {
		let Some(k) = self
			.asks
			.iter()
			.position(|ask| ask.peer == peer && ask.part == part)
		else {
			return Ok(Came::Unasked);
		};
		let ask = self.asks.swap_remove(k);
		self.peers[peer].asked -= 1;
		let (len, bytes) = match reply {
			Reply::No => {
				self.peers[peer].lacks = true;
				self.wants.push((ask.part, ask.value));
				return Ok(Came::No);
			}
			Reply::File(len, bytes) => (len, bytes),
		};
		let ban = |get: &mut Self| -> Result<Came, Error> {
			get.wants.push((ask.part, ask.value));
			Ok(Came::Ban)
		};
		if self.len.is_some_and(|known| known != len) || !part.is_of(len) {
			return ban(self);
		}
		let part = if part == Part::ROOT {
			Part::root(len)
		} else {
			part
		};
		let mut nodes = [(Part::ROOT, [0; 32]); 2 * VALUES];
		let n = match part.is_chunk() {
			true if check_chunk(part, len, bytes, &ask.value) => {
				nodes[0] = (part, chunk_value(bytes, part.start, false));
				1
			}
			true => return ban(self),
			false => {
				let (whole, rest) = bytes.as_chunks::<32>();
				let mut below = [Part::ROOT; VALUES];
				let count = part.below(&mut below);
				let checked = (rest.is_empty() && whole.len() == count)
					.then(|| check_values(part, len, whole, &ask.value, &mut nodes))
					.flatten();
				let Some(n) = checked else {
					return ban(self);
				};
				for (part, value) in below[..count].iter().zip(whole).rev() {
					self.wants.push((*part, *value));
				}
				n
			}
		};
		self.peers[peer].has = true;
		(self.rounds, self.later) = (0, None);
		if self.len.is_none() {
			if len > self.max {
				self.wants.clear();
				self.asks.clear();
				self.too_big = Some(len);
				return Ok(Came::Took);
			}
			self.len = Some(len);
			self.begin(len)?;
		}
		let (data, tree) = self.files.as_ref().expect("begun");
		let io = |e: io::Error| io_error(&e);
		if part.is_chunk() {
			platform::write_all_at(data, bytes, part.start * CHUNK as u64).map_err(io)?;
			self.got += bytes.len() as u64;
		}
		for (part, value) in &nodes[..n] {
			if let Some(at) = slot(len, *part) {
				platform::write_all_at(tree, value, at * 32).map_err(io)?;
			}
		}
		Ok(Came::Took)
	}

	fn begin(&mut self, len: u64) -> Result<(), Error> {
		let (data_path, tree_path) = self.part_paths();
		let made = (|| {
			let data = platform::create(&data_path)?;
			data.set_len(len)?;
			let tree = platform::create(&tree_path)?;
			tree.set_len(tree_bytes(len))?;
			Ok((data, tree))
		})();
		self.files = Some(made.map_err(|e: io::Error| io_error(&e))?);
		Ok(())
	}

	/// It's done: its files synced and named as held, to be adopted.
	pub fn finish(mut self) -> Result<Hash, Error> {
		let (data_path, tree_path) = self.part_paths();
		let (data, tree) = self.files.take().expect("begun");
		let named = name(&self.hash);
		let done = (|| {
			data.sync_all()?;
			tree.sync_all()?;
			drop((data, tree));
			platform::rename(&data_path, &self.dir.join(&named))?;
			platform::rename(&tree_path, &self.dir.join(format!("{named}.tree")))
		})();
		done.map_err(|e| io_error(&e))?;
		Ok(self.hash)
	}
}

impl Drop for FileGet {
	/// One not finished leaves nothing behind.
	fn drop(&mut self) {
		if let Some(files) = self.files.take() {
			drop(files);
			let (data, tree) = self.part_paths();
			let _ = fs::remove_file(data);
			let _ = fs::remove_file(tree);
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	fn dir(name: &str) -> PathBuf {
		let dir = std::env::temp_dir().join(format!("tabminer-{name}-{}", std::process::id()));
		let _ = fs::remove_dir_all(&dir);
		fs::create_dir_all(&dir).unwrap();
		dir
	}

	fn bytes(len: usize) -> Vec<u8> {
		(0..len).map(|k| (k % 251) as u8).collect()
	}

	#[test]
	fn a_files_tree_is_blake3s() {
		// 5 chunks: 4 on the left, 1 on the right.
		let root = Part::root(4 * 1024 + 1);
		assert_eq!(root, Part { start: 0, count: 5 });
		let (left, right) = root.children().unwrap();
		assert_eq!(
			(left, right),
			(Part { start: 0, count: 4 }, Part { start: 4, count: 1 })
		);
		assert!(right.children().is_none() && right.is_chunk());
		assert_eq!(right.bytes(4 * 1024 + 1), 1);
		assert_eq!(chunks(0), 1);
		assert_eq!(Part::root(0).bytes(0), 0);
		assert!(Part { start: 2, count: 2 }.is_of(5000) && Part::ROOT.is_of(5000));
		assert!(!Part { start: 1, count: 2 }.is_of(5000));
		assert!(!Part { start: 4, count: 2 }.is_of(5000));
		// Below: 5 levels, or to chunks.
		let mut below = [Part::ROOT; VALUES];
		assert_eq!(root.below(&mut below), 5);
		let big = Part::root(1 << 30);
		assert_eq!(big.below(&mut below), 32);
		assert_eq!(
			below[1],
			Part {
				start: 1 << 15,
				count: 1 << 15
			}
		);
		let edge = Part::root(33 * 1024);
		assert_eq!(edge.below(&mut below), 17);
		// Slots: whole and aligned, and not the root.
		assert_eq!(slot(5000, Part { start: 4, count: 1 }), Some(4));
		assert_eq!(slot(5000, Part { start: 2, count: 2 }), Some(5 + 1));
		assert_eq!(slot(5000, Part { start: 0, count: 4 }), Some(5 + 2));
		assert_eq!(slot(5000, root), None);
		assert_eq!(slot(4096, Part::root(4096)), None);
		assert_eq!(tree_bytes(5000), 32 * (5 + 2 + 1));
	}

	/// The answer for `part` of `file`, made from the bytes.
	fn values_of(file: &[u8], part: Part) -> Vec<Hash> {
		fn value(file: &[u8], part: Part) -> Hash {
			match part.children() {
				None => {
					let at = part.start as usize * CHUNK;
					chunk_value(&file[at..(at + CHUNK).min(file.len())], part.start, false)
				}
				Some((left, right)) => parent_value(&value(file, left), &value(file, right), false),
			}
		}
		let mut below = [Part::ROOT; VALUES];
		let n = part.below(&mut below);
		below[..n].iter().map(|part| value(file, *part)).collect()
	}

	#[test]
	fn answers_are_checked_against_the_hash_from_the_top_down() {
		for len in [CHUNK + 1, 33 * CHUNK + 7, 100 * CHUNK, 1000 * CHUNK + 3] {
			let file = bytes(len);
			let hash = crate::blake3::hash(&file);
			let len = len as u64;
			let root = Part::root(len);
			let values = values_of(&file, root);
			let mut nodes = [(Part::ROOT, [0; 32]); 2 * VALUES];
			let n = check_values(root, len, &values, &hash, &mut nodes).unwrap();
			assert!(n >= values.len());
			// Each value checks the part it's of in turn.
			let mut below = [Part::ROOT; VALUES];
			let count = root.below(&mut below);
			for (part, value) in below[..count].iter().zip(&values) {
				match part.is_chunk() {
					true => {
						let at = part.start as usize * CHUNK;
						let chunk = &file[at..at + part.bytes(len)];
						assert!(check_chunk(*part, len, chunk, value));
					}
					false => assert!(
						check_values(*part, len, &values_of(&file, *part), value, &mut nodes)
							.is_some()
					),
				}
			}
			// Anything else doesn't.
			let mut wrong = values.clone();
			wrong[0][0] ^= 1;
			assert!(check_values(root, len, &wrong, &hash, &mut nodes).is_none());
			assert!(check_values(root, len, &values[1..], &hash, &mut nodes).is_none());
			assert!(check_values(root, len + CHUNK as u64, &values, &hash, &mut nodes).is_none());
		}
		// A file of one chunk is its root.
		let file = bytes(100);
		assert!(check_chunk(
			Part::root(100),
			100,
			&file,
			&crate::blake3::hash(&file)
		));
		assert!(!check_chunk(
			Part::root(100),
			100,
			&file[1..],
			&crate::blake3::hash(&file)
		));
	}

	#[test]
	fn a_file_added_is_held_and_served_and_fetched_from_that_whole() {
		let dir = dir("aux-file");
		for len in [0, 100, 4096, 33 * CHUNK + 7, 300 * CHUNK + 5] {
			let source = dir.join(format!("source-{len}"));
			let file = bytes(len);
			fs::write(&source, &file).unwrap();
			let mut files = Files::open(&dir).unwrap();
			let (hash, got) = import(files.dir(), &source).unwrap();
			assert_eq!((hash, got), (crate::blake3::hash(&file), len as u64));
			files.adopt(&hash, Why::Added, 0).unwrap();
			// Fetched, by another, from these answers alone.
			let other = dir.join(format!("other-{len}"));
			let mut theirs = Files::open(&other).unwrap();
			let mut get = FileGet::new(theirs.dir(), &hash, u64::MAX, 2, 3);
			let mut out = [0; ANSWER_MOST];
			let mut now = 0;
			let mut asked = 0;
			loop {
				match get.next(now, |_| true) {
					Next::Ask(peer, part) => {
						asked += 1;
						let came = match files.answer(&hash, part, &mut out).unwrap() {
							Some((len, Answer::Values(n) | Answer::Chunk(n))) => {
								get.answered(peer, part, Reply::File(len, &out[..n]))
							}
							None => get.answered(peer, part, Reply::No),
						};
						assert_eq!(came.unwrap(), Came::Took);
					}
					Next::Done => break,
					next => panic!("{next:?}"),
				}
				now += 1;
			}
			assert!(asked >= chunks(len as u64));
			get.finish().unwrap();
			theirs.adopt(&hash, Why::Fetched, 0).unwrap();
			// The same bytes, and the same tree.
			let (data, tree) = files.paths(&hash);
			let (their_data, their_tree) = theirs.paths(&hash);
			assert_eq!(fs::read(&their_data).unwrap(), file);
			let (ours, others) = (fs::read(&tree).unwrap(), fs::read(&their_tree).unwrap());
			assert_eq!(ours, others, "{len}");
			let _ = data;
		}
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_lie_is_caught_and_a_file_too_big_is_skipped_as_its_length_is_known() {
		let dir = dir("aux-file-lie");
		let file = bytes(40 * CHUNK);
		let source = dir.join("source");
		fs::write(&source, &file).unwrap();
		let mut files = Files::open(&dir).unwrap();
		let (hash, _) = import(files.dir(), &source).unwrap();
		files.adopt(&hash, Why::Added, 0).unwrap();
		let mut out = [0; ANSWER_MOST];
		let other = dir.join("other");
		fs::create_dir_all(&other).unwrap();
		// Too big: skipped, with nothing written.
		let mut get = FileGet::new(&other, &hash, 39 * CHUNK as u64, 2, 3);
		let Next::Ask(peer, part) = get.next(0, |_| true) else {
			panic!("not asked");
		};
		let Some((len, Answer::Values(n))) = files.answer(&hash, part, &mut out).unwrap() else {
			panic!("not values");
		};
		assert_eq!(
			get.answered(peer, part, Reply::File(len, &out[..n]))
				.unwrap(),
			Came::Took
		);
		assert_eq!(get.next(1, |_| true), Next::TooBig(40 * CHUNK as u64));
		assert_eq!(fs::read_dir(&other).unwrap().count(), 0);
		// A wrong value: banned, and asked of the other.
		let mut get = FileGet::new(&other, &hash, u64::MAX, 2, 3);
		let Next::Ask(peer, part) = get.next(0, |_| true) else {
			panic!("not asked");
		};
		let Some((len, Answer::Values(n))) = files.answer(&hash, part, &mut out).unwrap() else {
			panic!("not values");
		};
		out[5] ^= 1;
		assert_eq!(
			get.answered(peer, part, Reply::File(len, &out[..n]))
				.unwrap(),
			Came::Ban
		);
		assert_eq!(
			get.answered(peer, part, Reply::File(len, &out[..n]))
				.unwrap(),
			Came::Unasked
		);
		// One that hasn't it isn't asked again this round; then nobody's
		// asked till later, then it's given up.
		let Next::Ask(other_peer, part) = get.next(1, |p| p != peer) else {
			panic!("not asked");
		};
		assert_eq!(get.answered(other_peer, part, Reply::No).unwrap(), Came::No);
		assert_eq!(get.next(2, |p| p != peer), Next::Wait(2 + LATER));
		let mut now = 2 + LATER;
		for _ in 0..2 {
			let Next::Ask(asked, part) = get.next(now, |p| p != peer) else {
				panic!("not asked");
			};
			assert_eq!(get.answered(asked, part, Reply::No).unwrap(), Came::No);
			now += 1;
			match get.next(now, |p| p != peer) {
				Next::Wait(at) => now = at,
				Next::GivenUp => break,
				next => panic!("{next:?}"),
			}
		}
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
		assert!(files.hold(&b, Why::Followed, 8).unwrap());
		assert!(!files.hold(&[9; 32], Why::Fetched, 0).unwrap());
		fs::write(files.dir().join("stray.part"), b"x").unwrap();
		drop(files);
		let mut files = Files::open(&dir).unwrap();
		assert!(!files.dir().join("stray.part").exists());
		assert_eq!(files.get(&b).unwrap().until, 8);
		assert_eq!(files.expire(8).unwrap(), 0);
		assert_eq!(files.expire(9).unwrap(), 1);
		assert!(files.get(&b).is_none() && !files.dir().join(name(&b)).exists());
		// Followed no more, but added: kept.
		assert_eq!(files.expire(11).unwrap(), 0);
		assert_eq!(files.get(&a).unwrap().whys, Why::Added as u8);
		assert!(files.release(&a, Why::Added).unwrap());
		assert!(!files.release(&a, Why::Added).unwrap());
		assert!(files.held().is_empty());
		// Version 1's index is read: it's as this one, but for the last 4
		// bytes of each entry.
		let one = Held {
			hash: [1; 32],
			len: 5,
			whys: Why::Added as u8,
			until: 0,
			ours_until: 0,
		};
		let mut old = encode(&[one]);
		old[0] = 1;
		old.truncate(old.len() - 4);
		assert_eq!(decode(&old), Some(vec![one]));
		let ours = Held {
			whys: 8,
			ours_until: 77,
			..one
		};
		assert_eq!(decode(&encode(&[ours])), Some(vec![ours]));
		// A damaged index is said to be.
		fs::write(dir.join(INDEX), [VERSION, 1, 0, 0, 0, 1]).unwrap();
		assert!(Files::open(&dir).is_err());
		fs::remove_dir_all(&dir).unwrap();
	}
}
