//! Timestamps (`stamp`, `verify`, `verify-proof`): proof that a document was
//! there by the time a block was made. See `docs/aux-leaves.md`.
//!
//! The document's hash is a once leaf of a block of ours, under
//! [`BRANCH`]; nothing else of it leaves the machine. Once the block's the
//! chain's, its stamp is kept: where the leaf is, the hashes beside its
//! path, and the block. With that and the block's header, which every node
//! keeps, anyone can check it, and nobody has to keep anything for it.
//!
//! The leaf can be the root of a tree of many documents, made as an aux
//! tree is: then each one's stamp has its path in that tree too. That's how
//! a service stamps for others, all with one leaf.
//!
//! The branch is these commands' convention, so that stamps and published
//! files keep off each other's path. A stamp says where its leaf is, so one
//! made anywhere in the tree checks out.

use crate::aux_tree::{self, Position};
use crate::domain::Hash;
use crate::error::Error;
use crate::filing::{self, io_error};
use crate::mining::Hex;
use crate::platform;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Read};
use std::path::{Path, PathBuf};

/// Where stamps go, by convention.
pub const BRANCH: Position = Position {
	depth: 4,
	index: 15,
};

/// The stamps' directory, in the data dir.
pub const DIR: &str = "stamps";
const BEGIN: &str = "---Begin stamp proof---";
const END: &str = "---End stamp proof---";
const FIRST_LINE: &str = "tabminer stamp 1";
/// The most bytes of a file a proof is read from: a mail with one in it.
pub const MOST: u64 = 1 << 20;
/// The most trees a stamp goes up through, the block's included.
pub const TREES: usize = 4;

/// A document's stamp.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stamp {
	/// The document's plain BLAKE3 hash.
	pub hash: Hash,
	/// The block, and its height.
	pub block: (Hash, u32),
	/// Where it is in a tree, and the hashes beside its path, from it up;
	/// then where that tree's root is in the next, and so on. The last is
	/// the block's.
	pub paths: Vec<(Position, Vec<Hash>)>,
}

/// Why a text has no stamp to read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unread {
	/// There's none in it.
	Missing,
	/// There is, but not all of it, or it was changed.
	Damaged,
}

impl Stamp {
	/// Whether the block with `aux` in its header has it.
	pub fn holds(&self, aux: &Hash) -> bool {
		let up = |hash: Hash, (at, beside): &(Position, Vec<Hash>)| {
			aux_tree::root_of(&hash, *at, beside)
		};
		!self.paths.is_empty() && self.paths.iter().try_fold(self.hash, up) == Some(*aux)
	}

	/// The proof, as it's told and saved: lines of text, none longer than a
	/// mail's. Allocates.
	pub fn text(&self) -> String {
		let mut out = format!(
			"{BEGIN}\n{FIRST_LINE}\nhash {}\nblock {} {}\n",
			Hex(&self.hash),
			self.block.1,
			Hex(&self.block.0),
		);
		for (at, beside) in &self.paths {
			let _ = writeln!(out, "leaf {} {}", at.depth, at.index);
			for hash in beside {
				let _ = writeln!(out, "beside {}", Hex(hash));
			}
		}
		out.push_str(END);
		out.push('\n');
		out
	}

	/// The first stamp in `text`, whatever's around it; a mail's quote
	/// marks and spaces are passed over. Allocates.
	pub fn read(text: &str) -> Result<Self, Unread> {
		let mut lines = (text.lines())
			.map(|line| line.trim_start_matches(['>', ' ', '\t']).trim_end())
			.filter(|line| !line.is_empty());
		// One kept before there were these lines around it is all there is.
		let whole = match lines.find(|line| [BEGIN, FIRST_LINE].contains(line)) {
			None => return Err(Unread::Missing),
			Some(line) => line == FIRST_LINE,
		};
		if !whole && lines.next() != Some(FIRST_LINE) {
			return Err(Unread::Damaged);
		}
		Self::read_lines(lines, whole).ok_or(Unread::Damaged)
	}

	/// The rest, after the first line, to the last: the end of the text if
	/// it's the `whole` of it.
	fn read_lines<'a>(mut lines: impl Iterator<Item = &'a str>, whole: bool) -> Option<Self> {
		let hex = crate::aux_console::hex;
		let hash = hex(lines.next()?.strip_prefix("hash ")?)?;
		let (height, id) = lines.next()?.strip_prefix("block ")?.split_once(' ')?;
		let block = (hex(id)?, height.parse().ok()?);
		let mut paths: Vec<(Position, Vec<Hash>)> = Vec::new();
		loop {
			let line = match lines.next() {
				Some(END) => break,
				None if whole => break,
				line => line?,
			};
			if let Some(at) = line.strip_prefix("leaf ") {
				let (depth, index) = at.split_once(' ')?;
				let at = Position::new(depth.parse().ok()?, index.parse().ok()?)?;
				if paths.len() == TREES {
					return None;
				}
				paths.push((at, Vec::new()));
			} else {
				let (_, beside) = paths.last_mut()?;
				beside.push(hex(line.strip_prefix("beside ")?)?);
			}
		}
		let full = |(at, beside): &(Position, Vec<Hash>)| beside.len() == usize::from(at.depth);
		(!paths.is_empty() && paths.iter().all(full)).then_some(Self { hash, block, paths })
	}
}

/// The stamp in the file at `path`: or why there's none. Allocates.
pub fn read_file(path: &Path) -> io::Result<Result<Stamp, Unread>> {
	let mut bytes = Vec::new();
	fs::File::open(path)?.take(MOST).read_to_end(&mut bytes)?;
	Ok(Stamp::read(&String::from_utf8_lossy(&bytes)))
}

/// Saves `proof` at `path`, in place of nothing but another proof: or why
/// it isn't.
pub fn save_proof(path: &Path, proof: &str) -> Result<(), String> {
	if platform::exists(path) && !matches!(read_file(path), Ok(Ok(_) | Err(Unread::Damaged))) {
		return Err(format!(
			"'{}' is there already, and isn't a proof: nothing's saved",
			path.display()
		));
	}
	save(path, proof).map_err(|e| format!("'{}' couldn't be written: {e}", path.display()))
}

fn save(path: &Path, text: &str) -> io::Result<()> {
	filing::write_whole(path, &filing::beside(path), text.as_bytes())
}

/// The stamps made here, each kept for good in the data dir's `stamps/`
/// (`HASH.stamp`).
pub struct Stamps {
	dir: PathBuf,
	/// Those seen to be written: each document, and its block.
	written: Vec<(Hash, Hash)>,
	/// Those to be written; and those the files thread has, to write.
	new: Vec<Stamp>,
	writing: Vec<(Hash, Hash)>,
}

/// Stamps to be written, and where.
pub struct Batch {
	dir: PathBuf,
	stamps: Vec<Stamp>,
}

impl Batch {
	/// Writes each, in place of the one of its document before: whether it is. Waits for
	/// the disk.
	pub fn write(self) -> Vec<(Stamp, Result<(), Error>)> {
		let written = |stamp: &Stamp| {
			let path = path_of(&self.dir, &stamp.hash);
			save(&path, &stamp.text()).map_err(|e| io_error(&e))
		};
		(self.stamps.into_iter())
			.map(|stamp| {
				let wrote = written(&stamp);
				(stamp, wrote)
			})
			.collect()
	}
}

/// Where in `dir` the stamp of the document `hash` is.
fn path_of(dir: &Path, hash: &Hash) -> PathBuf {
	dir.join(format!("{}.stamp", Hex(hash)))
}

impl Stamps {
	pub fn open(data_dir: &Path) -> Result<Self, Error> {
		let dir = data_dir.join(DIR);
		fs::create_dir_all(&dir).map_err(|e| io_error(&e))?;
		Ok(Self {
			dir,
			written: Vec::new(),
			new: Vec::new(),
			writing: Vec::new(),
		})
	}

	pub fn dir(&self) -> &Path {
		&self.dir
	}

	/// The stamp made here of the document `hash`, if there's one.
	pub fn get(&self, hash: &Hash) -> Option<Stamp> {
		let stamp = read_file(&path_of(&self.dir, hash)).ok()?.ok()?;
		(stamp.hash == *hash).then_some(stamp)
	}

	/// Whether the stamp of the document `hash` in the block `id` is
	/// written.
	pub fn has(&mut self, hash: &Hash, id: &Hash) -> bool {
		if self.written.contains(&(*hash, *id)) {
			return true;
		}
		let has = self.get(hash).is_some_and(|stamp| stamp.block.0 == *id);
		if has {
			self.written.push((*hash, *id));
		}
		has
	}

	/// No longer remembers the document `hash`'s was written: it's read
	/// from the disk if it's asked again.
	pub fn settled(&mut self, hash: &Hash) {
		self.written.retain(|(written, _)| written != hash);
	}

	/// Whether that one's written, or about to be.
	pub fn is_kept(&mut self, hash: &Hash, id: &Hash) -> bool {
		let new = |stamp: &Stamp| (stamp.hash, stamp.block.0) == (*hash, *id);
		self.writing.contains(&(*hash, *id)) || self.new.iter().any(new) || self.has(hash, id)
	}

	/// `stamp` is to be written, in place of the document's one before.
	pub fn keep(&mut self, stamp: Stamp) {
		self.new.push(stamp);
	}

	/// Those to be written now: none while others are ([`Stamps::wrote`]).
	pub fn batch(&mut self) -> Option<Batch> {
		if self.new.is_empty() || !self.writing.is_empty() {
			return None;
		}
		let stamps = std::mem::take(&mut self.new);
		(self.writing).extend(stamps.iter().map(|stamp| (stamp.hash, stamp.block.0)));
		Some(Batch {
			dir: self.dir.clone(),
			stamps,
		})
	}

	/// What was being written is, but for what couldn't be.
	pub fn wrote(&mut self, stamps: &[(Stamp, Result<(), Error>)]) {
		self.writing.clear();
		for (stamp, wrote) in stamps {
			if wrote.is_ok() {
				self.written.retain(|(hash, _)| *hash != stamp.hash);
				self.written.push((stamp.hash, stamp.block.0));
			}
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::aux_tree::Leaf;
	use crate::test_support::temp_dir;

	fn at(depth: u8, index: u32) -> Position {
		Position::new(depth, index).unwrap()
	}

	/// A tree of `leaves`, the one at `of`'s path in it, and its root.
	fn tree(leaves: &[(Position, u8)], of: Position) -> ((Position, Vec<Hash>), Hash) {
		let mut leaves: Vec<Leaf> = (leaves.iter())
			.map(|&(at, value)| Leaf {
				at,
				value: [value; 32],
			})
			.collect();
		aux_tree::sort(&mut leaves);
		((of, aux_tree::proof(&leaves, of)), aux_tree::root(&leaves))
	}

	fn stamp() -> (Stamp, Hash) {
		let leaves = [(at(4, 0), 1), (at(5, 30), 2), (at(5, 31), 3)];
		let (path, aux) = tree(&leaves, at(5, 31));
		let stamp = Stamp {
			hash: [3; 32],
			block: ([9; 32], 77),
			paths: vec![path],
		};
		(stamp, aux)
	}

	#[test]
	fn a_stamp_is_read_as_written_and_holds_for_its_block_alone() {
		let (stamp, aux) = stamp();
		assert!(stamp.holds(&aux) && !stamp.holds(&[0; 32]));
		let text = stamp.text();
		assert!(text.starts_with("---Begin stamp proof---\n"));
		assert!(text.ends_with("---End stamp proof---\n"));
		assert!(text.lines().all(|line| line.len() < 78));
		assert_eq!(Stamp::read(&text), Ok(stamp.clone()));
		// Any line gone: no stamp.
		for (line, _) in text.lines().enumerate() {
			let less: Vec<&str> = (text.lines().enumerate())
				.filter(|(k, _)| *k != line)
				.map(|(_, line)| line)
				.collect();
			let read = Stamp::read(&less.join("\n"));
			// Without the line it begins with, it's one as they were kept,
			// which its last line is no part of.
			assert!(
				read.is_err() || (line == 0 && read == Ok(stamp.clone())),
				"{line}"
			);
		}
		let damaged = |from: &str, to: &str| Stamp::read(&text.replace(from, to));
		assert_eq!(damaged("leaf 5 31", "leaf 5 32"), Err(Unread::Damaged));
		assert_eq!(damaged("leaf 5 31", "leaf 4 15"), Err(Unread::Damaged));
		assert_eq!(damaged("leaf 5 31\n", ""), Err(Unread::Damaged));
		for (from, to) in [
			("hash ", "hash x"),
			("block 77", "block x"),
			("block 77 ", "block 77"),
			("block 77 0", "block 77 x"),
			("leaf 5 31", "leaf 5"),
			("leaf 5 31", "leaf x 31"),
			("leaf 5 31", "leaf 5 x"),
			("beside ", "beside x"),
		] {
			assert_eq!(damaged(from, to), Err(Unread::Damaged), "{to}");
		}
		let more = format!("beside {}\n---End", Hex(&[0; 32]));
		assert_eq!(damaged("---End", &more), Err(Unread::Damaged));
		assert_eq!(damaged("---End", "more\n---End"), Err(Unread::Damaged));
		assert!(!damaged("leaf 5 31", "leaf 5 30").unwrap().holds(&aux));
		assert_eq!(Stamp::read("nothing\nhere"), Err(Unread::Missing));
	}

	#[test]
	fn a_stamp_is_found_in_a_mail_and_as_it_was_kept_before() {
		let (stamp, _) = stamp();
		let text = stamp.text();
		let mail = format!("Hello,\nhere it is:\n\n{text}\nBye\nhash of nothing\n");
		assert_eq!(Stamp::read(&mail), Ok(stamp.clone()));
		let quoted: String = mail.lines().map(|line| format!(">> {line} \r\n")).collect();
		assert_eq!(Stamp::read(&quoted), Ok(stamp.clone()));
		let bare = text.replace("---Begin stamp proof---\n", "");
		let bare = bare.replace("---End stamp proof---\n", "");
		assert_eq!(Stamp::read(&bare), Ok(stamp));
	}

	#[test]
	fn a_document_among_many_is_proven_by_the_one_leaf_of_them_all() {
		let (mine, root) = tree(&[(at(3, 1), 7), (at(3, 2), 8), (at(1, 1), 9)], at(3, 2));
		let mut leaves = [
			Leaf {
				at: at(4, 15),
				value: root,
			},
			Leaf {
				at: at(4, 0),
				value: [1; 32],
			},
		];
		aux_tree::sort(&mut leaves);
		let aux = aux_tree::root(&leaves);
		let stamp = Stamp {
			hash: [8; 32],
			block: ([9; 32], 77),
			paths: vec![
				mine.clone(),
				(at(4, 15), aux_tree::proof(&leaves, at(4, 15))),
			],
		};
		assert!(stamp.holds(&aux));
		assert_eq!(Stamp::read(&stamp.text()), Ok(stamp.clone()));
		// Not another's hash, nor either path alone.
		let mut other = stamp.clone();
		other.hash = [7; 32];
		assert!(!other.holds(&aux));
		for k in 0..2 {
			let mut less = stamp.clone();
			less.paths.remove(k);
			assert!(!less.holds(&aux));
		}
		let none = Stamp {
			paths: Vec::new(),
			hash: aux,
			..stamp.clone()
		};
		assert!(!none.holds(&aux));
		// As many trees as there may be, and one more.
		let mut many = stamp;
		many.paths = vec![mine; TREES];
		assert_eq!(Stamp::read(&many.text()), Ok(many.clone()));
		many.paths.push(many.paths[0].clone());
		assert_eq!(Stamp::read(&many.text()), Err(Unread::Damaged));
	}

	#[test]
	fn a_stamp_is_kept_and_its_proof_saved_over_nothing_but_a_proof() {
		let dir = temp_dir("stamps");
		let (stamp, _) = stamp();
		let mut stamps = Stamps::open(&dir).unwrap();
		assert!(!stamps.is_kept(&stamp.hash, &stamp.block.0));
		assert!(stamps.batch().is_none());
		// Known to be on its way from when it's to be kept, and to be written once it is.
		stamps.keep(stamp.clone());
		assert!(stamps.is_kept(&stamp.hash, &stamp.block.0));
		let batch = stamps.batch().unwrap();
		assert!(stamps.is_kept(&stamp.hash, &stamp.block.0));
		assert!(!stamps.has(&stamp.hash, &stamp.block.0));
		let wrote = batch.write();
		assert_eq!((wrote.len(), &wrote[0].0), (1, &stamp));
		stamps.wrote(&wrote);
		assert!(stamps.has(&stamp.hash, &stamp.block.0));
		assert_eq!(stamps.get(&stamp.hash), Some(stamp.clone()));
		let again = Stamp {
			block: ([8; 32], 78),
			..stamp.clone()
		};
		stamps.keep(again.clone());
		let batch = stamps.batch().unwrap();
		// One batch at a time: what comes meanwhile goes with the next. One that can't be
		// written isn't kept.
		let other = Stamp {
			hash: [5; 32],
			..stamp.clone()
		};
		stamps.keep(other.clone());
		assert!(stamps.batch().is_none());
		stamps.wrote(&batch.write());
		let batch = stamps.batch().unwrap();
		fs::create_dir(filing::beside(&path_of(stamps.dir(), &other.hash))).unwrap();
		let wrote = batch.write();
		assert!(wrote[0].1.is_err());
		stamps.wrote(&wrote);
		assert!(!stamps.is_kept(&other.hash, &other.block.0) && stamps.batch().is_none());
		assert_eq!(stamps.get(&stamp.hash), Some(again.clone()));
		assert!(!stamps.has(&stamp.hash, &stamp.block.0));
		// Known to be written as it's opened again.
		let mut stamps = Stamps::open(&dir).unwrap();
		assert!(stamps.has(&stamp.hash, &again.block.0));
		assert!(!stamps.has(&stamp.hash, &stamp.block.0));
		stamps.settled(&stamp.hash);
		assert!(stamps.has(&stamp.hash, &again.block.0));
		// Another's in its place is none of its own.
		let [from, to] = [&stamp.hash, &[4; 32]].map(|hash| path_of(stamps.dir(), hash));
		fs::copy(from, to).unwrap();
		assert_eq!(stamps.get(&[4; 32]), None);
		// A proof saved: over a proof, whole or not, and nothing else.
		let path = dir.join("a.proof");
		save_proof(&path, &stamp.text()).unwrap();
		save_proof(&path, &again.text()).unwrap();
		assert_eq!(read_file(&path).unwrap(), Ok(again.clone()));
		fs::write(&path, &again.text()[..100]).unwrap();
		save_proof(&path, &again.text()).unwrap();
		fs::write(&path, "mine").unwrap();
		assert!(
			save_proof(&path, &again.text())
				.unwrap_err()
				.contains("isn't a proof")
		);
		assert_eq!(fs::read_to_string(&path).unwrap(), "mine");
		assert!(save_proof(&dir, &again.text()).is_err());
		assert!(save_proof(&dir.join("no").join("a.proof"), "").is_err());
		fs::remove_dir_all(&dir).unwrap();
	}
}
