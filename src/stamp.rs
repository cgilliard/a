//! Timestamps (`stamp`, `verify`): proof that a document was there by the
//! time a block was made. See `docs/aux-leaves.md`.
//!
//! The document's hash is a once leaf of a block of ours, under
//! [`BRANCH`]; nothing else of it leaves the machine. Once the block's the
//! chain's, its stamp is written: where the leaf is, the hashes beside its
//! path, and the block. With that and the block's header, which every node
//! keeps, anyone can check it, and nobody has to keep anything for it.
//!
//! The branch is these commands' convention, so that stamps and published
//! files keep off each other's path. A stamp says where its leaf is, so one
//! made anywhere in the tree checks out.

use crate::aux_tree::{self, Position};
use crate::domain::Hash;
use crate::error::{Code, Error};
use crate::mining::Hex;
use crate::platform;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

/// Where stamps go, by convention.
pub const BRANCH: Position = Position {
	depth: 4,
	index: 15,
};

/// The stamps' directory, in the data dir.
pub const DIR: &str = "stamps";
const FIRST_LINE: &str = "tabminer stamp 1";
/// The most bytes of a stamp's file: 32 hashes beside the path, and more
/// than what's around them.
pub const MOST: u64 = 4096;

/// A document's stamp.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stamp {
	/// The document's plain BLAKE3 hash: the leaf's value.
	pub hash: Hash,
	/// The block, and its height.
	pub block: (Hash, u32),
	pub at: Position,
	/// The hashes beside the leaf's path, from it up.
	pub beside: Vec<Hash>,
}

impl Stamp {
	/// Whether the block with `aux` in its header has the leaf.
	pub fn holds(&self, aux: &Hash) -> bool {
		aux_tree::verify(&self.hash, self.at, &self.beside, aux)
	}

	/// As it's written: lines of text. Allocates.
	pub fn text(&self) -> String {
		let mut out = format!(
			"{FIRST_LINE}\nhash {}\nblock {} {}\nleaf {} {}\n",
			Hex(&self.hash),
			self.block.1,
			Hex(&self.block.0),
			self.at.depth,
			self.at.index
		);
		for hash in &self.beside {
			let _ = writeln!(out, "beside {}", Hex(hash));
		}
		out
	}

	/// The stamp `text` is, if it's one. Allocates.
	pub fn read(text: &str) -> Option<Self> {
		let hex = crate::aux_console::hex;
		let mut lines = text.lines();
		if lines.next()? != FIRST_LINE {
			return None;
		}
		let hash = hex(lines.next()?.strip_prefix("hash ")?)?;
		let (height, id) = lines.next()?.strip_prefix("block ")?.split_once(' ')?;
		let block = (hex(id)?, height.parse().ok()?);
		let (depth, index) = lines.next()?.strip_prefix("leaf ")?.split_once(' ')?;
		let at = Position::new(depth.parse().ok()?, index.parse().ok()?)?;
		let mut beside = Vec::new();
		for line in lines {
			beside.push(hex(line.strip_prefix("beside ")?)?);
		}
		(beside.len() == usize::from(at.depth)).then_some(Self {
			hash,
			block,
			at,
			beside,
		})
	}
}

/// The stamp in the file at `path`: `None` if there's no file, or it isn't
/// one. Allocates.
pub fn read_file(path: &Path) -> Option<Stamp> {
	if fs::metadata(path).ok()?.len() > MOST {
		return None;
	}
	Stamp::read(&fs::read_to_string(path).ok()?)
}

/// The stamp's file beside the document at `path`: `NAME.stamp`.
pub fn beside(path: &Path) -> PathBuf {
	let mut name = path.as_os_str().to_owned();
	name.push(".stamp");
	name.into()
}

fn save(path: &Path, text: &str) -> io::Result<()> {
	let mut tmp = path.as_os_str().to_owned();
	tmp.push(".tmp");
	let tmp = PathBuf::from(tmp);
	let saved = platform::create(&tmp)
		.and_then(|mut file| {
			file.write_all(text.as_bytes())
				.and_then(|()| file.sync_all())
		})
		.and_then(|()| platform::rename(&tmp, path));
	if saved.is_err() {
		let _ = fs::remove_file(&tmp);
	}
	saved
}

fn io_error(e: &io::Error) -> Error {
	Error::new(Code::UnknownIOError {
		kind: e.kind(),
		errno: e.raw_os_error(),
	})
}

/// The stamps made here, each kept for good in the data dir's `stamps/`
/// (`HASH.stamp`), and where the document was (`HASH.to`), if it's known,
/// for a copy beside it.
pub struct Stamps {
	dir: PathBuf,
	/// Those seen to be written: each document, and its block.
	written: Vec<(Hash, Hash)>,
}

impl Stamps {
	pub fn open(data_dir: &Path) -> Result<Self, Error> {
		let dir = data_dir.join(DIR);
		fs::create_dir_all(&dir).map_err(|e| io_error(&e))?;
		Ok(Self {
			dir,
			written: Vec::new(),
		})
	}

	pub fn dir(&self) -> &Path {
		&self.dir
	}

	fn path(&self, hash: &Hash, kind: &str) -> PathBuf {
		self.dir.join(format!("{}.{kind}", Hex(hash)))
	}

	/// The document `hash` is at `path`: its stamp is to be put beside it.
	pub fn is_at(&self, hash: &Hash, path: &str) -> Result<(), Error> {
		save(&self.path(hash, "to"), path).map_err(|e| io_error(&e))
	}

	/// The stamp made here of the document `hash`, if there's one.
	pub fn get(&self, hash: &Hash) -> Option<Stamp> {
		read_file(&self.path(hash, "stamp")).filter(|stamp| stamp.hash == *hash)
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

	/// Writes `stamp`, and a copy beside its document, unless what's there
	/// isn't a stamp: where to look for it, the copy if there is one.
	pub fn write(&mut self, stamp: &Stamp) -> Result<PathBuf, Error> {
		let path = self.path(&stamp.hash, "stamp");
		let text = stamp.text();
		save(&path, &text).map_err(|e| io_error(&e))?;
		self.written.retain(|(hash, _)| *hash != stamp.hash);
		self.written.push((stamp.hash, stamp.block.0));
		let Ok(document) = fs::read_to_string(self.path(&stamp.hash, "to")) else {
			return Ok(path);
		};
		let copy = beside(Path::new(&document));
		let free = !platform::exists(&copy) || read_file(&copy).is_some();
		match free && save(&copy, &text).is_ok() {
			true => Ok(copy),
			false => Ok(path),
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::aux_tree::Leaf;
	use crate::test_support::temp_dir;

	fn stamp() -> (Stamp, Hash) {
		let at = |depth, index| Position::new(depth, index).unwrap();
		let mut leaves = [
			Leaf {
				at: at(4, 0),
				value: [1; 32],
			},
			Leaf {
				at: at(5, 30),
				value: [2; 32],
			},
			Leaf {
				at: at(5, 31),
				value: [3; 32],
			},
		];
		aux_tree::sort(&mut leaves);
		let stamp = Stamp {
			hash: [3; 32],
			block: ([9; 32], 77),
			at: at(5, 31),
			beside: aux_tree::proof(&leaves, at(5, 31)),
		};
		(stamp, aux_tree::root(&leaves))
	}

	#[test]
	fn a_stamp_is_read_as_written_and_holds_for_its_block_alone() {
		let (stamp, aux) = stamp();
		assert!(stamp.holds(&aux) && !stamp.holds(&[0; 32]));
		let text = stamp.text();
		let read = Stamp::read(&text).unwrap();
		assert_eq!(read, stamp);
		// Any change to what it says: no stamp, or one that doesn't hold.
		for (line, _) in text.lines().enumerate() {
			let less: Vec<&str> = (text.lines().enumerate())
				.filter(|(k, _)| *k != line)
				.map(|(_, line)| line)
				.collect();
			assert_eq!(Stamp::read(&less.join("\n")), None, "{line}");
		}
		assert_eq!(Stamp::read(&format!("{text}more\n")), None);
		assert_eq!(Stamp::read(&text.replace("leaf 5 31", "leaf 5 32")), None);
		let moved = Stamp::read(&text.replace("leaf 5 31", "leaf 5 30")).unwrap();
		assert!(!moved.holds(&aux));
		// The deepest there can be fits.
		let deepest = Stamp {
			at: Position::new(32, u32::MAX).unwrap(),
			beside: vec![[7; 32]; 32],
			block: ([9; 32], u32::MAX),
			..stamp
		};
		assert!(deepest.text().len() as u64 <= MOST);
	}

	#[test]
	fn a_stamp_is_kept_and_put_beside_its_document_over_nothing_but_a_stamp() {
		let dir = temp_dir("stamps");
		let (stamp, _) = stamp();
		let mut stamps = Stamps::open(&dir).unwrap();
		assert!(!stamps.has(&stamp.hash, &stamp.block.0));
		// Where the document is isn't known: in the data dir alone.
		let kept = dir.join(DIR).join(format!("{}.stamp", Hex(&stamp.hash)));
		assert_eq!(stamps.write(&stamp).unwrap(), kept);
		assert_eq!(stamps.get(&stamp.hash), Some(stamp.clone()));
		// Known: beside it too, and in place of a stamp there.
		let document = dir.join("a document.pdf");
		stamps
			.is_at(&stamp.hash, &document.display().to_string())
			.unwrap();
		let copy = dir.join("a document.pdf.stamp");
		assert_eq!(stamps.write(&stamp).unwrap(), copy);
		let again = Stamp {
			block: ([8; 32], 78),
			..stamp.clone()
		};
		assert_eq!(stamps.write(&again).unwrap(), copy);
		assert_eq!(read_file(&copy), Some(again.clone()));
		assert!(!stamps.has(&stamp.hash, &stamp.block.0));
		// Something else there is left alone; as is one where it can't go.
		fs::write(&copy, "mine").unwrap();
		assert_eq!(stamps.write(&stamp).unwrap(), kept);
		assert_eq!(fs::read_to_string(&copy).unwrap(), "mine");
		let nowhere = dir.join("not").join("there").display().to_string();
		stamps.is_at(&stamp.hash, &nowhere).unwrap();
		assert_eq!(stamps.write(&stamp).unwrap(), kept);
		// Known to be written as it's opened again.
		let mut stamps = Stamps::open(&dir).unwrap();
		assert!(stamps.has(&stamp.hash, &stamp.block.0));
		assert!(!stamps.has(&stamp.hash, &again.block.0));
		stamps.settled(&stamp.hash);
		assert!(stamps.has(&stamp.hash, &stamp.block.0));
		fs::remove_dir_all(&dir).unwrap();
	}
}
