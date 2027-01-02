//! Room for the path of a file, made once: so files that are named by a hash, as those
//! held and the leaves of blocks are, can be opened without allocating.

use crate::domain::Hash;
use crate::mining::Hex;
use std::fmt;
use std::io::Write;
use std::path::{Path, PathBuf};

/// The most bytes of a name: a hash in hex, and what comes after it.
const NAME: usize = 64 + 16;

/// Where the files of a directory are, one at a time.
pub struct Paths(PathBuf);

impl Paths {
	/// For those in `dir`. Allocates: made once.
	pub fn new(dir: &Path) -> Self {
		let mut path = PathBuf::with_capacity(dir.as_os_str().len() + 1 + NAME);
		path.push(dir);
		// (Any name: it's what the first one takes the place of.)
		path.push("-");
		Self(path)
	}

	/// Where the file is that's named by `hash` in hex, with `end` after it: a few letters
	/// at the most.
	pub fn of(&mut self, hash: &Hash, end: &str) -> &Path {
		self.named(format_args!("{}{end}", Hex(hash)))
	}

	/// Where the one named so is: at most [`NAME`] bytes.
	pub fn named(&mut self, name: fmt::Arguments) -> &Path {
		let args = name;
		let mut name = [0; NAME];
		let mut rest = &mut name[..];
		rest.write_fmt(args).expect("a short name");
		let len = NAME - rest.len();
		let name = str::from_utf8(&name[..len]).expect("letters and digits");
		self.0.set_file_name(name);
		&self.0
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::allocations_during;

	#[test]
	fn a_path_is_as_joined_and_takes_no_memory() {
		let hash: Hash = std::array::from_fn(|k| k as u8 * 7);
		for dir in [Path::new("data"), &std::env::temp_dir().join("of a node")] {
			let mut paths = Paths::new(dir);
			for end in [".leaves", "", ".tree.part", ".tree"] {
				let whole = dir.join(format!("{}{end}", Hex(&hash)));
				let mut is = false;
				let used = allocations_during(|| is = paths.of(&hash, end) == whole);
				assert!(is && used == 0, "{whole:?}: {used}");
			}
		}
	}

	#[test]
	#[should_panic(expected = "a short name")]
	fn a_long_name_has_no_room() {
		Paths::new(Path::new("data")).of(&[1; 32], ".a-long-end-of-it");
	}
}
