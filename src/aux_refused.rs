//! The files the operator refused (`file refuse`), by their hashes: they aren't held,
//! fetched or served till that's taken back (`file allow`). Nodes hold what strangers
//! publish, so an operator can say no to one file without giving up the place it's named
//! at. See `docs/aux-leaves.md`, "Followed by default".
//!
//! They're kept in a file of their own, written before the index of the files held: if the
//! node stops between the two, what's refused is let go of as it starts.

use crate::domain::Hash;
use crate::error::{Code, Error};
use crate::filing::{Page, Small, io_error};
use crate::platform;
use std::fs;
use std::path::Path;

/// The file's name, in the data dir.
pub const FILE: &str = "refused_files.dat";
const VERSION: u8 = 1;

pub struct Refused {
	page: Page,
	/// In order.
	hashes: Vec<Hash>,
}

impl Refused {
	/// Those kept in `dir`. Allocates: made once.
	pub fn open(dir: &Path) -> Result<Self, Error> {
		let path = dir.join(FILE);
		let mut hashes = Vec::new();
		if platform::exists(&path) {
			let bytes = fs::read(&path).map_err(|e| io_error(&e))?;
			hashes = decode(&bytes).ok_or(Error::new(Code::RefusedFilesCorrupt))?;
		}
		Ok(Self {
			page: Page::new(&path),
			hashes,
		})
	}

	pub fn has(&self, hash: &Hash) -> bool {
		self.hashes.binary_search(hash).is_ok()
	}

	/// All of them, in order.
	pub fn all(&self) -> &[Hash] {
		&self.hashes
	}

	/// The file `hash` is refused from now on: whether it wasn't.
	pub fn add(&mut self, hash: &Hash) -> bool {
		let Err(k) = self.hashes.binary_search(hash) else {
			return false;
		};
		self.hashes.insert(k, *hash);
		self.page.change();
		true
	}

	/// It's refused no longer: whether it was.
	pub fn remove(&mut self, hash: &Hash) -> bool {
		let Ok(k) = self.hashes.binary_search(hash) else {
			return false;
		};
		self.hashes.remove(k);
		self.page.change();
		true
	}
}

impl Small for Refused {
	fn page(&self) -> &Page {
		&self.page
	}

	fn page_mut(&mut self) -> &mut Page {
		&mut self.page
	}

	fn write_out(&mut self, out: &mut Vec<u8>) {
		out.push(VERSION);
		out.extend_from_slice(self.hashes.as_flattened());
	}
}

fn decode(bytes: &[u8]) -> Option<Vec<Hash>> {
	let (&VERSION, rest) = bytes.split_first()? else {
		return None;
	};
	let (hashes, tail) = rest.as_chunks::<32>();
	(tail.is_empty() && hashes.is_sorted_by(|a, b| a < b)).then(|| hashes.to_vec())
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::temp_dir;

	#[test]
	fn whats_refused_is_kept_till_its_allowed() {
		let dir = temp_dir("aux-refused");
		let mut refused = Refused::open(&dir).unwrap();
		assert!(refused.all().is_empty() && !refused.has(&[1; 32]));
		assert!(refused.add(&[3; 32]) && refused.add(&[1; 32]) && refused.add(&[2; 32]));
		assert!(!refused.add(&[1; 32]));
		refused.save().unwrap();
		let mut again = Refused::open(&dir).unwrap();
		assert_eq!(again.all(), [[1; 32], [2; 32], [3; 32]]);
		assert!(again.has(&[2; 32]) && !again.has(&[4; 32]));
		assert!(!again.add(&[2; 32]) && !again.remove(&[4; 32]));
		assert!(!again.page().is_changed());
		assert!(again.remove(&[2; 32]) && !again.has(&[2; 32]));
		assert!(again.page().is_changed());
		again.save().unwrap();
		assert_eq!(Refused::open(&dir).unwrap().all(), [[1; 32], [3; 32]]);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_list_that_isnt_ours_is_refused() {
		let dir = temp_dir("aux-refused-damaged");
		let mut refused = Refused::open(&dir).unwrap();
		refused.add(&[1; 32]);
		refused.add(&[2; 32]);
		refused.save().unwrap();
		let good = fs::read(dir.join(FILE)).unwrap();
		let opens = |bytes: &[u8]| {
			fs::write(dir.join(FILE), bytes).unwrap();
			Refused::open(&dir).map(|refused| refused.all().len())
		};
		assert_eq!(opens(&good).unwrap(), 2);
		let twice = [&good[..33], &good[1..33]].concat();
		let turned = [&good[..1], &good[33..], &good[1..33]].concat();
		let other = [&[2], &good[1..]].concat();
		for bad in [&[][..], &good[..64], &twice, &turned, &other] {
			let code = opens(bad).err().map(|e| e.code().clone());
			assert_eq!(code, Some(Code::RefusedFilesCorrupt));
		}
		fs::remove_dir_all(&dir).unwrap();
	}
}
