//! Signed transactions for a log. A signature takes a quarter of a second to
//! make, so they're made on all processors, and can be kept in a file and
//! used again: the same transaction by the same key has the same one.

use std::collections::HashMap;
use std::fs::{File, OpenOptions};
use std::io::{self, Read, Write};
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::mpsc::channel;
use std::thread;
use tabminer::blake3;
use tabminer::domain::Hash;
use tabminer::network::MAIN;
use tabminer::sphincs::{SIGNATURE_SIZE, SecretKey};
use tabminer::transaction::{Address, Draft, Transaction};

type Signature = [u8; SIGNATURE_SIZE];

/// A signature, as kept: after the commitment it's of.
const KEPT: usize = 32 + SIGNATURE_SIZE;

/// A key, and what it has signed.
pub struct Signer {
	key: SecretKey,
	pub address: Address,
	/// How many sign at once.
	threads: usize,
	known: HashMap<Hash, Box<Signature>>,
	/// Where what's new is kept too.
	file: Option<File>,
	/// How many weren't known.
	pub made: usize,
}

impl Signer {
	/// The key made from `seed`.
	pub fn new(seed: u64, threads: usize) -> Self {
		let half = |which: &[u8]| {
			let hash = blake3::hash(&[b"a load test's key", which, &seed.to_le_bytes()].concat());
			*hash.first_chunk().expect("16 of 32 bytes")
		};
		let key = SecretKey::from_seeds(half(b"1"), half(b"2"), half(b"3"));
		Self {
			address: key.public_key().to_bytes(),
			key,
			threads,
			known: HashMap::new(),
			file: None,
			made: 0,
		}
	}

	/// Uses the signatures in the file `path`, and puts what's new there. It's
	/// made if there's none.
	pub fn keep(&mut self, path: &Path) -> io::Result<()> {
		let mut options = OpenOptions::new();
		let options = options.read(true).append(true).create(true);
		let mut file = options.open(path)?;
		let mut bytes = Vec::new();
		file.read_to_end(&mut bytes)?;
		let (all, rest) = bytes.as_chunks::<KEPT>();
		// (Of one that was being written as the program was stopped.)
		file.set_len((bytes.len() - rest.len()) as u64)?;
		for one in all {
			let (commitment, signature) = one.split_first_chunk().expect("32 bytes");
			let signature = Box::new(*signature.first_chunk().expect("the rest"));
			self.known.insert(*commitment, signature);
		}
		self.file = Some(file);
		Ok(())
	}

	/// The transactions `drafts`, each of which is for this key alone to sign,
	/// signed.
	pub fn sign(&mut self, mut drafts: Vec<Draft>) -> io::Result<Vec<Vec<u8>>> {
		let commitment = |draft: &Draft| read(draft.as_bytes()).commitment(&MAIN);
		let new: Vec<usize> = (0..drafts.len())
			.filter(|&n| !self.known.contains_key(&commitment(&drafts[n])))
			.collect();
		self.made += new.len();
		let (sends, signed) = channel();
		let (key, next, known) = (&self.key, AtomicUsize::new(0), &mut self.known);
		thread::scope(|scope| {
			for _ in 0..self.threads.min(new.len()) {
				let (sends, new, next, drafts) = (sends.clone(), &new, &next, &drafts);
				scope.spawn(move || {
					while let Some(&n) = new.get(next.fetch_add(1, Relaxed)) {
						let mut draft = drafts[n].clone();
						assert!(draft.sign(&MAIN, key), "one for this key to sign");
						let signature = *draft.as_bytes().last_chunk().expect("a signature");
						let _ = sends.send((commitment(&draft), Box::new(signature)));
					}
				});
			}
			drop(sends);
			for (commitment, signature) in signed {
				if let Some(file) = &mut self.file {
					file.write_all(&[&commitment[..], &signature[..]].concat())?;
				}
				known.insert(commitment, signature);
			}
			io::Result::Ok(())
		})?;
		let sign = |draft: Draft| {
			let signature = &self.known[&commitment(&draft)];
			let bytes = draft.as_bytes();
			let signed = [&bytes[..bytes.len() - SIGNATURE_SIZE], &signature[..]].concat();
			match read(&signed).verify(&MAIN) {
				Ok(_) => Ok(signed),
				Err(_) => Err(io::Error::other("a signature kept in the file is wrong")),
			}
		};
		drafts.drain(..).map(sign).collect()
	}
}

/// The transaction `bytes`, which were made here.
pub fn read(bytes: &[u8]) -> Transaction<'_> {
	Transaction::read(bytes).expect("a transaction of ours")
}

#[cfg(test)]
mod tests {
	use super::*;
	use std::fs;
	use tabminer::transaction::{Input, output};

	#[test]
	fn whats_signed_is_kept_and_used_again() {
		let name = format!("tabminer-signatures-{}", std::process::id());
		let path = std::env::temp_dir().join(name);
		let _ = fs::remove_file(&path);
		let drafts = |signer: &Signer, count: u64| -> Vec<Draft> {
			let coin = |at| Input::of(at, &output(&signer.address, 900, &[0; 16]));
			let pays = [output(&[7; 32], 800, &[0; 16])];
			let draft = |at| Draft::new(&[(signer.address, coin(at))], &pays).unwrap();
			(0..count).map(draft).collect()
		};
		let begin = || {
			let mut signer = Signer::new(5, 2);
			signer.keep(&path).unwrap();
			signer
		};
		let mut signer = begin();
		let first = signer.sign(drafts(&signer, 2)).unwrap();
		assert_eq!((first.len(), signer.made), (2, 2));
		// In their order, and each of its own.
		for (at, tx) in (0..).zip(&first) {
			assert!(read(tx).verify(&MAIN).is_ok());
			assert_eq!(read(tx).positions().collect::<Vec<_>>(), [at]);
		}
		// The program was stopped as it wrote one: that's no matter.
		let whole = fs::read(&path).unwrap();
		assert_eq!(whole.len(), 2 * KEPT);
		fs::write(&path, [&whole[..], &whole[..100]].concat()).unwrap();
		let mut signer = begin();
		let again = signer.sign(drafts(&signer, 3)).unwrap();
		assert_eq!((&again[..2], signer.made), (&first[..], 1));
		assert_eq!(fs::read(&path).unwrap().len(), 3 * KEPT);
		// None that's wrong is used. (They're in the order they were made in.)
		let mut bad = fs::read(&path).unwrap();
		bad.chunks_mut(KEPT).for_each(|one| one[KEPT - 1] ^= 1);
		fs::write(&path, bad).unwrap();
		let mut signer = begin();
		assert!(signer.sign(drafts(&signer, 1)).is_err());
		fs::remove_file(&path).unwrap();
	}
}
