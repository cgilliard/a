//! Blocks of the dev network for a log: all as a node would make them, but
//! for the proof, which is of nothing (so the node is to be told
//! `--no-proofs`). They're the same each time, their times too.

use crate::traffic::Id;
use std::fs::{self, File};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use tabminer::block_check::{Rules, Tip as Before, check};
use tabminer::chained::{Chained, main_nodes};
use tabminer::domain::Hash;
use tabminer::header::{Header, MEDIAN};
use tabminer::mine::{Making, Miner, search};
use tabminer::network::MAIN;
use tabminer::packet::{self, MAX_PACKET_SIZE, MAX_SECTIONS, SECTION_HASH};
use tabminer::store::{self, Store};
use tabminer::transaction::{Address, Signed};
use tabminer::{block_bytes, dev, state};

/// How many bytes a block's proof is, as `src/mining.rs` of the node has it.
const PROOF: usize = 419_000;
/// The first block's time is a year after the network began, and each other's
/// this long after the one before: well behind, so the work stays the least.
const YEAR: u64 = 365 * 24 * 3600;
const APART: u64 = 60;

/// A block, and what a `TIP` says of it besides.
pub struct Block {
	pub header: Header,
	pub bytes: Vec<u8>,
	next: u64,
	work: u64,
}

impl Block {
	pub fn id(&self) -> Hash {
		self.header.id()
	}

	/// The `TIP` that tells of it, to whoever has the number `to`.
	pub fn tip(&self, to: Id) -> Vec<u8> {
		let mut hashes = [[0; SECTION_HASH]; MAX_SECTIONS];
		let tip = packet::Tip {
			header: self.header,
			len: self.bytes.len(),
			next: self.next,
			work: self.work,
			hashes: packet::section_hashes(&self.bytes, &mut hashes),
		};
		let mut out = [0; MAX_PACKET_SIZE];
		let len = packet::tip(to, &tip, &mut out);
		out[..len].to_vec()
	}
}

/// A chain, in a directory of its own while it's made.
pub struct Chain {
	/// (Before the directory, so its files are closed when that goes.)
	store: Store<File>,
	_dir: TempDir,
	rules: Rules,
	miner: Miner,
	/// The proof of nothing.
	chained: Chained,
	/// Whom the rewards go to.
	to: Address,
	time: u64,
}

fn said(error: impl std::fmt::Display) -> String {
	error.to_string()
}

struct TempDir(PathBuf);

impl Drop for TempDir {
	fn drop(&mut self) {
		let _ = fs::remove_dir_all(&self.0);
	}
}

impl Chain {
	/// The dev network's, with no block yet, whose rewards go to `to`. No
	/// block of it is to spend and make more than `changes` outputs.
	pub fn new(to: Address, changes: usize) -> Result<Self, String> {
		static MADE: AtomicU32 = AtomicU32::new(0);
		let name = format!(
			"tabminer-make-{}-{}",
			std::process::id(),
			MADE.fetch_add(1, Relaxed)
		);
		let dir = TempDir(std::env::temp_dir().join(name));
		fs::create_dir_all(&dir.0).map_err(said)?;
		let genesis = dev::of(0);
		let rules = genesis.rules();
		let mut chained = Chained::of(&main_nodes());
		chained.name = Some(*b"tabminer: a block with no proof.");
		Ok(Self {
			store: store::open(&dir.0, &genesis.first(), &rules).map_err(said)?,
			_dir: dir,
			rules,
			miner: Miner::new(MAIN, changes),
			chained,
			to,
			time: genesis.began + YEAR,
		})
	}

	/// The position of the first output that the next block makes.
	pub fn next(&self) -> u64 {
		self.store.state().next_position()
	}

	/// The height of the last block.
	pub fn height(&self) -> u32 {
		self.store.tip().height
	}

	/// The next block, of `transactions` and the reward: checked, and the
	/// chain's from now on.
	pub fn block(&mut self, transactions: &[Signed]) -> Result<Block, String> {
		let mut times = [0; MEDIAN];
		let known = self.store.times(&mut times).map_err(said)?;
		let tip = Before {
			header: *self.store.tip(),
			times: &times[..known],
			next: self.next(),
		};
		self.time += APART;
		let making = Making {
			to: self.to,
			memo: [0; 4],
			time: self.time,
			aux: [0; 32],
		};
		let state = self.store.state();
		let made = self.miner.header(&tip, state, transactions, &making);
		let mut header = made.map_err(said)?;
		let Rules {
			began,
			schedule,
			work,
			..
		} = &self.rules;
		let target = schedule.after(*began, tip.header.height, tip.header.time);
		assert!(search(work, &target, &mut header, 0, u64::MAX));
		let mut bytes = Vec::with_capacity(block_bytes::MOST);
		self.miner.write(&header, &self.chained, &mut bytes);
		bytes.resize(bytes.len() + PROOF - self.chained.bytes(), 0);

		let mut spent = Vec::with_capacity(state::MAX_CHANGES);
		let anything = |_: &[u8], _: &Hash, _: &Hash| true;
		let checked = check(&self.rules, &tip, self.time, &bytes, &mut spent, anything);
		let checked = checked.unwrap_or_else(|refused| panic!("a block of ours: {refused:?}"));
		let extended = self.store.extend(&header, &bytes, checked.change);
		extended.map_err(said)?;
		Ok(Block {
			header,
			bytes,
			next: self.next(),
			work: self.store.work().rounded(),
		})
	}
}
