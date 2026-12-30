//! Blocks of the dev network for a log: all as a node would make them, but
//! for the proof, which is of nothing (so the node is to be told
//! `--no-proofs`). They're the same each time, their times too.

use crate::stage::Dice;
use crate::traffic::Id;
use std::fs::{self, File};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};
use tabminer::block_body::{Changes, SPEND};
use tabminer::block_check::{Rules, Tip as Before, check};
use tabminer::chained::{Chained, main_nodes};
use tabminer::coins::new_coins;
use tabminer::domain::Hash;
use tabminer::header::{Header, MEDIAN};
use tabminer::mine::{Making, Miner, search};
use tabminer::network::MAIN;
use tabminer::packet::{self, MAX_PACKET_SIZE, MAX_SECTIONS, SECTION_HASH};
use tabminer::reach::Reach;
use tabminer::state::{MAX_BODY, StateChange, Verified};
use tabminer::state_tree::OUTPUT;
use tabminer::store::{self, Store};
use tabminer::transaction::{Address, Signed, output};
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
	/// How many outputs it began with, and how many of those are spent.
	first: u64,
	gone: u64,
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
	/// The dev network's that begins with `first` outputs, with no block yet,
	/// whose rewards go to `to`. No block of it is to spend and make more than
	/// `changes` outputs, but for the full ones.
	pub fn new(to: Address, changes: usize, first: u64) -> Result<Self, String> {
		static MADE: AtomicU32 = AtomicU32::new(0);
		let name = format!(
			"tabminer-make-{}-{}",
			std::process::id(),
			MADE.fetch_add(1, Relaxed)
		);
		let dir = TempDir(std::env::temp_dir().join(name));
		fs::create_dir_all(&dir.0).map_err(said)?;
		let genesis = dev::of(first);
		let rules = genesis.rules();
		let mut chained = Chained::of(&main_nodes());
		chained.name = Some(*b"tabminer: a block with no proof.");
		let mut store = store::open(&dir.0, &genesis.first(), &rules).map_err(said)?;
		dev::fill(store.state_mut(), first).map_err(said)?;
		Ok(Self {
			store,
			_dir: dir,
			rules,
			miner: Miner::new(MAIN, changes),
			chained,
			to,
			time: genesis.began + YEAR,
			first,
			gone: 0,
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
		self.work(&mut header);
		let mut bytes = Vec::with_capacity(block_bytes::MOST);
		self.miner.write(&header, &self.chained, &mut bytes);
		self.add(header, bytes)
	}

	/// How many outputs a full block spends of those the chain began with, at
	/// the most: and as many it makes.
	pub const FULL: u64 = (MAX_BODY / (SPEND + OUTPUT)) as u64;

	/// The next block, as [`Chain::block`] makes it, but as full as a block may
	/// be: with payments of others that spend, from all over the state, outputs
	/// the chain began with, and make as many. Whether those are signed and add
	/// up only a proof would tell.
	pub fn full_block(
		&mut self,
		transactions: &[Signed],
		dice: &mut Dice,
	) -> Result<Block, String> {
		let (mut spent, mut outputs) = (Vec::new(), Vec::new());
		for signed in transactions {
			spent.extend(signed.transaction().positions());
			outputs.extend_from_slice(signed.transaction().outputs());
		}
		let height = self.height() + 1;
		let new = new_coins(height).ok_or("past the last block")?;
		outputs.push(output(&self.to, new, &[0; 4]));
		let left = MAX_BODY - SPEND * spent.len() - OUTPUT * outputs.len();
		let count = (left / (SPEND + OUTPUT)) as u64;
		if self.gone + count > self.first {
			let (gone, first) = (self.gone, self.first);
			return Err(format!("only {} of {first} outputs left", first - gone));
		}
		let step = step(self.first);
		for n in self.gone..self.gone + count {
			let which = u128::from(n) * u128::from(step) % u128::from(self.first);
			spent.push(dev::position(which as u64));
			outputs.push(output(&dice.bytes(), 1, &dice.bytes()));
		}
		self.gone += count;
		spent.sort_unstable();
		let changes = Changes {
			spent: &spent,
			outputs: &outputs,
			..Changes::default()
		};

		// The state after it: as it's there with the block applied, which is then
		// undone. (The miner's way takes far too long for so many changes.)
		let change = StateChange {
			spent: &spent,
			outputs: &outputs,
			hash: [0; 32],
			tip: [0; 32],
			ops: changes.ops,
			secrets: changes.secrets,
		};
		let next = self.next() + outputs.len() as u64;
		let state = self.store.state_mut();
		state
			.apply(Verified::without_a_hash(change))
			.map_err(said)?;
		let after = state.hash();
		state.undo().map_err(said)?;

		self.time += APART;
		let before = self.store.tip().id();
		let came = Reach {
			height,
			next,
			state: after,
			tip: before,
		};
		let mut header = Header {
			before,
			height,
			time: self.time,
			body: block_bytes::body_of(&changes),
			state: after,
			statement: came.hash(),
			..Header::default()
		};
		self.work(&mut header);
		let mut bytes = Vec::with_capacity(block_bytes::MOST);
		block_bytes::write(&header, &changes, &self.chained, &mut bytes);
		self.add(header, bytes)
	}

	/// Does the work for `header`, which goes on from the tip.
	fn work(&self, header: &mut Header) {
		let (tip, rules) = (self.store.tip(), &self.rules);
		let target = (rules.schedule).after(rules.began, tip.height, tip.time);
		assert!(search(&rules.work, &target, header, 0, u64::MAX));
	}

	/// The block `bytes`, of `header`, goes on the chain once it's checked, with
	/// a proof as long as a real one.
	fn add(&mut self, header: Header, mut bytes: Vec<u8>) -> Result<Block, String> {
		bytes.resize(bytes.len() + PROOF - self.chained.bytes(), 0);
		let mut times = [0; MEDIAN];
		let known = self.store.times(&mut times).map_err(said)?;
		let tip = Before {
			header: *self.store.tip(),
			times: &times[..known],
			next: self.next(),
		};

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

/// How far apart outputs that are spent one after another are, of `first`: so
/// they're from all over them, and each is once until all were.
fn step(first: u64) -> u64 {
	let gcd = |mut a: u64, mut b: u64| {
		while b != 0 {
			(a, b) = (b, a % b);
		}
		a
	};
	let golden = (first as f64 * 0.618) as u64;
	let fits = (golden.max(1)..).find(|&step| gcd(step, first) == 1);
	fits.expect("one more than a multiple, at the latest")
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn each_output_is_spent_once() {
		for first in [1, 2, 5, 618, 1_000, 2_000] {
			let step = step(first);
			let mut all: Vec<u64> = (0..first).map(|n| n * step % first).collect();
			all.sort_unstable();
			assert!(all.into_iter().eq(0..first), "{first}");
		}
	}

	/// A full block has no room for another payment, and spends outputs from all
	/// over the state. (The node's own checks and state took it, as it's made.)
	#[test]
	fn a_full_block_is_full() {
		let first = Chain::FULL + 1_000;
		let mut chain = Chain::new([3; 32], 2, first).unwrap();
		let mut dice = Dice::new(1);
		let next = chain.next();
		assert_eq!(next, dev::next(first));
		let block = chain.full_block(&[], &mut dice).unwrap();
		let mut spent = Vec::with_capacity(state::MAX_CHANGES);
		let read = block_bytes::read(&block.bytes, &mut spent).unwrap();
		let body = SPEND * spent.len() + OUTPUT * read.outputs.len();
		assert!((MAX_BODY - SPEND - OUTPUT..=MAX_BODY).contains(&body));
		assert_eq!(spent.len() + 1, read.outputs.len());
		assert!(block.bytes.len() > 1_990_000);
		// As many in each tenth of them, about.
		let tenth = next / 10;
		for from in (0..10).map(|n| n * tenth) {
			let there = spent.iter().filter(|at| (from..from + tenth).contains(at));
			let (there, even) = (there.count(), spent.len() / 10);
			assert!((even * 9 / 10..=even * 11 / 10).contains(&there));
		}
		// There aren't enough for another; but one of a reward goes on from it.
		assert!(chain.full_block(&[], &mut dice).is_err());
		assert_eq!(chain.block(&[]).unwrap().header.before, block.id());
		assert_eq!(chain.height(), 2);
	}
}
