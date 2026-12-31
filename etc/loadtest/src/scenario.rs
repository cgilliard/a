//! What logs are made of: each scenario a function that makes one.
//!
//! Another is made by putting together what a [`Stage`] does: hosts that come,
//! give the node blocks and transactions, and take them from it.

use crate::chain::{Block, Chain};
use crate::log::Log;
use crate::payments::{Signer, read};
use crate::stage::{Dice, Stage};
use std::collections::VecDeque;
use tabminer::block_body::SPEND;
use tabminer::coins::{COIN, new_coins};
use tabminer::domain::Hash;
use tabminer::network::MAIN;
use tabminer::pool::Rules;
use tabminer::state::MAX_BODY;
use tabminer::state_tree::{OUTPUT, Output};
use tabminer::transaction::{Draft, Input, output};

/// How many hosts tell the node of each block and transaction, one after
/// another; and how many of the rest ask it for each. A node dials 16 of about
/// as many as there are, so 15 of 240 ask a well-connected one for what's new.
/// Blocks are tested with some margin.
const TELL: usize = 3;
const TAKE_TX: usize = 15;
const TAKE_BLOCK: usize = 24;

/// The most coins a block splits a reward into: it has room for them, and for what it
/// spends and its own reward.
const SPLIT: usize = 28_000;
const _: () = assert!(SPEND + (SPLIT + 1) * OUTPUT <= MAX_BODY);
/// How many bytes a payment of one coin and two outputs is.
const PAYMENT: usize = 6_400;
/// How long after its transactions were given a block may have them, in
/// milliseconds: whoever mined it had to hear of them too.
const HEARD: u64 = 5_000;

/// The most outputs a chain begins with, that's made here.
pub const OUTPUTS: u64 = 1_000_000_000;

/// A steady load of payments on a node's pool, while blocks come.
#[derive(Clone, Debug, PartialEq)]
pub struct Load {
	/// How many are connected.
	pub hosts: usize,
	/// Payments a second.
	pub rate: f64,
	/// How long they come for, in milliseconds.
	pub length: u64,
	/// How long from one block to the next, in milliseconds.
	pub blocks_every: u64,
	/// How many of the payments waiting each block has, besides its reward.
	pub mined: usize,
	/// Whether each block is as full as one may be: with payments besides that
	/// the node wasn't told of.
	pub full: bool,
	/// How many outputs the chain begins with: the size of the state.
	pub outputs: u64,
	pub seed: u64,
}

impl Load {
	/// A full pool, while blocks come that are nearly empty.
	pub fn mempool() -> Self {
		Self {
			hosts: 240,
			rate: 30.0,
			length: 180_000,
			blocks_every: 15_000,
			mined: 8,
			full: false,
			outputs: 0,
			seed: 1,
		}
	}

	/// The same, while full blocks come.
	pub fn blocks() -> Self {
		Self {
			blocks_every: 30_000,
			full: true,
			outputs: 2_000_000,
			..Self::mempool()
		}
	}

	/// How many payments it has.
	pub fn payments(&self) -> usize {
		(self.length as f64 / 1000.0 * self.rate) as usize
	}

	/// What it is, in a line.
	pub fn about(&self) -> String {
		format!(
			"{}: {} payments, {} a second; a block every {} s, with {} of them{}; \
			 {} hosts; {} outputs before; seed {}",
			if self.full { "blocks" } else { "mempool" },
			self.payments(),
			self.rate,
			self.blocks_every as f64 / 1000.0,
			self.mined,
			if self.full { ", and full" } else { "" },
			self.hosts,
			self.outputs,
			self.seed
		)
	}

	/// The log:
	///
	/// 1. The hosts connect.
	/// 2. Blocks whose rewards are split into a coin for each payment.
	/// 3. The payments, given and taken at their rate, and blocks meanwhile,
	///    each with a few of those that wait.
	/// 4. A host that connects at the end, and is told of all that still wait.
	pub fn log(&self, signer: &mut Signer) -> Result<Log, String> {
		let mut stage = Stage::new(self.seed);
		for _ in 0..self.hosts {
			let at = stage.dice.of(0..=4_000);
			stage.joins(at);
		}
		let count = self.payments();
		let blocks = self.length / self.blocks_every;
		let least = if self.full { blocks * Chain::FULL } else { 0 };
		if self.outputs < least {
			let outputs = self.outputs;
			return Err(format!(
				"{blocks} full blocks spend {least} outputs, and there are {outputs}"
			));
		}
		let changes = count.min(SPLIT) + 2 + 2 * self.mined;
		let mut chain = Chain::new(signer.address, changes, self.outputs)?;
		let mut now = 6_000;
		let coins = self.split(&mut stage, &mut chain, signer, &mut now)?;

		// By dice of their own: so a log with other hosts or more payments begins
		// with the same ones, and their signatures are used again.
		let mut dice = Dice::new(!self.seed);
		let drafts = coins.iter().map(|coin| payment(&mut dice, signer, coin));
		let drafts = drafts.collect::<Result<Vec<_>, _>>()?;
		let payments = signer.sign(drafts).map_err(|error| error.to_string())?;

		let begins = now + 3_000;
		let mut block_at = begins + self.blocks_every;
		// Those no block has yet, and when each was given.
		let mut waiting: VecDeque<(u64, Hash, &[u8])> = VecDeque::new();
		let apart = 1000.0 / self.rate;
		for (n, tx) in payments.iter().enumerate() {
			let jitter = stage.dice.of(0..=apart as u64);
			let at = begins + (n as f64 * apart) as u64 + jitter;
			while block_at <= at {
				self.block(&mut stage, &mut chain, block_at, &mut waiting)?;
				block_at += self.blocks_every;
			}
			let id = read(tx).commitment(&MAIN);
			let some = stage.dice.some(TELL + TAKE_TX, self.hosts);
			let (tell, take) = some.split_at(TELL.min(some.len()));
			let told = stage.gives_tx(at, tell, (id, tx));
			stage.takes_tx(told, take, id);
			waiting.push_back((at, id, tx));
		}
		let ends = begins + self.length;
		while block_at <= ends {
			self.block(&mut stage, &mut chain, block_at, &mut waiting)?;
			block_at += self.blocks_every;
		}

		let last = stage.joins(ends + 2_000);
		let held = waiting.iter().map(|(_, id, tx)| (*id, tx.len() as u32));
		let held: Vec<_> = held.collect();
		let told = stage.tells_txs(ends + 2_500, last, &held);
		Ok(stage.ends(told + 1_000))
	}

	/// Blocks that give `signer` a coin for each payment: the outputs, and where
	/// they are. `now` is when the first comes, and then when all have.
	fn split(
		&self,
		stage: &mut Stage,
		chain: &mut Chain,
		signer: &mut Signer,
		now: &mut u64,
	) -> Result<Vec<Input>, String> {
		let mut coins = Vec::new();
		while coins.len() < self.payments() {
			let reward_at = chain.next();
			let block = chain.block(&[])?;
			self.pass_on(stage, *now, &block);
			let new = new_coins(chain.height()).expect("a block that makes coins");
			let reward = Input::of(reward_at, &output(&signer.address, new, &[0; 16]));
			// (What's left is the next miner's: no less than the fee it owes.)
			let count = SPLIT.min(self.payments() - coins.len());
			let coin = output(&signer.address, (new - COIN) / SPLIT as u64, &[0; 16]);
			let draft = Draft::new(&[(signer.address, reward)], &vec![coin; count]);
			let draft = draft.map_err(|error| error.to_string())?;
			let signed = signer
				.sign(vec![draft])
				.map_err(|error| error.to_string())?;
			let split = read(&signed[0]).verify(&MAIN);
			let first = chain.next();
			let block = chain.block(&[split.expect("signed just now")])?;
			self.pass_on(stage, *now + 2_000, &block);
			coins.extend((first..).take(count).map(|at| Input::of(at, &coin)));
			*now += 4_000;
		}
		Ok(coins)
	}

	/// The next block, at `at`, with the first of the payments `waiting`.
	fn block(
		&self,
		stage: &mut Stage,
		chain: &mut Chain,
		at: u64,
		waiting: &mut VecDeque<(u64, Hash, &[u8])>,
	) -> Result<(), String> {
		let heard = waiting.iter().take(self.mined);
		let heard = heard.take_while(|(given, ..)| given + HEARD <= at).count();
		let mined: Vec<_> = waiting.drain(..heard).collect();
		let signed = mined.iter().map(|(_, _, tx)| read(tx).verify(&MAIN));
		let signed: Vec<_> = signed.map(|tx| tx.expect("signed by us")).collect();
		let block = match self.full {
			true => chain.full_block(&signed, &mut stage.dice)?,
			false => chain.block(&signed)?,
		};
		self.pass_on(stage, at, &block);
		Ok(())
	}

	/// Some hosts give the node `block` at `at`, and others take it.
	fn pass_on(&self, stage: &mut Stage, at: u64, block: &Block) {
		let some = stage.dice.some(TELL + TAKE_BLOCK, self.hosts);
		let (tell, take) = some.split_at(TELL.min(some.len()));
		let told = stage.gives_block(at, tell, block);
		stage.takes_block(told, take, block);
	}
}

/// A payment that spends `coin`, of `signer`'s: part of it to someone, the rest
/// to someone else, and one to four times the least fee.
fn payment(dice: &mut Dice, signer: &Signer, coin: &Input) -> Result<Draft, String> {
	let least = Rules::DEFAULT.min_fee * PAYMENT as u64;
	let left = coin.value - dice.of(least..=4 * least);
	let part = dice.of(left / 4..=left / 2);
	let outputs: [Output; 2] =
		[part, left - part].map(|value| output(&dice.bytes(), value, &dice.bytes()));
	let draft = Draft::new(&[(signer.address, *coin)], &outputs);
	let draft = draft.map_err(|error| error.to_string())?;
	assert_eq!(draft.as_bytes().len(), PAYMENT);
	Ok(draft)
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::log::Way;
	use crate::measure::Measured;
	use crate::traffic::{Do, Traffic};
	use std::collections::HashSet;
	use std::time::Duration;
	use tabminer::packet::{self, Header, Type};

	const SMALL: Load = Load {
		hosts: 40,
		rate: 2.0,
		length: 12_000,
		blocks_every: 5_000,
		mined: 3,
		full: false,
		outputs: 0,
		seed: 3,
	};

	#[test]
	fn more_payments_than_a_block_splits_into_take_two() {
		// (Their coins alone: to sign so many payments takes minutes.)
		let load = Load {
			rate: 1000.0,
			length: SPLIT as u64 + 1,
			..SMALL
		};
		assert_eq!(load.payments(), SPLIT + 1);
		let mut signer = Signer::new(load.seed, 8);
		let mut stage = Stage::new(load.seed);
		(0..load.hosts).for_each(|_| {
			stage.joins(0);
		});
		let mut chain = Chain::new(signer.address, SPLIT + 2, 0).unwrap();
		let coins = load.split(&mut stage, &mut chain, &mut signer, &mut 0);
		let coins = coins.unwrap();
		assert_eq!((coins.len(), chain.height()), (SPLIT + 1, 4));
		assert!(coins.is_sorted_by(|a, b| a.position < b.position));
	}

	#[test]
	fn a_mempools_log_has_what_it_says() {
		let mut signer = Signer::new(SMALL.seed, 8);
		let log = SMALL.log(&mut signer).unwrap();
		assert_eq!((SMALL.payments(), signer.made), (24, 25));
		// The same again, and with another seed another.
		assert!(SMALL.log(&mut signer).unwrap() == log);
		assert_eq!(signer.made, 25);
		// Other hosts give the same payments; and a longer one has them too, but
		// that the reward is split into more.
		let other = Load { hosts: 30, ..SMALL };
		other.log(&mut signer).unwrap();
		assert_eq!(signer.made, 25);
		let longer = Load {
			length: 13_000,
			..SMALL
		};
		longer.log(&mut signer).unwrap();
		assert_eq!(signer.made, 25 + 1 + 2);

		let count = |way, kind: Type| {
			let lines = log.lines.iter();
			lines
				.filter(|line| line.way == way && line.kind() == Some(kind))
				.count()
		};
		assert_eq!(count(Way::Came, Type::Have), 24 * TELL);
		assert_eq!(count(Way::Came, Type::GetTx), 24 * TAKE_TX);
		// Two to begin with, and two more; in two asks each, all but those of the
		// tellers.
		assert_eq!(count(Way::Came, Type::Tip), 4 * TELL);
		assert_eq!(count(Way::Came, Type::GetBlock), 2 * 4 * TAKE_BLOCK);
		// Only what the node has told of is asked for.
		let mut told: HashSet<Hash> = HashSet::new();
		let mut lines = log.lines.clone();
		lines.sort_by_key(|line| line.at);
		for line in &lines {
			let (bytes, sent) = (&line.bytes[..], line.way == Way::Sent);
			match line.kind() {
				Some(Type::Have) if sent => {
					told.extend(packet::read_have(bytes).unwrap().map(|(id, _)| id));
				}
				Some(Type::Tip) if sent => {
					told.insert(packet::read_tip(bytes).unwrap().header.id());
				}
				Some(Type::GetTx | Type::GetBlock) if !sent => {
					let ask = packet::read_get_block(bytes).unwrap();
					assert!(told.contains(&ask.block));
				}
				_ => {}
			}
		}

		// As the tool reads it.
		let mut traffic = Traffic::default();
		traffic.add(&log);
		assert_eq!((traffic.hosts, traffic.left_out, traffic.ended), (41, 0, 0));
		assert_eq!(traffic.tip.map(|tip| tip.height), Some(4));
		// All but the three the last block has. (The one before came too soon to
		// have any.)
		let pool = traffic.pool.as_ref().unwrap();
		assert_eq!((pool.host, pool.ids.len()), (40, 24 - 3));
		assert_eq!(pool.going.len(), 3);
		let (offered, told) = traffic.measured.transactions();
		assert_eq!((offered, told.0.len()), (24, 24));
		assert_eq!(traffic.measured.lost(&Measured::default()), 24);
		let leaves = |what: &Do| matches!(what, Do::Leave);
		assert!(!traffic.events.iter().any(|event| leaves(&event.what)));
		let waits = traffic.events.iter().filter_map(|event| match &event.what {
			Do::Send {
				asks: true,
				needs,
				packet,
				..
			} => {
				let kind = Header::parse(packet).unwrap().kind;
				(kind != Type::GetPeers).then_some(needs.map(|(_, after)| after))
			}
			_ => None,
		});
		let waits: Vec<_> = waits.collect();
		assert_eq!(waits.len(), 24 * TAKE_TX + 2 * 4 * TAKE_BLOCK);
		let far = Duration::from_millis(10)..=Duration::from_millis(220);
		assert!(
			waits
				.iter()
				.all(|after| after.is_some_and(|after| far.contains(&after)))
		);
		// What was given is there to be asked for, and holds.
		let ids = traffic.store.transactions();
		assert_eq!(ids.len(), 24);
		assert!(pool.ids.iter().all(|id| ids.contains(id)));
	}

	#[test]
	fn a_few_hosts_do_and_no_blocks_or_mining() {
		let few = Load {
			hosts: 2,
			rate: 1.0,
			length: 2_000,
			blocks_every: 60_000,
			mined: 0,
			seed: 4,
			..SMALL
		};
		let log = few.log(&mut Signer::new(few.seed, 8)).unwrap();
		let mut traffic = Traffic::default();
		traffic.add(&log);
		assert_eq!(traffic.tip.map(|tip| tip.height), Some(2));
		assert_eq!(traffic.pool.unwrap().ids.len(), 2);
	}

	#[test]
	fn full_blocks_come_as_payments_do() {
		let full = Load {
			full: true,
			outputs: 2 * Chain::FULL,
			..SMALL
		};
		let log = full.log(&mut Signer::new(full.seed, 8)).unwrap();
		let mut traffic = Traffic::default();
		traffic.add(&log);
		assert_eq!(traffic.tip.map(|tip| tip.height), Some(4));
		// The same payments are mined, and the same are left.
		let pool = traffic.pool.unwrap();
		assert_eq!((pool.ids.len(), pool.going.len()), (24 - 3, 3));
		// In as many asks as a block of 2 MB takes, but for the first two.
		let asks = log
			.lines
			.iter()
			.filter(|line| line.way == Way::Came && line.kind() == Some(Type::GetBlock));
		let each = usize::from((packet::MAX_BLOCK_FRAGMENTS - 10).div_ceil(packet::MAX_ASKED));
		assert_eq!(asks.count(), (2 * 2 + 2 * each) * TAKE_BLOCK);

		let few = Load {
			outputs: 2 * Chain::FULL - 1,
			..full
		};
		assert!(few.log(&mut Signer::new(few.seed, 8)).is_err());
	}
}
