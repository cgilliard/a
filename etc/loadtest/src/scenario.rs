//! What logs are made of: each scenario a function that makes one.
//!
//! Another is made by putting together what a [`Stage`] does: hosts that come,
//! give the node blocks and transactions, and take them from it.

use crate::chain::{Block, Chain};
use crate::files::{self, Files, Named};
use crate::log::Log;
use crate::payments::{Signer, read};
use crate::stage::{BLOCK_PACE, Dice, Stage};
use std::collections::VecDeque;
use tabminer::block_body::SPEND;
use tabminer::block_bytes;
use tabminer::coins::{COIN, new_coins};
use tabminer::domain::Hash;
use tabminer::network::MAIN;
use tabminer::packet::Asked;
use tabminer::pool::Rules;
use tabminer::state::MAX_BODY;
use tabminer::state_tree::{OUTPUT, Output};
use tabminer::transaction::{Draft, Input, output};

/// How many hosts tell the node of each block, one after another; and how many of the
/// rest ask it for each block and transaction. A node dials 16 of about as many as there
/// are, so 15 of 240 ask a well-connected one for what's new. Blocks are tested with some
/// margin. (Of each transaction half of all hosts tell it: [`Load::tell_tx`].)
const TELL: usize = 3;
const TAKE_TX: usize = 15;
const TAKE_BLOCK: usize = 24;
/// The same of a block's files. More tell of them: a node asks several for the parts of
/// each, and hosts have them before it does, as it applies the block first.
const TELL_FILES: usize = 8;
const TAKE_FILES: usize = TAKE_BLOCK;

/// How many tell of a chain of many blocks that come at once, and how many then take it
/// from the node: those that are behind too, each a block every so many milliseconds. That's
/// longer than one takes at the pace they ask for: a node keeps only so many asks of a
/// host's (`serve::JOBS_EACH`), and a host that's a node never has more out. And they take no
/// other block, nor files: a node that's behind asks for none till it has the chain.
const TELL_CHAIN: usize = 8;
const TAKE_CHAIN: usize = 4;
const TAKES_EVERY: u64 = 2_000;
const _: () = assert!(block_bytes::MOST as u64 * 1000 < TAKES_EVERY * BLOCK_PACE.0 as u64);
/// A reorg: when the chain comes that's undone, after the first payment, in
/// milliseconds; and how long a node has for each block it takes or undoes.
const CHAIN_AFTER: u64 = 10_000;
const EACH: u64 = 3_000;

/// The most coins a block splits a reward into: it has room for them, and for what it
/// spends and its own reward.
const SPLIT: usize = 28_000;
const _: () = assert!(SPEND + (SPLIT + 1) * OUTPUT <= MAX_BODY);
/// How many bytes a payment of one coin and two outputs is.
const PAYMENT: usize = 6_400;
/// How many coins a costly transaction ([`Load::costly`]) lists: as many as fit in the longest
/// that nodes relay.
const LISTED: usize = 4_158;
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
	/// How many files each block names, of [`files::BYTES`], all of them new.
	pub files: usize,
	/// How many stamps each block has.
	pub stamps: usize,
	/// How many blocks a reorg undoes, if there's one: so many come at once, and then a
	/// chain that's half as long again and goes on from before them. The blocks after go
	/// on from that, and only they have files and stamps.
	pub reorg: usize,
	/// How many outputs the chain begins with: the size of the state.
	pub outputs: u64,
	/// How many transactions it has for hostile hosts to give (`hostile::Kind::Costly`): as
	/// long as any may be, signed, and each spends the same [`LISTED`] coins, of which the last
	/// isn't what it says. So a node that holds one to the state looks all of them up, and
	/// then refuses it.
	pub costly: usize,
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
			files: 0,
			stamps: 0,
			reorg: 0,
			outputs: 0,
			costly: 0,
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
			"{}: {} payments, {} a second; a block every {} s, with {} of them{}{}{}{}; \
			 {} hosts; {} outputs before{}; seed {}",
			if self.full { "blocks" } else { "mempool" },
			self.payments(),
			self.rate,
			self.blocks_every as f64 / 1000.0,
			self.mined,
			if self.full { ", and full" } else { "" },
			match self.files {
				0 => String::new(),
				files => format!(", and {files} files of {} bytes", files::BYTES),
			},
			match self.stamps {
				0 => String::new(),
				stamps => format!(", and {stamps} stamps"),
			},
			match self.reorg {
				0 => String::new(),
				undone => format!(
					"; a reorg that undoes {undone} and brings {}",
					self.branch()
				),
			},
			self.hosts,
			self.outputs,
			match self.costly {
				0 => String::new(),
				costly => format!("; {costly} costly transactions"),
			},
			self.seed
		)
	}

	/// How many coins it needs: one for each payment, and then those the costly ones list.
	fn coins(&self) -> usize {
		self.payments() + if self.costly > 0 { LISTED } else { 0 }
	}

	/// How many hosts tell of each transaction: half of them, as of two that are connected
	/// one tells the other. But for those that are to ask for it.
	fn tell_tx(&self) -> usize {
		self.hosts.div_ceil(2)
	}

	/// How many blocks the chain has that a reorg goes over to, from where they part.
	pub fn branch(&self) -> usize {
		self.reorg + self.reorg.div_ceil(2)
	}

	/// When a reorg's two chains come, after the first payment, and when it's over.
	fn reorg_at(&self) -> Option<([u64; 2], u64)> {
		let each = |blocks: usize| blocks as u64 * EACH;
		let then = CHAIN_AFTER + each(self.reorg + 1);
		let over = then + each(self.reorg + self.branch());
		(self.reorg > 0).then_some(([CHAIN_AFTER, then], over))
	}

	/// The log:
	///
	/// 1. The hosts connect.
	/// 2. Blocks whose rewards are split into a coin for each payment.
	/// 3. The payments, given and taken at their rate, and blocks meanwhile,
	///    each with a few of those that wait; and a reorg, if it has one.
	/// 4. A host that connects at the end, and is told of all that still wait.
	///
	/// And the files that the blocks meanwhile name, and their stamps, given and taken
	/// after each.
	pub fn log(&self, signer: &mut Signer) -> Result<Log, String> {
		let mut stage = Stage::new(self.seed);
		for _ in 0..self.hosts {
			let at = stage.dice.of(0..=4_000);
			stage.joins(at);
		}
		let count = self.payments();
		let reorg = self.reorg_at();
		if let Some((_, over)) = reorg.filter(|(_, over)| *over > self.length) {
			let over = over.div_ceil(1000);
			return Err(format!("a reorg of {} takes {over} s", self.reorg));
		}
		// (By themselves they come only once the reorg's have.)
		let alone = (self.length - reorg.map_or(0, |([_, then], _)| then)) / self.blocks_every;
		let blocks = alone + (self.reorg + self.branch()) as u64;
		let least = if self.full { blocks * Chain::FULL } else { 0 };
		if self.outputs < least {
			let outputs = self.outputs;
			return Err(format!(
				"{blocks} full blocks spend {least} outputs, and there are {outputs}"
			));
		}
		let changes = self.coins().min(SPLIT) + 2 + 2 * self.mined;
		let mut chain = Chain::new(signer.address, changes, self.outputs)?;
		let mut now = 6_000;
		let mut coins = self.split(&mut stage, &mut chain, signer, &mut now)?;
		let listed = coins.split_off(count);

		// By dice of their own: so a log with other hosts or more payments begins
		// with the same ones, and their signatures are used again.
		let mut dice = Dice::new(!self.seed);
		let drafts = coins.iter().map(|coin| payment(&mut dice, signer, coin));
		let drafts = drafts.collect::<Result<Vec<_>, _>>()?;
		let payments = signer.sign(drafts).map_err(|error| error.to_string())?;
		let costly = (0..self.costly as u64).map(|n| costly(signer, &listed, n));
		let costly = costly.collect::<Result<Vec<_>, _>>()?;
		let costly = signer.sign(costly).map_err(|error| error.to_string())?;

		// Of their own too, as they're made.
		let shares = Shares {
			made: Files::new()?,
			dice: Dice::new(self.seed.rotate_left(32) ^ !self.seed),
			given: Vec::new(),
		};
		let begins = now + 3_000;
		let chains = reorg.map_or([None; 2], |(at, _)| at.map(|at| Some(begins + at)));
		let mut blocks = Blocks {
			chain,
			next: chains[1].unwrap_or(begins) + self.blocks_every,
			chains,
			waiting: VecDeque::new(),
			undone: Vec::new(),
			shares,
		};
		let apart = 1000.0 / self.rate;
		for (n, tx) in payments.iter().enumerate() {
			let jitter = stage.dice.of(0..=apart as u64);
			let at = begins + (n as f64 * apart) as u64 + jitter;
			self.blocks_until(&mut stage, &mut blocks, at)?;
			let id = read(tx).commitment(&MAIN);
			let some = stage.dice.some(self.tell_tx() + TAKE_TX, self.hosts);
			let (tell, take) = some.split_at(self.tell_tx());
			let told = stage.gives_tx(at, tell, (id, tx));
			stage.takes_tx(told, take, id);
			blocks.waiting.push_back((at, id, tx));
		}
		let ends = begins + self.length;
		self.blocks_until(&mut stage, &mut blocks, ends)?;

		// (Once the hosts have told of the last payment, all of them.)
		let last = stage.joins(ends + 3_000);
		let held = blocks.waiting.iter();
		let held: Vec<_> = held.map(|(_, id, tx)| (*id, tx.len() as u32)).collect();
		let told = stage.tells_txs(ends + 3_500, last, &held);
		// (Last, so a log without files and stamps is the same but for them.)
		if self.files + self.stamps > 0 {
			(0..self.hosts).for_each(|host| stage.follows(5_000, host));
		}
		for (when, id, named) in &blocks.shares.given {
			let tell = stage.dice.some(TELL_FILES, self.at_the_tip());
			let (leaves, had) = stage.gives_named(*when, &tell, *id, named);
			let (take, parts) = ((TAKE_FILES, self.at_the_tip()), named.parts());
			let parts = parts.iter().map(|(at, _)| Asked::Leaves(*at));
			stage.takes_parts(leaves, take, *id, parts);
			for (file, had) in named.files.iter().zip(had) {
				let parts = file.parts.iter().map(|(part, _)| Asked::File(*part));
				stage.takes_parts(had, take, file.hash, parts);
			}
		}
		Ok(Log {
			costly,
			..stage.ends(told + 1_000)
		})
	}

	/// Blocks that give `signer` the coins it needs: the outputs, and where
	/// they are. `now` is when the first comes, and then when all have.
	fn split(
		&self,
		stage: &mut Stage,
		chain: &mut Chain,
		signer: &mut Signer,
		now: &mut u64,
	) -> Result<Vec<Input>, String> {
		let mut coins = Vec::new();
		while coins.len() < self.coins() {
			let reward_at = chain.next();
			let block = chain.block(&[])?;
			self.pass_on(stage, *now, &block);
			let new = new_coins(chain.height()).expect("a block that makes coins");
			let reward = Input::of(reward_at, &output(&signer.address, new, &[0; 16]));
			// (What's left is the next miner's: no less than the fee it owes.)
			let count = SPLIT.min(self.coins() - coins.len());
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

	/// All that come until `at`.
	fn blocks_until(&self, stage: &mut Stage, blocks: &mut Blocks, at: u64) -> Result<(), String> {
		loop {
			let (first, second) = (blocks.chains[0], blocks.chains[1]);
			let now = first.or(second).unwrap_or(blocks.next).min(blocks.next);
			if now > at {
				return Ok(());
			}
			if first == Some(now) {
				blocks.chains[0] = None;
				self.chain(stage, blocks, now, self.reorg)?;
			} else if second == Some(now) {
				blocks.chains[1] = None;
				self.goes_over(stage, blocks, now)?;
			} else {
				self.block(stage, blocks, now)?;
				blocks.next += self.blocks_every;
			}
		}
	}

	/// The next `count` blocks, which come together at `at`. What they took of the
	/// payments is kept in `undone`.
	fn chain(
		&self,
		stage: &mut Stage,
		blocks: &mut Blocks,
		at: u64,
		count: usize,
	) -> Result<(), String> {
		blocks.chain.aux = [0; 32];
		let mut made = Vec::with_capacity(count);
		for _ in 0..count {
			let (block, mined) = self.next_block(stage, blocks, at)?;
			made.push(block);
			blocks.undone.extend(mined);
		}
		let tell = stage.dice.some(TELL_CHAIN, self.at_the_tip());
		let take: Vec<usize> = (self.at_the_tip()..self.hosts).collect();
		let told = stage.gives_blocks(at, &tell, &made);
		for (n, block) in made.iter().enumerate() {
			stage.takes_block(told + n as u64 * TAKES_EVERY, &take, block);
		}
		Ok(())
	}

	/// At `at` comes a chain that goes on from before the last one ([`Self::chain`]), which
	/// is undone. Of each two payments that one had, this has the first. The other waits
	/// again, and is the last to be mined: so the node has to have it at the end.
	fn goes_over(&self, stage: &mut Stage, blocks: &mut Blocks, at: u64) -> Result<(), String> {
		for _ in 0..self.reorg {
			blocks.chain.undo()?;
		}
		let undone = std::mem::take(&mut blocks.undone);
		for (n, payment) in undone.into_iter().enumerate().rev() {
			match n % 2 {
				0 => blocks.waiting.push_front(payment),
				_ => blocks.waiting.push_back(payment),
			}
		}
		self.chain(stage, blocks, at, self.branch())
	}

	/// The next block, at `at`, with files and stamps.
	fn block(&self, stage: &mut Stage, blocks: &mut Blocks, at: u64) -> Result<(), String> {
		let shares = &mut blocks.shares;
		let make = |_| shares.made.make(&mut shares.dice, files::BYTES);
		let files = (0..self.files).map(make).collect::<Result<_, _>>()?;
		let stamps: Vec<Hash> = (0..self.stamps).map(|_| shares.dice.bytes()).collect();
		let named = Named::new(files, &stamps);
		blocks.chain.aux = named.root();
		let (block, _) = self.next_block(stage, blocks, at)?;
		let told = self.pass_on(stage, at, &block);
		if !named.leaves.is_empty() {
			(blocks.shares.given).push(((at, told), block.id(), named));
		}
		Ok(())
	}

	/// The next block, which comes at `at`, and the payments it has: the first of those
	/// that wait.
	fn next_block<'a>(
		&self,
		stage: &mut Stage,
		blocks: &mut Blocks<'a>,
		at: u64,
	) -> Result<(Block, Vec<Given<'a>>), String> {
		let heard = blocks.waiting.iter().take(self.mined);
		let heard = heard.take_while(|(given, ..)| given + HEARD <= at).count();
		let mined: Vec<_> = blocks.waiting.drain(..heard).collect();
		let signed = mined.iter().map(|(_, _, tx)| read(tx).verify(&MAIN));
		let signed: Vec<_> = signed.map(|tx| tx.expect("signed by us")).collect();
		let block = match self.full {
			true => blocks.chain.full_block(&signed, &mut stage.dice)?,
			false => blocks.chain.block(&signed)?,
		};
		Ok((block, mined))
	}

	/// How many of the hosts, the first, have the chain the node has. The rest are behind, if
	/// there's a reorg: they take its chains.
	fn at_the_tip(&self) -> usize {
		match self.reorg {
			0 => self.hosts,
			_ => self.hosts.saturating_sub(TAKE_CHAIN).max(1),
		}
	}

	/// Some hosts give the node `block` at `at`, and others take it. When it told of it.
	fn pass_on(&self, stage: &mut Stage, at: u64, block: &Block) -> u64 {
		let some = stage.dice.some(TELL + TAKE_BLOCK, self.at_the_tip());
		let (tell, take) = some.split_at(TELL.min(some.len()));
		let told = stage.gives_block(at, tell, block);
		stage.takes_block(told, take, block);
		told
	}
}

/// A payment: when it was given, its id and its bytes.
type Given<'a> = (u64, Hash, &'a [u8]);

/// The blocks of a log, as they're made.
struct Blocks<'a> {
	chain: Chain,
	/// When the next comes by itself.
	next: u64,
	/// When a reorg's two chains come, if they haven't.
	chains: [Option<u64>; 2],
	/// The payments no block has yet.
	waiting: VecDeque<Given<'a>>,
	/// Those of the chain that's undone.
	undone: Vec<Given<'a>>,
	shares: Shares,
}

/// The files and stamps of a log: of each block, when it came and when the node told of
/// it, its id, and them.
struct Shares {
	made: Files,
	dice: Dice,
	given: Vec<((u64, u64), Hash, Named)>,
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

/// The `n`th costly transaction ([`Load::costly`]), which spends `coins`, of `signer`'s.
fn costly(signer: &Signer, coins: &[Input], n: u64) -> Result<Draft, String> {
	let mut coins: Vec<_> = coins.iter().map(|coin| (signer.address, *coin)).collect();
	let (_, last) = coins.last_mut().expect("coins to list");
	last.value -= 1;
	let all: u64 = coins.iter().map(|(_, coin)| coin.value).sum();
	let rules = Rules::DEFAULT;
	let pays = output(
		&signer.address,
		all - 2 * rules.min_fee * rules.max_tx as u64 - n,
		&[0; 16],
	);
	let draft = Draft::new(&coins, &[pays]).map_err(|error| error.to_string())?;
	let left = rules.max_tx - draft.as_bytes().len();
	// (A position, a value and a memo each.)
	assert!(left < 6 + 8 + 16, "room for more: {left}");
	Ok(draft)
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::log::{Line, Way};
	use crate::measure::Measured;
	use crate::traffic::{Do, Event, Told, Traffic};
	use std::collections::HashSet;
	use std::time::Duration;
	use tabminer::aux_file;
	use tabminer::packet::{self, Header, Type};

	const SMALL: Load = Load {
		hosts: 40,
		rate: 2.0,
		length: 12_000,
		blocks_every: 5_000,
		mined: 3,
		full: false,
		files: 0,
		stamps: 0,
		reorg: 0,
		outputs: 0,
		costly: 0,
		seed: 3,
	};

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
		// Half of the hosts tell of each payment, in fewer packets than that.
		let haves = log.lines.iter().filter(|line| line.way == Way::Came);
		let haves = haves.filter_map(|line| Some((line.host, packet::read_have(&line.bytes)?)));
		let haves = haves.flat_map(|(host, have)| have.map(move |(id, _)| (host, id)));
		let all: Vec<_> = haves.collect();
		assert_eq!(all.len(), 24 * 20);
		assert_eq!(all.iter().collect::<HashSet<_>>().len(), all.len());
		assert!(count(Way::Came, Type::Have) < all.len());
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

	/// The costly ones are as long as any may be, signed, and each another; and what they
	/// spend is there, but for the last, which isn't what they say. The payments are the same
	/// as without them.
	#[test]
	fn costly_transactions_list_all_they_can() {
		let mut signer = Signer::new(SMALL.seed, 8);
		SMALL.log(&mut signer).unwrap();
		let made = signer.made;
		let load = Load { costly: 2, ..SMALL };
		let log = load.log(&mut signer).unwrap();
		// (The split, which is another's, and they.)
		assert_eq!(signer.made, made + 1 + 2);
		let coins = {
			let mut chain = Chain::new(signer.address, load.coins() + 8, 0).unwrap();
			let (mut stage, mut now) = (Stage::new(load.seed), 0);
			(0..load.hosts).for_each(|_| _ = stage.joins(0));
			load.split(&mut stage, &mut chain, &mut signer, &mut now)
				.unwrap()
		};
		let ids = log.costly.iter().map(|bytes| {
			assert!(bytes.len() <= Rules::DEFAULT.max_tx);
			let tx = read(bytes);
			assert!(tx.verify(&MAIN).is_ok());
			let fee = Rules::DEFAULT.min_fee * bytes.len() as u64;
			assert!(tx.fee().unwrap() >= fee);
			let spends: Vec<_> = tx.spends().collect();
			assert_eq!(spends.len(), LISTED);
			let there = |(at, spent): &(u64, Output)| {
				let coin = coins.iter().find(|coin| coin.position == *at).unwrap();
				*spent == output(&signer.address, coin.value, &coin.memo)
			};
			assert!(spends[..LISTED - 1].iter().all(there));
			assert!(!there(&spends[LISTED - 1]));
			tx.commitment(&MAIN)
		});
		assert_eq!(ids.collect::<HashSet<_>>().len(), 2);
	}

	/// Two blocks come at once, and then three that go on from before them; and one more
	/// after. Half the payments of the first two are in those, and the others wait again.
	#[test]
	fn a_reorg_undoes_a_chain_that_came() {
		let reorg = Load {
			length: 34_000,
			blocks_every: 15_000,
			reorg: 2,
			..SMALL
		};
		let log = reorg.log(&mut Signer::new(SMALL.seed, 8)).unwrap();
		let mut told = Vec::new();
		for line in log.lines.iter().filter(|line| line.way == Way::Sent) {
			if let Some(tip) = packet::read_tip(&line.bytes) {
				told.push((line.at, tip.header.height, tip.header.id()));
			}
		}
		let heights: Vec<_> = told.iter().map(|&(_, height, _)| height).collect();
		assert_eq!(heights, [1, 2, 4, 5, 6]);
		// It has 3 s for each block it's to take, and one more, before the other comes.
		let came = |id: Hash| {
			let lines = log.lines.iter().filter(|line| line.way == Way::Came);
			let tips = lines.filter_map(|line| Some((line.at, packet::read_tip(&line.bytes)?)));
			let mut its = tips.filter(move |(_, tip)| tip.header.id() == id);
			let first = its.next().unwrap().0;
			(first, 1 + its.count())
		};
		let ((first, tellers), (second, _)) = (came(told[2].2), came(told[3].2));
		assert_eq!((second - first, tellers), (9_000, TELL_CHAIN));

		let mut traffic = Traffic::default();
		traffic.add(&log);
		// Whoever tells of a chain has all its blocks.
		assert_eq!((traffic.left_out, traffic.ended), (0, 0));
		assert_eq!(traffic.tip.map(|tip| tip.id), Some(told[4].2));
		let back = |id| traffic.store.back(id).collect::<HashSet<_>>();
		let (undone, stays) = (back(told[2].2), back(told[4].2));
		// (And the first header, before the six.)
		assert_eq!((undone.difference(&stays).count(), stays.len()), (2, 7));
		assert!(stays.contains(&told[1].2) && stays.contains(&told[3].2));
		// Three in each block: of the six undone, three are in the new chain, and three wait.
		let pool = traffic.pool.as_ref().unwrap();
		assert_eq!((pool.ids.len(), pool.going.len()), (68 - 4 * 3, 3));
		// Those behind take each block of both chains, one after the other.
		let asks = |id: Hash| {
			let lines = log.lines.iter().filter(|line| line.way == Way::Came);
			let asks = lines.filter_map(|line| packet::read_get_block(&line.bytes));
			asks.filter(|ask| ask.block == id).count()
		};
		for id in undone.symmetric_difference(&stays) {
			let takers = if *id == told[4].2 {
				TAKE_BLOCK
			} else {
				TAKE_CHAIN
			};
			assert_eq!(asks(*id), 2 * takers);
		}

		// And nothing else: whoever takes other blocks, or leaves or files, is at the tip.
		let files = Load { files: 2, ..reorg };
		let log = files.log(&mut Signer::new(SMALL.seed, 8)).unwrap();
		let (mut behind, mut others) = (HashSet::new(), HashSet::new());
		let sent = log.lines.iter().filter(|line| line.way == Way::Sent);
		let tips = sent.filter_map(|line| packet::read_tip(&line.bytes));
		let chains: Vec<_> = (tips.skip(2).take(2)).map(|tip| tip.header.id()).collect();
		for line in log.lines.iter().filter(|line| line.way == Way::Came) {
			match packet::read_get_block(&line.bytes) {
				Some(ask) if ask.asked == Asked::Tx => {}
				Some(ask) if chains.contains(&ask.block) => {
					behind.insert(line.host);
				}
				Some(ask) if ask.asked != Asked::Block || ask.height == 6 => {
					others.insert(line.host);
				}
				_ => {}
			}
		}
		assert_eq!(behind.len(), TAKE_CHAIN);
		assert!(others.len() > TAKE_BLOCK && behind.is_disjoint(&others));

		// It has to be over before the payments are.
		let short = Load {
			length: 33_999,
			..reorg
		};
		let said = short.log(&mut Signer::new(SMALL.seed, 8)).unwrap_err();
		assert_eq!(said, "a reorg of 2 takes 34 s");
		// And full blocks need outputs to spend: six of them here.
		let full = Load {
			full: true,
			outputs: 6 * Chain::FULL - 1,
			..reorg
		};
		let said = full.log(&mut Signer::new(SMALL.seed, 8)).unwrap_err();
		assert!(said.starts_with("6 full blocks spend "), "{said}");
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
	fn the_files_and_stamps_of_blocks_are_given_and_taken() {
		let mut signer = Signer::new(SMALL.seed, 8);
		let without = SMALL.log(&mut signer).unwrap();
		let stamps = 3_000;
		let some = Load {
			files: 2,
			stamps,
			..SMALL
		};
		let log = some.log(&mut signer).unwrap();
		let files = [
			Type::Follows,
			Type::HaveLeaves,
			Type::GetLeaves,
			Type::Leaves,
			Type::GetFile,
			Type::File,
		];
		let of_files = |line: &&Line| files.contains(&line.kind().unwrap());
		let others = log.lines.iter().filter(|line| !of_files(line));
		// All else is as it was, but for the blocks' ids.
		let kinds = |line: &Line| (line.at, line.host, line.way, line.kind());
		assert!(others.map(kinds).eq(without.lines.iter().map(kinds)));

		let mut traffic = Traffic::default();
		traffic.add(&log);
		// Each block has others.
		let (given, told) = traffic.measured.files();
		assert_eq!((given, told.0.len()), (2 * 2, 2 * 2));
		let asks = |kind| {
			let hosts = log.lines.iter().filter(|line| line.way == Way::Came);
			hosts.filter(|line| line.kind() == Some(kind)).count()
		};
		let parts = 1 + files::BYTES.div_ceil(aux_file::SECTION_BYTES);
		assert_eq!(asks(Type::GetFile), 2 * 2 * parts * TAKE_FILES);
		// What's asked for of the leaves: the top, and below it where each file is named,
		// and the stamps; and then so many lists of those, 256 each.
		let parts = 2 * (1 + 2 + 1 + stamps.div_ceil(256));
		assert_eq!(asks(Type::GetLeaves), parts * TAKE_FILES);
		let (given, told) = traffic.measured.leaves();
		assert_eq!((given, told.0.len()), (parts, parts));
		// The host that shows what the node has still comes last, and each comes once.
		let connects = |event: &&Event| matches!(event.what, Do::Connect(_));
		let came = traffic.events.iter().filter(connects);
		assert_eq!(came.count(), SMALL.hosts + 1);
		let pool = traffic.pool.as_ref().unwrap();
		assert_eq!((pool.host, pool.ids.len()), (SMALL.hosts, 24 - 3));
		// Each waits for the node to have it.
		let mut waits = traffic.events.iter().filter_map(|event| match &event.what {
			Do::Send { packet, needs, .. } => {
				let kind = Header::parse(packet).unwrap().kind;
				matches!(kind, Type::GetFile | Type::GetLeaves).then_some(*needs)
			}
			_ => None,
		});
		let is =
			|needs: Option<(Told, _)>| matches!(needs, Some((Told::File(_) | Told::Leaves(..), _)));
		assert!(waits.all(is));
		let follow = log.lines.iter();
		let follow = follow.filter(|line| line.kind() == Some(Type::Follows));
		assert_eq!(follow.count(), SMALL.hosts);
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
