//! The dev network: a network nobody uses, for trying a node at the size of
//! a chain that has run for years without running one for years. It's built
//! only with the `dev` feature (and for the crate's own tests), and a node is
//! of it only when told so (`--network dev`): a build without the feature has
//! none of this, and a node of the main network is held to all it ever was.
//!
//! It's the main network but for its first header ([`genesis`]): it began at
//! the start of 2025, its target is the easiest there is, and it may begin
//! with a state of many outputs. Its blocks are proven as the main network's
//! are, of the same work and the same network ([`crate::network::MAIN`]), so
//! the proofs' names are the main network's too. Only the first header
//! differs, and so no node of either takes a block of the other.
//!
//! The first outputs are made from their numbers alone ([`output`]), one every
//! [`SPACING`] positions, the positions between as if spent: the same in every
//! node told the same count. A node told `--debug-fill-outputs <n>` writes
//! them to its state as it starts ([`fill`]), as the storage benchmark does.
//! One told `--debug-genesis-outputs <n>` works out only their root
//! ([`root`]), a piece at a time, never holding them: the network's first
//! header has it. Its state is then taken from a peer at a sync point (see
//! `keeper::take`), as a new node of the main network takes it, and it takes
//! no block until then.
//!
//! What else a node of it may be told: `--debug-sync-every <k>`, sync points
//! `k` blocks apart, so a state is taken after a few blocks rather than
//! hundreds; and `--blocks <h>`, to mine to the height `h` and no further.
//! Nodes of one dev network are to be told the same count and spacing.
//!
//! And for load tests (see `docs/load-test.md`), `--no-proofs`: blocks are
//! taken whether or not the chain's proof in them is one, and mined without
//! proving. All else of a block is checked as ever, but only the proof says
//! that whoever spends an output may, so a node told this follows a chain
//! nobody else would: it's for the dev network alone. Without proving, blocks
//! would be mined as fast as they can be sent, so they come no sooner than
//! [`BLOCK_EVERY`] after one another, or `--debug-block-every <time>`. A node told
//! `--debug-fill-blocks <n>` as well makes that many as it starts, ten minutes apart
//! by their times ([`fill_blocks`]): a chain of years, for a new node to sync.

use crate::blake3;
use crate::block_bytes;
use crate::block_check::Tip;
use crate::coins::new_coins;
use crate::domain::Hash;
use crate::error::{Code, Error};
use crate::genesis::{self, Genesis};
use crate::logger::Logger;
use crate::mine::{Making, Miner, search};
use crate::mining::{Hex, How, Unproven};
use crate::name::Ops;
use crate::network::MAIN;
use crate::page_file::{self, Disk};
use crate::past::{LEVELS, SYNC_EVERY};
use crate::state::{MAX_REORG, State, StateChange, Verified};
use crate::state_tree::{HEIGHT, Output, Record, StateTree};
use crate::state_unit::{LIST, PIECE_OUTPUTS, Tree};
use crate::store::Store;
use crate::target::{Schedule, Target};
use crate::transaction;
use crate::work::Params;
use std::time::{Duration, Instant};

/// When the dev network began: the start of 2025. A chain of it is well
/// behind its time, so its target stays the easiest.
pub const BEGAN: u64 = 1_735_689_600;

/// What its first header holds for its miner's bytes.
pub const NAMED: Hash = *b"tabminer: a dev network, no main";

/// The first outputs are one every this many positions: as many pieces of
/// the state as a chain with as many outputs would have, about.
pub const SPACING: u64 = 5;

/// Its work: the main network's, but in the crate's own tests, which have
/// quicker work compiled in (its first header's would take most of a second
/// each time a node starts).
#[cfg(not(test))]
const WORK: Params = genesis::WORK;
#[cfg(test)]
const WORK: Params = crate::block_proof::tests::SMALL;

/// With `--no-proofs`, how long after a block the next is mined, at the
/// least, if it isn't told.
pub const BLOCK_EVERY: Duration = Duration::from_secs(10);

/// How far apart the blocks of [`fill_blocks`] are, in seconds: as the main network's
/// are to be, so its target stays what it began with.
pub const APART: u64 = 600;
/// The most of them: the last is in 2026, and no block may be of a time to come.
pub const MOST_BLOCKS: u32 = 100_000;

/// The most first outputs: their positions are below 2^41.
pub const MOST_OUTPUTS: u64 = 1 << 38;

const _: () = assert!((MOST_OUTPUTS - 1) * SPACING < 1 << crate::state_tree::HEIGHT);

/// What `--help` says of the dev options, after the rest.
pub const USAGE: &str = "\
Dev builds only (the dev network, for trying the node at scale):
      --network <main|dev>        the network (default main)
      --debug-fill-outputs <n>    begin the dev network with <n> outputs,
                                  written to the state as the node starts
      --debug-genesis-outputs <n> the same network, its state taken from a peer
      --debug-fill-blocks <n>     begin with a chain of <n> blocks, made as the
                                  node starts, ten minutes apart by their times
                                  (with --no-proofs)
      --debug-sync-every <k>      sync points <k> blocks apart (default 144)
      --blocks <h>                mine to the height <h> only
      --debug-block-every <time>  mine no block sooner than this after the last
      --no-proofs                 take blocks without checking their proofs, and
                                  mine without proving, a block every 10s";

/// A dev option.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Opt {
	Network,
	FillOutputs,
	GenesisOutputs,
	FillBlocks,
	SyncEvery,
	Blocks,
	BlockEvery,
	NoProofs,
}

impl Opt {
	/// Whether a value follows it.
	pub fn takes_value(self) -> bool {
		self != Opt::NoProofs
	}
}

/// The dev options, as `config`'s are.
pub const OPTIONS: [(&str, Opt); 8] = [
	("--network", Opt::Network),
	("--debug-fill-outputs", Opt::FillOutputs),
	("--debug-genesis-outputs", Opt::GenesisOutputs),
	("--debug-fill-blocks", Opt::FillBlocks),
	("--debug-sync-every", Opt::SyncEvery),
	("--blocks", Opt::Blocks),
	("--debug-block-every", Opt::BlockEvery),
	("--no-proofs", Opt::NoProofs),
];

/// What a node is told of the dev network.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Dev {
	/// `--network dev`.
	pub network: bool,
	/// `--debug-fill-outputs`.
	pub fill: Option<u64>,
	/// `--debug-genesis-outputs`.
	pub genesis: Option<u64>,
	/// `--debug-fill-blocks`.
	pub fill_blocks: Option<u32>,
	/// `--debug-sync-every`.
	pub sync_every: Option<u64>,
	/// `--blocks`.
	pub blocks: Option<u32>,
	/// `--debug-block-every`.
	pub block_every: Option<Duration>,
	/// `--no-proofs`.
	pub no_proofs: bool,
}

impl Dev {
	/// Sets the option `opt`, named `flag`, to `value`.
	pub fn set(&mut self, flag: &'static str, opt: Opt, value: &str) -> Result<(), Error> {
		let number = |most: u64| match value.parse::<u64>() {
			Ok(n) if n <= most => Ok(n),
			_ => Err(Error::new(Code::InvalidDevNumber(flag))),
		};
		match opt {
			Opt::Network => {
				self.network = match value {
					"main" => false,
					"dev" => true,
					_ => return Err(Error::new(Code::InvalidNetwork)),
				};
			}
			Opt::FillOutputs => self.fill = Some(number(MOST_OUTPUTS)?),
			Opt::GenesisOutputs => self.genesis = Some(number(MOST_OUTPUTS)?),
			Opt::FillBlocks => {
				self.fill_blocks = Some(number(u64::from(MOST_BLOCKS))? as u32);
			}
			Opt::SyncEvery => {
				let every = number(SYNC_EVERY)?;
				if every == 0 {
					return Err(Error::new(Code::InvalidDevNumber(flag)));
				}
				self.sync_every = Some(every);
			}
			Opt::Blocks => self.blocks = Some(number(u64::from(u32::MAX))? as u32),
			Opt::BlockEvery => {
				self.block_every = Some(crate::config::duration_value(value, flag)?);
			}
			Opt::NoProofs => self.no_proofs = true,
		}
		Ok(())
	}

	/// Whether what was told goes together, once all of it was: `mines`
	/// says whether the node mines.
	pub fn check(&self, mines: bool) -> Result<(), Error> {
		let told = [
			(self.fill.is_some(), "--debug-fill-outputs"),
			(self.genesis.is_some(), "--debug-genesis-outputs"),
			(self.fill_blocks.is_some(), "--debug-fill-blocks"),
			(self.sync_every.is_some(), "--debug-sync-every"),
			(self.blocks.is_some(), "--blocks"),
			(self.block_every.is_some(), "--debug-block-every"),
			(self.no_proofs, "--no-proofs"),
		];
		if let Some((_, flag)) = told.iter().find(|(told, _)| *told && !self.network) {
			return Err(Error::new(Code::NotDevNetwork(flag)));
		}
		if self.fill.is_some() && self.genesis.is_some() {
			return Err(Error::new(Code::FillAndGenesisOutputs));
		}
		if self.fill_blocks.is_some() && !self.no_proofs {
			return Err(Error::new(Code::FillBlocksWithProofs));
		}
		// (Nor on a state it's still to take.)
		if self.fill_blocks.is_some() && self.genesis.is_some() {
			return Err(Error::new(Code::FillBlocksWithoutState));
		}
		if self.blocks.is_some() && !mines {
			return Err(Error::new(Code::BlocksWithoutMine));
		}
		if self.block_every.is_some() && !mines {
			return Err(Error::new(Code::BlockEveryWithoutMine));
		}
		Ok(())
	}

	/// How the node mines.
	pub fn mines(&self) -> How {
		How {
			last: self.blocks,
			every: self.block_every.or(self.no_proofs.then_some(BLOCK_EVERY)),
			unproven: self.no_proofs,
		}
	}

	/// The network the node is of, as `genesis` has it, logged if it's the
	/// dev network: working out the root takes a while for many outputs.
	pub fn begin(&self, logger: &mut Logger) -> Genesis {
		if !self.network {
			return genesis::genesis();
		}
		let (outputs, began) = (self.outputs(), Instant::now());
		logger.log_all(format_args!(
			"Dev network: working out the root of its {outputs} first outputs..."
		));
		let genesis = self.genesis();
		logger.log_all(format_args!(
			"Dev network: {outputs} first outputs, the next position {}, the state {} (in {:.1} s)",
			genesis.next,
			Hex(&genesis.state),
			began.elapsed().as_secs_f64()
		));
		genesis
	}

	/// `store`, of the network `genesis` (as `begin` gave it), as the dev network
	/// has it: its sync points as far apart as told, and its first outputs, and
	/// blocks, written, if they're to be and aren't yet.
	pub fn ready<D: Disk>(
		&self,
		store: Store<D>,
		genesis: &Genesis,
		logger: &mut Logger,
	) -> Result<Store<D>, Error> {
		let mut store = match self.sync_every {
			Some(every) => store.with_sync_points(every),
			None => store,
		};
		// (Once there are blocks, they went on the outputs: they're all there.)
		if let Some(outputs) = self.fill
			&& store.tip().height == 0
		{
			let began = Instant::now();
			if fill(store.state_mut(), outputs)? {
				logger.log_all(format_args!(
					"Dev network: wrote its {outputs} first outputs to the state (in {:.1} s)",
					began.elapsed().as_secs_f64()
				));
			}
		}
		if let Some(blocks) = self.fill_blocks {
			let began = Instant::now();
			if fill_blocks(&mut store, genesis, (blocks, MAX_REORG as u32))? {
				logger.log_all(format_args!(
					"Dev network: made a chain of {blocks} blocks, to {} (in {:.1} s)",
					Hex(&store.tip().id()),
					began.elapsed().as_secs_f64()
				));
			}
		}
		Ok(store)
	}

	/// How many outputs the network begins with.
	pub fn outputs(&self) -> u64 {
		self.fill.or(self.genesis).unwrap_or(0)
	}

	/// The network the node is of: the main one, or the dev network of as
	/// many first outputs as it was told, whose root this works out.
	pub fn genesis(&self) -> Genesis {
		match self.network {
			true => of(self.outputs()),
			false => genesis::genesis(),
		}
	}
}

/// The dev network that begins with `outputs` outputs.
pub fn of(outputs: u64) -> Genesis {
	Genesis {
		began: BEGAN,
		named: NAMED,
		schedule: Schedule::main(Target::MOST, Target::MOST),
		work: WORK,
		next: next(outputs),
		state: crate::state::of_outputs(&root(outputs)),
		..genesis::genesis()
	}
}

/// Where the `i`th first output is.
pub fn position(i: u64) -> u64 {
	i * SPACING
}

/// The position the first new output takes after `outputs` first ones.
pub fn next(outputs: u64) -> u64 {
	match outputs {
		0 => 0,
		n => position(n - 1) + 1,
	}
}

/// The `i`th first output: a hash of its number.
pub fn output(i: u64) -> Output {
	let mut output = [0; crate::state_tree::OUTPUT];
	blake3::hash_parts(&[b"tabminer dev output", &i.to_le_bytes()], &mut output);
	output
}

/// The hash of the state of `outputs` first outputs, worked out a piece at
/// a time as the state is sent (see `state_unit`): each piece's hash, then
/// each list's of those below it, to the top's. Holds a list of each height
/// at most, never the outputs.
pub fn root(outputs: u64) -> Hash {
	let tree = StateTree::new();
	let pieces = next(outputs).div_ceil(PIECE_OUTPUTS as u64);
	// The heights of parts, from the lowest; and the hashes of parts of
	// each, but the whole tree's, as lists of the one above them have them.
	let heights: [u32; 6] = std::array::from_fn(|at| LEVELS.get(at).copied().unwrap_or(HEIGHT));
	let mut lists: [Vec<Hash>; 5] = std::array::from_fn(|_| Vec::with_capacity(LIST));
	let mut records: Vec<Record> = Vec::with_capacity(PIECE_OUTPUTS);
	let lowest = Tree::Outputs.lowest();
	let mut i = 0;
	for piece in 0..pieces {
		let base = piece << lowest;
		let end = base + PIECE_OUTPUTS as u64;
		records.clear();
		while i < outputs && position(i) < end {
			records.push((position(i), output(i)));
			i += 1;
		}
		lists[0].push(tree.records_hash(base, lowest, &records));
		// A list that's whole is a part of the one above.
		for at in 0..lists.len() - 1 {
			if lists[at].len() == LIST {
				let hash = tree.list_hash(heights[at], heights[at + 1], &lists[at]);
				lists[at].clear();
				lists[at + 1].push(hash);
			}
		}
	}
	// The last lists, which aren't whole: the rest of them is empty.
	for at in 0..lists.len() - 1 {
		if !lists[at].is_empty() {
			let hash = tree.list_hash(heights[at], heights[at + 1], &lists[at]);
			lists[at + 1].push(hash);
		}
	}
	tree.list_hash(heights[4], HEIGHT, &lists[4])
}

/// Makes the blocks of `store` after its tip, up to the height `last`, of the network
/// `genesis`: each of its reward alone, paid to nobody, [`APART`] after the one before.
/// The same in every node, and gone on with if it was stopped before. Whether there
/// were any to make.
///
/// None is proven, and only the last `whole` are otherwise as a miner's are: as long as
/// with a proof, their work done. Of those before, a node gives out only the headers,
/// whose work is for the chain's proof to state: so a chain of a year is made in a
/// minute or so, and not with 20 GB written. Nor is it all on disk before the next
/// block is: after a power cut meanwhile, the node may have to begin with no files.
pub fn fill_blocks<D: Disk>(
	store: &mut Store<D>,
	genesis: &Genesis,
	(last, whole): (u32, u32),
) -> Result<bool, Error> {
	if store.tip().height >= last {
		return Ok(false);
	}
	let _unsynced = page_file::unsynced();
	let rules = genesis.rules();
	let unproven = Unproven::new();
	let chained = unproven.nothing();
	let mut miner = Miner::new(MAIN, 1);
	let mut bytes = Vec::with_capacity(block_bytes::MOST);
	while store.tip().height < last {
		let before = *store.tip();
		let height = before.height + 1;
		let tip = Tip {
			header: before,
			times: &[before.time],
			next: store.state().next_position(),
		};
		let making = Making {
			to: NAMED,
			memo: [0; 4],
			time: before.time + APART,
			aux: [0; 32],
		};
		let mut header = miner.header(&tip, store.state(), &[], &making)?;
		let is_whole = last - height < whole;
		if is_whole {
			let target = (rules.schedule).after(rules.began, before.height, before.time);
			assert!(search(&rules.work, &target, &mut header, 0, u64::MAX));
		}
		bytes.clear();
		miner.write(&header, &chained, &mut bytes);
		if is_whole {
			unproven.lengthen(&mut bytes);
		}
		let new = new_coins(height).expect("the rewards last longer than this");
		let change = StateChange {
			spent: &[],
			outputs: &[transaction::output(&making.to, new, &making.memo)],
			hash: header.state,
			tip: header.id(),
			ops: Ops::default(),
			secrets: &[],
		};
		store.extend(&header, &bytes, Verified::without_checking(change))?;
	}
	Ok(true)
}

/// Writes the `outputs` first outputs to `state`, a new one, unless they're
/// there already. Whether it wrote them. Fails if what's there is neither
/// nothing nor them: the node was stopped while it wrote them.
pub fn fill<D: Disk>(state: &mut State<D>, outputs: u64) -> Result<bool, Error> {
	let made = state.blocks() == 0 && state.next_position() == next(outputs);
	if outputs == 0 || made {
		return Ok(false);
	}
	if state.blocks() != 0 || state.next_position() != 0 {
		return Err(Error::new(Code::DevStateHalfMade));
	}
	state.fill(outputs, position, output)?;
	Ok(true)
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::state;
	use crate::state_tree::empty_hash;
	use crate::test_support::temp_dir;
	use std::fs;

	fn told(args: &[(&'static str, &str)]) -> Result<Dev, Error> {
		let mut dev = Dev::default();
		for (flag, value) in args {
			let (_, opt) = OPTIONS.iter().find(|(name, _)| name == flag).unwrap();
			dev.set(flag, *opt, value)?;
		}
		Ok(dev)
	}

	fn code(result: Result<Dev, Error>) -> Code {
		result.unwrap_err().code().clone()
	}

	#[test]
	fn the_options() {
		let dev = told(&[
			("--network", "dev"),
			("--debug-genesis-outputs", "7"),
			("--debug-sync-every", "3"),
			("--blocks", "12"),
			("--debug-block-every", "2m"),
			("--no-proofs", ""),
		])
		.unwrap();
		let want = Dev {
			network: true,
			genesis: Some(7),
			sync_every: Some(3),
			blocks: Some(12),
			block_every: Some(Duration::from_secs(120)),
			no_proofs: true,
			fill: None,
			fill_blocks: None,
		};
		assert_eq!(dev, want);
		dev.check(true).unwrap();
		assert_eq!(dev.outputs(), 7);
		let fill = told(&[("--network", "dev"), ("--debug-fill-outputs", "9")]).unwrap();
		assert_eq!((fill.fill, fill.outputs()), (Some(9), 9));
		let blocks = told(&[("--debug-fill-blocks", "100000")]).unwrap();
		assert_eq!(blocks.fill_blocks, Some(MOST_BLOCKS));
		assert_eq!(Dev::default().outputs(), 0);
		// Each in the help, as wide as the rest of it.
		for (name, opt) in OPTIONS {
			let shown = match opt.takes_value() {
				true => format!("{name} <"),
				false => format!("{name}  "),
			};
			assert!(USAGE.contains(&shown), "{name}");
		}
		let every = told(&[("--debug-block-every", "soon")]);
		assert_eq!(code(every), Code::InvalidDuration("--debug-block-every"));
		assert!(USAGE.lines().all(|line| line.len() <= 80));
		assert!(!told(&[("--network", "main")]).unwrap().network);
		// Each in its range.
		assert_eq!(code(told(&[("--network", "x")])), Code::InvalidNetwork);
		let most = MOST_OUTPUTS.to_string();
		let over = (MOST_OUTPUTS + 1).to_string();
		told(&[("--debug-fill-outputs", &most)]).unwrap();
		let max = (u64::from(u32::MAX)).to_string();
		told(&[("--blocks", &max)]).unwrap();
		told(&[("--debug-sync-every", "144")]).unwrap();
		for (flag, value) in [
			("--debug-fill-outputs", over.as_str()),
			("--debug-genesis-outputs", "-1"),
			("--debug-sync-every", "0"),
			("--debug-sync-every", "145"),
			("--debug-fill-blocks", "100001"),
			("--blocks", "4294967296"),
			("--blocks", "x"),
		] {
			let got = code(told(&[(flag, value)]));
			assert_eq!(got, Code::InvalidDevNumber(flag), "{flag} {value}");
		}
	}

	#[test]
	fn the_options_go_together() {
		// Each only on the dev network.
		for (flag, value) in [
			("--debug-fill-outputs", "1"),
			("--debug-genesis-outputs", "1"),
			("--debug-sync-every", "1"),
			("--blocks", "1"),
			("--debug-block-every", "1"),
			("--no-proofs", ""),
			("--debug-fill-blocks", "1"),
		] {
			let dev = told(&[(flag, value)]).unwrap();
			assert_eq!(
				dev.check(true).unwrap_err().code(),
				&Code::NotDevNetwork(flag)
			);
			let mut on = dev;
			on.network = true;
			on.no_proofs |= flag == "--debug-fill-blocks";
			on.check(true).unwrap();
		}
		// Blocks made as the node starts aren't proven, and go on a state it has.
		let mut blocks = told(&[("--network", "dev"), ("--debug-fill-blocks", "1")]).unwrap();
		let refused = blocks.check(false).unwrap_err();
		assert_eq!(refused.code(), &Code::FillBlocksWithProofs);
		blocks.no_proofs = true;
		blocks.fill = Some(1);
		blocks.check(false).unwrap();
		(blocks.fill, blocks.genesis) = (None, Some(1));
		let refused = blocks.check(false).unwrap_err();
		assert_eq!(refused.code(), &Code::FillBlocksWithoutState);
		let both = told(&[
			("--network", "dev"),
			("--debug-fill-outputs", "1"),
			("--debug-genesis-outputs", "1"),
		]);
		let both = both.unwrap().check(true).unwrap_err();
		assert_eq!(both.code(), &Code::FillAndGenesisOutputs);
		let blocks = told(&[("--network", "dev"), ("--blocks", "3")]).unwrap();
		assert_eq!(
			blocks.check(false).unwrap_err().code(),
			&Code::BlocksWithoutMine
		);
		let every = told(&[("--network", "dev"), ("--debug-block-every", "3")]).unwrap();
		assert_eq!(
			every.check(false).unwrap_err().code(),
			&Code::BlockEveryWithoutMine
		);
		Dev::default().check(false).unwrap();
		// A node that doesn't mine may still take blocks with no proof.
		let unproven = told(&[("--network", "dev"), ("--no-proofs", "")]).unwrap();
		unproven.check(false).unwrap();
	}

	#[test]
	fn how_the_node_mines() {
		let mines = |args: &[(&'static str, &str)]| told(args).unwrap().mines();
		assert_eq!(mines(&[]), How::default());
		let some = mines(&[("--blocks", "7"), ("--debug-block-every", "3")]);
		let every = Some(Duration::from_secs(3));
		assert_eq!(
			(some.last, some.every, some.unproven),
			(Some(7), every, false)
		);
		// With no proving to wait for, it waits.
		let quick = mines(&[("--no-proofs", "")]);
		assert_eq!((quick.every, quick.unproven), (Some(BLOCK_EVERY), true));
		let told = mines(&[("--no-proofs", ""), ("--debug-block-every", "2")]);
		assert_eq!(told.every, Some(Duration::from_secs(2)));
	}

	#[test]
	fn the_network() {
		// Not the main one, but for what's in no header.
		let main = genesis::genesis();
		assert_eq!(Dev::default().genesis(), main);
		let dev = Dev {
			network: true,
			..Dev::default()
		};
		let empty = dev.genesis();
		let state = crate::state::of_outputs(&empty_hash());
		assert_eq!((empty.next, empty.state), (0, state));
		assert_eq!((empty.began, empty.named), (BEGAN, NAMED));
		assert_eq!((empty.nonce, empty.work), (main.nonce, WORK));
		assert_ne!(empty.identity(), main.identity());
		assert_eq!(empty.schedule.after(BEGAN, 0, BEGAN), Target::MOST);
		// Of first outputs: those in the first header, and where proofs begin.
		let some = of(3);
		let state = crate::state::of_outputs(&root(3));
		assert_eq!((some.next, some.state), (2 * SPACING + 1, state));
		assert_eq!(some.rules().begin, some.reach().hash());
		assert_ne!(some.reach().hash(), empty.reach().hash());
		assert_eq!(next(1), 1);
		assert_ne!(output(0), output(1));
	}

	/// The root, as a state written with the outputs has it.
	fn written(outputs: u64) -> Hash {
		let dir = temp_dir("dev-root");
		let path = dir.join("state.dat");
		state::create(&path).unwrap();
		let mut state = state::open(&path).unwrap();
		assert!(fill(&mut state, outputs).unwrap());
		assert_eq!(state.next_position(), next(outputs));
		let hash = state.roots()[0];
		drop(state);
		fs::remove_dir_all(&dir).unwrap();
		hash
	}

	#[test]
	fn the_root_is_the_written_states() {
		assert_eq!(root(0), empty_hash());
		// Within a piece, and across pieces.
		for outputs in [1, 2, 205, 206, 5_000] {
			assert_eq!(root(outputs), written(outputs), "{outputs}");
		}
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_the_root_across_whole_lists() {
		// A whole list of pieces, then one more piece.
		let list = (LIST * PIECE_OUTPUTS) as u64 / SPACING;
		for outputs in [list, list + 300] {
			assert_eq!(root(outputs), written(outputs), "{outputs}");
		}
	}

	#[test]
	fn a_store_is_made_ready_as_told() {
		let dir = temp_dir("dev-ready");
		let config = crate::logger::LogConfig {
			path: Some(dir.join("main.log")),
			..crate::logger::LogConfig::default()
		};
		let mut logger = Logger::without_stderr(config).unwrap();
		let dev = Dev {
			network: true,
			fill: Some(10),
			sync_every: Some(3),
			..Dev::default()
		};
		let genesis = dev.begin(&mut logger);
		assert_eq!(genesis, of(10));
		let store = crate::store::open(&dir, &genesis.first(), &genesis.rules()).unwrap();
		let store = dev.ready(store, &genesis, &mut logger).unwrap();
		assert_eq!(store.state().sync_every(), 3);
		assert_eq!(store.state().hash(), genesis.state);
		assert_eq!(store.tip().state, genesis.state);
		// Told nothing: as it was.
		let store = Dev::default().ready(store, &genesis, &mut logger).unwrap();
		assert_eq!((store.state().sync_every(), store.tip().height), (3, 0));
		// And blocks, once.
		let dev = Dev {
			fill_blocks: Some(2),
			..dev
		};
		let store = dev.ready(store, &genesis, &mut logger).unwrap();
		let tip = store.tip().id();
		assert_eq!(store.tip().height, 2);
		let store = dev.ready(store, &genesis, &mut logger).unwrap();
		assert_eq!(store.tip().id(), tip);
		drop(store);
		let log = fs::read_to_string(dir.join("main.log")).unwrap();
		assert!(log.contains("Dev network: working out the root of its 10 first outputs..."));
		assert!(log.contains("Dev network: wrote its 10 first outputs to the state"));
		let made = format!("Dev network: made a chain of 2 blocks, to {} (", Hex(&tip));
		assert_eq!(log.matches(&made).count(), 1, "{log}");
		fs::remove_dir_all(&dir).unwrap();
	}

	/// The blocks a node makes as it starts: a chain any node takes, but for the
	/// proofs, and for the work of those it gives out only the headers of.
	#[test]
	fn a_chain_of_blocks_is_made_at_once_or_in_two_goes() {
		let genesis = of(10);
		let rules = genesis.rules();
		let made = |name: &str, goes: &[(u32, u32)]| {
			let dir = temp_dir(name);
			let mut store = crate::store::open(&dir, &genesis.first(), &rules).unwrap();
			fill(store.state_mut(), 10).unwrap();
			for &go in goes {
				assert!(fill_blocks(&mut store, &genesis, go).unwrap());
				// There already: none is made.
				assert!(!fill_blocks(&mut store, &genesis, go).unwrap());
			}
			(dir, store)
		};
		let (dir, mut store) = made("dev-blocks", &[(14, 4)]);
		assert_eq!((store.tip().height, store.state().blocks()), (14, 14));
		assert_eq!(store.tip().time, BEGAN + 14 * APART);
		// The last four, as a miner's: the store they go on takes each once it's
		// checked as any block is.
		let (other_dir, mut other) = made("dev-blocks-other", &[(10, 0)]);
		assert_eq!(
			Some(other.tip().id()),
			store.header(10).unwrap().map(|h| h.id())
		);
		let mut buf = vec![0; block_bytes::MOST];
		let mut spent = Vec::with_capacity(crate::state::MAX_CHANGES);
		let mut lens = Vec::new();
		for height in 1..=14 {
			let header = store.header(height).unwrap().unwrap();
			let bytes = store.block(height, &mut buf).unwrap().unwrap();
			lens.push(bytes.len());
			assert_eq!(
				header.worked(&genesis.work).is_some(),
				height > 10,
				"{height}"
			);
			if height <= 10 {
				continue;
			}
			let mut times = [0; crate::header::MEDIAN];
			let known = other.times(&mut times).unwrap();
			let tip = Tip {
				header: *other.tip(),
				times: &times[..known],
				next: other.state().next_position(),
			};
			let any = |_: &[u8], _: &Hash, _: &Hash| true;
			let now = header.time;
			let checked = crate::block_check::check(&rules, &tip, now, bytes, &mut spent, any);
			other
				.extend(&header, bytes, checked.unwrap().change)
				.unwrap();
		}
		assert_eq!(other.tip(), store.tip());
		assert_eq!(other.state().hash(), store.state().hash());
		// As long as with a proof, or with none to speak of.
		assert!(lens[..10].iter().all(|&len| len == lens[0]), "{lens:?}");
		assert!(lens[10..].iter().all(|&len| len == lens[13]), "{lens:?}");
		assert!(lens[13] > 419_000 && lens[0] < lens[13], "{lens:?}");
		drop((store, other));
		for dir in [dir, other_dir] {
			fs::remove_dir_all(&dir).unwrap();
		}
	}

	#[test]
	fn the_outputs_are_written_once() {
		let dir = temp_dir("dev-fill");
		let path = dir.join("state.dat");
		state::create(&path).unwrap();
		let mut state = state::open(&path).unwrap();
		assert!(!fill(&mut state, 0).unwrap());
		assert!(fill(&mut state, 10).unwrap());
		// There already: not again.
		assert!(!fill(&mut state, 10).unwrap());
		assert_eq!(state.hash(), state::of_outputs(&root(10)));
		// Others than were told: half made.
		let other = fill(&mut state, 11).unwrap_err();
		assert_eq!(other.code(), &Code::DevStateHalfMade);
		drop(state);
		fs::remove_dir_all(&dir).unwrap();
	}
}
