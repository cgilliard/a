//! Mining in the node (`--mine`): a thread of its own that makes blocks
//! after one another from where the chain begins, each proven, its work
//! done, and then taken as any block is ([`crate::block_check`]), before
//! it's applied to the state.
//!
//! For trying the node out, until there's sync: the chain is the node's
//! own, from [`crate::genesis`], kept in the store (`<data dir>/state/`,
//! see `store`) and gone on with when the node starts again; and the blocks
//! go to no other node. The prover's threads are started as mining begins, and
//! the provers are made then, once: some gigabytes, and some seconds.
//!
//! A block is proven and then its nonce is searched for. The search is
//! short beside the proof (at the first target, some tens of tries, each a
//! few milliseconds), so they aren't yet done side by side, as the
//! reference has them.

use crate::block_bytes;
use crate::block_check::{Tip, check};
use crate::block_proof::{Circuits, PART_ROOMS, Proving, ROOT_ROOM};
use crate::chained::{Chain, Chaining, main_nodes};
use crate::error::{Code, Error};
use crate::genesis::{Genesis, genesis};
use crate::header::MEDIAN;
use crate::logger::Logger;
use crate::mine::{Making, Miner, Provers, search};
use crate::network::{MAIN, Network};
use crate::par;
use crate::rand::Rng;
use crate::state::MAX_CHANGES;
use crate::store::{self, Store};
use crate::transaction::Address;
use std::fmt;
use std::path::PathBuf;
use std::thread;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

/// The most changes a block this node makes has: its prover is for small
/// blocks.
const CHANGES: usize = 1024;

/// How many nonces are tried before the time is looked at again.
const TRIES: u64 = 1 << 12;

/// What mining is given: whom it pays, where the chain is, and what it
/// logs to.
pub struct Mining {
	to: Address,
	/// The store's directory.
	dir: PathBuf,
	logger: Logger,
	rng: Rng,
}

impl Mining {
	/// Mining for `to`, with the chain in `state_dir`, logging to `logger`.
	pub fn new(to: Address, state_dir: PathBuf, logger: Logger, rng: Rng) -> Self {
		Self {
			to,
			dir: state_dir,
			logger,
			rng,
		}
	}

	/// Starts its thread. It mines until the process ends, or a block it
	/// makes isn't one, which it logs.
	pub fn spawn(self) {
		let begun = thread::Builder::new()
			.name("miner".into())
			.spawn(move || self.run());
		begun.expect("the miner's thread could not be started");
	}

	fn run(mut self) {
		if let Err(error) = self.mine() {
			self.logger.log(format_args!("Mining stopped: {error}"));
		}
	}

	fn mine(&mut self) -> Result<(), Error> {
		let begun = Instant::now();
		let logger = &mut self.logger;
		let workers = thread::available_parallelism()
			.map_or(1, |n| n.get())
			.saturating_sub(1);
		let threads = par::start(workers.clamp(1, 63));
		logger.log(format_args!(
			"Mining: making the provers, on {} threads...",
			threads + 1
		));
		let genesis = genesis();
		let circuits = Circuits::new(&MAIN, genesis.work);
		let mut proving = Proving::with_rooms(&MAIN, &circuits, ROOT_ROOM, &PART_ROOMS);
		let chain = Chain::of_blocks(main_nodes(), &circuits, &proving);
		let mut chaining = Chaining::new(&chain);
		let mut store = store::open(&self.dir, &genesis.first())?;
		logger.log(format_args!(
			"Mining: ready in {} s, from block {}; blocks are paid to {}",
			begun.elapsed().as_secs(),
			store.tip().height,
			Hex(&self.to)
		));
		let mut provers = Provers {
			circuits: &circuits,
			proving: &mut proving,
			chaining: &mut chaining,
		};
		let mut log = |line: fmt::Arguments| logger.log(line);
		let to = (self.to, &mut self.rng);
		mine_blocks(
			(&genesis, &MAIN),
			&mut provers,
			&mut store,
			to,
			&mut log,
			|_| true,
		)
	}
}

/// Mines blocks of `network`, which begins at `genesis`, after the tip of
/// `store`, paying each to `to` (with a memo of `rng`'s), while `more` says
/// so of the height of the next: each made, proven, worked, taken as any
/// block is, kept, and logged by `log`. Only a block that isn't one, which
/// is a bug, ends it.
pub(crate) fn mine_blocks<D: crate::page_file::Disk>(
	(genesis, network): (&Genesis, &Network),
	provers: &mut Provers,
	store: &mut Store<D>,
	(to, rng): (Address, &mut Rng),
	log: &mut dyn FnMut(fmt::Arguments),
	mut more: impl FnMut(u32) -> bool,
) -> Result<(), Error> {
	let rules = genesis.rules();
	let mut miner = Miner::new(*network, CHANGES);
	let mut chained = provers.chaining.chained();
	let mut received = provers.chaining.chained();
	let mut spent = Vec::with_capacity(MAX_CHANGES);
	let mut bytes = vec![0; block_bytes::MOST];
	// The chain's proof goes on from the tip's: as it was received, as
	// another node's would be.
	let tip = *store.tip();
	if tip.height > 0 {
		let block = store
			.block(tip.height, &mut bytes)?
			.map(|b| block_bytes::read(b, &mut spent));
		let begin = rules.begin;
		let taken = block.flatten().is_some_and(|block| {
			(provers.chaining).received(block.proof, &begin, &tip.statement, &mut chained)
		});
		if !taken {
			log(format_args!("The tip's block isn't one: {tip:?}"));
			return Err(Error::new(Code::BlockNotProven));
		}
	}
	let mut times = [0; MEDIAN];
	while more(store.tip().height + 1) {
		let known = store.times(&mut times)?;
		let state = store.state();
		let tip = Tip {
			header: *store.tip(),
			times: &times[..known],
			next: state.next_position(),
		};
		let begun = Instant::now();
		let making = Making {
			to,
			memo: rng.bytes(),
			time: now().max(middle(tip.times) + 1),
			aux: [0; 32],
		};
		let mut made = miner.header(&tip, state, &[], &making)?;
		let reborrowed = Provers {
			circuits: provers.circuits,
			proving: &mut *provers.proving,
			chaining: &mut *provers.chaining,
		};
		miner.prove((&tip, state), &[], reborrowed, &mut chained)?;
		let proven = begun.elapsed();
		let target = (rules.schedule).after(rules.began, tip.header.height, tip.header.time);
		let mut from = 0;
		while !search(&rules.work, &target, &mut made, from, TRIES) {
			from += TRIES;
		}
		let worked = begun.elapsed() - proven;
		bytes.clear();
		miner.write(&made, &chained, &mut bytes);
		let chaining = &mut *provers.chaining;
		let proof =
			|proof: &[u8], begin: &_, end: &_| chaining.received(proof, begin, end, &mut received);
		let checked = match check(&rules, &tip, now(), &bytes, &mut spent, proof) {
			Ok(checked) => checked,
			Err(refused) => {
				log(format_args!(
					"A block this node made isn't one: {refused:?}"
				));
				return Err(Error::new(Code::BlockNotProven));
			}
		};
		let outputs = checked.outputs.len();
		store.extend(&made, &bytes, checked.change)?;
		// The next goes on from this one's proof, as it was received.
		std::mem::swap(&mut chained, &mut received);
		log(format_args!(
			"Mined block {} {}: {} outputs, {} bytes, proven in {:.1} s, worked in {} ms",
			made.height,
			Hex(&made.id()),
			outputs,
			bytes.len(),
			proven.as_secs_f64(),
			worked.as_millis()
		));
	}
	Ok(())
}

/// The middle one of `times`, as a header's time is to be after.
fn middle(times: &[u64]) -> u64 {
	let mut sorted = [0; MEDIAN];
	let sorted = &mut sorted[..times.len()];
	sorted.copy_from_slice(times);
	sorted.sort_unstable();
	sorted[sorted.len() / 2]
}

/// Now, in seconds since the start of 1970.
fn now() -> u64 {
	let since = SystemTime::now().duration_since(UNIX_EPOCH);
	since.map_or(0, |since| since.as_secs())
}

/// Bytes as digits of base sixteen.
pub(crate) struct Hex<'a>(pub &'a [u8]);

impl fmt::Display for Hex<'_> {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		self.0.iter().try_for_each(|byte| write!(f, "{byte:02x}"))
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::block_proof::tests::{LITTLE, PARTS, SMALL, circuits};
	use crate::chained::SET;
	use crate::chained::tests::small;
	use crate::network::DEV;
	use crate::node::Nodes;
	use crate::target::{Schedule, Target};
	use crate::test_support::temp_dir;
	use std::fs;

	#[test]
	fn the_middle_time() {
		assert_eq!(middle(&[5]), 5);
		assert_eq!(middle(&[9, 1, 5]), 5);
		assert_eq!(middle(&[4, 1, 3, 2]), 3);
		assert_eq!(Hex(&[0, 0xab, 7]).to_string(), "00ab07");
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_mining_blocks() {
		// As the node mines, at the prover's tests' size: from where the
		// chain begins, three blocks, each taken as any block is, applied,
		// and logged.
		crate::par::tests::started();
		let circuits = circuits();
		let mut proving = Proving::with_rooms(&DEV, circuits, LITTLE, &PARTS);
		let chain = Chain::of_blocks(Nodes::new(small(), 19, 13, SET), circuits, &proving);
		let mut chaining = Chaining::new(&chain);
		let mut provers = Provers {
			circuits,
			proving: &mut proving,
			chaining: &mut chaining,
		};
		let began = genesis();
		let begins = Genesis {
			schedule: Schedule::main(Target::MOST, Target::MOST),
			work: SMALL,
			..began
		};
		// Two blocks, and then, opened again as after a restart, a third:
		// from the second's proof, as it was kept.
		let dir = temp_dir("mining");
		let first = begins.first();
		let mut lines = Vec::new();
		let mut rng = Rng::new().unwrap();
		for (last, from) in [(2, 0), (3, 2)] {
			let mut store = store::open(&dir, &first).unwrap();
			assert_eq!(store.tip().height, from);
			let mut log = |line: fmt::Arguments| lines.push(line.to_string());
			let to = ([7; 32], &mut rng);
			let more = |height: u32| height <= last;
			mine_blocks(
				(&begins, &DEV),
				&mut provers,
				&mut store,
				to,
				&mut log,
				more,
			)
			.unwrap();
			let state = store.state();
			assert_eq!(
				(state.blocks(), state.next_position()),
				(u64::from(last), u64::from(last))
			);
		}
		assert_eq!(lines.len(), 3, "{lines:?}");
		for (line, height) in lines.iter().zip(1..) {
			assert!(
				line.starts_with(&format!("Mined block {height} ")),
				"{line}"
			);
			assert!(line.contains(": 1 outputs,"), "{line}");
		}
		fs::remove_dir_all(&dir).unwrap();
	}
}
