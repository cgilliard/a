//! Mining in the node (`--mine`): a thread of its own that makes a block
//! after each tip the chain thread gives it ([`Job`]), proves it, does its
//! work, and hands it back ([`Exchange`]), to be checked and taken as any
//! block is ([`crate::keeper`]), and sent on as any is.
//!
//! The miner has no store. What a block of no transactions reads of the
//! state is in the job ([`AtTip`]), with the chain's proof in the tip's
//! block: it's gone on from as it was received, as another node's would
//! be. The prover's threads are started as mining begins, and the provers
//! are made then, once: some gigabytes, and a few seconds. The nodes'
//! names are the main network's, built in ([`crate::chained::MAIN`]), and
//! each node is laid out as a block first needs it (a wrap as a chain
//! begins, a step by each kind of leaf the first time one is taken): so a
//! miner of blocks of the reward alone, on a chain begun, lays out one.
//!
//! A block is proven and then its nonce is searched for. The search is
//! short beside the proof (at the first target, some tens of tries, each a
//! few milliseconds), so they aren't yet done side by side, as the
//! reference has them. A job that comes while the nonce is searched for
//! ends the search; one that comes while the block is proven is taken
//! after, and the block, which is then of an old tip, is let go.

use crate::block_bytes;
use crate::block_check::{Rules, Tip};
use crate::block_proof::{Circuits, PART_ROOMS, Proving, ROOT_ROOM};
use crate::chained::{Chain, Chained, Chaining, MAIN as MAIN_NAMES, main_nodes};
use crate::domain::Hash;
use crate::error::{Code, Error};
use crate::genesis::Genesis;
use crate::header::{Header, MEDIAN};
use crate::logger::Logger;
use crate::mine::{AtTip, Making, Miner, Provers, search};
use crate::network::MAIN;
use crate::node::Said;
use crate::page_file::Disk;
use crate::par;
use crate::rand::Rng;
use crate::store::Store;
use crate::touch;
use crate::transaction::Address;
use std::fmt;
use std::sync::{Arc, Condvar, Mutex};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

/// The most changes a block this node makes has: its prover is for small
/// blocks.
const CHANGES: usize = 1024;

/// How many nonces are tried before the time is looked at again, and
/// whether a job has come.
const TRIES: u64 = 1 << 12;

/// What a block is made after: the tip, as a block after it is checked
/// against; what of the state the block reads; and the chain's proof in
/// the tip's block (none for the chain's first header). Room made once.
pub struct Job {
	pub header: Header,
	/// The times of the tip and of those before it: the first `known`.
	pub times: [u64; MEDIAN],
	pub known: usize,
	pub at: AtTip,
	pub proof: Vec<u8>,
}

impl Job {
	/// Room for a job. Allocates: made once.
	pub fn new() -> Self {
		let mut proof = Vec::with_capacity(block_bytes::MOST);
		touch::vec(&mut proof, 0);
		Self {
			header: Header::default(),
			times: [0; MEDIAN],
			known: 0,
			at: AtTip::NONE,
			proof,
		}
	}

	/// Of the tip of `store`: its block is read into `buf`, with `spent`
	/// for room. A tip's block that isn't one gives no proof, which the
	/// miner refuses. Allocates nothing.
	pub fn of<D: Disk>(
		&mut self,
		store: &mut Store<D>,
		buf: &mut [u8],
		spent: &mut Vec<u64>,
	) -> Result<(), Error> {
		self.header = *store.tip();
		self.known = store.times(&mut self.times)?;
		self.at = AtTip::of(store.state())?;
		self.proof.clear();
		if self.header.height > 0
			&& let Some(block) = store.block(self.header.height, buf)?
			&& let Some(block) = block_bytes::read(block, spent)
		{
			self.proof.extend_from_slice(block.proof);
		}
		Ok(())
	}

	/// The tip, as a block after it is checked against.
	pub fn tip(&self) -> Tip<'_> {
		Tip {
			header: self.header,
			times: &self.times[..self.known],
			next: self.at.next,
		}
	}

	/// The same as `other`. Allocates nothing.
	fn copy_from(&mut self, other: &Job) {
		(self.header, self.times) = (other.header, other.times);
		(self.known, self.at) = (other.known, other.at);
		self.proof.clear();
		self.proof.extend_from_slice(&other.proof);
	}
}

impl Default for Job {
	fn default() -> Self {
		Self::new()
	}
}

/// How long a block took: to prove, and to work.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Made {
	pub proven: Duration,
	pub worked: Duration,
}

/// Where the chain thread hands the miner jobs, and the miner hands back
/// blocks. Its lock is taken a few times a block, and held for a copy.
pub struct Exchange {
	desk: Mutex<Desk>,
	posted: Condvar,
}

struct Desk {
	job: Job,
	/// A job not yet taken.
	fresh: bool,
	block: Vec<u8>,
	made: Option<Made>,
}

impl Exchange {
	/// Room for a job and a block. Allocates: made once.
	pub fn new() -> Self {
		let mut block = Vec::with_capacity(block_bytes::MOST);
		touch::vec(&mut block, 0);
		let desk = Desk {
			job: Job::new(),
			fresh: false,
			block,
			made: None,
		};
		Self {
			desk: Mutex::new(desk),
			posted: Condvar::new(),
		}
	}

	/// A job for the miner, in place of any it hasn't taken.
	pub fn post(&self, job: &Job) {
		let mut desk = self.desk.lock().unwrap();
		desk.job.copy_from(job);
		desk.fresh = true;
		drop(desk);
		self.posted.notify_one();
	}

	/// No job: the one posted, if it wasn't taken, isn't to be. What the
	/// miner is on, it finishes.
	pub fn withdraw(&self) {
		self.desk.lock().unwrap().fresh = false;
	}

	/// Whether a job is waiting to be taken.
	pub(crate) fn fresh(&self) -> bool {
		self.desk.lock().unwrap().fresh
	}

	/// Waits for a job, and takes it into `into`.
	pub(crate) fn take(&self, into: &mut Job) {
		let mut desk = self.desk.lock().unwrap();
		while !desk.fresh {
			desk = self.posted.wait(desk).unwrap();
		}
		into.copy_from(&desk.job);
		desk.fresh = false;
	}

	/// Hands in the block `bytes`, made as `made` says; unless a job came
	/// while it was made, as it's then of an old tip. Whether it was.
	pub(crate) fn hand_in(&self, bytes: &[u8], made: Made) -> bool {
		let mut desk = self.desk.lock().unwrap();
		if desk.fresh {
			return false;
		}
		desk.block.clear();
		desk.block.extend_from_slice(bytes);
		desk.made = Some(made);
		true
	}

	/// The block handed in, if one was since the last taken, into `into`.
	/// Allocates nothing, if `into` has room for a block.
	pub fn take_block(&self, into: &mut Vec<u8>) -> Option<Made> {
		let mut desk = self.desk.lock().unwrap();
		let made = desk.made.take()?;
		into.clear();
		into.extend_from_slice(&desk.block);
		Some(made)
	}
}

impl Default for Exchange {
	fn default() -> Self {
		Self::new()
	}
}

/// What mining is given: whom it pays, what it logs to, where its jobs
/// come from, and what it calls when it has handed a block in.
pub struct Mining {
	to: Address,
	/// The network mined, and the height to mine to, if not on and on.
	genesis: Genesis,
	last: Option<u32>,
	logger: Logger,
	rng: Rng,
	exchange: Arc<Exchange>,
	handed_in: Box<dyn FnMut() + Send>,
}

impl Mining {
	/// Mining for `to` on the network `genesis` (to the height `last`, if
	/// it's given), logging to `logger`, its jobs from `exchange`; it calls
	/// `handed_in` after it hands a block in.
	pub fn new(
		to: Address,
		(genesis, last): (Genesis, Option<u32>),
		logger: Logger,
		rng: Rng,
		exchange: Arc<Exchange>,
		handed_in: Box<dyn FnMut() + Send>,
	) -> Self {
		Self {
			to,
			genesis,
			last,
			logger,
			rng,
			exchange,
			handed_in,
		}
	}

	/// Starts its thread. It mines until the process ends, or a block it
	/// was to go on from isn't one, which it logs.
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
		let genesis = self.genesis;
		let threads = par::start(workers.clamp(1, 63));
		logger.log(format_args!(
			"Mining: making the provers, on {} threads...",
			threads + 1
		));
		let circuits = Circuits::new(&MAIN, genesis.work);
		let mut proving = Proving::with_rooms(&MAIN, &circuits, ROOT_ROOM, &PART_ROOMS);
		let chain = Chain::of_blocks(main_nodes(), &circuits, &proving);
		let mut chaining = Chaining::new(&chain, &MAIN_NAMES);
		logger.log(format_args!(
			"Mining: ready in {} s; blocks are paid to {}",
			begun.elapsed().as_secs(),
			Hex(&self.to)
		));
		let mut provers = Provers {
			circuits: &circuits,
			proving: &mut proving,
			chaining: &mut chaining,
		};
		let rules = genesis.rules();
		let mut miner = Miner::new(MAIN, CHANGES);
		let mut chained = provers.chained();
		let mut job = Job::new();
		let mut bytes = Vec::with_capacity(block_bytes::MOST);
		let exchange = &self.exchange;
		let mut done = false;
		loop {
			exchange.take(&mut job);
			if !to_mine(&job, self.last) {
				if !done {
					done = true;
					let last = self.last.unwrap_or_default();
					logger.log(format_args!(
						"Mining: at the height {last}, the last to mine"
					));
				}
				continue;
			}
			let to = (self.to, &mut self.rng);
			let made = mine_on(
				&job,
				(&rules, &mut miner),
				&mut provers,
				&mut chained,
				to,
				&mut bytes,
				|| exchange.fresh(),
			)?;
			if let Some(made) = made
				&& exchange.hand_in(&bytes, made)
			{
				(self.handed_in)();
			}
		}
	}
}

/// Whether a block is to be mined on the tip of `job`: always, unless only
/// to the height `last`, and that's reached.
fn to_mine(job: &Job, last: Option<u32>) -> bool {
	last.is_none_or(|last| job.tip().header.height < last)
}

/// What mining proves with: the provers, or in the unit tests something
/// quick that proves nothing.
pub(crate) trait Proves {
	/// Proves the block `miner` made after `tip`, from the chain's proof of
	/// the tip, `chained`, which becomes the block's.
	fn prove(
		&mut self,
		miner: &mut Miner,
		at: (&Tip, &AtTip),
		chained: &mut Chained,
	) -> Result<(), Error>;
	/// Reads a chain's proof, from `begin` to `end`, from `bytes`, as
	/// received, into `into`: whether it's one.
	fn received(&mut self, bytes: &[u8], begin: &Hash, end: &Hash, into: &mut Chained) -> bool;
	/// Room for a chain's proof.
	fn chained(&self) -> Chained;
}

impl Proves for Provers<'_, '_> {
	fn prove(
		&mut self,
		miner: &mut Miner,
		at: (&Tip, &AtTip),
		chained: &mut Chained,
	) -> Result<(), Error> {
		let reborrowed = Provers {
			circuits: self.circuits,
			proving: &mut *self.proving,
			chaining: &mut *self.chaining,
		};
		miner.prove(at, &[], reborrowed, chained)
	}

	fn received(&mut self, bytes: &[u8], begin: &Hash, end: &Hash, into: &mut Chained) -> bool {
		self.chaining.received(bytes, begin, end, into)
	}

	fn chained(&self) -> Chained {
		self.chaining.chained()
	}
}

/// Makes the block after `job`'s tip, of a chain of `rules`, with `miner`
/// and `provers`, into `bytes`: paying `to` (with a memo of `rng`'s),
/// proven from the chain's proof in the tip's block (read into `chained`,
/// which becomes the block's), and its work done, unless `stop` says to
/// stop first (`None`). Fails if the tip's block has no chain's proof
/// (`BlockNotProven`): it was taken, so that's a bug. Allocates nothing,
/// but as a chain is begun, and to build an error.
pub(crate) fn mine_on(
	job: &Job,
	(rules, miner): (&Rules, &mut Miner),
	provers: &mut impl Proves,
	chained: &mut Chained,
	(to, rng): (Address, &mut Rng),
	bytes: &mut Vec<u8>,
	mut stop: impl FnMut() -> bool,
) -> Result<Option<Made>, Error> {
	let tip = job.tip();
	if tip.header.height == 0 {
		chained.name = None;
		chained.said = Said::default();
	} else if !provers.received(&job.proof, &rules.begin, &tip.header.statement, chained) {
		return Err(Error::new(Code::BlockNotProven));
	}
	let begun = Instant::now();
	let making = Making {
		to,
		memo: rng.bytes(),
		time: now().max(middle(tip.times) + 1),
		aux: [0; 32],
	};
	let mut made = miner.header(&tip, &job.at, &[], &making)?;
	provers.prove(miner, (&tip, &job.at), chained)?;
	let proven = begun.elapsed();
	let target = (rules.schedule).after(rules.began, tip.header.height, tip.header.time);
	let mut from = 0;
	while !search(&rules.work, &target, &mut made, from, TRIES) {
		if stop() {
			return Ok(None);
		}
		from += TRIES;
	}
	let worked = begun.elapsed() - proven;
	bytes.clear();
	miner.write(&made, chained, bytes);
	Ok(Some(Made { proven, worked }))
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
pub(crate) fn now() -> u64 {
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
pub(crate) mod tests {
	use super::*;
	use crate::block_check::check;
	use crate::block_proof::tests::{LITTLE, PARTS, SMALL, circuits};
	use crate::chained::SET;
	use crate::chained::tests::small;
	use crate::genesis::{Genesis, genesis};
	use crate::header::AHEAD;
	use crate::network::DEV;
	use crate::node::Nodes;
	use crate::state::MAX_CHANGES;
	use crate::store;
	use crate::target::{Schedule, Target};
	use crate::test_support::temp_dir;
	use std::fs;
	use std::path::Path;

	#[test]
	fn the_middle_time() {
		assert_eq!(middle(&[5]), 5);
		assert_eq!(middle(&[9, 1, 5]), 5);
		assert_eq!(middle(&[4, 1, 3, 2]), 3);
		assert_eq!(Hex(&[0, 0xab, 7]).to_string(), "00ab07");
	}

	/// Proves nothing, at once: for the loop around the proofs. Each chain's
	/// proof received is taken, unless it's to `refuse` them.
	pub(crate) struct Quick {
		nodes: Nodes,
		pub(crate) refuse: bool,
	}

	impl Quick {
		pub(crate) fn new(refuse: bool) -> Self {
			Self {
				nodes: Nodes::new(small(), 17, 11, SET),
				refuse,
			}
		}
	}

	impl Proves for Quick {
		fn prove(
			&mut self,
			_: &mut Miner,
			(tip, _): (&Tip, &AtTip),
			chained: &mut Chained,
		) -> Result<(), Error> {
			// It goes on from the tip's proof, as it was received: none
			// before the first block.
			let from = (tip.header.height > 0).then_some(tip.header.statement);
			assert_eq!(chained.name.map(|_| chained.said.end), from);
			// Of a leaf, so it can be written; and not as received.
			chained.name = Some([1; 32]);
			chained.said.end = [0xAA; 32];
			Ok(())
		}

		fn received(&mut self, _: &[u8], begin: &Hash, end: &Hash, into: &mut Chained) -> bool {
			into.name = Some([2; 32]);
			into.said.begin = *begin;
			into.said.end = *end;
			!self.refuse
		}

		fn chained(&self) -> Chained {
			Chained::of(&self.nodes)
		}
	}

	/// A network that begins with no target to speak of, and quick work.
	pub(crate) fn begins() -> Genesis {
		Genesis {
			schedule: Schedule::main(Target::MOST, Target::MOST),
			work: SMALL,
			..genesis()
		}
	}

	/// Mines with `provers`, of a chain that begins as `begins` does, to
	/// the height `last` in the store in `dir`, as the chain thread has it
	/// done: a job of the tip, the block mined on it, and taken as any
	/// block is. Why it stopped, if before `last`.
	fn mine_to(
		dir: &Path,
		begins: &Genesis,
		provers: &mut impl Proves,
		last: u32,
	) -> Result<(), String> {
		let rules = begins.rules();
		let mut store = store::open(dir, &begins.first(), &rules).unwrap();
		let mut miner = Miner::new(DEV, CHANGES);
		let (mut chained, mut received) = (provers.chained(), provers.chained());
		let mut job = Job::new();
		let mut buf = vec![0; block_bytes::MOST];
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		let mut bytes = Vec::with_capacity(block_bytes::MOST);
		let mut rng = Rng::new().unwrap();
		while store.tip().height < last {
			job.of(&mut store, &mut buf, &mut spent).unwrap();
			let to = ([7; 32], &mut rng);
			let mined = mine_on(
				&job,
				(&rules, &mut miner),
				provers,
				&mut chained,
				to,
				&mut bytes,
				|| false,
			);
			let made = mined.map_err(|e| e.to_string())?.expect("not stopped");
			assert!(made.worked < Duration::from_secs(5));
			let proof = |proof: &[u8], begin: &_, end: &_| {
				provers.received(proof, begin, end, &mut received)
			};
			let checked = check(&rules, &job.tip(), now(), &bytes, &mut spent, proof);
			let checked = checked.map_err(|refused| format!("refused: {refused:?}"))?;
			assert_eq!(checked.outputs.len(), 1);
			let header = checked.header;
			store.extend(&header, &bytes, checked.change).unwrap();
		}
		Ok(())
	}

	#[test]
	fn blocks_mined_kept_and_gone_on_with() {
		// The loop around the proofs: each block made on a job of the tip,
		// worked, written, taken as any block is (but for its proof), and
		// kept; and after the store is opened again, on from the tip.
		let dir = temp_dir("mining-quick");
		let mut quick = Quick::new(false);
		let begins = begins();
		mine_to(&dir, &begins, &mut quick, 2).unwrap();
		mine_to(&dir, &begins, &mut quick, 4).unwrap();
		let mut store = store::open(&dir, &begins.first(), &begins.rules()).unwrap();
		let tip = *store.tip();
		assert_eq!(tip.height, 4);
		assert_eq!(
			(store.state().blocks(), store.state().next_position()),
			(4, 4)
		);
		// Each no further ahead of now than a header may be: blocks made in
		// the same second go after the middle of the times before.
		for height in 1..=4 {
			let header = store.header(height).unwrap().unwrap();
			assert!(header.time <= now() + AHEAD);
			let mut buf = vec![0; block_bytes::MOST];
			assert!(store.block(height, &mut buf).unwrap().is_some());
		}
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_block_that_isnt_one_is_refused_and_not_gone_on_from() {
		// One this node made, refused as another's would be; and a tip
		// whose block's proof isn't one, which the miner won't go on from.
		let dir = temp_dir("mining-refused");
		let begins = begins();
		let refused = mine_to(&dir, &begins, &mut Quick::new(true), 1);
		assert_eq!(refused.unwrap_err(), "refused: Proof");
		mine_to(&dir, &begins, &mut Quick::new(false), 1).unwrap();
		let refused = mine_to(&dir, &begins, &mut Quick::new(true), 2);
		let error = Error::new(Code::BlockNotProven).to_string();
		assert_eq!(refused.unwrap_err(), error);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn mining_goes_to_the_last_height_only() {
		let mut job = Job::new();
		job.header.height = 4;
		assert!(to_mine(&job, None) && to_mine(&job, Some(5)));
		assert!(!to_mine(&job, Some(4)) && !to_mine(&job, Some(3)));
	}

	#[test]
	fn a_job_that_comes_ends_the_search() {
		// A target no nonce of the first tries meets: it's asked after
		// each, and stops the search.
		let dir = temp_dir("mining-stopped");
		let begins = Genesis {
			schedule: Schedule::main(Target::of_zeros(60), Target::MOST),
			..begins()
		};
		let rules = begins.rules();
		let mut store = store::open(&dir, &begins.first(), &rules).unwrap();
		let mut quick = Quick::new(false);
		let mut chained = quick.chained();
		let mut job = Job::new();
		let mut buf = vec![0; block_bytes::MOST];
		job.of(&mut store, &mut buf, &mut Vec::new()).unwrap();
		let mut asked = 0;
		let stop = || {
			asked += 1;
			asked == 3
		};
		let mut rng = Rng::new().unwrap();
		let mut miner = Miner::new(DEV, CHANGES);
		let mut bytes = Vec::new();
		let to = ([7; 32], &mut rng);
		let made = mine_on(
			&job,
			(&rules, &mut miner),
			&mut quick,
			&mut chained,
			to,
			&mut bytes,
			stop,
		);
		assert_eq!(made.unwrap(), None);
		assert_eq!(asked, 3);
		assert!(bytes.is_empty());
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn jobs_and_blocks_are_handed_over() {
		let exchange = Arc::new(Exchange::default());
		let mut job = Job::default();
		job.header.height = 5;
		job.proof.extend_from_slice(b"proof");
		// The miner waits for a job.
		let miner = Arc::clone(&exchange);
		let taken = thread::spawn(move || {
			let mut job = Job::new();
			miner.take(&mut job);
			(job.header.height, job.proof)
		});
		thread::sleep(Duration::from_millis(20));
		assert!(!taken.is_finished());
		exchange.post(&job);
		assert_eq!(taken.join().unwrap(), (5, b"proof".to_vec()));
		assert!(!exchange.fresh());
		// A block handed in, and taken once.
		let made = Made {
			proven: Duration::from_secs(2),
			worked: Duration::from_millis(3),
		};
		let mut block = Vec::with_capacity(block_bytes::MOST);
		assert_eq!(exchange.take_block(&mut block), None);
		assert!(exchange.hand_in(b"a block", made));
		assert_eq!(exchange.take_block(&mut block), Some(made));
		assert_eq!(block, b"a block");
		assert_eq!(exchange.take_block(&mut block), None);
		// One made while a job came is of an old tip: not handed in.
		exchange.post(&job);
		assert!(exchange.fresh());
		assert!(!exchange.hand_in(b"old", made));
		assert_eq!(exchange.take_block(&mut block), None);
		// A job withdrawn isn't to be taken.
		exchange.withdraw();
		assert!(!exchange.fresh());
		assert!(exchange.hand_in(b"new", made));
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_mining_blocks() {
		// As the node mines, at the prover's tests' size: from where the
		// chain begins, three blocks, each taken as any block is, applied,
		// and kept.
		crate::par::tests::started();
		let circuits = circuits();
		let mut proving = Proving::with_rooms(&DEV, circuits, LITTLE, &PARTS);
		let chain = Chain::of_blocks(Nodes::new(small(), 19, 13, SET), circuits, &proving);
		let names = chain.names();
		let mut chaining = Chaining::new(&chain, &names);
		let mut provers = Provers {
			circuits,
			proving: &mut proving,
			chaining: &mut chaining,
		};
		let begins = begins();
		// Two blocks, and then, opened again as after a restart, a third:
		// from the second's proof, as it was kept.
		let dir = temp_dir("mining");
		for last in [2, 3] {
			mine_to(&dir, &begins, &mut provers, last).unwrap();
			let store = store::open(&dir, &begins.first(), &begins.rules()).unwrap();
			let state = store.state();
			assert_eq!(
				(state.blocks(), state.next_position()),
				(u64::from(last), u64::from(last))
			);
		}
		fs::remove_dir_all(&dir).unwrap();
	}
}
