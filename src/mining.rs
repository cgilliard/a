//! Mining in the node (unless `--no-mine`): a thread of its own that makes a block
//! after each tip the network thread says to ([`Post`]), proves it, does its
//! work, and hands it back ([`Exchange`]), to be checked and taken as any
//! block is ([`crate::keeper`]), and sent on as any is.
//!
//! The miner chooses what its block has ([`crate::choosing`]), just as it begins
//! it. It reads all that at once, by a view of the chain, into a job ([`Job`]):
//! the hash of the state at the tip and the next position ([`AtTip`]), the outputs
//! that the transactions chosen spend, with the paths of all the block changes,
//! and the chain's proof in the tip's block. That's gone on from as it was
//! received, as another node's would be. The block is made of the job alone, so
//! nothing is held up while it's proven. The provers are made as mining begins,
//! once, on the prover's threads: some gigabytes, and a few seconds. The nodes'
//! names are the main network's, built in ([`crate::chained::MAIN`]), and
//! each node is laid out as a block first needs it (a wrap as a chain
//! begins, a step by each kind of leaf the first time one is taken): so a
//! miner of blocks of the reward alone, on a chain begun, lays out one.
//!
//! A block is proven and then its nonce is searched for. The search is
//! short beside the proof (at the first target, some tens of tries, each a
//! few milliseconds), so they aren't yet done side by side, as the
//! reference has them. A post that comes while transactions are chosen or the
//! nonce is searched for ends that; one that comes while the block is proven is
//! taken after, and the block, which is then of an old tip, is let go.

use crate::aux_own::{Laid, STAMPS_MOST};
use crate::aux_tree::{Leaf, Position};
use crate::block_body::{self, View, changes};
use crate::block_bytes;
use crate::block_check::{Rules, Tip};
use crate::block_proof::{Circuits, OUR_ROOMS, Proving};
use crate::chained::{Chain, Chained, Chaining, MAIN as MAIN_NAMES, OURS, main_nodes};
use crate::choosing::Choosing;
#[cfg(any(test, feature = "dev"))]
use crate::dev::Filled;
use crate::domain::Hash;
use crate::error::{Code, Error};
use crate::genesis::Genesis;
use crate::header::{Header, MEDIAN};
use crate::logger::Logger;
use crate::mine::{
	AtTip, Making, Miner, NAMES_MOST, NamePath, POLICIES_MOST, Path, Provers, Reads, SlotPath,
	search,
};
use crate::name::{self, Op, Record};
use crate::network::MAIN;
use crate::node::Said;
use crate::page_file::Disk;
use crate::panic_log::named_thread;
use crate::par;
use crate::rand::Rng;
use crate::slots::{self, Slot};
use crate::state_tree::Output;
use crate::store::Known;
use crate::touch;
use crate::transaction::{Address, Signed, Transaction};
use std::fmt;
use std::fs::File;
#[cfg(any(test, feature = "dev"))]
use std::sync::mpsc::Receiver;
use std::sync::{Arc, Condvar, Mutex};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

/// The most changes a block this node makes has, the reward's among them:
/// its prover is for small blocks.
pub const CHANGES: usize = 1024;
/// The most bytes of transactions a job carries.
pub const JOB_BYTES: usize = 4 << 20;

/// A leaf, for room to be made with.
const NO_LEAF: Leaf = Leaf {
	at: Position::ROOT,
	value: [0; 32],
};

/// How many nonces are tried before the time is looked at again, and
/// whether a job has come.
const TRIES: u64 = 1 << 12;

/// What the network thread says a block is to be made after: our tip. The miner
/// reads all else itself ([`crate::choosing`]).
#[derive(Clone, Debug)]
pub struct Post {
	pub header: Header,
	/// The times of the tip and of those before it: the first `known`.
	pub times: [u64; MEDIAN],
	pub known: usize,
	/// Our own leaves, as blocks are to have them now, if the node keeps any.
	pub leaves: Option<Arc<Laid>>,
}

impl Post {
	/// After the tip of `chain`, with `leaves`.
	pub fn of<D: Disk>(chain: &Known<D>, leaves: Option<Arc<Laid>>) -> Result<Self, Error> {
		let mut times = [0; MEDIAN];
		let known = chain.times(&mut times)?;
		Ok(Self {
			header: *chain.tip(),
			times,
			known,
			leaves,
		})
	}
}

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
	/// What the block's header commits to as its miner's own: the root of
	/// our aux leaves (`aux_own`) and the transactions' stamps, zero for none; and
	/// those leaves.
	pub aux: Hash,
	pub leaves: Vec<Leaf>,
	/// The transactions for the block, one after another; and each one's
	/// length, and where it goes in the block's order.
	transactions: Vec<u8>,
	lens: Vec<(usize, Goes)>,
	/// What they spend, by position: the output there, and its path.
	spent: Vec<(u64, Output, Path)>,
	/// The paths of the positions from `at.next` on that the block's
	/// outputs take, the reward's last; none if it's the reward alone.
	made: Vec<Path>,
	/// The names its operations change, by place, with their records and
	/// paths; the slots its reveals' commitments are in, and those that say
	/// how old an output is that a policy asks it of, with what they keep and
	/// their paths; and how many commits, reveals and policies there are. (Its
	/// body's bytes are its filler's to see to.) The miner proves no more than
	/// [`NAMES_MOST`] names a block, and [`POLICIES_MOST`] policies: its prover
	/// is for small blocks.
	owners: Vec<(u128, Option<Record>, NamePath)>,
	slots: Vec<SlotRead>,
	commits: usize,
	reveals: usize,
	policies: usize,
}

/// Where a transaction goes in a block's order: so that its proof is of as few
/// leaves as may be ([`crate::block_proof`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Goes {
	/// In the root's leaf, which has those that the block begins with.
	First,
	/// After those: payments that it hasn't room for, and operations on names.
	Ahead,
	/// After all the rest: what spends from policies, which are in leaves of
	/// their own, and what goes with them.
	Last,
}

/// A slot a job read: what it keeps, and the path there.
type SlotRead = (u32, Option<Slot>, SlotPath);

/// What the transactions of a job read of the state at the tip, for the
/// block after it: what's in the state, if it's the job's.
struct Reading<'a, R>(&'a R, u32);

impl<R: Reads> View for Reading<'_, R> {
	fn unspent(&mut self, position: u64) -> Result<Option<Output>, Error> {
		self.0.get(position)
	}

	fn owner(&mut self, place: u128) -> Result<Option<Address>, Error> {
		self.0.owner(place)
	}

	fn slot(&mut self, slot: u32) -> Result<Option<Slot>, Error> {
		self.0.slot(slot)
	}

	fn height(&self) -> u32 {
		self.1
	}
}

impl Job {
	/// Room for a job. Allocates: made once.
	pub fn new() -> Self {
		let mut proof = Vec::with_capacity(block_bytes::MOST);
		touch::vec(&mut proof, 0);
		let mut transactions = Vec::with_capacity(JOB_BYTES);
		touch::vec(&mut transactions, 0);
		let mut lens = Vec::with_capacity(CHANGES);
		touch::vec(&mut lens, (0, Goes::First));
		let mut spent = Vec::with_capacity(CHANGES);
		touch::vec(
			&mut spent,
			(0, [0; crate::state_tree::OUTPUT], AtTip::NONE.path),
		);
		let mut made = Vec::with_capacity(CHANGES);
		touch::vec(&mut made, AtTip::NONE.path);
		let mut owners = Vec::with_capacity(NAMES_MOST);
		touch::vec(&mut owners, (1, None, [[1; 32]; name::HEIGHT as usize]));
		let mut slots = Vec::with_capacity(name::REVEALS + POLICIES_MOST);
		touch::vec(&mut slots, (1, Some(Slot::default()), AtTip::NONE.own.2));
		let mut leaves = Vec::with_capacity(STAMPS_MOST);
		touch::vec(&mut leaves, NO_LEAF);
		Self {
			header: Header::default(),
			times: [0; MEDIAN],
			known: 0,
			at: AtTip::NONE,
			proof,
			aux: [0; 32],
			leaves,
			transactions,
			lens,
			spent,
			made,
			owners,
			slots,
			commits: 0,
			reveals: 0,
			policies: 0,
		}
	}

	/// Whether there's room for `bytes` more of a transaction that spends
	/// `spends` and makes `outputs`.
	pub fn has_room(&self, bytes: usize, spends: usize, outputs: usize) -> bool {
		let made = self.made.len().max(1) + outputs;
		self.transactions.len() + bytes <= JOB_BYTES
			&& self.lens.len() < CHANGES
			&& self.spent.len() + spends + made <= CHANGES
	}

	/// Adds the transaction `bytes`, whose signatures were checked, to the
	/// block, reading from `state` (at the tip) what it spends and the
	/// paths of what it changes: unless what it spends isn't there as it
	/// says, or what it asks of the block doesn't hold. Whether it was added.
	/// It has to have room ([`Job::has_room`]).
	/// Allocates nothing, but to build an error.
	pub fn add(&mut self, bytes: &[u8], state: &impl Reads) -> Result<bool, Error> {
		self.add_in(Goes::First, bytes, state)
	}

	/// The same, where it `goes` in the block's order.
	pub fn add_in(&mut self, goes: Goes, bytes: &[u8], state: &impl Reads) -> Result<bool, Error> {
		let transaction = Transaction::read(bytes)?;
		for (position, output) in transaction.spends() {
			if state.get(position)? != Some(output) {
				return Ok(false);
			}
		}
		if !self.fits(&transaction) {
			return Ok(false);
		}
		let height = self.header.height + 1;
		let mut view = Reading(state, height);
		if block_body::names_hold(&transaction, &mut view)?.is_err()
			|| block_body::policies_hold(&transaction, &mut view)?.is_err()
		{
			return Ok(false);
		}
		for (shown, _) in transaction.policies() {
			self.policies += 1;
			if let Some(before) = shown.way.aged(height) {
				self.read_slot(slots::of(before), state)?;
			}
		}
		for op in transaction.ops().iter() {
			match op {
				Op::Commit { .. } => self.commits += 1,
				Op::Reveal { height: at, .. } => {
					self.reveals += 1;
					self.read_slot(slots::of(at), state)?;
				}
				Op::Update { .. } => {}
			}
			if let Some(place) = changes(&op) {
				let at = self.owners.partition_point(|(at, _, _)| *at < place);
				let read = (place, state.record(place)?, state.name_path(place)?);
				self.owners.insert(at, read);
			}
		}
		for (position, output) in transaction.spends() {
			self.spent.push((position, output, state.path(position)?));
		}
		if self.made.is_empty() {
			self.made.push(self.at.path);
		}
		for _ in transaction.outputs() {
			let position = self.at.next + self.made.len() as u64;
			self.made.push(state.path(position)?);
		}
		self.transactions.extend_from_slice(bytes);
		self.lens.push((bytes.len(), goes));
		self.spent
			.sort_unstable_by_key(|(position, _, _)| *position);
		Ok(true)
	}

	/// Reads what the slot `slot` keeps, and its path, if it wasn't read yet.
	fn read_slot(&mut self, slot: u32, state: &impl Reads) -> Result<(), Error> {
		if self.slots.iter().all(|(read, _, _)| *read != slot) {
			let kept = state.slot(slot)?;
			self.slots.push((slot, kept, state.slot_path(slot)?));
		}
		Ok(())
	}

	/// Whether `transaction`'s operations on names, and its policies, fit in
	/// the block with those of the job's: no more commits or reveals than a
	/// block may have, no name twice, and no more names or policies than the
	/// miner proves.
	fn fits(&self, transaction: &Transaction) -> bool {
		if self.policies + transaction.policies().count() > POLICIES_MOST {
			return false;
		}
		let ops = transaction.ops();
		let mut commits = self.commits;
		let mut reveals = self.reveals;
		let mut names = self.owners.len();
		for op in ops.iter() {
			match op {
				Op::Commit { .. } => commits += 1,
				Op::Reveal { .. } => reveals += 1,
				Op::Update { .. } => {}
			}
			if let Some(place) = changes(&op) {
				names += 1;
				if self
					.owners
					.binary_search_by_key(&place, |(at, _, _)| *at)
					.is_ok()
				{
					return false;
				}
			}
		}
		commits <= name::COMMITS && reveals <= name::REVEALS && names <= NAMES_MOST
	}

	/// The transactions for the block, in its order.
	pub fn transactions(&self) -> impl Iterator<Item = Signed<'_>> {
		let order = [Goes::First, Goes::Ahead, Goes::Last];
		order.into_iter().flat_map(|goes| self.run(goes))
	}

	/// Those that go in one place of the block's order: as they were added.
	fn run(&self, place: Goes) -> impl Iterator<Item = Signed<'_>> {
		let mut rest = &self.transactions[..];
		self.lens.iter().filter_map(move |&(len, goes)| {
			let (bytes, others) = rest.split_at(len);
			rest = others;
			(goes == place).then(|| {
				let transaction = Transaction::read(bytes).expect("read when added");
				Signed::without_checking(transaction)
			})
		})
	}

	/// Begins a block after `post`'s, with no transactions yet and no leaves:
	/// `state` is the state after that, and `proof` the chain's proof in its block,
	/// none if it's the chain's first header. Allocates nothing.
	pub fn begin(&mut self, post: &Post, state: &impl Reads, proof: &[u8]) -> Result<(), Error> {
		(self.header, self.times, self.known) = (post.header, post.times, post.known);
		self.at = AtTip::of(state, self.header.height + 1)?;
		self.proof.clear();
		self.proof.extend_from_slice(proof);
		self.transactions.clear();
		self.lens.clear();
		self.spent.clear();
		self.made.clear();
		self.owners.clear();
		self.slots.clear();
		(self.commits, self.reveals, self.policies) = (0, 0, 0);
		self.aux = [0; 32];
		self.leaves.clear();
		Ok(())
	}

	/// The block commits to `ours`, if there are any, and to the stamps of the
	/// transactions it has.
	pub fn with_leaves(&mut self, ours: Option<&Laid>) {
		let mut leaves = std::mem::take(&mut self.leaves);
		if let Some(ours) = ours {
			let stamps = self.transactions();
			let stamps = stamps.filter_map(|signed| signed.transaction().stamp().copied());
			self.aux = ours.with_stamps(stamps, &mut leaves);
		}
		self.leaves = leaves;
	}

	/// The tip, as a block after it is checked against.
	pub fn tip(&self) -> Tip<'_> {
		Tip {
			header: self.header,
			times: &self.times[..self.known],
			next: self.at.next,
		}
	}
}

/// What the block reads of the state: what the job has of it.
impl Reads for Job {
	fn hash(&self) -> Hash {
		self.at.hash
	}

	fn next_position(&self) -> u64 {
		self.at.next
	}

	fn get(&self, position: u64) -> Result<Option<Output>, Error> {
		let at = self.spent.binary_search_by_key(&position, |(at, _, _)| *at);
		Ok(at.ok().map(|at| self.spent[at].1))
	}

	fn path(&self, position: u64) -> Result<Path, Error> {
		let next = self.at.next;
		if position == next {
			return Ok(self.at.path);
		}
		if position > next
			&& let Some(path) = self.made.get((position - next) as usize)
		{
			return Ok(*path);
		}
		match self.spent.binary_search_by_key(&position, |(at, _, _)| *at) {
			Ok(at) => Ok(self.spent[at].2),
			Err(_) => Err(Error::new(Code::OutputMissing(position))),
		}
	}

	fn roots(&self) -> [Hash; 3] {
		self.at.roots
	}

	fn record(&self, place: u128) -> Result<Option<Record>, Error> {
		let at = self.owners.binary_search_by_key(&place, |(at, _, _)| *at);
		Ok(at.ok().and_then(|at| self.owners[at].1))
	}

	fn name_path(&self, place: u128) -> Result<NamePath, Error> {
		let at = self.owners.binary_search_by_key(&place, |(at, _, _)| *at);
		Ok(self.owners[at.expect("a name the job read")].2)
	}

	fn slot(&self, slot: u32) -> Result<Option<Slot>, Error> {
		if slot == self.at.own.0 {
			return Ok(self.at.own.1);
		}
		let read = self.slots.iter().find(|(at, _, _)| *at == slot);
		Ok(read.and_then(|(_, kept, _)| *kept))
	}

	fn slot_path(&self, slot: u32) -> Result<SlotPath, Error> {
		if slot == self.at.own.0 {
			return Ok(self.at.own.2);
		}
		let read = self.slots.iter().find(|(at, _, _)| *at == slot);
		Ok(read.expect("a slot the job read").2)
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

/// Where the network thread says what the miner is to mine on, and the miner hands
/// back blocks. Its lock is taken a few times a block, and held for a copy.
pub struct Exchange {
	desk: Mutex<Desk>,
	posted: Condvar,
}

struct Desk {
	/// One not yet taken.
	post: Option<Post>,
	/// There won't be any more.
	closed: bool,
	block: Vec<u8>,
	leaves: Vec<Leaf>,
	made: Option<Made>,
	/// How often a post was waited for. Counted before the lock is let go of,
	/// which only the wait does: so a test that sees it knows of the wait.
	#[cfg(test)]
	waits: usize,
}

impl Desk {
	/// Whether whoever mines has something else to do.
	fn fresh(&self) -> bool {
		self.post.is_some() || self.closed
	}
}

impl Exchange {
	/// Holds up whoever posts or takes a block, until it's dropped.
	#[cfg(test)]
	pub(crate) fn hold(&self) -> impl Sized + '_ {
		self.desk.lock().unwrap()
	}

	/// Room for a block. Allocates: made once.
	pub fn new() -> Self {
		let mut block = Vec::with_capacity(block_bytes::MOST);
		touch::vec(&mut block, 0);
		let mut leaves = Vec::with_capacity(STAMPS_MOST);
		touch::vec(&mut leaves, NO_LEAF);
		let desk = Desk {
			post: None,
			closed: false,
			block,
			leaves,
			made: None,
			#[cfg(test)]
			waits: 0,
		};
		let exchange = Self {
			desk: Mutex::new(desk),
			posted: Condvar::new(),
		};
		// Some systems (macOS) allocate a lock, and what's waited on, when
		// it's first used. So that's now.
		let desk = exchange.desk.lock().unwrap();
		drop(exchange.posted.wait_timeout(desk, Duration::ZERO));
		exchange
	}

	/// The miner is to mine on `post`, in place of any it hasn't taken.
	pub fn post(&self, post: Post) {
		self.desk.lock().unwrap().post = Some(post);
		self.posted.notify_one();
	}

	/// There's nothing to mine on: what was posted, if it wasn't taken, isn't to
	/// be. What the miner is on, it finishes.
	pub fn withdraw(&self) {
		self.desk.lock().unwrap().post = None;
	}

	/// Nothing more is posted, nor taken: the miner ends, once it's done with a
	/// block it's proving.
	pub fn close(&self) {
		let mut desk = self.desk.lock().unwrap();
		(desk.post, desk.closed) = (None, true);
		drop(desk);
		self.posted.notify_one();
	}

	/// Whether a post is waiting to be taken, or no more come.
	pub(crate) fn fresh(&self) -> bool {
		self.desk.lock().unwrap().fresh()
	}

	/// Waits till `due`, or for that: whether it's so.
	fn fresh_by(&self, due: Instant) -> bool {
		let mut desk = self.desk.lock().unwrap();
		while !desk.fresh() {
			let left = due.saturating_duration_since(Instant::now());
			if left.is_zero() {
				return false;
			}
			#[cfg(test)]
			(desk.waits += 1);
			desk = self.posted.wait_timeout(desk, left).unwrap().0;
		}
		true
	}

	/// Waits for a post, and takes it: none if no more come.
	pub(crate) fn take(&self) -> Option<Post> {
		let mut desk = self.desk.lock().unwrap();
		while !desk.fresh() {
			#[cfg(test)]
			(desk.waits += 1);
			desk = self.posted.wait(desk).unwrap();
		}
		desk.post.take()
	}

	/// Hands in the block `bytes`, made as `made` says, whose header commits to
	/// `leaves`; unless a post came while it was made, as it's then of an old tip.
	/// Whether it was.
	pub(crate) fn hand_in(&self, bytes: &[u8], leaves: &[Leaf], made: Made) -> bool {
		let mut desk = self.desk.lock().unwrap();
		if desk.fresh() {
			return false;
		}
		desk.block.clear();
		desk.block.extend_from_slice(bytes);
		desk.leaves.clear();
		desk.leaves.extend_from_slice(leaves);
		desk.made = Some(made);
		true
	}

	/// The block handed in, if one was since the last taken, into `into`, and the
	/// leaves it commits to into `leaves`. Allocates nothing, if those have room.
	pub fn take_block(&self, into: &mut Vec<u8>, leaves: &mut Vec<Leaf>) -> Option<Made> {
		let mut desk = self.desk.lock().unwrap();
		let made = desk.made.take()?;
		into.clear();
		into.extend_from_slice(&desk.block);
		leaves.clear();
		leaves.extend_from_slice(&desk.leaves);
		Some(made)
	}
}

impl Default for Exchange {
	fn default() -> Self {
		Self::new()
	}
}

/// How a dev network is mined (see `dev`): on the main one, as fast as can
/// be, on and on.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct How {
	/// The height to mine to.
	pub last: Option<u32>,
	/// How long after a block the next is begun, at the least.
	pub every: Option<Duration>,
	/// Without proving (dev builds only).
	#[cfg(any(test, feature = "dev"))]
	pub unproven: bool,
}

/// How long after a block the next is begun ([`How::every`]).
struct Pace {
	every: Option<Duration>,
	/// The tip last mined on, and when it was first.
	on: Option<(Hash, Instant)>,
}

impl Pace {
	fn new(every: Option<Duration>) -> Self {
		Self { every, on: None }
	}

	/// When the block after `tip` is to be begun, it being `now`: the same
	/// for each job of that tip. `None` if at once.
	fn due(&mut self, tip: &Header, now: Instant) -> Option<Instant> {
		let every = self.every?;
		let id = tip.id();
		if self.on.is_none_or(|(on, _)| on != id) {
			self.on = Some((id, now));
		}
		self.on.map(|(_, since)| since + every)
	}
}

/// What mining is given: whom it pays, and what it logs to.
pub struct Mining {
	to: Address,
	/// The network mined, and how.
	genesis: Genesis,
	how: How,
	logger: Logger,
	rng: Rng,
	/// Where the blocks it hands in come from, if it makes none itself (see
	/// [`crate::dev::Filler`]).
	#[cfg(any(test, feature = "dev"))]
	filled: Option<Receiver<Filled>>,
}

/// What the miner's thread works by: where it's told what to mine on, what it
/// chooses by what a block has, and what it calls when it has handed one in.
struct Bench<'a> {
	exchange: &'a Exchange,
	choosing: Choosing<File>,
	handed_in: Box<dyn FnMut() + Send>,
}

/// Why mining ends before there's nothing more to mine on.
#[derive(Debug)]
enum Stopped {
	/// The chain's files can't be read.
	Reading(Error),
	/// A block can't be made, or gone on from.
	Making(Error),
}

impl Mining {
	/// Mining for `to` on the network `genesis`, as `how` says, logging to
	/// `logger`.
	pub fn new(to: Address, (genesis, how): (Genesis, How), logger: Logger, rng: Rng) -> Self {
		Self {
			to,
			genesis,
			how,
			logger,
			rng,
			#[cfg(any(test, feature = "dev"))]
			filled: None,
		}
	}

	/// It hands in those that `filled` has, and makes none.
	#[cfg(any(test, feature = "dev"))]
	pub fn filled(self, filled: Receiver<Filled>) -> Self {
		let filled = Some(filled);
		Self { filled, ..self }
	}

	/// Starts its thread: it's told what to mine on by `exchange`, chooses by
	/// `choosing` what a block has, and calls `handed_in` after it hands one in. It
	/// mines until the exchange is closed; or a block it was to go on from isn't
	/// one, which it logs; or it can't read the chain, which `failed` is told.
	pub fn spawn(
		mut self,
		exchange: Arc<Exchange>,
		choosing: Choosing<File>,
		handed_in: Box<dyn FnMut() + Send>,
		failed: Box<dyn FnOnce(Error) + Send>,
	) -> thread::JoinHandle<()> {
		named_thread("miner", move || {
			let bench = Bench {
				exchange: &exchange,
				choosing,
				handed_in,
			};
			match self.mine(bench) {
				Ok(()) => {}
				Err(Stopped::Making(error)) => {
					self.logger.log(format_args!("Mining stopped: {error}"));
				}
				Err(Stopped::Reading(error)) => failed(error),
			}
		})
	}

	fn mine(&mut self, bench: Bench) -> Result<(), Stopped> {
		#[cfg(any(test, feature = "dev"))]
		if let Some(filled) = self.filled.take() {
			self.logger
				.log(format_args!("Mining: ready; each block is full"));
			hand_in_filled(&filled, self.how, bench);
			return Ok(());
		}
		#[cfg(any(test, feature = "dev"))]
		if self.how.unproven {
			self.logger.log(format_args!(
				"Mining: ready, without proving; blocks are paid to {}",
				crate::address::encode(&self.to)
			));
			return self.go_on(&mut Unproven::new(), bench);
		}
		let begun = Instant::now();
		let logger = &mut self.logger;
		let genesis = self.genesis;
		let threads = par::start_all();
		logger.log(format_args!(
			"Mining: making the provers, on {} threads...",
			threads + 1
		));
		let circuits = Circuits::new(&MAIN, genesis.work);
		let mut proving = Proving::with_rooms(&MAIN, &circuits, &OUR_ROOMS);
		let chain = Chain::of_blocks(main_nodes(), &circuits, &OUR_ROOMS);
		let mut chaining = Chaining::new(&chain, &MAIN_NAMES, &OURS);
		logger.log(format_args!(
			"Mining: ready in {} s; blocks are paid to {}",
			begun.elapsed().as_secs(),
			crate::address::encode(&self.to)
		));
		let mut provers = Provers {
			circuits: &circuits,
			proving: &mut proving,
			chaining: &mut chaining,
		};
		self.go_on(&mut provers, bench)
	}

	/// Mines on what's posted, with `provers`, till no more is.
	fn go_on(&mut self, provers: &mut impl Proves, bench: Bench) -> Result<(), Stopped> {
		let Bench {
			exchange,
			mut choosing,
			mut handed_in,
		} = bench;
		let rules = self.genesis.rules();
		let logger = &mut self.logger;
		let mut miner = Miner::new(MAIN, CHANGES);
		let mut chained = provers.chained();
		let mut job = Job::new();
		let mut bytes = Vec::with_capacity(block_bytes::MOST);
		let mut done = false;
		let mut pace = Pace::new(self.how.every);
		while let Some(post) = exchange.take() {
			if !to_mine(&post, self.how.last) {
				if !done {
					done = true;
					let last = self.how.last.unwrap_or_default();
					logger.log(format_args!(
						"Mining: at the height {last}, the last to mine"
					));
				}
				continue;
			}
			// (One that comes meanwhile is of the newest tip there is.)
			if let Some(due) = pace.due(&post.header, Instant::now())
				&& exchange.fresh_by(due)
			{
				continue;
			}
			// What the block has is chosen now, not as the tip came: so it has what
			// came since. If the tip is another by now, it's posted soon.
			let chosen = choosing.job(&post, &mut job, || exchange.fresh());
			if !chosen.map_err(Stopped::Reading)? {
				continue;
			}
			let to = (self.to, &mut self.rng);
			let made = mine_on(
				&job,
				(&rules, &mut miner),
				provers,
				&mut chained,
				to,
				&mut bytes,
				|| exchange.fresh(),
			);
			if let Some(made) = made.map_err(Stopped::Making)?
				&& exchange.hand_in(&bytes, &job.leaves, made)
			{
				handed_in();
			}
		}
		Ok(())
	}
}

/// Hands in the blocks of `filled`, each as long after the tip it's on was posted as `how`
/// says, till no more are.
#[cfg(any(test, feature = "dev"))]
fn hand_in_filled(filled: &Receiver<Filled>, how: How, bench: Bench) {
	let Bench {
		exchange,
		mut handed_in,
		..
	} = bench;
	let mut pace = Pace::new(how.every);
	let mut next: Option<Filled> = None;
	while let Some(post) = exchange.take() {
		if !to_mine(&post, how.last) {
			continue;
		}
		let tip = (post.header.height, post.header.id());
		let on = |next: &Filled| (next.header.height - 1, next.header.before);
		// (One is made for each tip there is, before that's posted; and not each is.)
		while (next.as_ref()).is_none_or(|next| on(next).0 <= tip.0 && on(next) != tip) {
			let Ok(made) = filled.recv() else {
				return;
			};
			next = Some(made);
		}
		let due = pace.due(&post.header, Instant::now());
		if due.is_some_and(|due| exchange.fresh_by(due)) {
			continue;
		}
		let made = Made {
			proven: Duration::ZERO,
			worked: Duration::ZERO,
		};
		if let Some(next) = next.as_ref().filter(|next| on(next) == tip)
			&& exchange.hand_in(&next.block, &next.leaves, made)
		{
			handed_in();
		}
	}
}

/// Whether a block is to be mined on `post`: always, unless only to the height
/// `last`, and that's reached.
fn to_mine(post: &Post, last: Option<u32>) -> bool {
	last.is_none_or(|last| post.header.height < last)
}

/// What mining proves with: the provers, or in the unit tests something
/// quick that proves nothing.
pub(crate) trait Proves {
	/// Proves the block `miner` made after `tip`, from the chain's proof of
	/// the tip, `chained`, which becomes the block's.
	fn prove(
		&mut self,
		miner: &mut Miner,
		at: (&Tip, &Job),
		transactions: &[Signed],
		chained: &mut Chained,
	) -> Result<(), Error>;
	/// Reads a chain's proof, from `begin` to `end`, from `bytes`, as
	/// received, into `into`: whether it's one.
	fn received(&mut self, bytes: &[u8], begin: &Hash, end: &Hash, into: &mut Chained) -> bool;
	/// Room for a chain's proof.
	fn chained(&self) -> Chained;
	/// `block` is made, and written, its proof last: nothing more to do, but
	/// for what makes no proofs ([`Unproven`]).
	fn written(&self, _block: &mut Vec<u8>) {}
}

impl Proves for Provers<'_, '_> {
	fn prove(
		&mut self,
		miner: &mut Miner,
		at: (&Tip, &Job),
		transactions: &[Signed],
		chained: &mut Chained,
	) -> Result<(), Error> {
		let reborrowed = Provers {
			circuits: self.circuits,
			proving: &mut *self.proving,
			chaining: &mut *self.chaining,
		};
		miner.prove(at, transactions, reborrowed, chained)
	}

	fn received(&mut self, bytes: &[u8], begin: &Hash, end: &Hash, into: &mut Chained) -> bool {
		self.chaining.received(bytes, begin, end, into)
	}

	fn chained(&self) -> Chained {
		self.chaining.chained()
	}
}

/// What a node that doesn't look at proofs mines with (`--no-proofs`): in a
/// block goes a proof of nothing, as long as a real one, so blocks are as
/// large as they'll be. On the dev network only: see `dev`.
#[cfg(any(test, feature = "dev"))]
pub(crate) struct Unproven {
	nodes: crate::node::Nodes,
	/// How much shorter a proof of nothing is than a real one.
	short: usize,
}

#[cfg(any(test, feature = "dev"))]
impl Unproven {
	/// How long a real one is: they're 415 to 421 KB, whatever's proven.
	pub(crate) const LONG: usize = 419_000;
	const _LONG: () = assert!(Self::LONG <= crate::chained::PROOF_MOST);
	/// What it's a proof by.
	const NAME: Hash = *b"tabminer: a block with no proof.";

	pub(crate) fn new() -> Self {
		let nodes = main_nodes();
		let short = Self::LONG - Chained::of(&nodes).bytes();
		Self { nodes, short }
	}

	/// The proof of nothing.
	pub(crate) fn nothing(&self) -> Chained {
		let mut chained = Chained::of(&self.nodes);
		chained.name = Some(Self::NAME);
		chained
	}

	/// The block `block`, whose proof is of nothing, is as long as with a real one.
	pub(crate) fn lengthen(&self, block: &mut Vec<u8>) {
		block.resize(block.len() + self.short, 0);
	}
}

#[cfg(any(test, feature = "dev"))]
impl Proves for Unproven {
	fn prove(
		&mut self,
		_: &mut Miner,
		_: (&Tip, &Job),
		_: &[Signed],
		chained: &mut Chained,
	) -> Result<(), Error> {
		chained.name = Some(Self::NAME);
		Ok(())
	}

	fn received(&mut self, _: &[u8], _: &Hash, _: &Hash, _: &mut Chained) -> bool {
		true
	}

	fn chained(&self) -> Chained {
		Chained::of(&self.nodes)
	}

	fn written(&self, block: &mut Vec<u8>) {
		self.lengthen(block);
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
		aux: job.aux,
	};
	let mut transactions = miner.list();
	transactions.extend(job.transactions());
	let made = miner.header(&tip, job, &transactions, &making);
	let made = made.and_then(|made| {
		provers.prove(miner, (&tip, job), &transactions, chained)?;
		Ok(made)
	});
	miner.give_back(transactions);
	let mut made = made?;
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
	provers.written(bytes);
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
	#[cfg(not(coverage))]
	use crate::block_proof::Leaf;
	use crate::block_proof::tests::{LITTLE_ROOMS, SMALL, circuits};
	use crate::chained::SET;
	use crate::chained::tests::small;
	use crate::genesis::{Genesis, genesis};
	use crate::header::AHEAD;
	use crate::network::DEV;
	use crate::node::Nodes;
	use crate::state::MAX_CHANGES;
	use crate::store;
	use crate::store::Store;
	use crate::target::{Schedule, Target};
	use crate::test_support::{HUNG, temp_dir, wait_until};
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
			(tip, _): (&Tip, &Job),
			_: &[Signed],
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

	/// `header`, after `before`, states how far the chain comes, the next output going
	/// to `next`; and its work is done.
	pub(crate) fn state_and_work(
		header: &mut Header,
		next: u64,
		(rules, before): (&Rules, &Header),
	) {
		let height = before.height + 1;
		let reach = crate::reach::Reach {
			height,
			next,
			state: header.state,
			tip: header.before,
		};
		header.statement = reach.hash();
		let target = (rules.schedule).after(rules.began, before.height, before.time);
		for n in 0u64.. {
			header.nonce[..8].copy_from_slice(&n.to_le_bytes());
			let worked = crate::work::work(&rules.work, height, &header.work(), &header.nonce);
			if target.met(&worked.result) {
				header.mix = worked.mix;
				return;
			}
		}
	}

	/// What a miner is told of the tip of `store`. Allocates nothing, unlike what the
	/// network thread goes by as it's made ([`Store::known`]).
	fn post_of(store: &Store<File>) -> Post {
		let mut times = [0; MEDIAN];
		let known = store.times(&mut times).unwrap();
		Post {
			header: *store.tip(),
			times,
			known,
			leaves: None,
		}
	}

	/// Begins `job` after the tip of `store`, with nothing of a pool's. `buf` and
	/// `spent` are room for a block.
	fn begin(job: &mut Job, store: &mut Store<File>, (buf, spent): (&mut [u8], &mut Vec<u64>)) {
		let post = post_of(store);
		let block = store.block(post.header.height, buf).unwrap();
		let block = block.and_then(|block| block_bytes::read(block, spent));
		let proof = block.map_or(&[][..], |block| block.proof);
		job.begin(&post, store.state(), proof).unwrap();
	}

	/// What the miner of `store`'s chain makes its next block of, if nothing waits
	/// for one.
	pub(crate) fn job_on(store: &Store<File>) -> Job {
		let texts = crate::pool::Texts::new(1 << 10);
		let mut choosing = Choosing::new(store.followed_by().unwrap(), texts, 1);
		let mut job = Job::new();
		let post = post_of(store);
		assert!(choosing.job(&post, &mut job, || false).unwrap());
		job
	}

	/// Mines with `provers`, of a chain that begins as `begins` does, to
	/// the height `last` in the store in `dir`, as the network thread has it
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
			begin(&mut job, &mut store, (&mut buf, &mut spent));
			let to = ([7; 32], &mut rng);
			let start = Instant::now();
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
			// How long each part took, of all it took.
			assert!(made.proven + made.worked <= start.elapsed());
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
	fn a_job_carries_payments_into_the_block() {
		// What the job is given of the pool is in the block, read from the
		// state as it is at the tip; what isn't there as it says isn't
		// added. Mined again, it allocates nothing.
		let dir = temp_dir("mining-pays");
		let mut quick = Quick::new(false);
		let begins = begins();
		// Three, so the outputs' positions, from 3, cross a boundary of
		// the tree, and their paths differ.
		mine_to(&dir, &begins, &mut quick, 3).unwrap();
		let rules = begins.rules();
		let mut store = store::open(&dir, &begins.first(), &rules).unwrap();
		let coin = store.state().get(0).unwrap().unwrap();
		let value = u64::from_le_bytes(coin[32..40].try_into().unwrap());
		let pay = |coin: &Output| {
			let paid = crate::transaction::output(&[9; 32], value - 1_000_000, &[0; 16]);
			let input = crate::transaction::Input::of(0, coin);
			let draft = crate::transaction::Draft::new(&[([7; 32], input)], &[paid]).unwrap();
			draft.as_bytes().to_vec()
		};
		let mut job = Job::new();
		let (mut buf, mut spent) = (vec![0; block_bytes::MOST], Vec::with_capacity(MAX_CHANGES));
		begin(&mut job, &mut store, (&mut buf, &mut spent));
		let mut other = coin;
		other[39] ^= 1;
		assert!(!job.add(&pay(&other), store.state()).unwrap());
		assert_eq!(job.transactions().count(), 0);
		assert!(job.has_room(6_344, 1, 1));
		assert!(job.add(&pay(&coin), store.state()).unwrap());
		assert_eq!(job.transactions().count(), 1);
		// What it reads of the state is the state's: what's spent, and the
		// paths of each change.
		assert_eq!(job.get(0).unwrap(), Some(coin));
		assert_eq!(job.get(1).unwrap(), None);
		for position in [0, 3, 4] {
			let path = store.state().path(position).unwrap();
			assert_eq!(job.path(position).unwrap(), path);
		}
		assert!(job.path(5).is_err());
		assert_ne!(
			store.state().path(3).unwrap(),
			store.state().path(4).unwrap()
		);
		let mut miner = Miner::new(DEV, CHANGES);
		let mut chained = quick.chained();
		let mut bytes = Vec::with_capacity(block_bytes::MOST);
		let mut rng = Rng::new().unwrap();
		let mut mine = |chained: &mut Chained, bytes: &mut Vec<u8>| {
			let to = ([7; 32], &mut rng);
			let mined = mine_on(
				&job,
				(&rules, &mut miner),
				&mut quick,
				chained,
				to,
				bytes,
				|| false,
			);
			mined.unwrap().unwrap();
		};
		mine(&mut chained, &mut bytes);
		let n = crate::test_support::allocations_during(|| mine(&mut chained, &mut bytes));
		assert_eq!(n, 0);
		let mut checker = Quick::new(false);
		let mut received = checker.chained();
		let proof =
			|proof: &[u8], begin: &_, end: &_| checker.received(proof, begin, end, &mut received);
		let checked = check(&rules, &job.tip(), now(), &bytes, &mut spent, proof).unwrap();
		assert_eq!(checked.outputs.len(), 2);
		assert_eq!(checked.outputs[0][..32], [9; 32]);
		store
			.extend(&checked.header, &bytes, checked.change)
			.unwrap();
		assert_eq!(store.state().get(0).unwrap(), None);
		drop(store);
		fs::remove_dir_all(&dir).unwrap();
	}

	/// Mines one block of `transactions` (unsigned, as the proof's not
	/// checked) on the tip of the store in `dir`, and takes it.
	fn mine_with(dir: &Path, begins: &Genesis, transactions: &[Vec<u8>]) {
		mine_these(dir, begins, &mut Quick::new(false), [7; 32], transactions);
	}

	/// The same, with `provers`, for `to`.
	fn mine_these(
		dir: &Path,
		begins: &Genesis,
		provers: &mut impl Proves,
		to: Address,
		transactions: &[Vec<u8>],
	) {
		let rules = begins.rules();
		let mut store = store::open(dir, &begins.first(), &rules).unwrap();
		let (mut chained, mut received) = (provers.chained(), provers.chained());
		let mut job = Job::new();
		let mut buf = vec![0; block_bytes::MOST];
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		let mut bytes = Vec::with_capacity(block_bytes::MOST);
		begin(&mut job, &mut store, (&mut buf, &mut spent));
		for transaction in transactions {
			assert!(job.add(transaction, store.state()).unwrap());
		}
		let mut miner = Miner::new(DEV, CHANGES);
		let to = (to, &mut Rng::new().unwrap());
		let rules = (&rules, &mut miner);
		let mined = mine_on(&job, rules, provers, &mut chained, to, &mut bytes, || false);
		mined.unwrap().unwrap();
		let proof =
			|proof: &[u8], begin: &_, end: &_| provers.received(proof, begin, end, &mut received);
		let checked = check(
			&begins.rules(),
			&job.tip(),
			now(),
			&bytes,
			&mut spent,
			proof,
		);
		let checked = checked.unwrap();
		store
			.extend(&checked.header, &bytes, checked.change)
			.unwrap();
	}

	/// A name committed to, revealed and handed on, in blocks mined as any
	/// are: each in the state after its block. A job takes no more of a
	/// name than a block may, nor what doesn't hold against the state.
	#[test]
	fn names_are_mined_into_blocks() {
		use crate::name::{Name, Record};
		use crate::transaction::{Draft, Input, output};
		let dir = temp_dir("mining-names");
		let begins = begins();
		mine_to(&dir, &begins, &mut Quick::new(false), 3).unwrap();
		let rules = begins.rules();
		let (me, them) = ([7; 32], [8; 32]);
		let record = |owner| Record {
			name: Name::new("alice").unwrap(),
			owner,
			value: [1; 32],
			data: [2; 32],
		};
		let salt = [3; 32];
		// Spends the reward at `position` for `ops`, its updates ours.
		let naming = |position: u64, ops: &[Op]| {
			let store = store::open(&dir, &begins.first(), &rules).unwrap();
			let coin = store.state().get(position).unwrap().unwrap();
			let value = u64::from_le_bytes(coin[32..40].try_into().unwrap());
			let change = output(&me, value - 1_000_000, &[0; 16]);
			let input = [(me, Input::of(position, &coin))];
			let draft = Draft::owned(&input, &[change], ops, me).unwrap();
			draft.as_bytes().to_vec()
		};
		let commit = Op::Commit {
			commitment: record(me).commit(&salt),
		};
		mine_with(&dir, &begins, &[naming(0, &[commit])]);
		let place = Name::new("alice").unwrap().place();
		{
			let store = store::open(&dir, &begins.first(), &rules).unwrap();
			let kept = store.state().slot_of(4).unwrap().unwrap();
			assert_eq!(kept.commitment, record(me).commit(&salt));
		}
		// Revealed in its time: six blocks on.
		mine_to(&dir, &begins, &mut Quick::new(false), 9).unwrap();
		let reveal = Op::Reveal {
			record: record(me),
			salt,
			height: 4,
		};
		mine_with(&dir, &begins, &[naming(1, &[reveal])]);
		let store = store::open(&dir, &begins.first(), &rules).unwrap();
		let held = store.state().name(place).unwrap().unwrap();
		assert_eq!(Record::from_bytes(&held), Some(record(me)));
		let kept = store.state().slot_of(4).unwrap().unwrap();
		assert_eq!(kept.commitment, slots::NOTHING);
		// A job takes one change of a name, and only its owner's.
		let mut job = Job::new();
		let (mut buf, mut spent) = (vec![0; block_bytes::MOST], Vec::with_capacity(MAX_CHANGES));
		let mut store = store;
		begin(&mut job, &mut store, (&mut buf, &mut spent));
		let handed = Op::Update {
			record: record(them),
		};
		drop(store);
		let theirs = naming(2, &[handed]);
		let again = naming(3, &[handed]);
		let mut store = store::open(&dir, &begins.first(), &rules).unwrap();
		begin(&mut job, &mut store, (&mut buf, &mut spent));
		assert!(job.add(&theirs, store.state()).unwrap());
		assert!(!job.add(&again, store.state()).unwrap());
		assert_eq!(job.get(3).unwrap(), None);
		drop(store);
		mine_with(&dir, &begins, &[theirs]);
		let store = store::open(&dir, &begins.first(), &rules).unwrap();
		let held = store.state().name(place).unwrap().unwrap();
		assert_eq!(Record::from_bytes(&held), Some(record(them)));
		// Now it's theirs: ours to hand on no more.
		let mut store = store;
		begin(&mut job, &mut store, (&mut buf, &mut spent));
		drop(store);
		let ours = naming(3, &[handed]);
		let store = store::open(&dir, &begins.first(), &rules).unwrap();
		assert!(!job.add(&ours, store.state()).unwrap());
		drop(store);
		fs::remove_dir_all(&dir).unwrap();
	}

	/// What spends from policies, in blocks mined as any are: a job takes only
	/// what the next block may have, with all that its proof reads of the state.
	#[test]
	fn policies_are_mined_into_blocks() {
		use crate::block_proof::tests::{POLICY_ROOMS, leafed};
		use crate::policy::{Outputs, Policy, Way, cover, lock};
		use crate::test_support::allocations_during;
		use crate::transaction::{Draft, Input, Using, output};
		let dir = temp_dir("mining-policies");
		let begins = begins();
		mine_to(&dir, &begins, &mut Quick::new(false), 3).unwrap();
		let rules = begins.rules();
		let me = [7; 32];
		let secret = [3; 32];
		let bound = [output(&[9; 32], 1_000, &[0; 16])];
		let shown = [Way {
			lock: Some(lock(&secret)),
			older: 4,
			..Way::OPEN
		}];
		let binding = [Way {
			older: 3,
			outputs: Outputs::These(cover(&bound)),
			..Way::OPEN
		}];
		let later = [Way {
			after: 9,
			..Way::OPEN
		}];
		let policies = [&shown, &shown, &shown, &binding, &later].map(|ways| Policy(ways));
		// Block 4 pays them, at the positions from 3 on.
		let open = || store::open(&dir, &begins.first(), &rules).unwrap();
		let paying = |at: u64, outputs: &[Output]| {
			let coin = open().state().get(at).unwrap().unwrap();
			let input = [(me, Input::of(at, &coin))];
			let draft = Draft::new(&input, outputs).unwrap();
			draft.as_bytes().to_vec()
		};
		let coins = policies.map(|policy| output(&policy.address(), 1_000, &[0; 16]));
		mine_with(&dir, &begins, &[paying(0, &coins)]);
		let using = |at: usize| {
			let spent = Using {
				policy: policies[at],
				way: 0,
				inputs: &[Input::of(3 + at as u64, &coins[at])],
				updates: &[],
				signing: 0,
				secret: (at < 3).then_some(secret),
				state: 0,
				covered: u16::from(at == 3),
			};
			// The first has a signer too, whose input comes before the policy's
			// and is after it in the state.
			let coin = open().state().get(8).unwrap().unwrap();
			let fee = [(me, Input::of(8, &coin))];
			let fee = &fee[..usize::from(at == 0)];
			let draft = Draft::with_policies(fee, &[spent], &bound).unwrap();
			draft.as_bytes().to_vec()
		};
		let spends: [Vec<u8>; 5] = std::array::from_fn(using);
		let mut job = Job::new();
		let (mut buf, mut spent) = (vec![0; block_bytes::MOST], Vec::with_capacity(MAX_CHANGES));
		// In block 7 the first three are three blocks old, not four.
		mine_to(&dir, &begins, &mut Quick::new(false), 6).unwrap();
		let mut store = open();
		begin(&mut job, &mut store, (&mut buf, &mut spent));
		assert!(!job.add(&spends[0], store.state()).unwrap());
		assert!(job.add(&spends[3], store.state()).unwrap());
		drop(store);
		// In block 8 they're old enough. The last is for block 9.
		mine_to(&dir, &begins, &mut Quick::new(false), 7).unwrap();
		let payments = [1, 2].map(|at| paying(at, &bound));
		let mut store = open();
		let allocated = allocations_during(|| {
			begin(&mut job, &mut store, (&mut buf, &mut spent));
			let state = store.state();
			assert!(!job.add_in(Goes::Last, &spends[4], state).unwrap());
			assert!(job.add_in(Goes::Ahead, &payments[0], state).unwrap());
			for spend in &spends[..4] {
				assert!(job.add_in(Goes::Last, spend, state).unwrap());
			}
			assert!(job.add(&payments[1], state).unwrap());
		});
		assert_eq!(allocated, 0);
		// Three of an age read one slot; and each is where it goes in the block,
		// and of those that go in one place, as they were added.
		assert_eq!((job.slots.len(), job.policies), (2, 4));
		let id = |transaction: &Transaction| transaction.commitment(&DEV);
		let order = job.transactions().map(|signed| id(&signed.transaction()));
		let expected = [&payments[1], &payments[0]].into_iter();
		let expected = expected.chain(&spends[..4]);
		assert!(order.eq(expected.map(|bytes| id(&Transaction::read(bytes).unwrap()))));
		// Made and proven from the job alone, it's the block the state makes.
		let mut miner = Miner::new(DEV, CHANGES);
		let making = Making {
			to: me,
			memo: [0; 16],
			time: now(),
			aux: [0; 32],
		};
		let transactions: Vec<Signed> = job.transactions().collect();
		let tip = job.tip();
		let header = miner
			.header(&tip, store.state(), &transactions, &making)
			.unwrap();
		assert_eq!(
			miner.header(&tip, &job, &transactions, &making).unwrap(),
			header
		);
		let mut proving = Proving::with_rooms(&DEV, circuits(), &POLICY_ROOMS);
		let mut leaves = 0;
		let mut take = |proving: &mut Proving| {
			leafed(proving);
			leaves += 1;
		};
		let after = miner
			.gather((&tip, &job), &transactions, &mut proving, &mut take)
			.unwrap();
		assert!(leaves > 1);
		assert_eq!(after.hash(), header.statement);
		// A job takes no more policies than the miner has room for; and what's
		// read for ages is no reveal's place.
		job.policies = POLICIES_MOST;
		assert!(!job.add(&spends[0], store.state()).unwrap());
		drop(store);
		// Taken by a node, the block's slot has the secrets.
		let all: Vec<Vec<u8>> = payments.into_iter().chain(spends[..4].to_vec()).collect();
		mine_with(&dir, &begins, &all);
		let store = open();
		let slot = store.state().slot_of(8).unwrap().unwrap();
		assert_eq!(slot.secrets, slots::all_shown(&[secret; 3]));
		assert!((3..7).all(|at| store.state().get(at).unwrap().is_none()));
		drop(store);
		fs::remove_dir_all(&dir).unwrap();
	}

	/// The slots read for policies' ages take no reveal's place.
	#[test]
	fn a_job_has_room_for_reveals_whatever_the_ages() {
		use crate::name::{Name, Record};
		use crate::transaction::{Draft, Input, output};
		let me = [7; 32];
		let coin = output(&me, 10, &[0; 16]);
		let reveal = Op::Reveal {
			record: Record {
				name: Name::new("alice").unwrap(),
				owner: me,
				value: [1; 32],
				data: [2; 32],
			},
			salt: [3; 32],
			height: 4,
		};
		let draft = Draft::owned(&[(me, Input::of(0, &coin))], &[coin], &[reveal], me).unwrap();
		let transaction = Transaction::read(draft.as_bytes()).unwrap();
		let mut job = Job::new();
		for slot in 0..2 * name::REVEALS as u32 {
			job.slots.push((slot, None, AtTip::NONE.own.2));
		}
		job.reveals = name::REVEALS - 1;
		assert!(job.fits(&transaction));
		job.reveals = name::REVEALS;
		assert!(!job.fits(&transaction));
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

	/// A post of a tip at `height`, for who looks at no more.
	fn post_at(height: u32) -> Post {
		Post {
			header: Header {
				height,
				..Header::default()
			},
			times: [0; MEDIAN],
			known: 1,
			leaves: None,
		}
	}

	#[test]
	fn mining_goes_to_the_last_height_only() {
		let post = post_at(4);
		assert!(to_mine(&post, None) && to_mine(&post, Some(5)));
		assert!(!to_mine(&post, Some(4)) && !to_mine(&post, Some(3)));
	}

	#[test]
	fn blocks_with_no_proof_are_mined_as_long_as_with_one() {
		// Made and gone on from by who doesn't look at proofs; not what
		// anybody who does would take.
		let dir = temp_dir("mining_unproven");
		let begins = begins();
		mine_to(&dir, &begins, &mut Unproven::new(), 2).unwrap();
		let mut store = store::open(&dir, &begins.first(), &begins.rules()).unwrap();
		assert_eq!(store.tip().height, 2);
		let mut buf = vec![0; block_bytes::MOST];
		let bytes = store.block(2, &mut buf).unwrap().unwrap();
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		let block = block_bytes::read(bytes, &mut spent).unwrap();
		assert!(block.proof.starts_with(b"tabminer: a block with no proof."));
		assert_eq!(block.proof.len(), Unproven::LONG);
		let nodes = main_nodes();
		let mut checking = crate::chained::Checking::new(&nodes, &crate::chained::MAIN);
		let mut into = Chained::of(&nodes);
		let (first, end) = (begins.rules().begin, block.header.statement);
		assert!(!checking.received(block.proof, &first, &end, &mut into));
		drop(store);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_block_comes_no_sooner_than_the_pace_after_the_last() {
		let second = Duration::from_secs(1);
		let start = Instant::now();
		let first = begins().first();
		let next = Header { height: 1, ..first };
		assert_eq!(Pace::new(None).due(&first, start), None);
		let mut pace = Pace::new(Some(10 * second));
		assert_eq!(pace.due(&first, start), Some(start + 10 * second));
		// Another job of the same tip changes nothing; another tip does, and
		// so does the one before, come back.
		let later = start + 7 * second;
		assert_eq!(pace.due(&first, later), Some(start + 10 * second));
		assert_eq!(pace.due(&next, later), Some(later + 10 * second));
		assert_eq!(pace.due(&first, later), Some(later + 10 * second));
	}

	/// The miner's thread, as the network thread has it: it waits its pace out,
	/// chooses what its block has only then, and hands it in with its leaves.
	#[test]
	fn the_miner_chooses_waits_and_hands_a_block_in() {
		let dir = temp_dir("mining_paced");
		let begins = begins();
		let config = crate::logger::LogConfig {
			path: Some(dir.join("main.log")),
			..crate::logger::LogConfig::default()
		};
		let logger = Logger::without_stderr(config).unwrap();
		let every = Duration::from_millis(20);
		let how = How {
			last: Some(1),
			every: Some(every),
			unproven: true,
		};
		let exchange = Arc::new(Exchange::new());
		let (told, handed_in) = std::sync::mpsc::channel();
		let tell = Box::new(move || told.send(Instant::now()).unwrap());
		let store = store::open(&dir, &begins.first(), &begins.rules()).unwrap();
		let texts = crate::pool::Texts::new(1 << 10);
		let choosing = Choosing::new(store.followed_by().unwrap(), texts, 1);
		let failed = Box::new(|error| panic!("{error}"));
		let mining = Mining::new([7; 32], (begins, how), logger, Rng::new().unwrap());
		let miner = mining.spawn(Arc::clone(&exchange), choosing, tell, failed);
		let mut mine = crate::aux_own::Mine::open(&dir).unwrap();
		let at = crate::aux_tree::Position::new(4, 3).unwrap();
		let own = crate::aux_own::Own::standing(at, [6; 32]);
		mine.add(own).unwrap();
		let post = Post::of(&store.known().unwrap(), Some(mine.laid())).unwrap();
		let posted = Instant::now();
		exchange.post(post);
		let at = handed_in.recv_timeout(HUNG).unwrap();
		assert!(at >= posted + every);
		let mut block = Vec::with_capacity(block_bytes::MOST);
		let mut leaves = Vec::new();
		assert!(exchange.take_block(&mut block, &mut leaves).is_some());
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		let read = block_bytes::read(&block, &mut spent).unwrap();
		assert_eq!((read.header.height, read.proof.len()), (1, Unproven::LONG));
		assert_eq!(read.header.aux, mine.root());
		assert!(leaves.iter().eq(mine.layout()));
		// It ends when there's no more to come.
		exchange.close();
		miner.join().unwrap();
		let log = fs::read_to_string(dir.join("main.log")).unwrap();
		assert!(log.contains("Mining: ready, without proving; "), "{log}");
		assert!(!log.contains("Mining stopped"), "{log}");
		drop(store);
		fs::remove_dir_all(&dir).unwrap();
	}

	/// Told of a tip that the state isn't after (any more, or yet), it makes nothing,
	/// and waits to be told of another.
	#[test]
	fn nothing_is_mined_after_a_tip_the_state_isn_t_at() {
		let dir = temp_dir("mining_elsewhere");
		let begins = begins();
		let log = crate::logger::LogConfig {
			path: Some(dir.join("main.log")),
			..crate::logger::LogConfig::default()
		};
		let store = store::open(&dir, &begins.first(), &begins.rules()).unwrap();
		let texts = crate::pool::Texts::new(1 << 10);
		let choosing = Choosing::new(store.followed_by().unwrap(), texts, 1);
		let how = How {
			unproven: true,
			..How::default()
		};
		let logger = Logger::without_stderr(log).unwrap();
		let mining = Mining::new([7; 32], (begins, how), logger, Rng::new().unwrap());
		let exchange = Arc::new(Exchange::new());
		let (told, mined) = std::sync::mpsc::channel();
		let handed_in = Box::new(move || told.send(()).unwrap());
		let failed = Box::new(|error| panic!("{error}"));
		let miner = mining.spawn(Arc::clone(&exchange), choosing, handed_in, failed);
		wait_until("the miner", || exchange.waits() == 1);
		let post = post_of(&store);
		let mut elsewhere = post.clone();
		(elsewhere.header.height, elsewhere.header.before) = (1, post.header.id());
		exchange.post(elsewhere);
		wait_until("the miner, done with that", || exchange.waits() == 2);
		assert!(mined.try_recv().is_err());
		exchange.post(post);
		mined.recv_timeout(HUNG).unwrap();
		let mut block = Vec::with_capacity(block_bytes::MOST);
		assert!(exchange.take_block(&mut block, &mut Vec::new()).is_some());
		let header = Header::from_bytes(block.first_chunk().unwrap());
		assert_eq!((header.height, header.before), (1, begins.first().id()));
		exchange.close();
		miner.join().unwrap();
		drop(store);
		fs::remove_dir_all(&dir).unwrap();
	}

	/// A chain that can't be read isn't the miner's to get over: whoever keeps the
	/// chain is told, and the miner ends.
	#[test]
	fn the_miner_says_if_the_chain_cant_be_read() {
		let dir = temp_dir("mining_unread");
		let begins = begins();
		mine_to(&dir, &begins, &mut Quick::new(false), 2).unwrap();
		let log = crate::logger::LogConfig {
			path: Some(dir.join("main.log")),
			..crate::logger::LogConfig::default()
		};
		let store = store::open(&dir, &begins.first(), &begins.rules()).unwrap();
		let post = post_of(&store);
		let texts = crate::pool::Texts::new(1 << 10);
		let choosing = Choosing::new(store.followed_by().unwrap(), texts, 1);
		let state = dir.join(store::STATE_FILE);
		let state = fs::OpenOptions::new().write(true).open(state).unwrap();
		state.set_len(0).unwrap();
		let how = How {
			unproven: true,
			..How::default()
		};
		let logger = Logger::without_stderr(log).unwrap();
		let mining = Mining::new([7; 32], (begins, how), logger, Rng::new().unwrap());
		let exchange = Arc::new(Exchange::new());
		let (told, failed) = std::sync::mpsc::channel();
		let failing = Box::new(move |error| told.send(error).unwrap());
		let handed_in = Box::new(|| panic!("nothing's mined"));
		let miner = mining.spawn(Arc::clone(&exchange), choosing, handed_in, failing);
		exchange.post(post);
		failed.recv_timeout(HUNG).unwrap();
		miner.join().unwrap();
		drop((store, state));
		fs::remove_dir_all(&dir).unwrap();
	}

	impl Exchange {
		fn waits(&self) -> usize {
			self.desk.lock().unwrap().waits
		}
	}

	#[test]
	fn a_job_that_comes_ends_the_wait_for_the_next_block() {
		let exchange = Exchange::new();
		let start = Instant::now();
		// None came by then: not before it, and at once if it's past.
		let due = start + Duration::from_millis(1);
		assert!(!exchange.fresh_by(due));
		assert!(Instant::now() >= due);
		assert!(!exchange.fresh_by(start));
		// One comes, or is there: the hour isn't waited out.
		let long = Instant::now() + Duration::from_secs(60 * 60);
		let before = exchange.waits();
		thread::scope(|s| {
			let waits = s.spawn(|| exchange.fresh_by(long));
			wait_until("the wait", || exchange.waits() > before);
			exchange.post(post_at(0));
			assert!(waits.join().unwrap());
		});
		assert!(exchange.fresh_by(long) && exchange.fresh_by(start));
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
		begin(&mut job, &mut store, (&mut buf, &mut Vec::new()));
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

	/// What the last block committed to isn't the next one's.
	#[test]
	fn a_job_begins_with_no_leaves() {
		let dir = temp_dir("mining_leaves");
		let begins = begins();
		let mut store = store::open(&dir, &begins.first(), &begins.rules()).unwrap();
		let mut ours = crate::aux_own::Mine::open(&dir).unwrap();
		let at = Position::new(4, 3).unwrap();
		let own = crate::aux_own::Own::standing(at, [6; 32]);
		ours.add(own).unwrap();
		let mut job = Job::new();
		let mut begin = |job: &mut Job| {
			let mut buf = vec![0; block_bytes::MOST];
			begin(job, &mut store, (&mut buf, &mut Vec::new()));
		};
		begin(&mut job);
		job.with_leaves(Some(&ours.laid()));
		assert_eq!((job.aux, job.leaves.len()), (ours.root(), 1));
		begin(&mut job);
		job.with_leaves(None);
		assert_eq!((job.aux, job.leaves.len()), ([0; 32], 0));
		drop(store);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn posts_and_blocks_are_handed_over() {
		let exchange = Arc::new(Exchange::default());
		// The miner waits for a post.
		let miner = Arc::clone(&exchange);
		let taken = thread::spawn(move || miner.take().map(|post| post.header.height));
		wait_until("the wait", || exchange.waits() > 0);
		assert!(!taken.is_finished());
		exchange.post(post_at(5));
		assert_eq!(taken.join().unwrap(), Some(5));
		assert!(!exchange.fresh());
		// A block handed in with its leaves, and taken once.
		let made = Made {
			proven: Duration::from_secs(2),
			worked: Duration::from_millis(3),
		};
		let leaf = |value| crate::aux_tree::Leaf {
			value: [value; 32],
			..NO_LEAF
		};
		let mut block = Vec::with_capacity(block_bytes::MOST);
		let mut leaves = vec![leaf(9)];
		assert_eq!(exchange.take_block(&mut block, &mut leaves), None);
		assert!(exchange.hand_in(b"a block", &[leaf(1), leaf(2)], made));
		assert_eq!(exchange.take_block(&mut block, &mut leaves), Some(made));
		assert_eq!(
			(&block[..], &leaves[..]),
			(&b"a block"[..], &[leaf(1), leaf(2)][..])
		);
		assert_eq!(exchange.take_block(&mut block, &mut leaves), None);
		// One made while a post came is of an old tip: not handed in.
		exchange.post(post_at(5));
		assert!(exchange.fresh());
		assert!(!exchange.hand_in(b"old", &[], made));
		assert_eq!(exchange.take_block(&mut block, &mut leaves), None);
		// The last posted is the one taken; one withdrawn isn't.
		exchange.post(post_at(6));
		assert_eq!(exchange.take().map(|post| post.header.height), Some(6));
		exchange.post(post_at(7));
		exchange.withdraw();
		assert!(!exchange.fresh());
		assert!(exchange.hand_in(b"new", &[], made));
		assert_eq!(exchange.take_block(&mut block, &mut leaves), Some(made));
		assert_eq!((&block[..], leaves.len()), (&b"new"[..], 0));
	}

	/// Once it's closed, whoever mines has no more to do: not what was posted, nor
	/// to wait, nor to search, nor to hand anything in.
	#[test]
	fn a_closed_exchange_ends_the_mining() {
		let made = Made {
			proven: Duration::ZERO,
			worked: Duration::ZERO,
		};
		fn hour() -> Instant {
			Instant::now() + Duration::from_secs(60 * 60)
		}
		let waits: [fn(&Exchange) -> bool; 2] = [
			|exchange| exchange.take().is_none(),
			|exchange| exchange.fresh_by(hour()),
		];
		for wait in waits {
			let exchange = Exchange::new();
			thread::scope(|s| {
				let waiting = s.spawn(|| wait(&exchange));
				wait_until("the wait", || exchange.waits() > 0);
				exchange.close();
				assert!(waiting.join().unwrap());
			});
		}
		let exchange = Exchange::new();
		exchange.post(post_at(1));
		exchange.close();
		assert!(exchange.take().is_none() && exchange.take().is_none());
		assert!(exchange.fresh() && exchange.fresh_by(hour()));
		assert!(!exchange.hand_in(b"a block", &[], made));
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
		let rooms = one_ahead();
		let mut proving = Proving::with_rooms(&DEV, circuits, &rooms);
		let chain = Chain::of_blocks(Nodes::new(small(), 19, 13, SET), circuits, &rooms);
		let names = chain.names();
		let mut chaining = Chaining::new(&chain, &names, &names);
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

	/// The rooms of the tests' blocks of payments: as few as there may be, so
	/// there are few nodes to lay out.
	#[cfg(not(coverage))]
	fn one_ahead() -> crate::block_proof::Rooms<'static> {
		crate::block_proof::Rooms {
			ahead: &LITTLE_ROOMS.ahead[..1],
			..LITTLE_ROOMS
		}
	}

	/// Proves a block with many machines: every leaf by itself, each of the
	/// state's tied to the one ahead whose list it does, and their proofs joined
	/// two by two, and the block's to the chain's.
	#[cfg(not(coverage))]
	struct AtOnce<'a, 'c> {
		provers: Provers<'a, 'c>,
		/// How many proofs the last block's leaves were made into, the root's and
		/// each tie's, and in how many rounds they were joined.
		last: (usize, usize),
	}

	#[cfg(not(coverage))]
	impl Proves for AtOnce<'_, '_> {
		fn prove(
			&mut self,
			miner: &mut Miner,
			at: (&Tip, &Job),
			transactions: &[Signed],
			chained: &mut Chained,
		) -> Result<(), Error> {
			let Provers {
				circuits,
				proving,
				chaining,
			} = &mut self.provers;
			// (A leaf's tables are read off the block, and take no other's
			// proof: here one's proven after another, for want of machines.)
			let mut runs: Vec<Chained> = Vec::new();
			let mut take = |proving: &mut Proving| {
				let leaf = proving.leaf();
				let tables = proving.tables(circuits);
				if let Leaf::State(_) = leaf {
					let run = runs.last_mut().expect("a list before what does it");
					return chaining.tie(&tables, run).expect("a tie");
				}
				let mut run = chaining.chained();
				chaining.wrap(&tables, &mut run).expect("a leaf's proof");
				runs.push(run);
			};
			let after = miner.gather(at, transactions, proving, &mut take)?;
			let leaves = runs.len();
			let (block, rounds) = crate::chained::tests::joined(runs, |first, second| {
				chaining.join(first, second).expect("a join");
			});
			self.last = (leaves, rounds);
			match chained.name {
				None => *chained = block,
				Some(_) => chaining.join(chained, &block).expect("the chain's join"),
			}
			assert_eq!(chained.said.end, after.hash());
			Ok(())
		}

		fn received(&mut self, bytes: &[u8], begin: &Hash, end: &Hash, into: &mut Chained) -> bool {
			self.provers.received(bytes, begin, end, into)
		}

		fn chained(&self) -> Chained {
			self.provers.chained()
		}
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_a_block_proven_at_once() {
		// A chain whose miners prove as they like: our own, a leaf after
		// another; another, all the leaves of a block at once. Each block is
		// taken as any node takes it, and each miner goes on from what the
		// other made.
		use crate::sphincs::SecretKey;
		use crate::transaction::{Draft, Input, output, value};
		crate::par::tests::started();
		let circuits = circuits();
		let rooms = one_ahead();
		let mut proving = Proving::with_rooms(&DEV, circuits, &rooms);
		let chain = Chain::of_blocks(Nodes::new(small(), 19, 13, SET), circuits, &rooms);
		let names = chain.names();
		let mut chaining = Chaining::new(&chain, &names, &names);
		let begins = begins();
		let dir = temp_dir("mining-at-once");
		let key: SecretKey = SecretKey::from_seeds([1; 16], [3; 16], [5; 16]);
		let me = key.public_key().to_bytes();
		let open = || store::open(&dir, &begins.first(), &begins.rules()).unwrap();
		// Pays the output at each of `positions` on, as two of half of it.
		let paying = |positions: &[u64]| -> Vec<Vec<u8>> {
			let store = open();
			let paying = positions.iter().map(|position| {
				let coin = store.state().get(*position).unwrap().unwrap();
				let half = output(&me, value(&coin) / 2 - 500_000, &[0; 16]);
				let input = [(me, Input::of(*position, &coin))];
				let mut draft = Draft::new(&input, &[half, half]).unwrap();
				assert!(draft.sign(&DEV, &key));
				draft.as_bytes().to_vec()
			});
			paying.collect()
		};
		// The other's first block, of a leaf: a chain may begin with it. Then
		// one of ours, a step from that.
		let mut other = AtOnce {
			provers: Provers {
				circuits,
				proving: &mut proving,
				chaining: &mut chaining,
			},
			last: (0, 0),
		};
		mine_these(&dir, &begins, &mut other, me, &[]);
		assert_eq!(other.last, (1, 0));
		mine_these(&dir, &begins, &mut other.provers, me, &paying(&[0]));
		// Both rewards and their halves, spent in one block of the other's.
		let store = open();
		let unspent: Vec<u64> = (0..store.state().next_position())
			.filter(|position| store.state().get(*position).unwrap().is_some())
			.collect();
		drop(store);
		assert_eq!(unspent, [1, 2, 3]);
		mine_these(&dir, &begins, &mut other, me, &paying(&unspent));
		let (leaves, rounds) = other.last;
		assert_eq!(leaves, 1 + unspent.len());
		assert_eq!(1 << rounds, leaves.next_power_of_two());
		// And ours again, from what that joined.
		mine_these(&dir, &begins, &mut other.provers, me, &[]);
		let store = open();
		assert_eq!(store.tip().height, 4);
		assert!((1..4).all(|position| store.state().get(position).unwrap().is_none()));
		drop(store);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_policies_mined_and_proven() {
		// Coins paid to a policy that two sign and that asks for a secret, and
		// spent from it with a fee of another's: each block mined as the node
		// mines, and its proof checked as any node checks it.
		use crate::block_proof::tests::POLICY_ROOMS;
		use crate::policy::{Policy, Way, lock};
		use crate::sphincs::SecretKey;
		use crate::transaction::{Draft, Input, Using, output, value};
		crate::par::tests::started();
		let circuits = circuits();
		let rooms = POLICY_ROOMS;
		let mut proving = Proving::with_rooms(&DEV, circuits, &rooms);
		let chain = Chain::of_blocks(Nodes::new(small(), 19, 13, SET), circuits, &rooms);
		let names = chain.names();
		let mut chaining = Chaining::new(&chain, &names, &names);
		let mut provers = Provers {
			circuits,
			proving: &mut proving,
			chaining: &mut chaining,
		};
		let begins = begins();
		let dir = temp_dir("mining-proven");
		let keys = [1, 2, 3].map(|of| SecretKey::from_seeds([of; 16], [3; 16], [5; 16]));
		let [me, a, b] = (keys.each_ref()).map(|key: &SecretKey| key.public_key().to_bytes());
		let secret = [8; 32];
		let listed = [a, b];
		let ways = [Way {
			lock: Some(lock(&secret)),
			after: 3,
			..Way::signed(2, &listed)
		}];
		let policy = Policy(&ways);
		let signed = |mut draft: Draft| {
			keys.iter().for_each(|key| {
				draft.sign(&DEV, key);
			});
			let transaction = Transaction::read(draft.as_bytes()).unwrap();
			transaction.verify(&DEV).unwrap();
			draft.as_bytes().to_vec()
		};
		let open = || store::open(&dir, &begins.first(), &begins.rules()).unwrap();
		mine_these(&dir, &begins, &mut provers, me, &[]);
		let coin = open().state().get(0).unwrap().unwrap();
		let paid = [
			output(&policy.address(), 500, &[0; 16]),
			output(&me, value(&coin) - 500, &[0; 16]),
		];
		let paying = Draft::new(&[(me, Input::of(0, &coin))], &paid).unwrap();
		mine_these(&dir, &begins, &mut provers, me, &[signed(paying)]);
		assert_eq!(open().state().get(1).unwrap(), Some(paid[0]));
		let using = Using {
			policy,
			way: 0,
			inputs: &[Input::of(1, &paid[0])],
			updates: &[],
			signing: 0b11,
			secret: Some(secret),
			state: 0,
			covered: 0,
		};
		let fee = [(me, Input::of(2, &paid[1]))];
		let got = [
			output(&b, 500, &[0; 16]),
			output(&me, value(&coin) - 600, &[0; 16]),
		];
		let spending = Draft::with_policies(&fee, &[using], &got).unwrap();
		mine_these(&dir, &begins, &mut provers, me, &[signed(spending)]);
		let store = open();
		assert_eq!(store.tip().height, 3);
		assert_eq!(store.state().get(1).unwrap(), None);
		assert_eq!(store.state().get(4).unwrap(), Some(got[0]));
		let slot = store.state().slot_of(3).unwrap().unwrap();
		assert_eq!(slot.secrets, slots::all_shown(&[secret]));
		drop(store);
		fs::remove_dir_all(&dir).unwrap();
	}
}
