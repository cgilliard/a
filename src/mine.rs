//! Making a block: of transactions and the reward, after the chain's tip,
//! with the chain's proof to it and the work of its header. As the
//! reference makes one.
//!
//! The header is worked out first ([`Miner::header`]), with nothing proven:
//! what the block spends and makes, the state after it (from the paths of
//! its changes), and how far the chain has come with it. A block's proof is
//! of nothing of its own header but its height, so the search for a nonce
//! ([`search`]) may go on while the block is proven ([`Miner::prove`]):
//! the leaves of the block's proof, and each a step of the chain's. Then
//! its bytes ([`Miner::write`]), which the node holds to as any other's
//! ([`crate::block_check`]), so it takes no block of its own making that
//! another node wouldn't.
//!
//! The proof is given the path of each change as the state is when the
//! change is made ([`Paths`]): read from the state as it is at the tip, and
//! each made right, as the block goes, by the changes before it.
//!
//! All memory is taken when a miner is made, but for laying out the wrap
//! of a chain's first leaf (`chained::Chaining::take`).

use crate::block_body::{BlockBody, View};
use crate::block_bytes::{self, body_of};
use crate::block_check::Tip;
use crate::block_proof::{Circuits, Proving, Ways};
use crate::chained::{Chained, Chaining};
use crate::change::LEVELS;
use crate::domain::{self, Domain, Hash};
use crate::error::{Code, Error};
use crate::header::Header;
use crate::logic::{Change, EMPTY, Named, Of};
use crate::name::{self, Op, Record};
use crate::network::Network;
use crate::page_file::Disk;
use crate::reach::Reach;
use crate::reach::Trees;
use crate::slots::{self, SLOTS_HEIGHT, Slot};
use crate::state::State;
use crate::state_tree::{OUTPUT, Output};
use crate::target::Target;
use crate::touch;
use crate::transaction::{Address, COUNTS, Input, Memo, Signed, Transaction, output};
use crate::work::{self, Params};

/// The hashes beside the way up from a place, the lowest first: in the
/// tree of outputs, of names, and of slots.
pub type Path = [Hash; LEVELS];
pub type NamePath = [Hash; name::HEIGHT as usize];
pub type SlotPath = [Hash; SLOTS_HEIGHT as usize];

/// What making a block reads of the state as it is at the tip: the state
/// itself, or what of it a block of no transactions reads ([`AtTip`]).
pub trait Reads {
	/// The state's hash.
	fn hash(&self) -> Hash;
	/// The roots of its trees: the outputs', the names' and the slots'.
	fn roots(&self) -> [Hash; 3];
	/// The position the next output takes.
	fn next_position(&self) -> u64;
	/// The output at `position`, if there's one that isn't spent.
	fn get(&self, position: u64) -> Result<Option<Output>, Error>;
	/// The hashes beside the way up from `position`.
	fn path(&self, position: u64) -> Result<Path, Error>;
	/// The record of the name at `place`, if it's registered.
	fn record(&self, _place: u128) -> Result<Option<Record>, Error> {
		Ok(None)
	}
	/// Its owner.
	fn owner(&self, place: u128) -> Result<Option<Address>, Error> {
		Ok(self.record(place)?.map(|record| record.owner))
	}
	/// The hashes beside the way up from the name at `place`.
	fn name_path(&self, _place: u128) -> Result<NamePath, Error> {
		unreachable!("no operations on names")
	}
	/// What the slot `slot` keeps, if anything.
	fn slot(&self, _slot: u32) -> Result<Option<Slot>, Error> {
		Ok(None)
	}
	/// The hashes beside the way up from slot `slot`.
	fn slot_path(&self, slot: u32) -> Result<SlotPath, Error>;
}

/// What a block at `.1` reads of the state `.0`, as the block's rules have
/// it.
struct Before<'a, R: ?Sized>(&'a R, u32);

impl<R: Reads + ?Sized> View for Before<'_, R> {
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

impl<D: Disk> Reads for State<D> {
	fn hash(&self) -> Hash {
		State::hash(self)
	}

	fn roots(&self) -> [Hash; 3] {
		State::roots(self)
	}

	fn next_position(&self) -> u64 {
		State::next_position(self)
	}

	fn get(&self, position: u64) -> Result<Option<Output>, Error> {
		State::get(self, position)
	}

	fn path(&self, position: u64) -> Result<Path, Error> {
		State::path(self, position)
	}

	fn record(&self, place: u128) -> Result<Option<Record>, Error> {
		let held = State::name(self, place)?;
		Ok(held.and_then(|held| Record::from_bytes(&held)))
	}

	fn name_path(&self, place: u128) -> Result<NamePath, Error> {
		State::name_path(self, place)
	}

	fn slot(&self, slot: u32) -> Result<Option<Slot>, Error> {
		State::slot(self, slot)
	}

	fn slot_path(&self, slot: u32) -> Result<SlotPath, Error> {
		State::slot_path(self, slot)
	}
}

/// What a block of no transactions reads of the state at the tip: its
/// hash, and the next position, with the path there, where the reward
/// goes. So a miner can be handed it, and needn't have the state.
/// And the roots of the trees, and the slot the block writes: what it
/// keeps, and the path there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AtTip {
	pub hash: Hash,
	pub roots: [Hash; 3],
	pub next: u64,
	pub path: Path,
	pub own: (u32, Option<Slot>, SlotPath),
}

impl AtTip {
	/// Of nothing yet: room.
	pub const NONE: Self = Self {
		hash: [0; 32],
		roots: [[0; 32]; 3],
		next: 0,
		path: [[0; 32]; LEVELS],
		own: (0, None, [[0; 32]; SLOTS_HEIGHT as usize]),
	};

	/// Of `state`, as it is, for the block at `height` after it.
	pub fn of(state: &impl Reads, height: u32) -> Result<Self, Error> {
		let next = state.next_position();
		let slot = slots::of(height);
		Ok(Self {
			hash: state.hash(),
			roots: state.roots(),
			next,
			path: state.path(next)?,
			own: (slot, state.slot(slot)?, state.slot_path(slot)?),
		})
	}
}

impl Reads for AtTip {
	fn hash(&self) -> Hash {
		self.hash
	}

	fn roots(&self) -> [Hash; 3] {
		self.roots
	}

	fn slot(&self, slot: u32) -> Result<Option<Slot>, Error> {
		assert_eq!(slot, self.own.0, "the block's own slot");
		Ok(self.own.1)
	}

	fn slot_path(&self, slot: u32) -> Result<SlotPath, Error> {
		assert_eq!(slot, self.own.0, "the block's own slot");
		Ok(self.own.2)
	}

	fn next_position(&self) -> u64 {
		self.next
	}

	fn get(&self, _: u64) -> Result<Option<Output>, Error> {
		unreachable!("a block of no transactions spends nothing")
	}

	fn path(&self, position: u64) -> Result<Path, Error> {
		assert_eq!(position, self.next, "the reward's place");
		Ok(self.path)
	}
}

/// The paths of a block's changes, in their order, as the state is when
/// each is made.
pub struct Paths {
	paths: Vec<(u64, Path)>,
	/// How many have been given.
	given: usize,
}

impl Paths {
	/// Room for the paths of `changes` changes. Allocates: made once.
	pub fn new(changes: usize) -> Self {
		let mut paths = Vec::with_capacity(changes);
		touch::vec(&mut paths, (0, [EMPTY; LEVELS]));
		Self { paths, given: 0 }
	}

	/// Reads the paths of changes at `positions`, in the order they're to be
	/// made, from `state`: as it is before the first. Allocates nothing.
	pub fn read(
		&mut self,
		state: &impl Reads,
		mut positions: impl Iterator<Item = u64>,
	) -> Result<(), Error> {
		self.paths.clear();
		self.given = 0;
		positions.try_for_each(|position| self.push(state, position))
	}

	/// The same, of the changes `transactions` make, in the order a block's
	/// proof makes them: of each transaction, each signer's inputs, then each
	/// policy's, and then its outputs, which take the positions from `next`
	/// on.
	fn read_made<'a>(
		&mut self,
		state: &impl Reads,
		transactions: impl Iterator<Item = &'a Signed<'a>>,
		mut next: u64,
	) -> Result<(), Error> {
		self.paths.clear();
		self.given = 0;
		for signed in transactions {
			let transaction = signed.transaction();
			let signers = transaction.signers().map(|(_, inputs)| inputs);
			let policies = transaction.policies().map(|(_, inputs)| inputs);
			for input in signers.chain(policies).flatten() {
				self.push(state, Input::from_bytes(input).position)?;
			}
			for _ in transaction.outputs() {
				self.push(state, next)?;
				next += 1;
			}
		}
		Ok(())
	}

	fn push(&mut self, state: &impl Reads, position: u64) -> Result<(), Error> {
		let room = self.paths.len() < self.paths.capacity();
		assert!(room, "more changes than there's room for");
		self.paths.push((position, state.path(position)?));
		Ok(())
	}

	/// The path of `change`, the next of those read, as the state is when
	/// it's made; and the state's hash after it ([`Paths::made`]).
	pub fn next(&mut self, change: &Change) -> (Path, Hash) {
		self.made(change.position, &change.after)
	}

	/// The path of the next change, as the state is when it's made, which
	/// is to be at `position` and leave `after` there; and the state's
	/// hash after it. What was there before isn't needed. The paths of the
	/// changes after it are made right where it's beside them. Allocates
	/// nothing.
	pub fn made(&mut self, position: u64, after: &Hash) -> (Path, Hash) {
		let (read, path) = self.paths[self.given];
		assert_eq!(read, position, "a change of another place than was read");
		self.given += 1;
		let mut node = *after;
		for (height, beside) in path.iter().enumerate() {
			let at = position >> height;
			for (later, its) in &mut self.paths[self.given..] {
				if (*later >> height) ^ 1 == at {
					its[height] = node;
				}
			}
			node = match at & 1 {
				0 => domain::hash(Domain::StateNode, &[&node, beside]),
				_ => domain::hash(Domain::StateNode, &[beside, &node]),
			};
		}
		(path, node)
	}
}

/// The most names a block this node makes changes: its prover is for small
/// blocks.
pub const NAMES_MOST: usize = 64;
/// The most policies it spends from: more than 15 parts of a proof take.
pub const POLICIES_MOST: usize = 192;

/// The paths of the changes of the names, or of the slots, as [`Paths`] has
/// the outputs': in the order they're to be made, each made right by those
/// before it.
pub struct TreePaths<const L: usize> {
	node: Domain,
	paths: Vec<(u128, [Hash; L])>,
	given: usize,
}

impl<const L: usize> TreePaths<L> {
	/// Room for `changes`, of a tree whose nodes are hashed in `node`.
	/// Allocates: made once.
	pub fn new(node: Domain, changes: usize) -> Self {
		let mut paths = Vec::with_capacity(changes);
		touch::vec(&mut paths, (0, [EMPTY; L]));
		Self {
			node,
			paths,
			given: 0,
		}
	}

	fn clear(&mut self) {
		self.paths.clear();
		self.given = 0;
	}

	fn push(&mut self, place: u128, path: [Hash; L]) {
		let room = self.paths.len() < self.paths.capacity();
		assert!(room, "more changes than there's room for");
		self.paths.push((place, path));
	}

	/// The path of the next change, at `place`, which leaves `after` there;
	/// and the root after it. As [`Paths::made`].
	pub fn made(&mut self, place: u128, after: &Hash) -> ([Hash; L], Hash) {
		let (read, path) = self.paths[self.given];
		assert_eq!(read, place, "a change of another place than was read");
		self.given += 1;
		let mut node = *after;
		for (height, beside) in path.iter().enumerate() {
			let at = place >> height;
			for (later, its) in &mut self.paths[self.given..] {
				if (*later >> height) ^ 1 == at {
					its[height] = node;
				}
			}
			node = match at & 1 {
				0 => domain::hash(self.node, &[&node, beside]),
				_ => domain::hash(self.node, &[beside, &node]),
			};
		}
		(path, node)
	}
}

/// What the miner's prover is given of the state, as it's changed: the
/// paths read, and the state at the tip.
struct Given<'a, R: ?Sized> {
	outputs: &'a mut Paths,
	names: &'a mut TreePaths<{ name::HEIGHT as usize }>,
	slots: &'a mut TreePaths<{ SLOTS_HEIGHT as usize }>,
	state: &'a R,
}

impl<R: Reads + ?Sized> Ways for Given<'_, R> {
	fn output(&mut self, change: &Change) -> Path {
		self.outputs.next(change).0
	}

	fn named(&mut self, named: &Named, path: &mut [Hash]) {
		match named.of {
			Of::Names => path.copy_from_slice(&self.names.made(named.place, &named.after).0),
			Of::Slots => path.copy_from_slice(&self.slots.made(named.place, &named.after).0),
		}
	}

	fn record(&mut self, place: u128) -> Option<Record> {
		self.state.record(place).ok().flatten()
	}

	fn slot(&mut self, slot: u32) -> Option<Slot> {
		self.state.slot(slot).ok().flatten()
	}
}

/// `list`, emptied, of another lifetime: in the same room, as collecting
/// from a list's own iterator into one of the same layout is.
fn recycle<'a>(mut list: Vec<Signed<'_>>) -> Vec<Signed<'a>> {
	list.clear();
	list.into_iter().map(|_| unreachable!()).collect()
}

/// What a reward is as a transaction: no signers, and one output.
const REWARD: usize = COUNTS + OUTPUT;

/// The reward of `bytes`, as a transaction, if `rewards`.
fn reward<'a>(bytes: &'a [u8; REWARD], rewards: bool, network: &Network) -> Option<Signed<'a>> {
	let transaction = Transaction::read(bytes).expect("a reward that's read");
	let signed = transaction
		.verify(network)
		.expect("a reward with no signers");
	rewards.then_some(signed)
}

/// Who a block pays, and what its header holds of the miner's.
#[derive(Clone, Copy, Debug)]
pub struct Making {
	/// Whose the reward is: the new coins and the fees.
	pub to: Address,
	/// The reward's memo, which the chain doesn't look at.
	pub memo: Memo,
	/// When it's made, in seconds: after the middle one of the last
	/// headers' times.
	pub time: u64,
	/// The miner's own bytes.
	pub aux: Hash,
}

/// What proves a block: the circuits, the block's prover, and the chain's.
pub struct Provers<'a, 'c> {
	pub circuits: &'c Circuits,
	pub proving: &'a mut Proving,
	pub chaining: &'a mut Chaining<'c>,
}

/// Room for making blocks. Made once.
pub struct Miner {
	network: Network,
	body: BlockBody,
	paths: Paths,
	names: TreePaths<{ name::HEIGHT as usize }>,
	slots: TreePaths<{ SLOTS_HEIGHT as usize }>,
	/// The reward of the block being made, as a transaction: if there's
	/// anything to reward.
	reward: [u8; REWARD],
	rewards: bool,
	/// Room for a list of a block's transactions, lent out ([`Miner::list`]).
	list: Vec<Signed<'static>>,
}

impl Miner {
	/// An empty list, with room for a block's transactions, of whatever
	/// lifetime: to be given back ([`Miner::give_back`]), or the next is
	/// made. Allocates nothing, if it was given back.
	pub fn list<'a>(&mut self) -> Vec<Signed<'a>> {
		recycle(std::mem::take(&mut self.list))
	}

	/// The list lent, to lend again.
	pub fn give_back(&mut self, list: Vec<Signed<'_>>) {
		self.list = recycle(list);
	}

	/// Room for blocks of `network` of up to `changes` changes: as many as
	/// the miner chooses to make blocks of. Allocates: made once.
	pub fn new(network: Network, changes: usize) -> Self {
		Self {
			network,
			body: BlockBody::new(),
			paths: Paths::new(changes),
			names: TreePaths::new(Domain::NamesNode, NAMES_MOST),
			// The block's own, a commit, the reveals, and of each policy an
			// age and a secret.
			slots: TreePaths::new(Domain::SlotsNode, 2 + name::REVEALS + 2 * POLICIES_MOST),
			reward: [0; REWARD],
			rewards: false,
			list: Vec::with_capacity(changes),
		}
	}

	/// The header of the block after `tip` of `transactions`, and of the
	/// reward `making` says, in `state` as it is at the tip: all but its
	/// nonce and mix, which its work is to give ([`search`]). Nothing is
	/// proven. Fails if the transactions don't keep the rules together.
	/// Allocates nothing, but to build an error.
	pub fn header(
		&mut self,
		tip: &Tip,
		state: &impl Reads,
		transactions: &[Signed],
		making: &Making,
	) -> Result<Header, Error> {
		assert_eq!(
			tip.header.state,
			state.hash(),
			"a state that isn't the tip's"
		);
		assert_eq!(
			tip.next,
			state.next_position(),
			"a state that isn't the tip's"
		);
		let height = tip.header.height + 1;
		self.body.clear();
		for signed in transactions {
			self.body.add(signed, Before(state, height))?;
		}
		let left = self.body.left_over(height)?;
		self.rewards = left > 0;
		let pays = output(&making.to, left, &making.memo);
		// No signers, one output, no operations.
		self.reward[..COUNTS].copy_from_slice(&[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]);
		self.reward[COUNTS..].copy_from_slice(&pays);
		if let Some(reward) = reward(&self.reward, self.rewards, &self.network) {
			let body = &mut self.body;
			body.add(&reward, |_| unreachable!("a reward spends nothing"))?;
		}
		let changes = self.body.finish(height)?;
		// The state after it: from the changes, in any order, as it's the
		// same whatever the order.
		let made = tip.next..tip.next + changes.outputs.len() as u64;
		let spent = changes.spent.iter().copied();
		self.paths.read(state, spent.chain(made.clone()))?;
		let mut after = state.hash();
		for &position in changes.spent {
			after = self.paths.made(position, &EMPTY).1;
		}
		for (position, output) in made.zip(changes.outputs) {
			let made = domain::hash(Domain::Output, &[output]);
			after = self.paths.made(position, &made).1;
		}
		// The names after it, and the slots: likewise, in any order, each
		// place once. The block's own slot keeps its commitment and the
		// secrets shown in it.
		let [_, mut names, _] = state.roots();
		self.names.clear();
		self.slots.clear();
		let own = slots::of(height);
		self.slots.push(own.into(), state.slot_path(own)?);
		let mut slot = Slot {
			secrets: slots::all_shown(changes.secrets),
			..Slot::begun(tip.next, height)
		};
		for op in changes.ops.iter() {
			match op {
				Op::Commit { commitment } => slot.commitment = commitment,
				Op::Reveal { record, height, .. } => {
					let slot = slots::of(height);
					self.slots.push(slot.into(), state.slot_path(slot)?);
					let place = record.name.place();
					self.names.push(place, state.name_path(place)?);
				}
				Op::Update { record } => {
					let place = record.name.place();
					self.names.push(place, state.name_path(place)?);
				}
			}
		}
		let mut slotted = self.slots.made(own.into(), &slot.leaf()).1;
		for op in changes.ops.iter() {
			let record = match op {
				Op::Commit { .. } => continue,
				Op::Reveal { record, height, .. } => {
					let at = slots::of(height);
					let kept = state.slot(at)?.expect("one the body found");
					slotted = self.slots.made(at.into(), &kept.revealed().leaf()).1;
					record
				}
				Op::Update { record } => record,
			};
			names = self.names.made(record.name.place(), &record.hash()).1;
		}
		let after = crate::reach::state_of(&after, &names, &slotted);
		let came = Reach {
			height,
			next: tip.next + changes.outputs.len() as u64,
			state: after,
			tip: tip.header.id(),
		};
		Ok(Header {
			before: tip.header.id(),
			height,
			time: making.time,
			body: body_of(&changes),
			state: after,
			statement: came.hash(),
			aux: making.aux,
			mix: [0; 32],
			nonce: [0; 32],
		})
	}

	/// The proof of the block whose header [`Miner::header`] last gave, of
	/// the same `transactions` after the same `tip` in the same `state`:
	/// each of its leaves taken into `chained`, the chain's proof to the
	/// tip (of no leaf, if the tip is where the chain begins), which is then
	/// the chain's proof to the block. Fails only if the prover refuses
	/// what the rules let in, which is a bug. Allocates nothing, but to
	/// build an error, and as a chain is begun.
	pub fn prove(
		&mut self,
		(tip, state): (&Tip, &impl Reads),
		transactions: &[Signed],
		provers: Provers,
		chained: &mut Chained,
	) -> Result<(), Error> {
		let not_proven = || Error::new(Code::BlockNotProven);
		let Provers {
			circuits,
			proving,
			chaining,
		} = provers;
		let mut taken = true;
		let mut take = |proving: &mut Proving| {
			taken &= chaining.take(&proving.tables(circuits), chained).is_some();
		};
		let after = self.gather((tip, state), transactions, proving, &mut take)?;
		let said = chained.said.end == after.hash();
		(taken && said).then_some(()).ok_or_else(not_proven)
	}

	/// The same block gathered by `proving`, each leaf given to `take`: how
	/// far the chain comes with it.
	pub(crate) fn gather(
		&mut self,
		(tip, state): (&Tip, &impl Reads),
		transactions: &[Signed],
		proving: &mut Proving,
		take: &mut impl FnMut(&mut Proving),
	) -> Result<Reach, Error> {
		let not_proven = || Error::new(Code::BlockNotProven);
		let reward = reward(&self.reward, self.rewards, &self.network);
		let all = || transactions.iter().chain(reward.as_ref());
		self.paths.read_made(state, all(), tip.next)?;
		// The names' and the slots', in the order the proof makes them: the
		// block's own slot written first, and then each transaction's
		// updates, ages and secrets, commit and reveals.
		let height = tip.header.height + 1;
		let own = slots::of(height);
		self.names.clear();
		self.slots.clear();
		self.slots.push(own.into(), state.slot_path(own)?);
		for signed in all() {
			let transaction = signed.transaction();
			for (_, op) in transaction.updates() {
				let Op::Update { record } = op else {
					unreachable!("an update")
				};
				let place = record.name.place();
				self.names.push(place, state.name_path(place)?);
			}
			for (shown, _) in transaction.policies() {
				if let Some(before) = shown.way.aged(height) {
					let slot = slots::of(before);
					self.slots.push(slot.into(), state.slot_path(slot)?);
				}
				if shown.secret.is_some() {
					self.slots.push(own.into(), state.slot_path(own)?);
				}
			}
			for op in transaction.named().iter() {
				match op {
					Op::Commit { .. } => self.slots.push(own.into(), state.slot_path(own)?),
					Op::Reveal { record, height, .. } => {
						let slot = slots::of(height);
						self.slots.push(slot.into(), state.slot_path(slot)?);
						let place = record.name.place();
						self.names.push(place, state.name_path(place)?);
					}
					Op::Update { .. } => unreachable!("the updates are the signers'"),
				}
			}
		}
		let came = Reach {
			height: tip.header.height,
			next: tip.next,
			state: state.hash(),
			tip: tip.header.before,
		};
		let [outputs, names, slots] = state.roots();
		let trees = Trees::of(&outputs, &names, &slots);
		let mut given = Given {
			outputs: &mut self.paths,
			names: &mut self.names,
			slots: &mut self.slots,
			state,
		};
		proving
			.begin(&came, &tip.header, &trees, &mut given)
			.map_err(|_| not_proven())?;
		for signed in all() {
			let gathered = proving.transaction_in_parts(signed, &mut given, take);
			gathered.map_err(|_| not_proven())?;
		}
		let after = proving.end().map_err(|_| not_proven())?;
		take(proving);
		Ok(after)
	}

	/// Into `out`, the bytes of the block of `header`, which is the one
	/// [`Miner::header`] last gave, with its work done, and whose proof is
	/// `chained` ([`block_bytes::write`]). Allocates nothing.
	pub fn write(&self, header: &Header, chained: &Chained, out: &mut Vec<u8>) {
		block_bytes::write(header, &self.body.changes(), chained, out);
	}
}

/// Does the work of `header`, as `params` has it, with each of `tries`
/// nonces from the number `from` on, until one meets `target`: which the
/// header is then left with, and its mix. Whether one did. Each try is the
/// work done in full, with each item made: there's no table of items.
pub fn search(
	params: &Params,
	target: &Target,
	header: &mut Header,
	from: u64,
	tries: u64,
) -> bool {
	let on = header.work();
	for number in from..from.saturating_add(tries) {
		let mut nonce = [0; 32];
		nonce[..8].copy_from_slice(&number.to_le_bytes());
		let worked = work::work(params, header.height, &on, &nonce);
		if target.met(&worked.result) {
			(header.nonce, header.mix) = (nonce, worked.mix);
			return true;
		}
	}
	false
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::block_body::Changes;
	use crate::block_bytes::{MOST, read};
	use crate::block_check::{Rules, check};
	use crate::block_proof::tests::{A, B, State as Leaves, paid, spend};
	use crate::chained::{MAIN, main_nodes};
	use crate::coins::new_coins;
	use crate::header::MEDIAN;
	use crate::name::Ops;
	use crate::network::DEV;
	use crate::state::{self, MAX_CHANGES, StateChange, Verified};
	use crate::state_tree::Output;
	use crate::state_tree::tests::{Model, hash_of, output as junk, state_after};
	use crate::target::Schedule;
	use crate::test_support::{FuzzRng, allocations_during, temp_dir};
	use crate::transaction::Draft;
	use std::fs;
	use std::path::PathBuf;

	/// Work that is quick.
	const QUICK: Params = Params {
		steps: 4,
		reads: 2,
		log_items: 6,
		log_most: 8,
		epoch: 10,
		log_cache: 6,
	};

	/// A state on disk, of `model`, which has outputs no further than
	/// `next`: made by a block of every output to `next`, and one that
	/// spends those not in it, so at height 2. Its directory goes when it
	/// does.
	struct Stored {
		dir: PathBuf,
		state: state::State<std::fs::File>,
	}

	impl Drop for Stored {
		fn drop(&mut self) {
			let _ = fs::remove_dir_all(&self.dir);
		}
	}

	fn stored(name: &str, model: &Model, next: u64) -> Stored {
		let dir = temp_dir(name);
		let path = dir.join("state.dat");
		state::create(&path).unwrap();
		let mut state = state::open(&path).unwrap();
		let all: Vec<Output> = (0..next)
			.map(|at| model.get(&at).copied().unwrap_or(junk(at)))
			.collect();
		let mut whole = Model::new();
		whole.extend((0..next).zip(all.iter().copied()));
		let change = StateChange {
			spent: &[],
			outputs: &all,
			hash: state_after(&whole, &[0]),
			tip: [0; 32],
			ops: Ops::default(),
			secrets: &[],
		};
		state.apply(Verified::without_checking(change)).unwrap();
		let gone: Vec<u64> = (0..next).filter(|at| !model.contains_key(at)).collect();
		let change = StateChange {
			spent: &gone,
			outputs: &[],
			hash: state_after(model, &[0, next]),
			tip: [0; 32],
			ops: Ops::default(),
			secrets: &[],
		};
		state.apply(Verified::without_checking(change)).unwrap();
		Stored { dir, state }
	}

	fn leaf(output: Option<&Output>) -> Hash {
		output.map_or(EMPTY, |output| domain::hash(Domain::Output, &[output]))
	}

	#[test]
	fn the_paths_of_a_block_as_it_goes() {
		// Changes beside one another and far apart, an output made and then
		// spent, in an order of their own: each path as the state is when
		// it's made, as the prover's tests' state has it, and the state's
		// hash after it.
		let mut rng = FuzzRng::new(5);
		let mut model: Model = (0..300)
			.filter(|at| at % 3 != 1)
			.map(|at| (at, junk(at)))
			.collect();
		model.insert(4000, junk(9));
		let stored = stored("mine_paths", &model, 4001);
		let mut leaves = Leaves::of(&model);
		let mut paths = Paths::new(64);
		let mut changes = Vec::new();
		let mut there = model.clone();
		let mut next = 4001;
		for _ in 0..40 {
			let change = match rng.below(3) {
				0 => {
					let made = junk(rng.next());
					there.insert(next, made);
					next += 1;
					Change {
						position: next - 1,
						before: EMPTY,
						after: leaf(Some(&made)),
					}
				}
				_ => {
					let keys: Vec<u64> = there.keys().copied().collect();
					let position = keys[rng.below(keys.len())];
					let before = leaf(there.remove(&position).as_ref());
					Change {
						position,
						before,
						after: EMPTY,
					}
				}
			};
			changes.push(change);
		}
		paths
			.read(&stored.state, changes.iter().map(|c| c.position))
			.unwrap();
		let mut hashes = Vec::new();
		for change in &changes {
			let (path, after) = paths.next(change);
			assert_eq!(path, leaves.changed(change), "{}", change.position);
			hashes.push(after);
		}
		assert_eq!(hashes.last(), Some(&leaves.outputs()));
		assert_eq!(leaves.outputs(), hash_of(&there));
		// Nothing allocates, read or given.
		let n = allocations_during(|| {
			paths
				.read(&stored.state, changes.iter().map(|c| c.position))
				.unwrap();
			changes.iter().for_each(|change| {
				paths.next(change);
			});
		});
		assert_eq!(n, 0);
	}

	#[test]
	fn the_paths_in_the_order_a_proof_makes_them() {
		// Of each transaction, each signer's inputs, by the signer's key,
		// and then its outputs, at the next positions.
		let model: Model = [(3, paid(&A, 100)), (5, paid(&A, 200)), (7, paid(&B, 9))].into();
		let stored = stored("mine_order", &model, 9);
		let first = spend(&model, &[7, 5, 3], &[paid(&A, 300)]);
		let second = Draft::new(&[], &[paid(&A, 1), paid(&A, 2)]).unwrap();
		let drafts = [first, second];
		let signed: Vec<Signed> = (drafts.iter())
			.map(|draft| Signed::without_checking(Transaction::read(draft.as_bytes()).unwrap()))
			.collect();
		let mut paths = Paths::new(8);
		paths.read_made(&stored.state, signed.iter(), 9).unwrap();
		let read: Vec<u64> = paths.paths.iter().map(|(at, _)| *at).collect();
		let mut inputs = [(A, 3), (A, 5), (B, 7)];
		inputs.sort();
		let spent = inputs.map(|(_, at)| at);
		assert_eq!(read, [&spent[..], &[9, 10, 11]].concat());
		let mut by_place = Paths::new(8);
		by_place.read(&stored.state, read.iter().copied()).unwrap();
		assert!(by_place.paths == paths.paths);
	}

	#[test]
	#[should_panic(expected = "a change of another place than was read")]
	fn a_change_of_another_place() {
		let stored = stored("mine_another", &Model::new(), 0);
		let mut paths = Paths::new(4);
		paths.read(&stored.state, [3].into_iter()).unwrap();
		paths.next(&Change {
			position: 4,
			before: EMPTY,
			after: EMPTY,
		});
	}

	#[test]
	#[should_panic(expected = "more changes than there's room for")]
	fn more_changes_than_room() {
		let stored = stored("mine_room", &Model::new(), 0);
		let mut paths = Paths::new(2);
		drop(paths.read(&stored.state, 0..3));
	}

	const NOW: u64 = 1_000_000;

	/// The tip of a chain whose state is `stored`'s.
	fn tip<'a>(stored: &Stored, times: &'a [u64]) -> Tip<'a> {
		let header = Header {
			height: stored.state.blocks() as u32,
			time: NOW - 100,
			state: stored.state.hash(),
			..Header::default()
		};
		Tip {
			header,
			times,
			next: stored.state.next_position(),
		}
	}

	fn making() -> Making {
		Making {
			to: A,
			memo: [4; 4],
			time: NOW,
			aux: [6; 32],
		}
	}

	#[test]
	fn a_block_made_is_one_a_node_takes() {
		// A payment and the reward: the header says what the block spends
		// and makes, and the state after it; worked, and written, it's a
		// block a node takes (its proof aside), and leaves the state as its
		// header says.
		let model: Model = [(3, paid(&A, 100)), (5, paid(&A, 200))].into();
		let mut stored = stored("mine_header", &model, 9);
		let times = [NOW - 100; MEDIAN];
		let tip = tip(&stored, &times);
		let draft = spend(&model, &[5, 3], &[paid(&A, 250), paid(&A, 45)]);
		let payment = Signed::without_checking(Transaction::read(draft.as_bytes()).unwrap());
		let mut miner = Miner::new(DEV, 64);
		let mut header = miner
			.header(&tip, &stored.state, &[payment], &making())
			.unwrap();
		let reward = paid(&A, new_coins(3).unwrap() + 5);
		let reward = output(&A, crate::transaction::value(&reward), &[4; 4]);
		let made = [paid(&A, 250), paid(&A, 45), reward];
		let mut after = model.clone();
		after.clear();
		after.extend((9..).zip(made));
		assert_eq!(header.before, tip.header.id());
		assert_eq!((header.height, header.time, header.aux), (3, NOW, [6; 32]));
		let changes = Changes {
			spent: &[3, 5],
			outputs: &made,
			..Changes::default()
		};
		assert_eq!(header.body, body_of(&changes));
		assert_eq!(header.state, state_after(&after, &[0, 9, 9]));
		let reach = Reach {
			height: 3,
			next: 12,
			state: header.state,
			tip: tip.header.id(),
		};
		assert_eq!(header.statement, reach.hash());
		// Worked, and written with a chain's proof, it's checked as any.
		assert!(search(&QUICK, &Target::MOST, &mut header, 0, 1));
		let mut chained = Chained::of(&main_nodes());
		chained.name = Some(MAIN[1]);
		let mut bytes = Vec::with_capacity(MOST);
		miner.write(&header, &chained, &mut bytes);
		let rules = Rules {
			begin: [8; 32],
			began: 0,
			schedule: Schedule::main(Target::MOST, Target::MOST),
			work: QUICK,
		};
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		let mut given = None;
		let proof = |_: &[u8], begin: &Hash, end: &Hash| {
			given = Some((*begin, *end));
			true
		};
		let checked = check(&rules, &tip, NOW, &bytes, &mut spent, proof).unwrap();
		assert_eq!(given, Some(([8; 32], header.statement)));
		assert_eq!(checked.outputs, made);
		stored.state.apply(checked.change).unwrap();
		assert_eq!(stored.state.hash(), header.state);
		// And as read, its header and what it does.
		let block = read(&bytes, &mut spent).unwrap();
		assert_eq!((block.header, &spent[..]), (header, &[3, 5][..]));
	}

	#[test]
	fn a_block_that_shows_a_secret_is_one_a_node_takes() {
		// Two outputs, each anyone's who shows its secret, spent in one
		// payment: the block lists both, and the state its header says has
		// their hash in the block's slot, as the node that takes it finds.
		use crate::policy::{Policy, Way, lock};
		use crate::transaction::{Input, Using};
		let secrets = [[7; 32], [8; 32]];
		let ways = secrets.map(|secret| {
			let lock = Some(lock(&secret));
			[Way { lock, ..Way::OPEN }]
		});
		let outputs = [0, 1].map(|at: usize| paid(&Policy(&ways[at]).address(), 100));
		let model: Model = [(3, outputs[0]), (5, outputs[1])].into();
		let mut stored = stored("mine_secrets", &model, 9);
		let times = [NOW - 100; MEDIAN];
		let tip = tip(&stored, &times);
		let inputs = [[Input::of(3, &outputs[0])], [Input::of(5, &outputs[1])]];
		let using = [0, 1].map(|at| Using {
			policy: Policy(&ways[at]),
			way: 0,
			inputs: &inputs[at],
			updates: &[],
			signing: 0,
			secret: Some(secrets[at]),
			state: 0,
			covered: 0,
		});
		let draft = Draft::with_policies(&[], &using, &[paid(&A, 190)]).unwrap();
		let read_draft = Transaction::read(draft.as_bytes()).unwrap();
		let shown: Vec<Hash> = crate::block_body::secrets(&read_draft).collect();
		assert_eq!(shown.len(), 2);
		let payment = Signed::without_checking(read_draft);
		let mut miner = Miner::new(DEV, 64);
		let mut header = miner
			.header(&tip, &stored.state, &[payment], &making())
			.unwrap();
		assert!(search(&QUICK, &Target::MOST, &mut header, 0, 1));
		let mut chained = Chained::of(&main_nodes());
		chained.name = Some(MAIN[1]);
		let mut bytes = Vec::with_capacity(MOST);
		miner.write(&header, &chained, &mut bytes);
		let rules = Rules {
			begin: [8; 32],
			began: 0,
			schedule: Schedule::main(Target::MOST, Target::MOST),
			work: QUICK,
		};
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		let checked = check(&rules, &tip, NOW, &bytes, &mut spent, |_, _, _| true).unwrap();
		assert_eq!(checked.secrets, shown);
		stored.state.apply(checked.change).unwrap();
		assert_eq!(stored.state.hash(), header.state);
		let slot = stored.state.slot_of(header.height).unwrap().unwrap();
		let own = Slot::begun(tip.next, header.height);
		let own = shown.iter().fold(own, |own, secret| own.showing(secret));
		assert_eq!(slot, own);
	}

	/// Applies a block of no outputs and `ops` to `state`, as the next.
	fn named(state: &mut state::State<std::fs::File>, ops: &[Op]) {
		let mut bytes = Vec::new();
		for op in ops {
			op.write(&mut bytes);
		}
		let change = StateChange {
			spent: &[],
			outputs: &[],
			hash: [0; 32],
			tip: [0; 32],
			ops: Ops::read(&bytes, ops.len() as u64).unwrap().0,
			secrets: &[],
		};
		state.apply(Verified::without_a_hash(change)).unwrap();
	}

	#[test]
	fn a_block_of_operations_on_names_made_is_one_a_node_takes() {
		// A payment that commits to a name, reveals another and hands a
		// third to another owner. The header says the state after it, of
		// the names and the slots too; its proof, in parts, holds; and a
		// node takes it, and is left with the state the header says.
		use crate::block_proof::tests::{LITTLE, PARTS, SMALL, circuits, header, leafed, record};
		let model: Model = [(3, paid(&A, 100)), (5, paid(&B, 300))].into();
		let mut stored = stored("mine_names", &model, 9);
		let (alice, bob) = (record("alice", A), record("bob", B));
		let salt = [8; 32];
		// B registers bob; A commits to alice, which is kept.
		named(
			&mut stored.state,
			&[Op::Commit {
				commitment: bob.commit(&salt),
			}],
		);
		named(
			&mut stored.state,
			&[Op::Commit {
				commitment: alice.commit(&salt),
			}],
		);
		while stored.state.blocks() < 9 {
			named(&mut stored.state, &[]);
		}
		let reveal = |record, height| Op::Reveal {
			record,
			salt,
			height,
		};
		named(&mut stored.state, &[reveal(bob, 3)]);
		assert_eq!(stored.state.blocks(), 10);
		let came = Reach {
			height: 10,
			next: stored.state.next_position(),
			state: stored.state.hash(),
			tip: [4; 32],
		};
		let times = [1000; MEDIAN];
		let tip = Tip {
			header: header(&came, &SMALL),
			times: &times,
			next: came.next,
		};
		let ops = [
			Op::Commit {
				commitment: [7; 32],
			},
			reveal(alice, 4),
		];
		let inputs = [
			(A, crate::transaction::Input::of(3, &model[&3])),
			(B, crate::transaction::Input::of(5, &model[&5])),
		];
		let handed = record("bob", A);
		let draft = Draft::with_names(&inputs, &[paid(&A, 350)], &ops, &[(B, handed)]).unwrap();
		let payment = Signed::without_checking(Transaction::read(draft.as_bytes()).unwrap());
		let mut miner = Miner::new(DEV, 64);
		let mut header = miner
			.header(&tip, &stored.state, &[payment], &making())
			.unwrap();
		assert_ne!(header.state, came.state);
		// Proven: each leaf holds, and the block comes to the header's state.
		let mut proving = Proving::with_rooms(&DEV, circuits(), LITTLE, &PARTS);
		let mut leaves = 0;
		let mut take = |proving: &mut Proving| {
			leafed(proving);
			leaves += 1;
		};
		let after = miner
			.gather((&tip, &stored.state), &[payment], &mut proving, &mut take)
			.unwrap();
		assert!(leaves > 1);
		assert_eq!(
			(after.state, after.hash()),
			(header.state, header.statement)
		);
		// Worked, and written with a chain's proof, it's checked as any.
		assert!(search(&QUICK, &Target::MOST, &mut header, 0, 1));
		let mut chained = Chained::of(&main_nodes());
		chained.name = Some(MAIN[1]);
		let mut bytes = Vec::with_capacity(MOST);
		miner.write(&header, &chained, &mut bytes);
		let rules = Rules {
			begin: [8; 32],
			began: 0,
			schedule: Schedule::main(Target::MOST, Target::MOST),
			work: QUICK,
		};
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		let checked = check(&rules, &tip, NOW, &bytes, &mut spent, |_, _, _| true).unwrap();
		stored.state.apply(checked.change).unwrap();
		assert_eq!(stored.state.hash(), header.state);
		for (name, owner) in [(alice, A), (handed, A)] {
			let held = stored.state.name(name.name.place()).unwrap().unwrap();
			assert_eq!(Record::from_bytes(&held).unwrap().owner, owner);
		}
	}

	#[test]
	fn blocks_that_cant_be_made() {
		// Of an output that isn't there, or that pays more than it spends:
		// refused, as a block of them would be.
		let model: Model = [(3, paid(&A, 100))].into();
		let stored = stored("mine_refused", &model, 4);
		let times = [NOW - 100; MEDIAN];
		let tip = tip(&stored, &times);
		let mut miner = Miner::new(DEV, 64);
		let mut code = |positions: &[u64], value: u64| {
			let mut there = model.clone();
			there.insert(2, paid(&A, 100));
			let draft = spend(&there, positions, &[paid(&A, value)]);
			let payment = Signed::without_checking(Transaction::read(draft.as_bytes()).unwrap());
			let made = miner.header(&tip, &stored.state, &[payment], &making());
			made.unwrap_err().code().clone()
		};
		assert_eq!(code(&[2], 100), Code::OutputMissing(2));
		let coins = new_coins(3).unwrap();
		assert_eq!(code(&[3], 101 + coins), Code::BlockUnbalanced);
		// Of nothing but the reward, it's a block.
		let header = miner.header(&tip, &stored.state, &[], &making()).unwrap();
		let changes = miner.body.changes();
		assert_eq!((changes.spent.len(), changes.outputs.len()), (0, 1));
		assert_eq!(header.body, body_of(&changes));
	}

	#[test]
	fn what_a_block_of_the_reward_alone_reads_of_the_state() {
		// Made from it, the same as from the state: so a miner needs no
		// more than it.
		let model: Model = [(3, paid(&A, 100))].into();
		let stored = stored("mine_at_tip", &model, 4);
		let times = [NOW - 100; MEDIAN];
		let tip = tip(&stored, &times);
		let at = AtTip::of(&stored.state, tip.header.height + 1).unwrap();
		assert_eq!((at.hash, at.next), (stored.state.hash(), 4));
		assert_eq!(at.path, stored.state.path(4).unwrap());
		let mut miner = Miner::new(DEV, 64);
		let header = miner.header(&tip, &stored.state, &[], &making()).unwrap();
		assert_eq!(miner.header(&tip, &at, &[], &making()).unwrap(), header);
		assert_eq!(Reads::path(&at, 4).unwrap(), at.path);
	}

	#[test]
	#[should_panic(expected = "the reward's place")]
	fn what_a_block_of_the_reward_alone_doesnt_read() {
		let at = AtTip::NONE;
		let _ = Reads::path(&at, 1);
	}

	#[test]
	#[should_panic(expected = "spends nothing")]
	fn a_block_of_the_reward_alone_spends_nothing() {
		let _ = Reads::get(&AtTip::NONE, 0);
	}

	#[test]
	fn making_a_header_allocates_nothing() {
		let model: Model = [(3, paid(&A, 100))].into();
		let stored = stored("mine_allocates", &model, 4);
		let times = [NOW - 100; MEDIAN];
		let tip = tip(&stored, &times);
		let draft = spend(&model, &[3], &[paid(&A, 100)]);
		let payment = [Signed::without_checking(
			Transaction::read(draft.as_bytes()).unwrap(),
		)];
		let mut miner = Miner::new(DEV, 64);
		let first = miner
			.header(&tip, &stored.state, &payment, &making())
			.unwrap();
		let n = allocations_during(|| {
			let again = miner
				.header(&tip, &stored.state, &payment, &making())
				.unwrap();
			assert_eq!(again, first);
		});
		assert_eq!(n, 0);
	}

	#[test]
	fn the_search_for_a_nonce() {
		// One that meets a target of four bits: its mix what the work comes
		// to. And with no tries, or none that meets it, the header is as it
		// was.
		let mut header = Header {
			height: 3,
			..Header::default()
		};
		let target = Target::of_zeros(4);
		assert!(search(&QUICK, &target, &mut header, 0, 1000));
		let result = header.worked(&QUICK).unwrap();
		assert!(target.met(&result));
		let number = u64::from_le_bytes(header.nonce[..8].try_into().unwrap());
		assert!(header.nonce[8..].iter().all(|b| *b == 0));
		let found = header;
		let mut again = Header {
			mix: [0; 32],
			nonce: [0; 32],
			..header
		};
		assert!(search(&QUICK, &target, &mut again, 0, number + 1));
		assert_eq!(again, found);
		let mut none = Header {
			mix: [0; 32],
			nonce: [0; 32],
			..header
		};
		let before = none;
		assert!(!search(&QUICK, &target, &mut none, 0, number));
		assert!(!search(&QUICK, &target, &mut none, 0, 0));
		assert_eq!(none, before);
	}

	mod slow {
		use super::*;
		use crate::block_check::{Rules, check};
		use crate::block_proof::tests::{
			LITTLE, PARTS, SMALL, circuits, header as worked_at, paid, spend,
		};
		use crate::chained::tests::small;
		use crate::chained::{Chain, SET};
		use crate::header::MEDIAN;
		use crate::network::DEV;
		use crate::node::Nodes;
		use crate::sphincs::SecretKey;
		use crate::state::{self, MAX_CHANGES};
		use crate::state_tree::tests::{Model, state_after};
		use crate::test_support::temp_dir;
		use std::fs;

		#[test]
		#[ignore = "slow: has its own CI job"]
		#[cfg(not(coverage))]
		fn slow_blocks_mined_and_taken() {
			// From where a chain begins: a block of the reward alone, and then
			// one of a signed payment of it, each made, proven, its work done
			// and written, and then checked as a node checks any block, by its
			// proof, and applied. Of the prover's tests' circuits and nodes.
			crate::par::tests::started();
			let key: SecretKey = SecretKey::from_seeds([1; 16], [3; 16], [5; 16]);
			let address = key.public_key().to_bytes();
			let circuits = circuits();
			let mut proving = Proving::with_rooms(&DEV, circuits, LITTLE, &PARTS);
			let chain = Chain::of_blocks(Nodes::new(small(), 19, 13, SET), circuits, &proving);
			let names = chain.names();
			let mut chaining = Chaining::new(&chain, &names);
			let mut chained = chaining.chained();
			let mut received = chaining.chained();
			let dir = temp_dir("mine_slow");
			let path = dir.join("state.dat");
			state::create(&path).unwrap();
			let mut state = state::open(&path).unwrap();
			// Where the chain begins: no outputs, and a first header worked.
			let began = Reach {
				height: 0,
				next: 0,
				state: state_after(&Model::new(), &[]),
				tip: [0; 32],
			};
			let first = worked_at(&began, &SMALL);
			let rules = Rules {
				begin: began.hash(),
				began: first.time,
				schedule: crate::target::Schedule::main(Target::MOST, Target::MOST),
				work: SMALL,
			};
			let mut times = vec![first.time];
			let mut tip = Tip {
				header: first,
				times: &[],
				next: 0,
			};
			let mut miner = Miner::new(DEV, 64);
			let mut spent = Vec::with_capacity(MAX_CHANGES);
			let (mut model, mut firsts) = (Model::new(), Vec::new());
			for at in 0..2 {
				let made;
				let signed: Vec<Signed> = match at {
					0 => vec![],
					_ => {
						let mut draft = spend(&model, &[0], &[paid(&address, 7)]);
						assert!(draft.sign(&DEV, &key));
						made = draft;
						let read = Transaction::read(made.as_bytes()).unwrap();
						vec![read.verify(&DEV).unwrap()]
					}
				};
				tip.times = &times[times.len().saturating_sub(MEDIAN)..];
				let time = tip.header.time + 600;
				let making = Making {
					to: address,
					memo: [at as u8; 4],
					time,
					aux: [0; 32],
				};
				let mut header = miner.header(&tip, &state, &signed, &making).unwrap();
				assert!(search(&SMALL, &Target::MOST, &mut header, 0, 1));
				let provers = Provers {
					circuits,
					proving: &mut proving,
					chaining: &mut chaining,
				};
				miner
					.prove((&tip, &state), &signed, provers, &mut chained)
					.unwrap();
				let mut bytes = Vec::with_capacity(block_bytes::MOST);
				miner.write(&header, &chained, &mut bytes);
				// As another node takes it.
				let proof = |proof: &[u8], begin: &Hash, end: &Hash| {
					chaining.received(proof, begin, end, &mut received)
				};
				let checked = check(&rules, &tip, time, &bytes, &mut spent, proof).unwrap();
				assert_eq!(checked.header, header);
				let outputs = checked.outputs;
				state.apply(checked.change).unwrap();
				firsts.push(tip.next);
				for (position, output) in (tip.next..).zip(outputs) {
					model.insert(position, *output);
				}
				for position in &spent {
					model.remove(position);
				}
				assert_eq!(state.hash(), state_after(&model, &firsts));
				assert!(received.proof == chained.proof);
				times.push(header.time);
				tip = Tip {
					header,
					times: &[],
					next: state.next_position(),
				};
			}
			assert_eq!(state.next_position(), 3);
			drop(state);
			fs::remove_dir_all(&dir).unwrap();
		}
	}
}
