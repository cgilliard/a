//! The pool: the transactions a node holds until a block has them, which it
//! passes on and mines from (see "Transactions between nodes" in
//! `docs/protocol.md`). It's the chain thread's, which has the state they're
//! held to. All its memory is made with it; taking a transaction, letting
//! one go and following blocks allocate nothing, but to build an error.
//!
//! # What's kept
//!
//! - The transactions' bytes, one after another in one buffer, each where
//!   it was put; when the end is reached, those still held are moved up
//!   together, in their order, and the rest of the room is free again.
//! - An entry for each, found by its ID; and each input it spends, found by
//!   the position, so a transaction spending the same as one held is seen
//!   at once. The same for each name it reveals or updates: a name, as an
//!   output, is changed by one transaction at a time, and another changes
//!   it only once a block has the first.
//! - A heap of the entries, the one paying least a byte on top: the next to
//!   go when there's no room.
//! - The IDs seen lately ([`BYTES_AN_ID_SEEN`]): taken, refused, let go, or
//!   in a block.
//!   One of those isn't fetched or taken again while it's there.
//! - A shelf ([`SHELF_PART`]) of what blocks took out of the pool, the
//!   oldest going first: when a block is undone, what it took can come back.
//!
//! # Taking one
//!
//! Cheapest first, as each refusal costs whoever sent it little and us
//! less: whether it's known; that it reads and holds to the relay rules
//! ([`Rules`]); what it spends that the pool's transactions spend too, which
//! it takes the place of only if it pays for them and for itself
//! (replacement by fee), and the names it changes that theirs do too;
//! room, made by letting go of those paying less a byte; the state, which
//! must have each output it spends as it says, the commitment each reveal
//! is of in its time and its name free, and each name it updates
//! registered to one of its signers; and last its signatures. A refusal says whether a peer that sent it is to be
//! banned ([`Refusal::bans`]): only for what no honest node sends.

use crate::block_body::{View, changes, names_hold};
use crate::domain::Hash;
use crate::error::Code;
use crate::error::Error;
use crate::name::{self, Ops};
use crate::names;
use crate::network::Network;
use crate::page_file::Disk;
use crate::sphincs::{self, PUBLIC_KEY_SIZE, SIGNATURE_SIZE};
use crate::state::State;
use crate::state_tree::{OUTPUT, Output};
use crate::table::Table;
use crate::transaction::{self, Address, COUNTS, INPUT, SIGNER, Transaction};
use std::collections::VecDeque;
use std::marker::PhantomData;

/// What a node relays and keeps: none of it a rule of blocks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rules {
	/// The most bytes a transaction may be.
	pub max_tx: usize,
	/// The least fee, in units a byte of the whole transaction.
	pub min_fee: u64,
	/// The least value of an output.
	pub dust: u64,
}

impl Rules {
	pub const DEFAULT: Self = Self {
		max_tx: 64 << 10,
		min_fee: 25,
		dust: 160_000,
	};
}

/// The default room for transactions' bytes.
pub const DEFAULT_SIZE: usize = 128 << 20;
/// The smallest transaction a node relays: one signer, an input and an
/// output.
pub const SMALLEST: usize = COUNTS + SIGNER + INPUT + OUTPUT + SIGNATURE_SIZE;
const _: () = assert!(SMALLEST == 6_320 && SIGNER == PUBLIC_KEY_SIZE + 6);
/// Room for an input spent for this many bytes of the pool's.
pub const BYTES_AN_INPUT: usize = 256;
/// Room for a name revealed or updated for this many bytes of the pool's:
/// 131,072 for the default. A transaction that changes one is 6,405 bytes
/// at the least.
pub const BYTES_A_NAME: usize = 1024;
/// How long a transaction is held, in seconds: 14 days.
pub const EXPIRY: u64 = 14 * 24 * 60 * 60;
/// An ID is kept of those seen lately for this many bytes of the pool's:
/// 65,536 for the default.
pub const BYTES_AN_ID_SEEN: usize = 2048;
/// The shelf has this part of the pool's bytes: 8 MiB for the default.
pub const SHELF_PART: usize = 16;

/// Why a transaction isn't taken.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
	/// It's held already, or was seen lately.
	Known,
	/// Longer than the rules let one be.
	TooLong,
	/// Its bytes aren't a transaction, or not in their one order.
	Unreadable,
	/// It isn't the one asked for.
	NotAsked,
	/// It spends nothing.
	NoInput,
	/// Its outputs come to more than its inputs.
	Overspends,
	FeeTooLow,
	/// An output is worth less than the rules let one be.
	Dust,
	/// It spends what the pool's spend, and doesn't pay enough to take
	/// their place.
	ReplacementTooCheap,
	/// There's no room, and it pays no more a byte than the least held.
	Full,
	/// An output it spends isn't in the state: spent, or not made yet.
	Missing,
	/// An output it spends isn't as it says: another key's, value or memo.
	Mismatch,
	/// A signature doesn't hold.
	Unsigned,
	/// A name it reveals is registered already.
	NameTaken,
	/// A reveal's commitment isn't kept, or it isn't its time.
	NoCommitment,
	/// A name it updates isn't registered.
	NotRegistered,
	/// A name it updates isn't any signer's.
	NotOwner,
}

impl Refusal {
	/// Whether whoever sent it is to be banned: for what an honest node
	/// never sends. A fee or an output below our rules isn't: another node
	/// may have rules of its own.
	pub fn bans(self) -> bool {
		matches!(self, Self::Unreadable | Self::NotAsked | Self::Unsigned)
	}

	/// Whether another peer's copy of the transaction may do: its ID covers
	/// neither its signatures nor its stamp, if it's `stamped`, whose bytes
	/// it pays for.
	pub fn is_of_this_copy(self, stamped: bool) -> bool {
		self.bans()
			|| stamped
				&& matches!(
					self,
					Self::FeeTooLow | Self::ReplacementTooCheap | Self::Full | Self::TooLong
				)
	}
}

/// No place in the heap: an entry that isn't held, or is taken out of it
/// for now.
const NOWHERE: u32 = u32::MAX;

#[derive(Clone, Copy, Debug)]
struct Entry {
	id: Hash,
	/// Where its bytes are, and how many; 0 for an entry not in use.
	at: usize,
	len: usize,
	inputs: usize,
	/// How many names it reveals or updates.
	names: usize,
	fee: u64,
	/// When it was taken, in seconds.
	arrived: u64,
	/// Its place in the heap.
	heap: u32,
}

impl Entry {
	const FREE: Self = Self {
		id: [0; 32],
		at: 0,
		len: 0,
		inputs: 0,
		names: 0,
		fee: 0,
		arrived: 0,
		heap: NOWHERE,
	};

	/// Whether it pays less a byte than `other`, or as much but came
	/// later: the first to go.
	fn below(&self, other: &Self) -> bool {
		let (mine, theirs) = (
			u128::from(self.fee) * other.len as u128,
			u128::from(other.fee) * self.len as u128,
		);
		mine < theirs || (mine == theirs && self.arrived > other.arrived)
	}
}

/// What's been seen lately: the last `most` IDs, the first in going
/// first.
struct Seen {
	table: Table<Hash, ()>,
	order: VecDeque<Hash>,
	most: usize,
}

impl Seen {
	fn new(most: usize) -> Self {
		Self {
			table: Table::new(most),
			order: VecDeque::with_capacity(most),
			most,
		}
	}

	fn add(&mut self, id: Hash) {
		if self.table.contains(&id) {
			return;
		}
		if self.order.len() == self.most {
			let oldest = self.order.pop_front().unwrap();
			self.table.remove(&oldest);
		}
		self.order.push_back(id);
		self.table.insert(id, ());
	}

	fn has(&self, id: &Hash) -> bool {
		self.table.contains(id)
	}
}

/// What blocks took out of the pool: their bytes one after another, round
/// a buffer, the oldest going to make room.
struct Shelf {
	bytes: Vec<u8>,
	size: usize,
	/// Where each is and how long, the oldest first; a length of 0 for one
	/// taken back.
	kept: VecDeque<(usize, usize)>,
	end: usize,
}

impl Shelf {
	fn new(size: usize) -> Self {
		Self {
			bytes: vec![0; size],
			size,
			kept: VecDeque::with_capacity(size / SMALLEST + 1),
			end: 0,
		}
	}

	fn put(&mut self, bytes: &[u8]) {
		if bytes.len() > self.size {
			return;
		}
		// The oldest is always the first after the end, round the buffer:
		// what's past the end goes if it's passed over to start again.
		if self.end + bytes.len() > self.size {
			while let Some(&(at, _)) = self.kept.front()
				&& at >= self.end
			{
				self.kept.pop_front();
			}
			self.end = 0;
		}
		let (start, end) = (self.end, self.end + bytes.len());
		while let Some(&(at, _)) = self.kept.front()
			&& (self.kept.len() == self.kept.capacity() || (start..end).contains(&at))
		{
			self.kept.pop_front();
		}
		self.bytes[start..end].copy_from_slice(bytes);
		self.kept.push_back((start, bytes.len()));
		self.end = end;
	}
}

/// The pool. `H` is the signatures' parameters, the node's
/// [`sphincs::Blake3`].
pub struct Pool<H = sphincs::Blake3> {
	rules: Rules,
	network: Network,
	bytes: Vec<u8>,
	/// Where the next is put, and how many bytes are held.
	end: usize,
	held: usize,
	entries: Vec<Entry>,
	free: Vec<u32>,
	ids: Table<Hash, u32>,
	spent: Table<u64, u32>,
	/// How many inputs the held spend, and the most they may.
	inputs: usize,
	inputs_most: usize,
	/// The names the held reveal or update, by place; how many, and the
	/// most.
	named: Table<u128, u32>,
	names: usize,
	names_most: usize,
	heap: Vec<u32>,
	seen: Seen,
	shelf: Shelf,
	/// For a transaction being taken: those it would take the place of, and
	/// those that would go to make room.
	replaced: Vec<u32>,
	evicted: Vec<u32>,
	/// Entries in the order of their bytes, while they're moved up.
	order: Vec<u32>,
	/// A transaction off the shelf, while it's taken again.
	again: Vec<u8>,
	signatures: PhantomData<H>,
}

/// What's told of to peers: what's held, in the heap's order.
impl<H> crate::relay::Held for Pool<H> {
	fn count(&self) -> usize {
		self.heap.len()
	}

	fn at(&self, at: usize) -> Option<(Hash, u32)> {
		let entry = &self.entries[*self.heap.get(at)? as usize];
		Some((entry.id, entry.len as u32))
	}

	fn holds(&self, id: &Hash) -> bool {
		self.ids.contains(id)
	}
}

/// The state at the tip, for the block after it, at `next`.
pub struct AtTip<'a, D: Disk> {
	pub state: &'a State<D>,
	pub next: u32,
}

impl<D: Disk> View for AtTip<'_, D> {
	fn unspent(&mut self, position: u64) -> Result<Option<Output>, Error> {
		self.state.get(position)
	}

	fn owner(&mut self, place: u128) -> Result<Option<Address>, Error> {
		let held = self.state.name(place)?;
		Ok(held
			.and_then(|held| name::Record::from_bytes(&held))
			.map(|r| r.owner))
	}

	fn slot(&mut self, slot: u32) -> Result<Option<(Hash, u32)>, Error> {
		Ok(self.state.slot(slot)?.map(|kept| names::of_kept(&kept)))
	}

	fn height(&self) -> u32 {
		self.next
	}
}

/// How a transaction comes out against the state.
pub type Unspent<'a> = &'a mut dyn View;

impl<H: sphincs::Params<Signature = [u8; SIGNATURE_SIZE]>> Pool<H> {
	/// Room for `size` bytes of transactions, of `network`, held to `rules`.
	pub fn new(network: Network, rules: Rules, size: usize) -> Self {
		assert!(
			rules.max_tx <= crate::packet::TX_MOST,
			"transactions sent whole"
		);
		let most = (size / SMALLEST).max(1);
		let inputs_most = (size / BYTES_AN_INPUT).max(1);
		let names_most = (size / BYTES_A_NAME).max(1);
		let spent_most = inputs_most.max(rules.max_tx / INPUT);
		Self {
			rules,
			network,
			bytes: vec![0; size],
			end: 0,
			held: 0,
			entries: vec![Entry::FREE; most],
			free: (0..most as u32).rev().collect(),
			ids: Table::new(most),
			spent: Table::new(inputs_most),
			inputs: 0,
			inputs_most,
			named: Table::new(names_most),
			names: 0,
			names_most,
			heap: Vec::with_capacity(most),
			seen: Seen::new((size / BYTES_AN_ID_SEEN).max(1024)),
			shelf: Shelf::new(size / SHELF_PART),
			replaced: Vec::with_capacity(
				(spent_most + rules.max_tx / name::UPDATE_BYTES).min(most),
			),
			evicted: Vec::with_capacity(most),
			order: Vec::with_capacity(most),
			again: Vec::with_capacity(rules.max_tx),
			signatures: PhantomData,
		}
	}

	/// How many transactions are held, and their bytes.
	pub fn len(&self) -> usize {
		self.heap.len()
	}

	pub fn is_empty(&self) -> bool {
		self.heap.is_empty()
	}

	pub fn held(&self) -> usize {
		self.held
	}

	/// What it holds transactions to.
	pub fn rules(&self) -> Rules {
		self.rules
	}

	/// The most transactions it has room for.
	pub fn most(&self) -> usize {
		self.entries.len()
	}

	/// Whether it's held, or was seen lately: not to be fetched.
	pub fn knows(&self, id: &Hash) -> bool {
		self.ids.contains(id) || self.seen.has(id)
	}

	/// The bytes of a transaction held.
	pub fn get(&self, id: &Hash) -> Option<&[u8]> {
		let entry = &self.entries[self.ids.get(id)? as usize];
		Some(&self.bytes[entry.at..entry.at + entry.len])
	}

	/// The bytes of each transaction held, in no order.
	pub fn each(&self) -> impl Iterator<Item = &[u8]> {
		(self.entries.iter())
			.filter(|entry| entry.len > 0)
			.map(|entry| &self.bytes[entry.at..entry.at + entry.len])
	}

	/// Takes the transaction `bytes` are, if it's `asked` for (when that's
	/// given) and holds to the rules, at `now`, against the state as
	/// `unspent` has it: its ID, or why not. An `Err` only if the state
	/// can't be read.
	pub fn offer(
		&mut self,
		bytes: &[u8],
		asked: Option<&Hash>,
		now: u64,
		unspent: Unspent<'_>,
	) -> Result<Result<Hash, Refusal>, Error> {
		self.take(bytes, asked, now, unspent, false)
	}

	fn take(
		&mut self,
		bytes: &[u8],
		asked: Option<&Hash>,
		now: u64,
		unspent: Unspent<'_>,
		again: bool,
	) -> Result<Result<Hash, Refusal>, Error> {
		if asked.is_some_and(|id| self.knows(id)) {
			return Ok(Err(Refusal::Known));
		}
		if bytes.len() > self.rules.max_tx {
			return Ok(Err(Refusal::TooLong));
		}
		let Ok(transaction) = Transaction::read(bytes) else {
			return Ok(Err(Refusal::Unreadable));
		};
		let id = transaction.commitment(&self.network);
		if asked.is_some_and(|asked| *asked != id) {
			return Ok(Err(Refusal::NotAsked));
		}
		if self.ids.contains(&id) || (!again && self.seen.has(&id)) {
			return Ok(Err(Refusal::Known));
		}
		let refused = match self.check(&transaction, bytes.len(), unspent)? {
			Ok(fee) => {
				self.put(id, bytes, fee, &transaction, now);
				return Ok(Ok(id));
			}
			Err(refused) => refused,
		};
		// What another copy might pass is forgotten, as the ID doesn't
		// cover the signatures, nor a stamp: so one that pays too little for
		// its bytes may be somebody's payment with a stamp put on it, and
		// that payment is still to be had. And what's refused for the state, as the
		// state may change: what's missing may come in a block, and a reorg
		// may move what's there.
		if !matches!(
			refused,
			Refusal::Unreadable
				| Refusal::NotAsked
				| Refusal::Unsigned
				| Refusal::Missing
				| Refusal::Mismatch
				| Refusal::NameTaken
				| Refusal::NoCommitment
				| Refusal::NotRegistered
				| Refusal::NotOwner
		) && !refused.is_of_this_copy(transaction.stamp().is_some())
		{
			self.seen.add(id);
		}
		Ok(Err(refused))
	}

	/// The fee, if `transaction`, of `len` bytes, may be taken; and then
	/// those it takes the place of, and those to go for room, are out of the
	/// heap, in `replaced` and `evicted`. Otherwise all is as it was.
	fn check(
		&mut self,
		transaction: &Transaction,
		len: usize,
		unspent: Unspent<'_>,
	) -> Result<Result<u64, Refusal>, Error> {
		let rules = self.rules;
		let inputs = transaction.positions().len();
		let names = transaction
			.ops()
			.iter()
			.filter_map(|op| changes(&op))
			.count();
		if inputs == 0 {
			return Ok(Err(Refusal::NoInput));
		}
		let Some(fee) = transaction.fee() else {
			return Ok(Err(Refusal::Overspends));
		};
		let floor = rules.min_fee.saturating_mul(len as u64);
		if fee < floor {
			return Ok(Err(Refusal::FeeTooLow));
		}
		if transaction
			.outputs()
			.iter()
			.any(|o| transaction::value(o) < rules.dust)
		{
			return Ok(Err(Refusal::Dust));
		}
		// What it would take the place of.
		self.replaced.clear();
		let mut theirs = 0u64;
		for position in transaction.positions() {
			if let Some(entry) = self.spent.get(&position)
				&& !self.replaced.contains(&entry)
			{
				self.replaced.push(entry);
				theirs = theirs.saturating_add(self.entries[entry as usize].fee);
			}
		}
		for place in transaction.ops().iter().filter_map(|op| changes(&op)) {
			if let Some(entry) = self.named.get(&place)
				&& !self.replaced.contains(&entry)
			{
				self.replaced.push(entry);
				theirs = theirs.saturating_add(self.entries[entry as usize].fee);
			}
		}
		if !self.replaced.is_empty() && fee < theirs.saturating_add(floor) {
			return Ok(Err(Refusal::ReplacementTooCheap));
		}
		for at in 0..self.replaced.len() {
			self.unheap(self.replaced[at]);
		}
		// Room, from those paying less a byte. What's held then is what's
		// in the heap.
		let new = Entry {
			len,
			fee,
			arrived: u64::MAX,
			..Entry::FREE
		};
		let (mut bytes, mut spends, mut named) = (self.held, self.inputs, self.names);
		for &at in &self.replaced {
			let entry = &self.entries[at as usize];
			(bytes, spends) = (bytes - entry.len, spends - entry.inputs);
			named -= entry.names;
		}
		self.evicted.clear();
		while self.heap.len() == self.entries.len()
			|| bytes + len > self.bytes.len()
			|| spends + inputs > self.inputs_most
			|| named + names > self.names_most
		{
			match self.heap.first() {
				Some(&least) if self.entries[least as usize].below(&new) => {
					self.unheap(least);
					self.evicted.push(least);
					let entry = &self.entries[least as usize];
					(bytes, spends) = (bytes - entry.len, spends - entry.inputs);
					named -= entry.names;
				}
				_ => {
					self.restore();
					return Ok(Err(Refusal::Full));
				}
			}
		}
		// The state, and the signatures.
		let refused = match names_hold(transaction, unspent) {
			Ok(Ok(())) => None,
			Ok(Err(Code::NameTaken)) => Some(Refusal::NameTaken),
			Ok(Err(Code::CommitmentMissing)) => Some(Refusal::NoCommitment),
			Ok(Err(Code::NameNotRegistered)) => Some(Refusal::NotRegistered),
			Ok(Err(_)) => Some(Refusal::NotOwner),
			Err(e) => {
				self.restore();
				return Err(e);
			}
		};
		if let Some(refused) = refused {
			self.restore();
			return Ok(Err(refused));
		}
		for (position, output) in transaction.spends() {
			let refused = match unspent.unspent(position) {
				Ok(Some(there)) if there == output => continue,
				Ok(Some(_)) => Refusal::Mismatch,
				Ok(None) => Refusal::Missing,
				Err(e) => {
					self.restore();
					return Err(e);
				}
			};
			self.restore();
			return Ok(Err(refused));
		}
		if transaction.verify_with::<H>(&self.network).is_err() {
			self.restore();
			return Ok(Err(Refusal::Unsigned));
		}
		Ok(Ok(fee))
	}

	/// Puts back in the heap those taken out of it for a transaction that
	/// isn't taken.
	fn restore(&mut self) {
		for at in 0..self.replaced.len() {
			self.enheap(self.replaced[at]);
		}
		for at in 0..self.evicted.len() {
			self.enheap(self.evicted[at]);
		}
		self.replaced.clear();
		self.evicted.clear();
	}

	/// Takes a transaction that passed `check`: in place of those it
	/// replaces, and those evicted gone.
	fn put(&mut self, id: Hash, bytes: &[u8], fee: u64, transaction: &Transaction, now: u64) {
		for at in 0..self.replaced.len() {
			let entry = self.replaced[at];
			self.seen.add(self.entries[entry as usize].id);
			self.drop_entry(entry);
		}
		for at in 0..self.evicted.len() {
			let entry = self.evicted[at];
			self.seen.add(self.entries[entry as usize].id);
			self.drop_entry(entry);
		}
		self.replaced.clear();
		self.evicted.clear();
		if self.end + bytes.len() > self.bytes.len() {
			self.move_up();
		}
		let at = self.free.pop().expect("room was made");
		let start = self.end;
		self.bytes[start..start + bytes.len()].copy_from_slice(bytes);
		self.end += bytes.len();
		self.held += bytes.len();
		let mut inputs = 0;
		for position in transaction.positions() {
			assert!(self.spent.insert(position, at), "room was made");
			inputs += 1;
		}
		self.inputs += inputs;
		let mut names = 0;
		for place in transaction.ops().iter().filter_map(|op| changes(&op)) {
			assert!(self.named.insert(place, at), "room was made");
			names += 1;
		}
		self.names += names;
		self.entries[at as usize] = Entry {
			id,
			at: start,
			len: bytes.len(),
			inputs,
			names,
			fee,
			arrived: now,
			heap: NOWHERE,
		};
		self.ids.insert(id, at);
		self.enheap(at);
	}

	/// Lets go of an entry out of the heap: its ID and spends are
	/// forgotten, and its bytes free once they're moved over.
	fn drop_entry(&mut self, at: u32) {
		let entry = self.entries[at as usize];
		debug_assert!(entry.len > 0 && entry.heap == NOWHERE);
		let bytes = &self.bytes[entry.at..entry.at + entry.len];
		let transaction = Transaction::read(bytes).expect("read when taken");
		for position in transaction.positions() {
			self.spent.remove(&position);
		}
		for place in transaction.ops().iter().filter_map(|op| changes(&op)) {
			self.named.remove(&place);
		}
		self.ids.remove(&entry.id);
		self.held -= entry.len;
		self.inputs -= entry.inputs;
		self.names -= entry.names;
		self.entries[at as usize] = Entry::FREE;
		self.free.push(at);
	}

	/// Lets go of an entry held, its ID kept as seen, and the bytes on
	/// the shelf if `shelve`.
	fn remove(&mut self, at: u32, shelve: bool) {
		let entry = self.entries[at as usize];
		self.unheap(at);
		self.seen.add(entry.id);
		if shelve {
			self.shelf.put(&self.bytes[entry.at..entry.at + entry.len]);
		}
		self.drop_entry(at);
	}

	/// Moves the bytes held up to the start, in their order.
	fn move_up(&mut self) {
		self.order.clear();
		self.order.extend_from_slice(&self.heap);
		self.order
			.sort_unstable_by_key(|at| self.entries[*at as usize].at);
		let mut end = 0;
		for &at in &self.order {
			let entry = &mut self.entries[at as usize];
			self.bytes.copy_within(entry.at..entry.at + entry.len, end);
			entry.at = end;
			end += entry.len;
		}
		self.end = end;
	}

	/// A block was taken that spent `spent`: what spends any of them goes,
	/// to the shelf.
	pub fn taken(&mut self, spent: impl IntoIterator<Item = u64>) {
		for position in spent {
			if let Some(at) = self.spent.get(&position) {
				self.remove(at, true);
			}
		}
	}

	/// A block was taken that changed the names `ops` do: what changes any
	/// of them goes, to the shelf, as it was made for the record before.
	pub fn named(&mut self, ops: Ops) {
		for place in ops.iter().filter_map(|op| changes(&op)) {
			if let Some(at) = self.named.get(&place) {
				self.remove(at, true);
			}
		}
	}

	/// A block was undone, so `next` is the next position again: what
	/// spends its outputs goes, and what's on the shelf comes back if it
	/// holds again.
	pub fn undone(&mut self, next: u64, now: u64, unspent: Unspent<'_>) -> Result<(), Error> {
		for at in 0..self.entries.len() as u32 {
			let entry = self.entries[at as usize];
			if entry.len == 0 {
				continue;
			}
			let bytes = &self.bytes[entry.at..entry.at + entry.len];
			let transaction = Transaction::read(bytes).expect("read when taken");
			if transaction.positions().any(|position| position >= next) {
				self.remove(at, false);
			}
		}
		let mut again = std::mem::take(&mut self.again);
		for i in 0..self.shelf.kept.len() {
			let (at, len) = self.shelf.kept[i];
			if len == 0 {
				continue;
			}
			again.clear();
			again.extend_from_slice(&self.shelf.bytes[at..at + len]);
			let taken = self.take(&again, None, now, &mut *unspent, true);
			match taken {
				Ok(Ok(_)) => self.shelf.kept[i].1 = 0,
				Ok(Err(_)) => {}
				Err(e) => {
					self.again = again;
					return Err(e);
				}
			}
		}
		self.again = again;
		Ok(())
	}

	/// Lets go of all that's held, and what's on the shelf: for a state
	/// taken in place of the one they were held to.
	pub fn clear(&mut self) {
		self.ids.clear();
		self.spent.clear();
		self.named.clear();
		self.heap.clear();
		self.entries.fill(Entry::FREE);
		self.free.clear();
		self.free.extend((0..self.entries.len() as u32).rev());
		(self.end, self.held, self.inputs, self.names) = (0, 0, 0, 0);
		self.shelf.kept.clear();
	}

	/// Lets go of what's been held [`EXPIRY`] or longer at `now`.
	pub fn expire(&mut self, now: u64) {
		for at in 0..self.entries.len() as u32 {
			let entry = &self.entries[at as usize];
			if entry.len > 0 && entry.arrived.saturating_add(EXPIRY) <= now {
				self.remove(at, false);
			}
		}
	}

	/// Puts the IDs held into `out`, the best paying a byte first.
	pub fn best(&mut self, out: &mut Vec<Hash>) {
		self.order.clear();
		self.order.extend_from_slice(&self.heap);
		let entries = &self.entries;
		self.order.sort_unstable_by(|a, b| {
			let (a, b) = (&entries[*a as usize], &entries[*b as usize]);
			if b.below(a) {
				std::cmp::Ordering::Less
			} else if a.below(b) {
				std::cmp::Ordering::Greater
			} else {
				std::cmp::Ordering::Equal
			}
		});
		out.clear();
		out.extend(self.order.iter().map(|at| entries[*at as usize].id));
	}

	// The heap: a binary one, the least on top.

	fn enheap(&mut self, at: u32) {
		self.entries[at as usize].heap = self.heap.len() as u32;
		self.heap.push(at);
		self.up(self.heap.len() - 1);
	}

	/// Takes `at` out of the heap, if it's there.
	fn unheap(&mut self, at: u32) {
		let place = self.entries[at as usize].heap;
		if place == NOWHERE {
			return;
		}
		let place = place as usize;
		let last = self.heap.pop().unwrap();
		self.entries[at as usize].heap = NOWHERE;
		if last != at {
			self.heap[place] = last;
			self.entries[last as usize].heap = place as u32;
			self.up(place);
			self.down(self.entries[last as usize].heap as usize);
		}
	}

	fn less(&self, a: usize, b: usize) -> bool {
		let (a, b) = (self.heap[a] as usize, self.heap[b] as usize);
		self.entries[a].below(&self.entries[b])
	}

	fn swap(&mut self, a: usize, b: usize) {
		self.heap.swap(a, b);
		self.entries[self.heap[a] as usize].heap = a as u32;
		self.entries[self.heap[b] as usize].heap = b as u32;
	}

	fn up(&mut self, mut place: usize) {
		while place > 0 {
			let parent = (place - 1) / 2;
			if !self.less(place, parent) {
				break;
			}
			self.swap(place, parent);
			place = parent;
		}
	}

	fn down(&mut self, mut place: usize) {
		loop {
			let (left, right) = (2 * place + 1, 2 * place + 2);
			let mut least = place;
			if left < self.heap.len() && self.less(left, least) {
				least = left;
			}
			if right < self.heap.len() && self.less(right, least) {
				least = right;
			}
			if least == place {
				return;
			}
			self.swap(place, least);
			place = least;
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::name::Op;
	use crate::network::DEV;
	use crate::rand::Rng;
	use crate::sphincs::SecretKey;
	use crate::sphincs::tests::Quick;
	use crate::test_support::{FuzzRng, allocations_during, fuzz};
	use crate::transaction::{Address, Draft, Input, MEMO, output};
	use std::collections::BTreeMap;

	const COIN: u64 = 10_000_000;

	/// A pool, the state it's held to, and keys to pay with.
	struct World {
		pool: Pool<Quick>,
		state: BTreeMap<u64, Output>,
		/// The names' owners, by place; the slots; the next block's height.
		owners: BTreeMap<u128, Address>,
		slots: BTreeMap<u32, (Hash, u32)>,
		height: u32,
		keys: Vec<SecretKey<Quick>>,
		next: u64,
	}

	/// The state of a world, as the pool sees it.
	struct Ahead<'a>(&'a World);

	impl View for Ahead<'_> {
		fn unspent(&mut self, position: u64) -> Result<Option<Output>, Error> {
			Ok(self.0.state.get(&position).copied())
		}

		fn owner(&mut self, place: u128) -> Result<Option<Address>, Error> {
			Ok(self.0.owners.get(&place).copied())
		}

		fn slot(&mut self, slot: u32) -> Result<Option<(Hash, u32)>, Error> {
			Ok(self.0.slots.get(&slot).copied())
		}

		fn height(&self) -> u32 {
			self.0.height
		}
	}

	impl World {
		fn new(rules: Rules, size: usize) -> Self {
			let mut rng = Rng::new().unwrap();
			Self {
				pool: Pool::new(DEV, rules, size),
				state: BTreeMap::new(),
				owners: BTreeMap::new(),
				slots: BTreeMap::new(),
				height: 1,
				keys: (0..4).map(|_| SecretKey::generate(&mut rng)).collect(),
				next: 0,
			}
		}

		fn address(&self, key: usize) -> Address {
			self.keys[key].public_key().to_bytes()
		}

		/// An output of `key`'s worth `value` in the state: its position.
		fn coin(&mut self, key: usize, value: u64) -> u64 {
			let position = self.next;
			self.state
				.insert(position, output(&self.address(key), value, &[0; MEMO]));
			self.next += 1;
			position
		}

		/// A payment spending `spends` (key, position), making `outputs`
		/// (key, value), signed by all.
		fn pay(&self, spends: &[(usize, u64)], outputs: &[(usize, u64)]) -> Vec<u8> {
			let mut draft = self.draft(spends, outputs);
			for key in &self.keys {
				draft.sign(&DEV, key);
			}
			draft.as_bytes().to_vec()
		}

		/// The same, doing `ops` to names, signed by `owners` besides.
		fn name(
			&self,
			spends: &[(usize, u64)],
			outputs: &[(usize, u64)],
			ops: &[Op],
			owners: &[usize],
		) -> Vec<u8> {
			let inputs: Vec<_> = spends
				.iter()
				.map(|&(key, at)| (self.address(key), Input::of(at, &self.state[&at])))
				.collect();
			let outputs: Vec<_> = outputs
				.iter()
				.map(|&(key, value)| output(&self.address(key), value, &[0; MEMO]))
				.collect();
			// Updates are under the first of `owners`, or the first spender.
			let owner = self.address(owners.first().copied().unwrap_or(spends[0].0));
			let mut draft = Draft::owned(&inputs, &outputs, ops, owner).unwrap();
			for key in &self.keys {
				draft.sign(&DEV, key);
			}
			draft.as_bytes().to_vec()
		}

		/// Spends a new coin of `COIN` for `ops`, paying `fee`, signed by
		/// `owners` besides.
		fn naming(&mut self, ops: &[Op], owners: &[usize], fee: u64) -> Vec<u8> {
			let at = self.coin(0, COIN);
			self.name(&[(0, at)], &[(0, COIN - fee)], ops, owners)
		}

		fn draft(&self, spends: &[(usize, u64)], outputs: &[(usize, u64)]) -> Draft {
			let inputs: Vec<_> = spends
				.iter()
				.map(|&(key, at)| (self.address(key), Input::of(at, &self.state[&at])))
				.collect();
			let outputs: Vec<_> = outputs
				.iter()
				.map(|&(key, value)| output(&self.address(key), value, &[0; MEMO]))
				.collect();
			Draft::new(&inputs, &outputs).unwrap()
		}

		/// Spends a new coin of `COIN` paying `fee`, to key 1.
		fn paying(&mut self, fee: u64) -> Vec<u8> {
			let at = self.coin(0, COIN);
			self.pay(&[(0, at)], &[(1, COIN - fee)])
		}

		fn pays(&mut self, fee: u64) -> Result<Hash, Refusal> {
			let bytes = self.paying(fee);
			self.offer(&bytes)
		}

		fn offer(&mut self, bytes: &[u8]) -> Result<Hash, Refusal> {
			let mut pool = std::mem::replace(&mut self.pool, Pool::new(DEV, Rules::DEFAULT, 1));
			let offered = pool.offer(bytes, None, 1000, &mut Ahead(self)).unwrap();
			self.pool = pool;
			offered
		}

		fn undone(&mut self, next: u64) {
			let mut pool = std::mem::replace(&mut self.pool, Pool::new(DEV, Rules::DEFAULT, 1));
			pool.undone(next, 2000, &mut Ahead(self)).unwrap();
			self.pool = pool;
		}

		/// What's held holds together: each where its entry says, its
		/// spends indexed, and the counts right.
		fn check(&self) {
			let pool = &self.pool;
			let (mut held, mut inputs, mut n, mut names) = (0, 0, 0, 0);
			for entry in pool.entries.iter().filter(|entry| entry.len > 0) {
				let bytes = &pool.bytes[entry.at..entry.at + entry.len];
				assert!(entry.at + entry.len <= pool.end);
				let transaction = Transaction::read(bytes).unwrap();
				assert_eq!(transaction.commitment(&DEV), entry.id);
				let at = pool.ids.get(&entry.id).unwrap();
				assert_eq!(pool.entries[at as usize].id, entry.id);
				assert_eq!(pool.heap[entry.heap as usize], at);
				for position in transaction.positions() {
					assert_eq!(pool.spent.get(&position), Some(at));
				}
				let places = transaction.ops().iter().filter_map(|op| changes(&op));
				assert_eq!(places.clone().count(), entry.names);
				for place in places {
					assert_eq!(pool.named.get(&place), Some(at));
				}
				(held, inputs, n) = (held + entry.len, inputs + entry.inputs, n + 1);
				names += entry.names;
			}
			assert_eq!((names, pool.named.len()), (pool.names, pool.names));
			assert!(names <= pool.names_most);
			assert_eq!((held, inputs, n), (pool.held, pool.inputs, pool.len()));
			assert_eq!((pool.ids.len(), pool.spent.len()), (n, inputs));
			assert_eq!(pool.free.len() + n, pool.entries.len());
			assert!(held <= pool.bytes.len() && inputs <= pool.inputs_most);
			for place in 1..pool.heap.len() {
				assert!(!pool.less(place, (place - 1) / 2), "a heap");
			}
		}
	}

	fn world() -> World {
		World::new(Rules::DEFAULT, DEFAULT_SIZE)
	}

	fn record(name: &str, owner: Address) -> name::Record {
		name::Record {
			name: name::Name::new(name).unwrap(),
			owner,
			value: [3; 32],
			data: [4; 32],
		}
	}

	fn place(name: &str) -> u128 {
		name::Name::new(name).unwrap().place()
	}

	/// A world where key 1 owns "taken", and "free" is committed to at
	/// height 10 with the salt [9; 32], for key 0: the reveal of it.
	fn named() -> (World, Op) {
		let mut world = world();
		world.owners.insert(place("taken"), world.address(1));
		let record = record("free", world.address(0));
		let salt = [9; 32];
		world
			.slots
			.insert(name::slot(10), (record.commit(&salt), 10));
		world.height = 16;
		let reveal = Op::Reveal {
			record,
			salt,
			height: 10,
		};
		(world, reveal)
	}

	/// A reveal holds if its commitment is kept and it's its time, and the
	/// name is free; an update, if the name's owner signs. What's refused
	/// for the state can come again.
	#[test]
	fn operations_on_names_are_held_to_the_state() {
		let (mut world, reveal) = named();
		let fee = 1_000_000;
		let Op::Reveal {
			record: revealed,
			salt,
			..
		} = reveal
		else {
			unreachable!()
		};
		let update = |name: &str, to: Address| Op::Update {
			record: record(name, to),
		};
		let (a, b) = (world.address(0), world.address(2));
		// The commitment's not kept: another salt, or another height.
		let other = Op::Reveal {
			record: revealed,
			salt: [8; 32],
			height: 10,
		};
		let early = Op::Reveal {
			record: revealed,
			salt,
			height: 11,
		};
		for (ops, owners, refused) in [
			(&[other][..], &[][..], Refusal::NoCommitment),
			(&[early], &[], Refusal::NoCommitment),
			(&[update("free", b)], &[], Refusal::NotRegistered),
			(&[update("taken", b)], &[], Refusal::NotOwner),
			(&[update("taken", b)], &[2], Refusal::NotOwner),
		] {
			let bytes = world.naming(ops, owners, fee);
			assert_eq!(world.offer(&bytes), Err(refused), "{ops:?}");
		}
		// Too soon, and too late; then in its time.
		let bytes = world.naming(&[reveal], &[], fee);
		for height in [15, 10 + name::REVEAL_UNTIL + 1] {
			world.height = height;
			assert_eq!(world.offer(&bytes), Err(Refusal::NoCommitment));
		}
		for height in [16, 10 + name::REVEAL_UNTIL] {
			world.height = height;
			let id = world.offer(&bytes).unwrap();
			assert!(world.pool.get(&id).is_some());
			world.pool.clear();
		}
		// What the state refused can come again, once it's changed: the
		// name handed to whoever signs.
		let theirs = world.naming(&[update("taken", b)], &[2], fee);
		assert_eq!(world.offer(&theirs), Err(Refusal::NotOwner));
		let was = world.owners.insert(place("taken"), b).unwrap();
		world.offer(&theirs).unwrap();
		world.owners.insert(place("taken"), was);
		world.pool.clear();
		// Taken already.
		world.owners.insert(place("free"), a);
		assert_eq!(world.offer(&bytes), Err(Refusal::NameTaken));
		// The owner signs, with no input of its own; or as the spender.
		let handed = world.naming(&[update("taken", a)], &[1], fee);
		world.offer(&handed).unwrap();
		world.owners.insert(place("taken"), a);
		world.pool.clear();
		let again = world.naming(&[update("taken", b)], &[], fee);
		world.offer(&again).unwrap();
		world.check();
	}

	/// A name is changed by one transaction at a time, as an output is
	/// spent: another takes its place only by paying for it and itself.
	/// Commits don't stand in each other's way.
	#[test]
	fn a_name_is_changed_by_one_at_a_time() {
		let (mut world, reveal) = named();
		let (fee, floor) = (1_000_000, 25 * 6_600);
		let update = |to: Address| Op::Update {
			record: record("taken", to),
		};
		let (a, b) = (world.address(0), world.address(2));
		let first = world.naming(&[update(a)], &[1], fee);
		let first = world.offer(&first).unwrap();
		let cheap = world.naming(&[update(b)], &[1], fee + floor - 1);
		assert_eq!(world.offer(&cheap), Err(Refusal::ReplacementTooCheap));
		let second = world.naming(&[update(b)], &[1], 2 * fee + floor);
		let second = world.offer(&second).unwrap();
		assert!(world.pool.get(&first).is_none() && world.pool.get(&second).is_some());
		// A reveal the same.
		let one = world.naming(&[reveal], &[], fee);
		world.offer(&one).unwrap();
		let two = world.naming(&[reveal], &[], fee);
		assert_eq!(world.offer(&two), Err(Refusal::ReplacementTooCheap));
		// Commits, any number.
		for k in 0..3 {
			let commit = Op::Commit {
				commitment: [k; 32],
			};
			let bytes = world.naming(&[commit], &[], fee);
			world.offer(&bytes).unwrap();
		}
		assert_eq!(world.pool.len(), 5);
		world.check();
		// What a block took lets the name go.
		let spent: Vec<_> = Transaction::read(world.pool.get(&second).unwrap())
			.unwrap()
			.positions()
			.collect();
		world.pool.taken(spent);
		assert_eq!(world.pool.named.get(&place("taken")), None);
		let third = world.naming(&[update(a)], &[1], fee);
		let third = world.offer(&third).unwrap();
		world.check();
		// A block of another's that changes the name: what changes it here
		// goes, though what it spends is unspent still.
		let theirs = world.naming(&[update(b)], &[1], fee);
		let theirs = Transaction::read(&theirs).unwrap();
		let other = Op::Update {
			record: record("other", a),
		};
		let others = world.naming(&[other], &[1], fee);
		let others = Transaction::read(&others).unwrap();
		world.pool.named(others.ops());
		assert!(world.pool.get(&third).is_some());
		world.pool.named(theirs.ops());
		assert!(world.pool.get(&third).is_none());
		assert_eq!(world.pool.named.get(&place("taken")), None);
		world.check();
	}

	/// There's room for so many names, as for inputs: one that would go
	/// past it takes the place of those paying less a byte, or isn't taken.
	#[test]
	fn names_have_room_of_their_own() {
		let size = 52_000;
		let mut world = World::new(Rules::DEFAULT, size);
		assert_eq!(world.pool.names_most, 50);
		let owner = world.address(0);
		let mut updates = |from: usize| -> Vec<Op> {
			(from..from + 30)
				.map(|k| {
					let name = format!("n{k}");
					world.owners.insert(place(&name), owner);
					Op::Update {
						record: record(&name, owner),
					}
				})
				.collect()
		};
		let (low, high, higher) = (updates(0), updates(30), updates(60));
		let first = world.naming(&low, &[], 1_000_000);
		let first = world.offer(&first).unwrap();
		// Bytes and inputs there's room for, but not names.
		let less = world.naming(&high, &[], 500_000);
		assert_eq!(world.offer(&less), Err(Refusal::Full));
		let more = world.naming(&higher, &[], 2_000_000);
		let more = world.offer(&more).unwrap();
		assert!(world.pool.get(&first).is_none() && world.pool.get(&more).is_some());
		assert!(world.pool.held() < size / 2);
		world.check();
	}

	#[test]
	fn a_payment_that_holds_is_taken() {
		let mut world = world();
		let bytes = world.paying(COIN / 10);
		assert_eq!(bytes.len(), 6_320);
		let id = world.offer(&bytes).unwrap();
		assert_eq!(world.pool.get(&id), Some(&bytes[..]));
		assert_eq!((world.pool.len(), world.pool.held()), (1, 6_320));
		assert!(world.pool.knows(&id));
		assert_eq!(world.offer(&bytes), Err(Refusal::Known));
		let state = &world.state;
		let mut unspent = |at| Ok(state.get(&at).copied());
		let pool = &mut world.pool;
		assert_eq!(
			pool.offer(&bytes, Some(&id), 0, &mut unspent).unwrap(),
			Err(Refusal::Known)
		);
		world.check();
	}

	#[test]
	fn what_was_seen_is_forgotten_oldest_first() {
		// One ID kept for every 2 KiB of the pool, and never fewer than
		// 1,024: past that, the oldest is forgotten, and is checked again.
		let mut world = World::new(Rules::DEFAULT, 1 << 20);
		let cheap: Vec<Vec<u8>> = (0..1_025)
			.map(|_| {
				let at = world.coin(0, COIN);
				world
					.draft(&[(0, at)], &[(1, COIN - 1)])
					.as_bytes()
					.to_vec()
			})
			.collect();
		for bytes in &cheap {
			assert_eq!(world.offer(bytes), Err(Refusal::FeeTooLow));
		}
		assert_eq!(world.offer(&cheap[1_024]), Err(Refusal::Known));
		assert_eq!(world.offer(&cheap[1]), Err(Refusal::Known));
		assert_eq!(world.offer(&cheap[0]), Err(Refusal::FeeTooLow));
	}

	#[test]
	fn what_doesnt_hold_to_the_rules_is_refused() {
		let mut world = world();
		// At the floor and at dust, and one below.
		let floor = 25 * 6_320;
		assert!(world.pays(floor).is_ok());
		assert_eq!(world.pays(floor - 1), Err(Refusal::FeeTooLow));
		let at = world.coin(0, COIN);
		let fee = COIN / 10;
		let bytes = world.pay(&[(0, at)], &[(1, COIN - fee - 160_000), (2, 160_000)]);
		assert!(world.offer(&bytes).is_ok());
		let at = world.coin(0, COIN);
		let bytes = world.pay(&[(0, at)], &[(1, COIN - fee - 159_999), (2, 159_999)]);
		assert_eq!(world.offer(&bytes), Err(Refusal::Dust));
		let at = world.coin(0, COIN);
		assert_eq!(
			world.offer(&world.pay(&[(0, at)], &[(1, COIN + 1)])),
			Err(Refusal::Overspends)
		);
		let only_outputs = world.pay(&[], &[(1, COIN)]);
		assert_eq!(world.offer(&only_outputs), Err(Refusal::NoInput));
		// Too long, by the rules.
		let mut short = World::new(
			Rules {
				max_tx: 6_313,
				..Rules::DEFAULT
			},
			DEFAULT_SIZE,
		);
		assert_eq!(short.pays(COIN / 10), Err(Refusal::TooLong));
		// None of those bans its sender, or is taken if it comes again.
		for refused in [
			Refusal::FeeTooLow,
			Refusal::Dust,
			Refusal::Overspends,
			Refusal::NoInput,
			Refusal::TooLong,
		] {
			assert!(!refused.bans());
		}
		world.check();
	}

	#[test]
	fn what_no_honest_node_sends_bans() {
		let mut world = world();
		assert_eq!(world.offer(&[1, 2, 3]), Err(Refusal::Unreadable));
		// Not signed, then signed: the ID is the same, and not refused for it.
		let at = world.coin(0, COIN);
		let unsigned = world.draft(&[(0, at)], &[(1, COIN / 2)]);
		assert_eq!(world.offer(unsigned.as_bytes()), Err(Refusal::Unsigned));
		let mut wrong = unsigned.clone();
		wrong.sign(&DEV, &world.keys[0]);
		let mut bytes = wrong.as_bytes().to_vec();
		*bytes.last_mut().unwrap() ^= 1;
		assert_eq!(world.offer(&bytes), Err(Refusal::Unsigned));
		let signed = world.pay(&[(0, at)], &[(1, COIN / 2)]);
		let id = Transaction::read(&signed).unwrap().commitment(&DEV);
		// Another one than asked for.
		let state = &world.state;
		let mut unspent = |at| Ok(state.get(&at).copied());
		let pool = &mut world.pool;
		assert_eq!(
			pool.offer(&signed, Some(&[7; 32]), 0, &mut unspent)
				.unwrap(),
			Err(Refusal::NotAsked)
		);
		assert_eq!(
			pool.offer(&signed, Some(&id), 0, &mut unspent).unwrap(),
			Ok(id)
		);
		for refused in [Refusal::Unreadable, Refusal::Unsigned, Refusal::NotAsked] {
			assert!(refused.bans());
		}
		world.check();
	}

	#[test]
	fn a_stamp_comes_with_its_transaction_and_pays_for_its_bytes() {
		let mut world = world();
		let floor = 25 * (6_320 + 48);
		let stamped = |world: &mut World, fee: u64| {
			let at = world.coin(0, COIN);
			let draft = world.draft(&[(0, at)], &[(1, COIN - fee)]);
			let mut draft = draft.stamped(&[9; 32]);
			draft.sign(&DEV, &world.keys[0]);
			draft.as_bytes().to_vec()
		};
		let bytes = stamped(&mut world, floor);
		let id = world.offer(&bytes).unwrap();
		assert_eq!(world.pool.get(&id), Some(&bytes[..]));
		let low = stamped(&mut world, floor - 1);
		assert_eq!(world.offer(&low), Err(Refusal::FeeTooLow));
		// Undone with its block, it's back with its stamp.
		let spent: Vec<u64> = Transaction::read(&bytes).unwrap().positions().collect();
		world.pool.taken(spent);
		assert_eq!(world.pool.get(&id), None);
		let next = world.next;
		world.undone(next);
		assert_eq!(world.pool.get(&id), Some(&bytes[..]));
		// Another's put in its place: the sender's to be banned.
		let mut other = stamped(&mut world, floor);
		let end = other.len();
		other[end - 48] ^= 1;
		assert_eq!(world.offer(&other), Err(Refusal::Unsigned));
		world.check();
	}

	#[test]
	fn a_payment_isnt_refused_for_the_stamp_somebody_put_on_it() {
		// It pays just enough for itself, and not for 48 bytes more.
		let mut world = world();
		let bytes = world.paying(25 * 6_320);
		let longer = [&bytes[..], &[7; 48]].concat();
		assert_eq!(world.offer(&longer), Err(Refusal::FeeTooLow));
		assert!(world.offer(&bytes).is_ok());
		for refused in [
			Refusal::FeeTooLow,
			Refusal::ReplacementTooCheap,
			Refusal::Full,
			Refusal::TooLong,
		] {
			assert!(refused.is_of_this_copy(true) && !refused.is_of_this_copy(false));
		}
		assert!(Refusal::Unsigned.is_of_this_copy(false));
		assert!(!Refusal::Dust.is_of_this_copy(true));
	}

	#[test]
	fn what_it_spends_has_to_be_in_the_state_as_it_says() {
		let mut world = world();
		let at = world.coin(0, COIN);
		let bytes = world.pay(&[(0, at)], &[(1, COIN / 2)]);
		let was = world.state.remove(&at).unwrap();
		assert_eq!(world.offer(&bytes), Err(Refusal::Missing));
		assert!(!Refusal::Missing.bans());
		// Of another value, or another key's.
		world
			.state
			.insert(at, output(&world.address(0), COIN + 1, &[0; MEMO]));
		assert_eq!(world.offer(&bytes), Err(Refusal::Mismatch));
		world
			.state
			.insert(at, output(&world.address(1), COIN, &[0; MEMO]));
		assert_eq!(world.offer(&bytes), Err(Refusal::Mismatch));
		// Refused for what's missing, it's taken once it's there.
		world.state.insert(at, was);
		let mut world_missing = world;
		world_missing.state.remove(&at);
		assert_eq!(world_missing.offer(&bytes), Err(Refusal::Missing));
		world_missing.state.insert(at, was);
		assert!(world_missing.offer(&bytes).is_ok());
		// An error reading the state is the caller's, and leaves all as it was.
		let fail = world_missing.paying(COIN / 10);
		let mut unspent = |_| Err(Error::new(crate::error::Code::TransactionEmpty));
		assert!(
			world_missing
				.pool
				.offer(&fail, None, 0, &mut unspent)
				.is_err()
		);
		world_missing.check();
	}

	#[test]
	fn a_replacement_pays_for_what_it_replaces_and_for_itself() {
		let mut world = world();
		let (a, b) = (world.coin(0, COIN), world.coin(0, COIN));
		let first = world.pay(&[(0, a)], &[(1, COIN - 1_000_000)]);
		let second = world.pay(&[(0, b)], &[(1, COIN - 1_000_000)]);
		let first = world.offer(&first).unwrap();
		let second = world.offer(&second).unwrap();
		// Spending both: it has to pay their 2,000,000, and the floor on its
		// own 6,338 bytes.
		let floor = 25 * 6_338;
		let cheap = world.pay(&[(0, a), (0, b)], &[(2, 2 * COIN - 2_000_000 - floor + 1)]);
		assert_eq!(world.offer(&cheap), Err(Refusal::ReplacementTooCheap));
		assert!(world.pool.get(&first).is_some() && world.pool.get(&second).is_some());
		let enough = world.pay(&[(0, a), (0, b)], &[(2, 2 * COIN - 2_000_000 - floor)]);
		let id = world.offer(&enough).unwrap();
		assert_eq!(world.pool.len(), 1);
		assert!(world.pool.get(&first).is_none() && world.pool.knows(&first));
		assert!(world.pool.get(&id).is_some());
		world.check();
	}

	#[test]
	fn when_full_the_least_paying_goes() {
		// Room for 3.
		let mut world = World::new(Rules::DEFAULT, 3 * 6_320);
		let ids: Vec<_> = [2, 1, 3]
			.map(|fee| world.pays(fee * COIN / 10).unwrap())
			.into();
		assert_eq!(world.pool.len(), 3);
		// One that would make room but spends what isn't there, or isn't
		// signed: those it would have pushed out are still held.
		let at = world.coin(0, COIN);
		let missing = world.pay(&[(0, at)], &[(1, COIN / 2)]);
		world.state.remove(&at);
		assert_eq!(world.offer(&missing), Err(Refusal::Missing));
		let at = world.coin(0, COIN);
		let unsigned = world.draft(&[(0, at)], &[(1, COIN / 2)]);
		assert_eq!(world.offer(unsigned.as_bytes()), Err(Refusal::Unsigned));
		assert!(ids.iter().all(|id| world.pool.get(id).is_some()));
		world.check();
		// Paying as little as the least isn't enough; more is.
		assert_eq!(world.pays(COIN / 10), Err(Refusal::Full));
		let more = world.pays(COIN / 10 + 1).unwrap();
		assert!(world.pool.get(&ids[1]).is_none() && world.pool.knows(&ids[1]));
		let mut best = Vec::new();
		world.pool.best(&mut best);
		assert_eq!(best, [ids[2], ids[0], more]);
		world.check();
	}

	#[test]
	fn bytes_are_moved_up_as_they_go() {
		// Room for 8, and many more through it: the end is passed again
		// and again, and what's held stays as it was.
		let mut world = World::new(Rules::DEFAULT, 8 * 6_320 + 100);
		let mut held = Vec::new();
		for round in 0..60 {
			let bytes = world.paying(COIN / 10 + round * 1000);
			let id = world.offer(&bytes).unwrap();
			held.push((id, bytes));
			if round % 3 == 0 {
				let at = world
					.state
					.keys()
					.copied()
					.find(|at| world.pool.spent.contains(at))
					.unwrap();
				world.pool.taken([at]);
			}
			world.check();
			for (id, bytes) in &held {
				assert!(world.pool.get(id).is_none_or(|there| there == &bytes[..]));
			}
		}
		assert_eq!(world.pool.len(), 8);
	}

	#[test]
	fn inputs_are_room_too() {
		// Room for 8 of the smallest, but for 80 inputs.
		let size = 80 * BYTES_AN_INPUT;
		let mut world = World::new(Rules::DEFAULT, size);
		assert_eq!((world.pool.entries.len(), world.pool.inputs_most), (3, 80));
		let coins: Vec<_> = (0..120).map(|_| world.coin(0, COIN)).collect();
		let spends = |range: std::ops::Range<usize>| {
			coins[range].iter().map(|at| (0, *at)).collect::<Vec<_>>()
		};
		let many = world.pay(&spends(0..70), &[(1, 70 * COIN - COIN)]);
		let many = world.offer(&many).unwrap();
		let more = world.pay(&spends(70..90), &[(1, 20 * COIN - COIN)]);
		let more = world.offer(&more).unwrap();
		assert!(world.pool.get(&many).is_none() && world.pool.get(&more).is_some());
		world.check();
	}

	#[test]
	fn blocks_take_what_they_spend_and_give_it_back_undone() {
		let mut world = world();
		let first = world.paying(COIN / 10);
		let first = world.offer(&first).unwrap();
		let later = world.paying(COIN / 10);
		let later = world.offer(&later).unwrap();
		let spent: Vec<u64> = world.state.keys().copied().collect();
		// A block spends the first's input, and makes an output; the second's
		// is untouched.
		world.pool.taken([spent[0], 100]);
		let was = world.state.remove(&spent[0]).unwrap();
		assert!(world.pool.get(&first).is_none() && world.pool.get(&later).is_some());
		assert_eq!(
			world.offer(&world.pool_bytes_of(&later)),
			Err(Refusal::Known)
		);
		// Undone: back it comes.
		world.state.insert(spent[0], was);
		world.undone(world.next);
		assert!(world.pool.get(&first).is_some());
		// One spending what an undone block made goes.
		let made = world.coin(0, COIN);
		let on_it = world.pay(&[(0, made)], &[(1, COIN / 2)]);
		let on_it = world.offer(&on_it).unwrap();
		world.state.remove(&made);
		world.undone(made);
		assert!(world.pool.get(&on_it).is_none() && world.pool.get(&first).is_some());
		world.check();
	}

	impl World {
		fn pool_bytes_of(&self, id: &Hash) -> Vec<u8> {
			self.pool.get(id).unwrap().to_vec()
		}
	}

	#[test]
	fn what_is_held_long_enough_expires() {
		let mut world = world();
		let id = world.pays(COIN / 10).unwrap();
		world.pool.expire(1000 + EXPIRY - 1);
		assert!(world.pool.get(&id).is_some());
		world.pool.expire(1000 + EXPIRY);
		assert!(world.pool.get(&id).is_none() && world.pool.knows(&id));
		world.check();
	}

	#[test]
	fn a_state_taken_empties_it() {
		let mut world = world();
		let id = world.pays(COIN / 10).unwrap();
		world.pool.taken([0]);
		world.pool.clear();
		world.check();
		assert!(world.pool.is_empty() && world.pool.shelf.kept.is_empty());
		assert!(world.pool.knows(&id), "what was seen is still known");
		assert!(world.pays(COIN / 10).is_ok());
		world.check();
	}

	#[test]
	fn the_shelf_keeps_the_latest() {
		const SIZE: usize = 1 << 20;
		let mut shelf = Shelf::new(SIZE);
		let third = SIZE / 3 + 1;
		for n in 0..10u8 {
			shelf.put(&vec![n; third]);
			let mut before = None;
			for &(at, len) in &shelf.kept {
				assert!(
					before.is_none_or(|(b, blen): (usize, usize)| b + blen <= at || at + len <= b)
				);
				before = Some((at, len));
			}
			let (at, len) = *shelf.kept.back().unwrap();
			assert!(shelf.bytes[at..at + len].iter().all(|b| *b == n));
			for &(at, len) in &shelf.kept {
				assert_eq!(len, third);
				assert!(shelf.bytes[at] + 2 >= n, "only the last two are kept");
			}
		}
		assert_eq!(shelf.kept.len(), 2);
	}

	#[test]
	fn nothing_allocates() {
		let mut world = World::new(Rules::DEFAULT, 4 * 6_320);
		let payments: Vec<_> = (0..12).map(|i| world.paying(COIN / 10 + i)).collect();
		let state = world.state.clone();
		let mut unspent = |at| Ok(state.get(&at).copied());
		let pool = &mut world.pool;
		let allocated = allocations_during(|| {
			for bytes in &payments {
				assert!(pool.offer(bytes, None, 0, &mut unspent).unwrap().is_ok());
			}
			assert_eq!(
				pool.offer(&payments[0], None, 0, &mut unspent).unwrap(),
				Err(Refusal::Known)
			);
			pool.taken(0..4);
			pool.undone(0, 0, &mut unspent).unwrap();
			pool.expire(EXPIRY);
		});
		assert_eq!(allocated, 0);
	}

	/// Random payments, replacements, blocks taken and undone, and
	/// expiry, on a small pool: it always holds together.
	fn round(seed: u64) {
		let mut rng = FuzzRng::new(seed);
		let size = 6_320 * (1 + rng.below(10)) + rng.below(6_320);
		let mut world = World::new(Rules::DEFAULT, size);
		let coins: Vec<_> = (0..16).map(|i| world.coin(i % 2, COIN)).collect();
		for step in 0..40u64 {
			match rng.below(8) {
				0 => {
					let at = coins[rng.below(coins.len())];
					world.state.remove(&at);
					world.pool.taken([at]);
				}
				1 => {
					let at = coins[rng.below(coins.len())];
					world.state.insert(
						at,
						output(&world.address(at as usize % 2), COIN, &[0; MEMO]),
					);
					world.undone(world.next);
				}
				2 => world.pool.expire(1000 + step * EXPIRY / 8),
				_ => {
					let spends: Vec<_> = (0..1 + rng.below(3))
						.map(|_| coins[rng.below(coins.len())])
						.filter(|at| world.state.contains_key(at))
						.map(|at| (at as usize % 2, at))
						.collect::<std::collections::BTreeSet<_>>()
						.into_iter()
						.collect();
					let value = spends.len() as u64 * COIN;
					let fee = 200_000 + rng.below(COIN as usize / 2) as u64;
					let bytes = world.pay(&spends, &[(2, value.saturating_sub(fee).max(1))]);
					let _ = world.offer(&bytes);
				}
			}
			world.check();
		}
	}

	#[test]
	fn rounds_hold_together() {
		for seed in 0..8 {
			round(seed);
		}
	}

	#[test]
	#[ignore = "fuzz: slow, has its own CI job"]
	#[cfg(not(coverage))]
	fn fuzz_pool() {
		fuzz("pool", round);
	}
}
