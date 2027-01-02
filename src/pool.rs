//! The pool: the transactions a node holds until a block has them, which it
//! passes on and mines from (see "Transactions between nodes" in
//! `docs/protocol.md`). It's the mempool thread's ([`crate::mempool`]); others
//! read what it holds ([`Texts`]). All its memory is made with it; taking a
//! transaction, letting one go and following blocks allocate nothing, but to
//! build an error.
//!
//! # What's kept
//!
//! - The transactions' bytes, each in as many cells of [`CELL`] bytes as it
//!   takes, wherever there are free ones. So room that one leaves is the next's
//!   at once, and none is ever moved, however full it is.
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
//! - Another ([`EARLY_PART`]) of what peers sent that the state isn't ready
//!   for: it's held to it again after each block ([`Pool::ready`]). A
//!   transaction can come sooner than the block it follows, as it's quicker to
//!   pass on, and no peer tells of it twice. One that spends an output of a
//!   block that hasn't come can't be told from one that spends what nobody
//!   will ever make, which costs nothing to make up: so the room is shared out
//!   among the hosts they come from, and one that sends too many pushes out
//!   its own ([`Early`]).
//!
//! # Taking one
//!
//! Cheapest first, as each refusal costs whoever sent it little and us
//! less: whether it's known; that it reads and holds to the relay rules
//! ([`Rules`]); what it spends that the pool's transactions spend too, which
//! it takes the place of only if it pays for them and for itself
//! (replacement by fee), and the names it changes that theirs do too;
//! room, made by letting go of those paying less a byte; its signatures; and
//! last the state, which must have each output it spends as it says, the
//! commitment each reveal is of in its time and its name free, each name it
//! updates registered to one of its signers or policies, and what its policies
//! ask of the next block's height and of how old its outputs are. A refusal
//! says whether a peer that sent it is to be banned ([`Refusal::bans`]): only
//! for what no honest node sends.
//!
//! What's held stays when a block is undone, unless it spends what the block
//! made. So for a while there may be some here that the next block can't have,
//! as its height went back: whoever makes the block passes them over, and
//! they hold again once the chain is as high as it was.
//!
//! # Following the chain
//!
//! A full block takes thousands out of the pool, and that's done a few at a
//! time, with others taken meanwhile ([`crate::mempool`]). Those were held to
//! the state after the block already, so they aren't touched by what's left to
//! do for it: each is marked with which state it was held to
//! ([`Pool::now_at`]), by a number that goes up with each. If the tip moves twice
//! before the pool looks, some may have been held to a tip that the chain has
//! left since: those are held to the state again ([`Pool::look_through`]).
//!
//! And for that moment what the block took still stands in the way of others: a
//! name can be updated again, say, but the update that the block has is still
//! here. So what's refused for one that's held, or for want of room, waits with
//! those that came early until the pool is done ([`Pool::may_pass`]).

use crate::block_body::{View, changes, names_hold, needs};
use crate::domain::Hash;
use crate::error::Code;
use crate::error::Error;
use crate::name;
use crate::network::Network;
use crate::serve::Host;
use crate::slots::Slot;
use crate::sphincs::{self, PUBLIC_KEY_SIZE, SIGNATURE_SIZE};
use crate::state::Reading;
use crate::state_tree::{OUTPUT, Output, Pages};
use crate::table::Table;
use crate::touch;
use crate::transaction::{self, Address, COUNTS, INPUT, POLICY, SIGNER, Transaction};
use std::collections::VecDeque;
use std::marker::PhantomData;
use std::net::{IpAddr, Ipv4Addr};
use std::sync::{Arc, RwLock, RwLockReadGuard, RwLockWriteGuard};

/// What a node relays and keeps: none of it a rule of blocks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rules {
	/// The most bytes a transaction may be. By default, room for twenty
	/// signatures.
	pub max_tx: usize,
	/// The least fee, in units a byte of the whole transaction
	/// ([`counted`]).
	pub min_fee: u64,
	/// The least value of an output.
	pub dust: u64,
}

impl Rules {
	pub const DEFAULT: Self = Self {
		max_tx: 128 << 10,
		min_fee: 25,
		dust: 160_000,
	};
}

/// The default room for transactions' bytes.
pub const DEFAULT_SIZE: usize = 128 << 20;
/// The smallest payment that a key signs: one signer, an input and an output.
pub const PAYMENT: usize = COUNTS + SIGNER + INPUT + OUTPUT + SIGNATURE_SIZE;
const _: () = assert!(PAYMENT == 6_344 && SIGNER == PUBLIC_KEY_SIZE + 6);
/// The smallest transaction there is that spends anything: from a policy, by a
/// way that no key signs, and all of it the fee.
pub const SMALLEST: usize = COUNTS + POLICY + INPUT;
const _: () = assert!(SMALLEST == 190);

/// The bytes that a transaction of `len` pays for: a payment's at the least.
/// One that no key signs is a small part of that, but takes a transaction's
/// place in the pool and in a block's proof as any does. So there's no filling
/// the pool with thousands of them for the price of a few.
pub fn counted(len: usize) -> usize {
	len.max(PAYMENT)
}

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
/// What came early has this part of them, and room for one at the least: 1 MiB
/// for the default.
pub const EARLY_PART: usize = 128;
/// The bytes of a cell, of which each transaction takes as many as it needs.
/// Smaller ones leave less unused, but there are more to find.
const CELL: usize = 256;
/// Entries looked at at once for what a block undone had made.
const LOOKED_AT: usize = 256;
/// And how many outputs are looked up for them, or few more: each is a read of
/// the state.
const LOOKED_UP: usize = 64;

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
	/// A policy it spends from asks for a later block than the next.
	TooEarly,
	/// An output it spends isn't as old yet as its policy asks.
	TooYoung,
}

impl Refusal {
	/// Whether whoever sent it is to be banned: for what an honest node
	/// never sends. A fee or an output below our rules isn't: another node
	/// may have rules of its own.
	pub fn bans(self) -> bool {
		matches!(self, Self::Unreadable | Self::NotAsked | Self::Unsigned)
	}

	/// Whether it's for what the state is, which a block may change: so it's
	/// not to be refused again for that.
	pub fn is_for_the_state(self) -> bool {
		matches!(
			self,
			Self::Missing
				| Self::Mismatch
				| Self::NameTaken
				| Self::NoCommitment
				| Self::NotRegistered
				| Self::NotOwner
				| Self::TooEarly
				| Self::TooYoung
		)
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

/// What a transaction is ranked by.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Worth {
	fee: u64,
	len: usize,
	/// When it was taken, in seconds.
	arrived: u64,
}

#[derive(Clone, Copy, Debug)]
struct Entry {
	id: Hash,
	/// Its length is 0 for an entry not in use.
	worth: Worth,
	inputs: usize,
	/// How many names it reveals or updates.
	names: usize,
	/// Which state it was held to ([`Pool::now_at`]).
	state: u64,
	/// Its place in the heap.
	heap: u32,
}

impl Entry {
	const FREE: Self = Self {
		id: [0; 32],
		worth: Worth {
			fee: 0,
			len: 0,
			arrived: 0,
		},
		inputs: 0,
		names: 0,
		state: 0,
		heap: NOWHERE,
	};
}

impl Worth {
	/// Whether it pays less a byte than `other`, or as much but came
	/// later: the first to go.
	fn below(&self, other: &Self) -> bool {
		let (mine, theirs) = (
			u128::from(self.fee) * counted(other.len) as u128,
			u128::from(other.fee) * counted(self.len) as u128,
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
			table: Table::new(most, ([0; 32], ())),
			order: touch::deque(most, [0; 32]),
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

/// Transactions to be held to the state again: their bytes one after another,
/// round a buffer, the oldest going to make room.
#[derive(Default)]
struct Shelf {
	bytes: Vec<u8>,
	size: usize,
	/// The oldest first.
	kept: VecDeque<Shelved>,
	end: usize,
}

/// One of a shelf's: where its bytes are, and how many; 0 for one that's gone.
#[derive(Clone, Copy, Debug)]
struct Shelved {
	id: Hash,
	at: usize,
	len: usize,
	/// Which state it was held to last ([`Pool::now_at`]).
	state: u64,
}

impl Shelved {
	/// None: what a room is first written with.
	const NONE: Self = Self {
		id: [0; 32],
		at: 0,
		len: 0,
		state: 0,
	};
}

impl Shelf {
	fn new(size: usize) -> Self {
		Self {
			bytes: touch::zeros(size),
			size,
			kept: touch::deque(size / PAYMENT + 1, Shelved::NONE),
			end: 0,
		}
	}

	fn put(&mut self, id: Hash, bytes: &[u8], state: u64) {
		if bytes.len() > self.size {
			return;
		}
		// The oldest is always the first after the end, round the buffer:
		// what's past the end goes if it's passed over to start again.
		if self.end + bytes.len() > self.size {
			while let Some(&Shelved { at, .. }) = self.kept.front()
				&& at >= self.end
			{
				self.kept.pop_front();
			}
			self.end = 0;
		}
		let (start, end) = (self.end, self.end + bytes.len());
		while let Some(&Shelved { at, .. }) = self.kept.front()
			&& (self.kept.len() == self.kept.capacity() || (start..end).contains(&at))
		{
			self.kept.pop_front();
		}
		self.bytes[start..end].copy_from_slice(bytes);
		self.kept.push_back(Shelved {
			id,
			at: start,
			len: bytes.len(),
			state,
		});
		self.end = end;
	}
}

/// What came early: transactions peers were asked for that wait for a block,
/// and the host each is from. When there's no room, the host that has the most
/// of it, what's come now counted, loses the first of its own. So whoever
/// fills it, with whatever they make up, fills it with theirs: each more they
/// send pushes out one of those, and what other hosts sent stays.
#[derive(Default)]
struct Early {
	/// Twice as much as is kept at the most: so what's kept is moved up once
	/// for as much again that comes, at the most.
	bytes: Vec<u8>,
	/// How much may be kept, as it's [`counted`].
	size: usize,
	/// In the order they came, which is that of their bytes.
	kept: Vec<Waiting>,
	end: usize,
	/// How much each host has, as it's counted: of those that have any.
	shares: Vec<(Host, usize)>,
}

#[derive(Clone, Copy, Debug)]
struct Waiting {
	shelved: Shelved,
	from: Host,
}

impl Waiting {
	/// None: what a room is first written with.
	const NONE: Self = Self {
		shelved: Shelved::NONE,
		from: (IpAddr::V4(Ipv4Addr::UNSPECIFIED), 0),
	};
}

impl Early {
	fn new(size: usize) -> Self {
		let most = size / PAYMENT + 1;
		Self {
			bytes: touch::zeros(2 * size),
			size,
			kept: touch::room(most, Waiting::NONE),
			end: 0,
			shares: touch::room(most, (Waiting::NONE.from, 0)),
		}
	}

	fn has(&self, id: &Hash) -> bool {
		self.kept.iter().any(|kept| kept.shelved.id == *id)
	}

	fn put(&mut self, id: Hash, from: Host, bytes: &[u8], state: u64) {
		let len = bytes.len();
		if counted(len) > self.size {
			return;
		}
		loop {
			let kept: usize = self.shares.iter().map(|(_, share)| share).sum();
			if kept + counted(len) <= self.size {
				break;
			}
			// Whoever has the most, this one in: of as much, its sender.
			let most = self.shares.iter().max_by_key(|(host, share)| {
				let its = *host == from;
				(share + if its { counted(len) } else { 0 }, its)
			});
			let &(host, _) = most.expect("one that's kept");
			let first = self.kept.iter().position(|kept| kept.from == host);
			self.let_go(first.expect("one of its"));
		}
		if self.end + len > self.bytes.len() {
			self.move_up();
		}
		let at = self.end;
		self.bytes[at..at + len].copy_from_slice(bytes);
		self.end += len;
		self.kept.push(Waiting {
			shelved: Shelved { id, at, len, state },
			from,
		});
		self.adds(from, counted(len));
	}

	/// Lets go of the one at `at` of those kept.
	fn let_go(&mut self, at: usize) {
		let gone = self.kept.remove(at);
		let share = self.shares.iter().position(|(host, _)| *host == gone.from);
		let share = share.expect("its host's share");
		self.shares[share].1 -= counted(gone.shelved.len);
		if self.shares[share].1 == 0 {
			self.shares.swap_remove(share);
		}
	}

	/// `size` more is `from`'s.
	fn adds(&mut self, from: Host, size: usize) {
		match self.shares.iter_mut().find(|(host, _)| *host == from) {
			Some((_, share)) => *share += size,
			None => self.shares.push((from, size)),
		}
	}

	/// Moves the bytes kept up to the start, in their order.
	fn move_up(&mut self) {
		self.end = 0;
		for Waiting { shelved, .. } in &mut self.kept {
			let bytes = shelved.at..shelved.at + shelved.len;
			self.bytes.copy_within(bytes, self.end);
			shelved.at = self.end;
			self.end += shelved.len;
		}
	}
}

/// The pool. `H` is the signatures' parameters, the node's
/// [`sphincs::Blake3`].
pub struct Pool<H = sphincs::Blake3> {
	rules: Rules,
	network: Network,
	texts: Texts,
	/// How many bytes there's room for, and how many are held.
	size: usize,
	held: usize,
	/// The chain's tip the state is of that it's held to, and which state that
	/// is: they're numbered as they come.
	tip: Hash,
	state: u64,
	/// The last state that all was done for ([`Pool::follows`]).
	done: u64,
	looked_up: u64,
	/// Whether it may still hold what the tip's block took ([`Pool::ready`]).
	behind: bool,
	entries: Vec<Entry>,
	free: Vec<u32>,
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
	/// What blocks took, and what came early.
	shelf: Shelf,
	early: Early,
	/// For a transaction being taken: those it would take the place of, and
	/// those that would go to make room.
	replaced: Vec<u32>,
	evicted: Vec<u32>,
	/// Room for a transaction held, to read it.
	text: Vec<u8>,
	signatures: PhantomData<H>,
}

/// The transactions held, and where the bytes of each are: all that other
/// threads read of the pool.
struct Room {
	/// How many bytes of transactions it's for, and how many it has.
	size: usize,
	held: usize,
	/// The cells, and the one that comes after each: of its transaction, or of
	/// the free ones, which `free` is the first of.
	cells: Vec<u8>,
	next: Vec<u32>,
	free: u32,
	places: Table<Hash, Place>,
	/// The tip of the chain it's held to: after what that made of it is done.
	follows: Hash,
}

/// A transaction's first cell, and what it's worth.
#[derive(Clone, Copy, Debug, Default)]
struct Place {
	first: u32,
	worth: Worth,
}

impl Room {
	/// Room for `size` bytes of transactions.
	fn new(size: usize) -> Self {
		let most = most(size);
		// Each may leave part of its last cell unused.
		let cells = size / CELL + most + 1;
		Self {
			size,
			held: 0,
			cells: touch::zeros(cells * CELL),
			next: (1..=cells as u32).collect(),
			free: 0,
			places: Table::new(most, ([0; 32], Place::default())),
			follows: [0; 32],
		}
	}

	/// Copies the transaction at `place` to the front of `out`: how long it is.
	fn read(&self, place: &Place, out: &mut [u8]) -> usize {
		let len = place.worth.len;
		let mut cell = place.first as usize;
		for part in out[..len].chunks_mut(CELL) {
			part.copy_from_slice(&self.cells[cell * CELL..][..part.len()]);
			cell = self.next[cell] as usize;
		}
		len
	}

	/// Puts the transaction `bytes` in the first cells that are free.
	fn put(&mut self, id: Hash, bytes: &[u8], worth: Worth) {
		let first = self.free;
		for part in bytes.chunks(CELL) {
			let cell = self.free as usize;
			self.cells[cell * CELL..][..part.len()].copy_from_slice(part);
			self.free = self.next[cell];
		}
		self.held += bytes.len();
		let put = self.places.insert(id, Place { first, worth });
		assert!(put, "room was made");
	}

	/// Lets go of the transaction `id`: its cells are the first to be used
	/// again.
	fn remove(&mut self, id: &Hash) {
		let Some(Place { first, worth }) = self.places.remove(id) else {
			return;
		};
		let mut last = first as usize;
		for _ in 1..worth.len.div_ceil(CELL) {
			last = self.next[last] as usize;
		}
		self.next[last] = self.free;
		self.free = first;
		self.held -= worth.len;
	}
}

/// The most transactions there are in a pool of `size` bytes.
fn most(size: usize) -> usize {
	(size / PAYMENT).max(1)
}

/// The transactions a pool holds, for any thread to read: as they're served to
/// peers, and chosen for a block, while the pool's own thread is at work.
///
/// Only the pool changes them, a transaction at a time, so nobody waits longer
/// than one takes to copy. Nor does it for whoever reads, but where all are
/// listed ([`Texts::best`], [`Texts::ids`]): a millisecond or so.
#[derive(Clone)]
pub struct Texts(Arc<RwLock<Room>>);

impl Texts {
	/// For a pool of `size` bytes of transactions. Allocates: made once.
	pub fn new(size: usize) -> Self {
		let room = RwLock::new(Room::new(size));
		// Some systems allocate a lock when it's first used: that's now.
		drop(room.write());
		Self(Arc::new(room))
	}

	/// Of the one transaction `bytes`, whose id is `id`.
	#[cfg(test)]
	pub(crate) fn of(id: Hash, bytes: &[u8]) -> Self {
		let texts = Self::new(bytes.len());
		let worth = Worth {
			len: bytes.len(),
			..Worth::default()
		};
		texts.change().put(id, bytes, worth);
		texts
	}

	fn room(&self) -> RwLockReadGuard<'_, Room> {
		self.0.read().unwrap()
	}

	fn change(&self) -> RwLockWriteGuard<'_, Room> {
		self.0.write().unwrap()
	}

	/// Whether the transaction `id` is held.
	pub fn has(&self, id: &Hash) -> bool {
		self.room().places.contains(id)
	}

	/// The bytes of the transaction `id`, into the front of `out` (room for
	/// `packet::TX_MOST`): how many, if it's held.
	pub fn read(&self, id: &Hash, out: &mut [u8]) -> Option<usize> {
		let room = self.room();
		let place = room.places.get(id)?;
		Some(room.read(&place, out))
	}

	/// The bytes of the transaction `id`, if it's held. Allocates.
	pub fn get(&self, id: &Hash) -> Option<Vec<u8>> {
		let room = self.room();
		let place = room.places.get(id)?;
		let mut bytes = vec![0; place.worth.len];
		room.read(&place, &mut bytes);
		Some(bytes)
	}

	/// How many transactions are held, and their bytes.
	pub fn held(&self) -> (usize, usize) {
		let room = self.room();
		(room.places.len(), room.held)
	}

	/// The most transactions there's room for.
	pub fn most(&self) -> usize {
		most(self.room().size)
	}

	/// The IDs of those held, in no order. Allocates.
	pub fn ids(&self) -> Vec<Hash> {
		let room = self.room();
		room.places.iter().map(|(id, _)| *id).collect()
	}

	/// The IDs of those held into `out` (room for [`Texts::most`]), the best
	/// paying a byte first.
	pub fn best(&self, out: &mut Vec<(Hash, Worth)>) {
		out.clear();
		let room = self.room();
		out.extend((room.places.iter()).map(|(id, place)| (*id, place.worth)));
		drop(room);
		// (Of the same worth, by id: so it's the same order each time.)
		out.sort_unstable_by(|(a, its), (b, others)| {
			let above = [others.below(its), its.below(others)];
			match above {
				[true, _] => std::cmp::Ordering::Less,
				[_, true] => std::cmp::Ordering::Greater,
				_ => a.cmp(b),
			}
		});
	}

	/// The tip of the chain that what's held was held to: the state's
	/// ([`crate::state::State::tip`]), once the pool has done all that its block
	/// asks.
	pub fn follows(&self) -> Hash {
		self.room().follows
	}
}

/// What's told of to peers: what's held, by its entries. (Not in the heap's
/// order: in that, one that goes moves others.)
impl<H> crate::relay::Held for Pool<H> {
	fn next(&self, from: usize) -> Option<(usize, Hash, u32)> {
		let mut entries = self.entries.iter().enumerate().skip(from);
		let (at, entry) = entries.find(|(_, entry)| entry.worth.len > 0)?;
		Some((at, entry.id, entry.worth.len as u32))
	}

	fn holds(&self, id: &Hash) -> bool {
		self.texts.has(id)
	}
}

/// The state at the tip, for the block after it.
pub struct AtTip<'a, P>(pub Reading<'a, P>);

impl<P: Pages> View for AtTip<'_, P> {
	fn unspent(&mut self, position: u64) -> Result<Option<Output>, Error> {
		self.0.get(position)
	}

	fn owner(&mut self, place: u128) -> Result<Option<Address>, Error> {
		let held = self.0.name(place)?;
		Ok(held
			.and_then(|held| name::Record::from_bytes(&held))
			.map(|r| r.owner))
	}

	fn slot(&mut self, slot: u32) -> Result<Option<Slot>, Error> {
		self.0.slot(slot)
	}

	fn height(&self) -> u32 {
		u32::try_from(self.0.blocks() + 1).unwrap_or(u32::MAX)
	}

	fn next_position(&self) -> u64 {
		self.0.next_position()
	}
}

/// The state a transaction's held to.
pub type Unspent<'a> = &'a mut dyn View;

/// How a transaction comes out against a state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Held {
	Holds,
	/// It doesn't, but may for a later block: what it spends is there as it says, or still
	/// to come.
	Waits(Refusal),
	/// It doesn't, and no block to come changes that. (An output that was there and is
	/// spent comes back only if a block is undone.)
	Not(Refusal),
}

/// How far a transaction has been held to a state, which may be done some at a time:
/// [`Holding::go_on`].
#[derive(Clone, Copy, Debug, Default)]
pub struct Holding {
	/// How many of its needs ([`needs`]) were looked at, and of its spends.
	needs: usize,
	spends: usize,
	/// What's against it that a later block may change.
	refused: Option<Refusal>,
}

impl Holding {
	/// How much of it was looked up.
	pub fn looked_up(&self) -> usize {
		self.needs + self.spends
	}

	/// Holds `transaction` to the state that `view` has, from where this is on, by
	/// `most` things of it looked up: how it comes out, if that's known by then. An
	/// `Err` only if the state can't be read.
	pub fn go_on(
		&mut self,
		transaction: &Transaction,
		view: Unspent<'_>,
		mut most: usize,
	) -> Result<Option<Held>, Error> {
		for need in needs(transaction).skip(self.needs) {
			if self.refused.is_some() {
				break;
			}
			if most == 0 {
				return Ok(None);
			}
			(most, self.needs) = (most - 1, self.needs + 1);
			self.refused = match need.holds(view)? {
				Ok(()) => None,
				Err(Code::NameTaken) => Some(Refusal::NameTaken),
				Err(Code::CommitmentMissing) => Some(Refusal::NoCommitment),
				Err(Code::NameNotRegistered) => Some(Refusal::NotRegistered),
				Err(Code::PolicyTooEarly(_)) => Some(Refusal::TooEarly),
				Err(Code::OutputTooYoung(_)) => Some(Refusal::TooYoung),
				Err(_) => Some(Refusal::NotOwner),
			};
		}
		for (position, output) in transaction.spends().skip(self.spends) {
			if most == 0 {
				return Ok(None);
			}
			(most, self.spends) = (most - 1, self.spends + 1);
			let against = match view.unspent(position)? {
				Some(there) if there == output => continue,
				Some(_) => Refusal::Mismatch,
				None => Refusal::Missing,
			};
			let refused = *self.refused.get_or_insert(against);
			if position < view.next_position() {
				return Ok(Some(Held::Not(refused)));
			}
		}
		Ok(Some(self.refused.map_or(Held::Holds, Held::Waits)))
	}
}

/// What's known of a transaction that's offered.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Known {
	/// Nothing.
	New,
	/// Nothing; and it isn't to be held to the state yet.
	Later,
	/// It was offered so before, and since then held to the state there is.
	Held(Held),
	/// It was taken before, or held to a state before, so it's signed.
	Again,
}

/// What came of one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Took {
	In(Hash),
	/// Refused for the state: a later one may take it, or none will.
	Waits(Refusal),
	Not(Refusal),
	/// Only how it comes out against the state isn't known ([`Known::Later`]).
	Later,
}

/// What came of one, to whoever offered it, if that's known.
fn result(took: Took) -> Option<Result<Hash, Refusal>> {
	match took {
		Took::In(id) => Some(Ok(id)),
		Took::Waits(refused) | Took::Not(refused) => Some(Err(refused)),
		Took::Later => None,
	}
}

impl<H: sphincs::Params<Signature = [u8; SIGNATURE_SIZE]>> Pool<H> {
	/// Room for `size` bytes of transactions, of `network`, held to `rules`.
	pub fn new(network: Network, rules: Rules, size: usize) -> Self {
		Self::of(network, rules, Texts::new(size))
	}

	/// The pool of those that other threads read as `texts`, which has none yet.
	pub fn of(network: Network, rules: Rules, texts: Texts) -> Self {
		assert!(
			rules.max_tx <= crate::packet::TX_MOST,
			"transactions sent whole"
		);
		let size = texts.room().size;
		let most = most(size);
		let inputs_most = (size / BYTES_AN_INPUT).max(1);
		let names_most = (size / BYTES_A_NAME).max(1);
		let spent_most = inputs_most.max(rules.max_tx / INPUT);
		Self {
			rules,
			network,
			texts,
			size,
			held: 0,
			tip: [0; 32],
			state: 0,
			done: 0,
			looked_up: 0,
			behind: false,
			entries: vec![Entry::FREE; most],
			free: (0..most as u32).rev().collect(),
			spent: Table::new(inputs_most, (0, 0)),
			inputs: 0,
			inputs_most,
			named: Table::new(names_most, (0, 0)),
			names: 0,
			names_most,
			heap: touch::room(most, 0),
			seen: Seen::new((size / BYTES_AN_ID_SEEN).max(1024)),
			shelf: Shelf::new(size / SHELF_PART),
			early: Early::new((size / EARLY_PART).max(rules.max_tx)),
			replaced: touch::room(
				(spent_most + rules.max_tx / name::UPDATE_BYTES).min(most),
				0,
			),
			evicted: touch::room(most, 0),
			text: touch::zeros(rules.max_tx),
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

	/// Whether blocks have nothing to take from it, or to give back.
	pub fn is_untouched(&self) -> bool {
		self.is_empty() && self.shelf.kept.is_empty()
	}

	/// How much it has looked up of the state, to hold transactions to it.
	pub fn looked_up(&self) -> u64 {
		self.looked_up
	}

	/// What it holds transactions to.
	pub fn rules(&self) -> Rules {
		self.rules
	}

	/// The most transactions it has room for.
	pub fn most(&self) -> usize {
		self.entries.len()
	}

	/// Whether it's held, or was seen lately, or waits for a block: not to be
	/// fetched.
	pub fn knows(&self, id: &Hash) -> bool {
		self.texts.has(id) || self.seen.has(id) || self.early.has(id)
	}

	/// Whose share of the room for what came early the transaction `id` is in.
	#[cfg(test)]
	pub(crate) fn waits_from(&self, id: &Hash) -> Option<Host> {
		let kept = self.early.kept.iter().find(|kept| kept.shelved.id == *id);
		kept.map(|kept| kept.from)
	}

	/// What other threads read the transactions held by.
	pub fn texts(&self) -> Texts {
		self.texts.clone()
	}

	/// The bytes of a transaction held.
	#[cfg(test)]
	pub(crate) fn get(&self, id: &Hash) -> Option<Vec<u8>> {
		self.texts.get(id)
	}

	/// What it's held to from here on is the state at `tip`, the chain's: which
	/// one that is. They're numbered as they come, so of two, the later has the
	/// higher number, though they be of the same tip.
	pub fn now_at(&mut self, tip: &Hash) -> u64 {
		if self.tip != *tip {
			self.tip = *tip;
			self.state += 1;
			self.behind = true;
		}
		self.state
	}

	/// Whether what's `refused` may be taken in a moment: what stands in its way
	/// may be what the tip's block took, and the pool holds still.
	pub fn may_pass(&self, refused: Refusal) -> bool {
		self.behind && matches!(refused, Refusal::ReplacementTooCheap | Refusal::Full)
	}

	/// All that `tip` made of it is done, whose state is `state`.
	pub fn follows(&mut self, tip: &Hash, state: u64) {
		self.done = state;
		self.texts.change().follows = *tip;
	}

	/// Whether all is done for the state there is.
	pub fn is_done(&self) -> bool {
		self.state == self.done
	}

	/// Whether there may be some held to states between the last that all was done
	/// for and the one there is: to tips that the way here may not go by.
	pub fn has_between(&self) -> bool {
		self.state > self.done + 1
	}

	/// Takes the transaction `bytes` are, if it's the one `asked` for, and of
	/// whom (when that's given), and holds to the rules, at `now`, against the
	/// state as `unspent` has it: its ID, or why not. One that was asked for,
	/// and that only the state is against, waits for the next block
	/// ([`Pool::ready`]), if what it spends is there or may come. An `Err`
	/// only if the state can't be read.
	pub fn offer(
		&mut self,
		bytes: &[u8],
		asked: Option<(&Hash, Host)>,
		now: u64,
		unspent: Unspent<'_>,
	) -> Result<Result<Hash, Refusal>, Error> {
		let took = self.take(bytes, asked, now, unspent, Known::New)?;
		Ok(result(took).expect("held to the state"))
	}

	/// The first part of [`Pool::offer`]: all but to hold it to the state, which takes long
	/// if it spends much. What came of it, if that's known already. Else it's for
	/// [`Holding::go_on`], and then [`Pool::offer_held`].
	pub fn begin(
		&mut self,
		bytes: &[u8],
		asked: (&Hash, Host),
		now: u64,
	) -> Result<Option<Result<Hash, Refusal>>, Error> {
		let mut nothing = |_| unreachable!("it isn't held to the state");
		let took = self.take(bytes, Some(asked), now, &mut nothing, Known::Later)?;
		Ok(result(took))
	}

	/// The last part: it came out as `held` against the state there is.
	pub fn offer_held(
		&mut self,
		bytes: &[u8],
		asked: (&Hash, Host),
		now: u64,
		held: Held,
	) -> Result<Result<Hash, Refusal>, Error> {
		let mut nothing = |_| unreachable!("it was held to the state");
		let took = self.take(bytes, Some(asked), now, &mut nothing, Known::Held(held))?;
		Ok(result(took).expect("held to the state"))
	}

	fn take(
		&mut self,
		bytes: &[u8],
		asked: Option<(&Hash, Host)>,
		now: u64,
		unspent: Unspent<'_>,
		known: Known,
	) -> Result<Took, Error> {
		let again = known == Known::Again;
		if asked.is_some_and(|(id, _)| self.knows(id)) {
			return Ok(Took::Not(Refusal::Known));
		}
		if bytes.len() > self.rules.max_tx {
			return Ok(Took::Not(Refusal::TooLong));
		}
		let Ok(transaction) = Transaction::read(bytes) else {
			return Ok(Took::Not(Refusal::Unreadable));
		};
		let id = transaction.commitment(&self.network);
		if asked.is_some_and(|(asked, _)| *asked != id) {
			return Ok(Took::Not(Refusal::NotAsked));
		}
		if self.texts.has(&id) || (!again && self.seen.has(&id)) {
			return Ok(Took::Not(Refusal::Known));
		}
		let checked = self.check(&transaction, bytes.len(), unspent, known)?;
		let refused = match checked {
			Ok(Some((fee, Held::Holds))) => {
				self.put(id, bytes, fee, &transaction, now);
				return Ok(Took::In(id));
			}
			Ok(None) => return Ok(Took::Later),
			// What's refused for the state isn't kept as seen, as the state may
			// change: what's missing may come in a block, and a reorg may move
			// what's there. A peer's waits here for that. (Its signatures hold, as
			// they're checked before: so whoever sends a false copy doesn't keep a
			// true one out.)
			Ok(Some((_, Held::Waits(refused)))) => {
				if let Some((_, from)) = asked {
					self.early.put(id, from, bytes, self.state);
				}
				return Ok(Took::Waits(refused));
			}
			Ok(Some((_, Held::Not(refused)))) => return Ok(Took::Not(refused)),
			Err(refused) => refused,
		};
		// What's to pass waits till what the block took is gone. (That it's
		// signed wasn't looked at yet.)
		if self.may_pass(refused) {
			if transaction.verify_with::<H>(&self.network).is_err() {
				return Ok(Took::Not(Refusal::Unsigned));
			}
			if let Some((_, from)) = asked {
				self.early.put(id, from, bytes, self.state - 1);
			}
			return Ok(Took::Not(refused));
		}
		// What another copy might pass is forgotten, as the ID doesn't
		// cover the signatures, nor a stamp: so one that pays too little for
		// its bytes may be somebody's payment with a stamp put on it, and
		// that payment is still to be had.
		if !refused.is_of_this_copy(transaction.stamp().is_some()) {
			self.seen.add(id);
		}
		Ok(Took::Not(refused))
	}

	/// The fee of `transaction`, of `len` bytes, and how it comes out against the
	/// state, if that's to be known yet; or why the rules refuse it, or the
	/// pool. If it holds, those it takes the place of, and those to go for
	/// room, are out of the heap, in `replaced` and `evicted`. Otherwise all is
	/// as it was.
	fn check(
		&mut self,
		transaction: &Transaction,
		len: usize,
		unspent: Unspent<'_>,
		known: Known,
	) -> Result<Result<Option<(u64, Held)>, Refusal>, Error> {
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
		let floor = rules.min_fee.saturating_mul(counted(len) as u64);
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
				theirs = theirs.saturating_add(self.entries[entry as usize].worth.fee);
			}
		}
		for place in transaction.ops().iter().filter_map(|op| changes(&op)) {
			if let Some(entry) = self.named.get(&place)
				&& !self.replaced.contains(&entry)
			{
				self.replaced.push(entry);
				theirs = theirs.saturating_add(self.entries[entry as usize].worth.fee);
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
		let new = Worth {
			fee,
			len,
			arrived: u64::MAX,
		};
		let (mut bytes, mut spends, mut named) = (self.held, self.inputs, self.names);
		for &at in &self.replaced {
			let entry = &self.entries[at as usize];
			(bytes, spends) = (bytes - entry.worth.len, spends - entry.inputs);
			named -= entry.names;
		}
		self.evicted.clear();
		while self.heap.len() == self.entries.len()
			|| bytes + len > self.size
			|| spends + inputs > self.inputs_most
			|| named + names > self.names_most
		{
			match self.heap.first() {
				Some(&least) if self.entries[least as usize].worth.below(&new) => {
					self.unheap(least);
					self.evicted.push(least);
					let entry = &self.entries[least as usize];
					(bytes, spends) = (bytes - entry.worth.len, spends - entry.inputs);
					named -= entry.names;
				}
				_ => {
					self.restore();
					return Ok(Err(Refusal::Full));
				}
			}
		}
		// The signatures, before the state: looking up what thousands of inputs
		// spend takes far longer than they do. So nobody has it done but with
		// outputs that are theirs. (Those on the shelf, and those that came early,
		// are `signed`: it was seen before they were put there.)
		let signed = matches!(known, Known::Again | Known::Held(_));
		if !signed && transaction.verify_with::<H>(&self.network).is_err() {
			self.restore();
			return Ok(Err(Refusal::Unsigned));
		}
		let held = match known {
			Known::Later => Ok(None),
			Known::Held(held) => Ok(Some(held)),
			_ => {
				let mut holding = Holding::default();
				let held = holding.go_on(transaction, unspent, usize::MAX);
				self.looked_up += holding.looked_up() as u64;
				held
			}
		};
		if !matches!(held, Ok(Some(Held::Holds))) {
			self.restore();
		}
		Ok(Ok(held?.map(|held| (fee, held))))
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
		let at = self.free.pop().expect("room was made");
		let worth = Worth {
			fee,
			len: bytes.len(),
			arrived: now,
		};
		self.texts.change().put(id, bytes, worth);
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
			worth,
			inputs,
			names,
			state: self.state,
			heap: NOWHERE,
		};
		self.enheap(at);
	}

	/// Reads the transaction of an entry in use into `text`: how long it is.
	fn load(&mut self, at: u32) -> usize {
		let id = self.entries[at as usize].id;
		self.texts.read(&id, &mut self.text).expect("held")
	}

	/// Lets go of an entry out of the heap: its ID and spends are
	/// forgotten, and its bytes free.
	fn drop_entry(&mut self, at: u32) {
		self.load(at);
		self.forget(at);
	}

	/// The same, with its transaction loaded.
	fn forget(&mut self, at: u32) {
		let entry = self.entries[at as usize];
		debug_assert!(entry.worth.len > 0 && entry.heap == NOWHERE);
		let bytes = &self.text[..entry.worth.len];
		let transaction = Transaction::read(bytes).expect("read when taken");
		for position in transaction.positions() {
			self.spent.remove(&position);
		}
		for place in transaction.ops().iter().filter_map(|op| changes(&op)) {
			self.named.remove(&place);
		}
		self.texts.change().remove(&entry.id);
		self.held -= entry.worth.len;
		self.inputs -= entry.inputs;
		self.names -= entry.names;
		self.entries[at as usize] = Entry::FREE;
		self.free.push(at);
	}

	/// Lets go of an entry held, its ID kept as seen, and the bytes on
	/// the shelf if `shelve` says which state they were held to.
	fn remove(&mut self, at: u32, shelve: Option<u64>) {
		self.unheap(at);
		let id = self.entries[at as usize].id;
		self.seen.add(id);
		let len = self.load(at);
		if let Some(state) = shelve {
			self.shelf.put(id, &self.text[..len], state);
		}
		self.forget(at);
	}

	/// Lets go of the one that the entry `at` is of, to the shelf, if it was held
	/// to the last state that all was done for, or before. Whether it was. (Of one
	/// held since, a block can't say: [`Pool::look_through`] does.)
	fn shelve(&mut self, at: Option<u32>, state: u64) -> bool {
		let at = at.filter(|at| self.entries[*at as usize].state <= self.done);
		if let Some(at) = at {
			self.remove(at, Some(state));
		}
		at.is_some()
	}

	/// A block was taken that spent the output at `position`, and the state after
	/// it is `state`: what spends it too goes, to the shelf. Whether one did.
	pub fn taken(&mut self, position: u64, state: u64) -> bool {
		self.shelve(self.spent.get(&position), state)
	}

	/// The same, of the name at `place`, which the block changed: what changes it
	/// too was made for the record before.
	pub fn named(&mut self, place: u128, state: u64) -> bool {
		self.shelve(self.named.get(&place), state)
	}

	/// Once the blocks on the way to the state there is are gone through, looks
	/// through a few of those held, from the entry `from` on, for what those don't
	/// say. If any were undone, back to where the next position is `next` (else
	/// it's past all there are), what spends their outputs goes, unless the same
	/// are there now. And what was held to a state between ([`Pool::has_between`])
	/// goes to the shelf, unless it holds. Where to go on from, unless that was
	/// all. Allocates nothing, but to build an error.
	pub fn look_through(
		&mut self,
		from: usize,
		next: u64,
		unspent: Unspent<'_>,
	) -> Result<Option<usize>, Error> {
		let to = self.entries.len().min(from + LOOKED_AT);
		let mut looked_up = 0;
		for at in from..to {
			let entry = self.entries[at];
			let between = entry.state > self.done;
			if entry.worth.len == 0 || entry.state == self.state || (!between && next == u64::MAX) {
				continue;
			}
			if looked_up >= LOOKED_UP {
				return Ok(Some(at));
			}
			let len = self.load(at as u32);
			let transaction = Transaction::read(&self.text[..len]).expect("read when taken");
			let next = if between { 0 } else { next };
			let mut holds = true;
			for (position, output) in transaction.spends().filter(|(at, _)| *at >= next) {
				looked_up += 1;
				holds = unspent.unspent(position)? == Some(output);
				if !holds {
					break;
				}
			}
			if holds && between {
				looked_up += entry.names;
				holds = names_hold(&transaction, unspent)?.is_ok();
			}
			if !holds {
				self.remove(at as u32, between.then_some(self.state));
			}
		}
		Ok((to < self.entries.len()).then_some(to))
	}

	/// After that, if blocks were undone: the next on the shelf that wasn't held to
	/// the state there is, which `unspent` has, is; and comes back if it holds.
	/// Whether there was one.
	pub fn back(&mut self, now: u64, unspent: Unspent<'_>) -> Result<bool, Error> {
		let mut kept = self.shelf.kept.iter();
		let Some(at) = kept.position(|kept| kept.len > 0 && kept.state < self.state) else {
			return Ok(false);
		};
		// (Nothing's put on the shelf while one of its own is taken again.)
		let mut shelf = std::mem::take(&mut self.shelf);
		let kept = &mut shelf.kept[at];
		let bytes = &shelf.bytes[kept.at..kept.at + kept.len];
		let taken = self.take(bytes, None, now, unspent, Known::Again);
		match taken {
			Ok(Took::In(_)) => kept.len = 0,
			_ => kept.state = self.state,
		}
		self.shelf = shelf;
		taken.map(|_| true)
	}

	/// And at last, when what blocks took is gone: the next of what came early that
	/// wasn't held to the state there is, which `unspent` has, is. `taken` is told
	/// if it's in the pool with that: which, and how long it is. If it's refused
	/// for anything but the state it goes, and so it does if it spends an output
	/// that a block has spent. Whether there was one. Allocates nothing, but to
	/// build an error.
	pub fn ready(
		&mut self,
		now: u64,
		unspent: Unspent<'_>,
		taken: impl FnOnce(&Hash, u32),
	) -> Result<bool, Error> {
		self.behind = false;
		let mut kept = self.early.kept.iter();
		let Some(at) = kept.position(|kept| kept.shelved.state < self.state) else {
			return Ok(false);
		};
		let mut early = std::mem::take(&mut self.early);
		let waits = self.comes(&early, at, now, unspent, taken);
		match waits {
			Ok(false) => early.let_go(at),
			_ => early.kept[at].shelved.state = self.state,
		}
		self.early = early;
		waits.map(|_| true)
	}

	/// Holds the one at `at` of `early` to the state again: whether it goes on
	/// waiting.
	fn comes(
		&mut self,
		early: &Early,
		at: usize,
		now: u64,
		unspent: Unspent<'_>,
		taken: impl FnOnce(&Hash, u32),
	) -> Result<bool, Error> {
		let Shelved { at, len, .. } = early.kept[at].shelved;
		let bytes = &early.bytes[at..at + len];
		let took = self.take(bytes, None, now, unspent, Known::Again)?;
		if let Took::In(id) = took {
			taken(&id, len as u32);
		}
		Ok(matches!(took, Took::Waits(_)))
	}

	/// Lets go of all that's held, and what blocks took: for a state taken in
	/// place of the one they were held to. What came early may be for that one,
	/// and stays.
	pub fn clear(&mut self) {
		let mut room = self.texts.change();
		for entry in self.entries.iter().filter(|entry| entry.worth.len > 0) {
			room.remove(&entry.id);
		}
		drop(room);
		self.spent.clear();
		self.named.clear();
		self.heap.clear();
		self.entries.fill(Entry::FREE);
		self.free.clear();
		self.free.extend((0..self.entries.len() as u32).rev());
		(self.held, self.inputs, self.names) = (0, 0, 0);
		self.shelf.kept.clear();
	}

	/// Lets go of what's been held [`EXPIRY`] or longer at `now`.
	pub fn expire(&mut self, now: u64) {
		for at in 0..self.entries.len() as u32 {
			let Worth { len, arrived, .. } = self.entries[at as usize].worth;
			if len > 0 && arrived.saturating_add(EXPIRY) <= now {
				self.remove(at, None);
			}
		}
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
		self.entries[a].worth.below(&self.entries[b].worth)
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
	use crate::policy::{Policy, Way};
	use crate::rand::Rng;
	use crate::slots;
	use crate::sphincs::SecretKey;
	use crate::sphincs::tests::Quick;
	use crate::test_support::{FuzzRng, allocations_during, fuzz};
	use crate::transaction::{Address, Draft, Input, MEMO, Using, output};
	use std::collections::BTreeMap;

	const COIN: u64 = 10_000_000;

	/// A pool, the state it's held to, and keys to pay with.
	struct World {
		pool: Pool<Quick>,
		state: BTreeMap<u64, Output>,
		/// The names' owners, by place; the slots; the next block's height.
		owners: BTreeMap<u128, Address>,
		slots: BTreeMap<u32, Slot>,
		height: u32,
		keys: Vec<SecretKey<Quick>>,
		next: u64,
		/// The next block's first position, if that's not all there are: those
		/// from it on are of blocks to come.
		coming: Option<u64>,
		/// How many times the tip has moved.
		moves: u64,
		/// How many peers have sent.
		sent: usize,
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

		fn slot(&mut self, slot: u32) -> Result<Option<Slot>, Error> {
			Ok(self.0.slots.get(&slot).copied())
		}

		fn height(&self) -> u32 {
			self.0.height
		}

		fn next_position(&self) -> u64 {
			self.0.coming.unwrap_or(self.0.next)
		}
	}

	/// The host `n`, of those that send.
	fn host(n: u8) -> Host {
		([10, 0, 0, n].into(), 0)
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
				coming: None,
				moves: 0,
				sent: 0,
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

		/// The same, as a peer sends it that it was asked of.
		fn sent(&mut self, bytes: &[u8]) -> Result<Hash, Refusal> {
			self.sent_by(1, bytes)
		}

		/// The same, by the host `n`. Every other one is held to the state by itself, as one
		/// is that spends much.
		fn sent_by(&mut self, n: u8, bytes: &[u8]) -> Result<Hash, Refusal> {
			let transaction = Transaction::read(bytes).unwrap();
			let (id, held) = (transaction.commitment(&DEV), self.held(&transaction));
			let asked = (&id, host(n));
			let mut pool = std::mem::replace(&mut self.pool, Pool::new(DEV, Rules::DEFAULT, 1));
			self.sent += 1;
			let offered = match self.sent % 2 {
				0 => pool.offer(bytes, Some(asked), 1000, &mut Ahead(self)),
				_ => match pool.begin(bytes, asked, 1000).unwrap() {
					Some(offered) => Ok(offered),
					None => pool.offer_held(bytes, asked, 1000, held),
				},
			};
			self.pool = pool;
			offered.unwrap()
		}

		/// How `transaction` comes out against the state: the same, however much of it is
		/// looked up at once.
		fn held(&self, transaction: &Transaction) -> Held {
			let mut all = Holding::default();
			let held = all.go_on(transaction, &mut Ahead(self), usize::MAX);
			let held = held.unwrap().expect("all of it");
			for most in 1..4 {
				let mut some = Holding::default();
				let came = loop {
					let before = some.looked_up();
					let came = some.go_on(transaction, &mut Ahead(self), most).unwrap();
					let looked_up = some.looked_up() - before;
					assert!(looked_up <= most && (came.is_some() || looked_up == most));
					if let Some(came) = came {
						break came;
					}
				};
				assert_eq!((came, some.looked_up()), (held, all.looked_up()));
			}
			held
		}

		/// The chain's tip moves: which state is the one there.
		fn moved(&mut self) -> u64 {
			self.moves += 1;
			let mut tip = [0; 32];
			tip[..8].copy_from_slice(&self.moves.to_le_bytes());
			self.pool.now_at(&tip)
		}

		/// A block was taken that spent what's at `positions`.
		fn taken(&mut self, positions: impl IntoIterator<Item = u64>) {
			let state = self.moved();
			for position in positions {
				self.pool.taken(position, state);
			}
			self.followed(state);
		}

		/// All's done for the tip, whose state is `state`.
		fn followed(&mut self, state: u64) {
			let tip = self.pool.tip;
			self.pool.follows(&tip, state);
		}

		/// A block was taken that did `ops`.
		fn changed(&mut self, ops: name::Ops) {
			let state = self.moved();
			for place in ops.iter().filter_map(|op| changes(&op)) {
				self.pool.named(place, state);
			}
			self.followed(state);
		}

		/// Once a block was taken: what's in the pool with it, that came early.
		fn ready(&mut self) -> Vec<(Hash, u32)> {
			let state = self.moved();
			let mut pool = std::mem::replace(&mut self.pool, Pool::new(DEV, Rules::DEFAULT, 1));
			let mut taken = Vec::new();
			let mut told = |id: &Hash, len| taken.push((*id, len));
			while pool.ready(2000, &mut Ahead(self), &mut told).unwrap() {}
			self.pool = pool;
			self.followed(state);
			taken
		}

		/// The IDs of those held, the best paying a byte first.
		fn best(&self) -> Vec<Hash> {
			let mut best = Vec::with_capacity(self.pool.most());
			assert_eq!(allocations_during(|| self.pool.texts().best(&mut best)), 0);
			best.into_iter().map(|(id, _)| id).collect()
		}

		/// Spends a new coin paid to `policy` by its first way, paying `fee`,
		/// the rest to key 1: with `secret`, and signed by all its keys.
		fn using(&mut self, policy: Policy, secret: Option<Hash>, fee: u64) -> Vec<u8> {
			let at = self.next;
			self.next += 1;
			let coin = output(&policy.address(), COIN, &[0; MEMO]);
			self.state.insert(at, coin);
			let inputs = [Input::of(at, &coin)];
			let using = Using {
				policy,
				way: 0,
				inputs: &inputs,
				updates: &[],
				signing: (1 << policy.0[0].need) - 1,
				secret,
				state: 0,
				covered: 0,
			};
			let rest = [output(&self.address(1), COIN - fee, &[0; MEMO])];
			let rest = &rest[..usize::from(fee < COIN)];
			let mut draft = Draft::with_policies(&[], &[using], rest).unwrap();
			for key in &self.keys {
				draft.sign(&DEV, key);
			}
			draft.as_bytes().to_vec()
		}

		/// Blocks were undone, back to where the next position is `next`.
		fn undone(&mut self, next: u64) {
			let state = self.moved();
			let mut pool = std::mem::replace(&mut self.pool, Pool::new(DEV, Rules::DEFAULT, 1));
			goes(&mut pool, next, &mut Ahead(self));
			while pool.back(2000, &mut Ahead(self)).unwrap() {}
			self.pool = pool;
			self.followed(state);
		}

		fn check(&self) {
			self.pool.holds_together();
		}
	}

	/// All of `pool` looked through.
	fn goes(pool: &mut Pool<Quick>, next: u64, unspent: Unspent<'_>) {
		let mut from = Some(0);
		while let Some(first) = from {
			from = pool.look_through(first, next, &mut *unspent).unwrap();
		}
	}

	impl<H: sphincs::Params<Signature = [u8; SIGNATURE_SIZE]>> Pool<H> {
		/// What's held holds together: each where its entry says, its
		/// spends indexed, and the counts right.
		pub(crate) fn holds_together(&self) {
			let pool = self;
			let room = pool.texts.room();
			room.check();
			let (mut held, mut inputs, mut n, mut names) = (0, 0, 0, 0);
			for entry in pool.entries.iter().filter(|entry| entry.worth.len > 0) {
				let place = room.places.get(&entry.id).unwrap();
				assert_eq!(place.worth, entry.worth);
				let mut bytes = vec![0; entry.worth.len];
				room.read(&place, &mut bytes);
				let transaction = Transaction::read(&bytes).unwrap();
				assert_eq!(transaction.commitment(&self.network), entry.id);
				let at = pool.heap[entry.heap as usize];
				assert_eq!(pool.entries[at as usize].id, entry.id);
				for position in transaction.positions() {
					assert_eq!(pool.spent.get(&position), Some(at));
				}
				let places = transaction.ops().iter().filter_map(|op| changes(&op));
				assert_eq!(places.clone().count(), entry.names);
				for place in places {
					assert_eq!(pool.named.get(&place), Some(at));
				}
				(held, inputs, n) = (held + entry.worth.len, inputs + entry.inputs, n + 1);
				names += entry.names;
			}
			assert_eq!((names, pool.named.len()), (pool.names, pool.names));
			assert!(names <= pool.names_most);
			assert_eq!((held, inputs, n), (pool.held, pool.inputs, pool.len()));
			assert_eq!((room.places.len(), pool.spent.len()), (n, inputs));
			assert_eq!(room.held, held);
			assert_eq!(pool.free.len() + n, pool.entries.len());
			assert!(held <= pool.size && inputs <= pool.inputs_most);
			for place in 1..pool.heap.len() {
				assert!(!pool.less(place, (place - 1) / 2), "a heap");
			}
			// What waits is whole.
			for Waiting { shelved, .. } in &pool.early.kept {
				let bytes = shelved.at..shelved.at + shelved.len;
				let transaction = Transaction::read(&pool.early.bytes[bytes]).unwrap();
				assert_eq!(transaction.commitment(&self.network), shelved.id);
			}
		}
	}

	impl Room {
		/// Each cell is of one transaction, or free.
		fn check(&self) {
			let mut of = vec![false; self.next.len()];
			let mut its = |cell: u32| {
				assert!(!std::mem::replace(&mut of[cell as usize], true), "twice");
				self.next[cell as usize]
			};
			let mut held = 0;
			for (_, place) in self.places.iter() {
				let mut cell = place.first;
				for _ in 0..place.worth.len.div_ceil(CELL) {
					cell = its(cell);
				}
				held += place.worth.len;
			}
			let mut free = self.free;
			while free as usize != self.next.len() {
				free = its(free);
			}
			assert_eq!(self.held, held);
			assert!(of.iter().all(|of| *of), "lost");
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
		let slot = Slot::begun(5, 10).committed(&record.commit(&salt));
		world.slots.insert(slots::of(10), slot);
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

	/// What a policy asks of the block is held to the next one: its height, and
	/// how old it is then what's spent. What's shown has to be the policy's,
	/// and signed. None of it but the signatures is the sender's fault.
	#[test]
	fn a_policy_is_held_to_the_next_block() {
		let mut world = world();
		let fee = COIN / 10;
		let keys = [world.address(0), world.address(2)];
		let after = [Way {
			after: 20,
			..Way::signed(2, &keys)
		}];
		let bytes = world.using(Policy(&after), None, fee);
		for (height, came) in [(19, Err(Refusal::TooEarly)), (20, Ok(()))] {
			world.height = height;
			assert_eq!(world.offer(&bytes).map(|_| ()), came, "{height}");
		}
		// Ten blocks old, in block 30: made before block 21, whose first
		// output the slot has.
		let older = [Way {
			older: 10,
			..Way::signed(1, &keys)
		}];
		world.height = 30;
		let bytes = world.using(Policy(&older), None, fee);
		let at = world.next - 1;
		assert_eq!(world.offer(&bytes), Err(Refusal::TooYoung), "no such slot");
		for (first, height, came) in [
			(at + 1, 20, Err(Refusal::TooYoung)),
			(at, 21, Err(Refusal::TooYoung)),
			(at + 1, 21, Ok(())),
		] {
			let slot = Slot::begun(first, height);
			world.slots.insert(slots::of(21), slot);
			assert_eq!(world.offer(&bytes).map(|_| ()), came, "{first} {height}");
		}
		// Another policy's way: nothing there is paid to it.
		let bytes = world.using(Policy(&after), None, fee);
		let spent = world.state.get_mut(&(world.next - 1)).unwrap();
		*spent = output(&Policy(&older).address(), COIN, &[0; MEMO]);
		assert_eq!(world.offer(&bytes), Err(Refusal::Mismatch));
		// A signature of its keys' that doesn't hold.
		let mut bytes = world.using(Policy(&after), None, fee);
		*bytes.last_mut().unwrap() ^= 1;
		assert_eq!(world.offer(&bytes), Err(Refusal::Unsigned));
		for refused in [Refusal::TooEarly, Refusal::TooYoung] {
			assert!(refused.is_for_the_state() && !refused.bans());
			assert!(!refused.is_of_this_copy(true));
		}
		assert_eq!(world.pool.len(), 2);
		world.check();
	}

	#[test]
	fn nothing_of_the_state_is_read_for_one_not_signed() {
		// What anyone may list, others' outputs by the thousand, isn't looked
		// up for them: neither of one offered here, nor of a peer's.
		struct Unread;
		impl View for Unread {
			fn unspent(&mut self, _: u64) -> Result<Option<Output>, Error> {
				panic!("read of the state");
			}
			fn next_position(&self) -> u64 {
				u64::MAX
			}
		}
		let mut world = World::new(Rules::DEFAULT, DEFAULT_SIZE);
		let coins = [world.coin(0, COIN), world.coin(0, COIN)];
		let signed = world.pay(&coins.map(|at| (0, at)), &[(1, COIN)]);
		let mut wrong = signed.clone();
		*wrong.last_mut().unwrap() ^= 1;
		let id = Transaction::read(&wrong).unwrap().commitment(&DEV);
		for asked in [None, Some((&id, host(1)))] {
			let offered = world.pool.offer(&wrong, asked, 1000, &mut Unread).unwrap();
			assert_eq!(offered, Err(Refusal::Unsigned));
		}
		// Signed, it is.
		assert!(world.offer(&signed).is_ok());
	}

	/// One that no key signs is a few bytes: it pays as a payment does, and
	/// takes a payment's place. So the pool can't be filled for less.
	#[test]
	fn one_that_no_key_signs_pays_as_a_payment() {
		let mut world = World::new(Rules::DEFAULT, 3 * 6_344);
		let open = [Way::OPEN];
		let floor = 25 * 6_344;
		let bytes = world.using(Policy(&open), None, floor - 1);
		assert_eq!(bytes.len(), SMALLEST + OUTPUT);
		assert_eq!(world.offer(&bytes), Err(Refusal::FeeTooLow));
		let mut offered = Vec::new();
		for fee in [floor, 3 * floor, COIN] {
			let bytes = world.using(Policy(&open), None, fee);
			offered.push(world.offer(&bytes).unwrap());
		}
		// The last has no output: it's the smallest there is.
		let smallest = world.pool.get(&offered[2]).unwrap();
		assert_eq!(smallest.len(), SMALLEST);
		// Few bytes are held, and yet it's full: of three.
		assert!(world.pool.held() < 1_000);
		assert_eq!(world.pays(floor), Err(Refusal::Full));
		let more = world.pays(2 * floor).unwrap();
		assert!(world.pool.get(&offered[0]).is_none());
		// A payment that pays less than one of them goes before it.
		assert_eq!(world.best(), [offered[2], offered[1], more]);
		world.check();
	}

	/// A peer's that the state isn't ready for waits for the block it follows,
	/// and is then taken, and told of. Nobody else's does, nor a false copy.
	#[test]
	fn what_comes_early_waits_for_its_block() {
		let mut world = world();
		let fee = COIN / 10;
		let keys = [world.address(0)];
		let after = [Way {
			after: 20,
			..Way::signed(1, &keys)
		}];
		world.height = 18;
		let locked = world.using(Policy(&after), None, fee);
		let made = world.paying(fee);
		let at = world.next - 1;
		let coin = world.state.remove(&at).unwrap();
		world.coming = Some(at);
		// Ours is refused, and that's that: whoever offered it is told.
		assert_eq!(world.offer(&locked), Err(Refusal::TooEarly));
		let id = Transaction::read(&locked).unwrap().commitment(&DEV);
		assert!(!world.pool.knows(&id));
		// A false copy is its sender's fault, and doesn't keep a true one out.
		let mut wrong = locked.clone();
		*wrong.last_mut().unwrap() ^= 1;
		assert_eq!(world.sent(&wrong), Err(Refusal::Unsigned));
		assert!(!world.pool.knows(&id));
		assert_eq!(world.sent(&locked), Err(Refusal::TooEarly));
		assert_eq!(world.sent(&made), Err(Refusal::Missing));
		assert!(world.pool.knows(&id) && world.pool.is_empty());
		assert_eq!(
			world.sent(&locked),
			Err(Refusal::Known),
			"not fetched twice"
		);
		// Each once a block has what it follows; and a state that's taken
		// instead of ours may be the one it follows.
		world.pool.clear();
		world.height = 19;
		assert_eq!(world.ready(), []);
		world.state.insert(at, coin);
		world.coming = None;
		let made = Transaction::read(&made).unwrap().commitment(&DEV);
		assert_eq!(world.ready(), [(made, 6_344)]);
		world.height = 20;
		assert_eq!(world.ready(), [(id, locked.len() as u32)]);
		assert_eq!(world.pool.get(&id).as_deref(), Some(&locked[..]));
		assert_eq!(world.ready(), []);
		assert_eq!(world.pool.len(), 2);
		// One that's refused then for what it is goes: here, as another that
		// spends the same is held, and it pays no more.
		let at = world.coin(0, COIN);
		let late = world.pay(&[(0, at)], &[(1, COIN - fee)]);
		let first = world.pay(&[(0, at)], &[(2, COIN - fee)]);
		let coin = world.state.remove(&at).unwrap();
		world.coming = Some(at);
		assert_eq!(world.sent(&late), Err(Refusal::Missing));
		world.state.insert(at, coin);
		world.coming = None;
		world.offer(&first).unwrap();
		assert_eq!(world.ready(), []);
		assert!(world.pool.early.kept.is_empty() && world.pool.early.shares.is_empty());
		let late = Transaction::read(&late).unwrap().commitment(&DEV);
		assert!(world.pool.knows(&late), "seen, as any that's refused");
		world.check();
	}

	/// What spends an output that's gone, or isn't as it says, isn't kept: only
	/// what no block has made yet may come. Nor is it once a block has spent
	/// what it was to spend.
	#[test]
	fn what_cant_come_doesnt_wait() {
		let mut world = world();
		let fee = COIN / 10;
		let keys = [world.address(0)];
		let after = [Way {
			after: 20,
			..Way::signed(1, &keys)
		}];
		world.height = 18;
		let locked = world.using(Policy(&after), None, fee);
		let at = world.next - 1;
		let gone = world.paying(fee);
		let spent = world.next - 1;
		world.state.remove(&spent);
		let id = |bytes: &[u8]| Transaction::read(bytes).unwrap().commitment(&DEV);
		assert_eq!(world.sent(&gone), Err(Refusal::Missing));
		assert!(!world.pool.knows(&id(&gone)));
		// A position that another output has.
		let other = output(&world.address(1), 7, &[0; MEMO]);
		world.state.insert(spent, other);
		assert_eq!(world.sent(&gone), Err(Refusal::Mismatch));
		assert!(!world.pool.knows(&id(&gone)));
		// Nor what waits for a height, if what it's to spend is gone.
		let coin = world.state.remove(&at).unwrap();
		assert_eq!(world.sent(&locked), Err(Refusal::TooEarly));
		assert!(!world.pool.knows(&id(&locked)));
		// It's there, and so it waits: till a block spends it.
		world.state.insert(at, coin);
		assert_eq!(world.sent(&locked), Err(Refusal::TooEarly));
		assert_eq!(world.ready(), []);
		assert!(world.pool.knows(&id(&locked)));
		world.state.remove(&at);
		assert_eq!(world.ready(), []);
		assert!(!world.pool.knows(&id(&locked)));
		assert!(world.pool.early.kept.is_empty() && world.pool.early.shares.is_empty());
		world.check();
	}

	/// What costs nothing to make up, of outputs no block has made, pushes out
	/// only what the same host sent: another's waits, and is taken when its
	/// block comes.
	#[test]
	fn whoever_fills_the_early_room_fills_it_with_theirs() {
		let mut world = world();
		// Of a policy that no key signs, all of it the fee.
		let nobody = [Way::signed(0, &[])];
		let policy = Policy(&nobody);
		let coin = output(&policy.address(), COIN, &[0; MEMO]);
		let mut made = 1_000_000;
		let mut junk = || {
			made += 1;
			let using = Using {
				policy,
				way: 0,
				inputs: &[Input::of(made, &coin)],
				updates: &[],
				signing: 0,
				secret: None,
				state: 0,
				covered: 0,
			};
			let draft = Draft::with_policies(&[], &[using], &[]).unwrap();
			draft.as_bytes().to_vec()
		};
		let honest = world.paying(COIN / 10);
		let at = world.next - 1;
		let coin = world.state.remove(&at).unwrap();
		world.coming = Some(at);
		let id = Transaction::read(&honest).unwrap().commitment(&DEV);
		// Before it and after it, from three hosts at once, many times what
		// there's room for.
		let most = world.pool.early.size / PAYMENT;
		for n in 0..2 * most {
			assert_eq!(world.sent_by(n as u8 % 3, &junk()), Err(Refusal::Missing));
		}
		assert_eq!(world.sent_by(9, &honest), Err(Refusal::Missing));
		for n in 0..10 * most {
			assert_eq!(world.sent_by(n as u8 % 3, &junk()), Err(Refusal::Missing));
		}
		assert!(world.pool.knows(&id));
		assert_eq!(world.pool.early.kept.len(), most);
		world.check();
		// Its block comes: it's taken, and told of.
		world.state.insert(at, coin);
		world.coming = None;
		assert_eq!(world.ready(), [(id, 6_344)]);
		// Those that were made up are of positions that are still to come.
		assert_eq!(world.pool.early.kept.len(), most - 1);
		world.check();
	}

	/// The early room, against a plain list of what was put in it: while
	/// there's no room, the host with the most, what's come counted, loses its
	/// first, and of as much, whoever sends. What's kept is whole, however it's
	/// been moved; and nothing's allocated.
	#[test]
	fn the_early_room_is_shared_out() {
		const SIZE: usize = 10 * PAYMENT;
		struct Held {
			id: Hash,
			from: Host,
			len: usize,
		}
		fn size<'a>(held: impl Iterator<Item = &'a Held>) -> usize {
			held.map(|held| counted(held.len)).sum()
		}
		let mut rng = FuzzRng::new(11);
		for hosts in [1, 2, 3, 12] {
			let mut early = Early::new(SIZE);
			let mut plain: Vec<Held> = Vec::new();
			for n in 0..2_000u32 {
				let mut id = [0; 32];
				id[..4].copy_from_slice(&n.to_le_bytes());
				let from = host(rng.below(hosts) as u8);
				let len = match rng.below(4) {
					0 => PAYMENT / 3,
					1 => PAYMENT + rng.below(3 * PAYMENT),
					2 if rng.one_in(20) => SIZE + 1,
					_ => PAYMENT,
				};
				let bytes = vec![n as u8; len];
				assert_eq!(allocations_during(|| early.put(id, from, &bytes, 0)), 0);
				let fits = len <= SIZE;
				while fits && size(plain.iter()) + counted(len) > SIZE {
					let share = |host: Host| {
						let more = if host == from { counted(len) } else { 0 };
						size(plain.iter().filter(|held| held.from == host)) + more
					};
					let most = plain.iter().map(|held| share(held.from)).max().unwrap();
					let its = plain.iter().any(|held| held.from == from) && share(from) == most;
					// Of others with as much, any may be the one.
					let goes = (0..plain.len()).find(|at| {
						let Held { id, from: of, .. } = plain[*at];
						let first = plain.iter().position(|held| held.from == of);
						let may = if its { of == from } else { share(of) == most };
						may && first == Some(*at) && !early.has(&id)
					});
					plain.remove(goes.expect("the first of whoever has the most"));
				}
				if fits {
					plain.push(Held { id, from, len });
				}
				// Now and then, some are taken.
				if rng.one_in(50) {
					for at in (0..plain.len()).rev().filter(|at| at % 3 == 0) {
						early.let_go(at);
						plain.remove(at);
					}
				}
				assert_eq!(early.kept.len(), plain.len());
				for (Waiting { shelved, from }, held) in early.kept.iter().zip(&plain) {
					let is = (shelved.id, *from, shelved.len);
					assert_eq!(is, (held.id, held.from, held.len));
					let bytes = &early.bytes[shelved.at..shelved.at + shelved.len];
					assert!(bytes.iter().all(|byte| *byte == held.id[0]));
				}
				for (from, share) in &early.shares {
					let its = plain.iter().filter(|held| held.from == *from);
					assert!(*share > 0 && *share == size(its));
				}
				let shares: usize = early.shares.iter().map(|(_, share)| share).sum();
				assert!(shares == size(plain.iter()) && shares <= SIZE);
			}
		}
	}

	/// Undoing a block takes its height back, and it comes again: so what waits
	/// for a height that's gone for now stays, and so does what the block took.
	#[test]
	fn whats_held_stays_as_its_height_goes_and_comes() {
		let mut world = world();
		let keys = [world.address(0)];
		let after = [Way {
			after: 20,
			..Way::signed(1, &keys)
		}];
		world.height = 20;
		let bytes = world.using(Policy(&after), None, COIN / 10);
		let id = world.offer(&bytes).unwrap();
		world.height = 19;
		world.undone(world.next);
		assert!(world.pool.get(&id).is_some());
		world.height = 20;
		// Taken by block 20: it's for block 20 again, once the chain, undone
		// further, is as high.
		world.taken([world.next - 1]);
		assert!(world.pool.get(&id).is_none());
		world.height = 19;
		world.undone(world.next);
		assert!(world.pool.get(&id).is_none());
		world.height = 20;
		world.undone(world.next);
		assert!(world.pool.get(&id).is_some());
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
		let spent: Vec<_> = Transaction::read(&world.pool.get(&second).unwrap())
			.unwrap()
			.positions()
			.collect();
		world.taken(spent);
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
		world.changed(others.ops());
		assert!(world.pool.get(&third).is_some());
		world.changed(theirs.ops());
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
		assert_eq!(bytes.len(), 6_344);
		let id = world.offer(&bytes).unwrap();
		assert_eq!(world.pool.get(&id).as_deref(), Some(&bytes[..]));
		assert_eq!((world.pool.len(), world.pool.held()), (1, 6_344));
		assert!(world.pool.knows(&id));
		assert_eq!(world.offer(&bytes), Err(Refusal::Known));
		let state = &world.state;
		let mut unspent = |at| Ok(state.get(&at).copied());
		let pool = &mut world.pool;
		assert_eq!(
			(pool.offer(&bytes, Some((&id, host(1))), 0, &mut unspent)).unwrap(),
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
		let floor = 25 * 6_344;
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
		// Of the default's length: twenty signatures of a way of 32 keys, with
		// one that pays the fee among them; and 11 of 15, which half of it
		// wouldn't hold.
		let length = |need: usize, listed: usize, payers: usize| {
			let keys: Vec<Address> = (0..listed).map(|at| [at as u8; 32]).collect();
			let coin = output(&keys[0], COIN, &[0; 16]);
			let using = Using {
				policy: Policy(&[Way::signed(need as u8, &keys)]),
				way: 0,
				inputs: &[Input::of(1, &coin)],
				updates: &[],
				signing: u32::MAX >> (32 - need),
				secret: None,
				state: 0,
				covered: 0,
			};
			let payers = vec![([99; 32], Input::of(2, &coin)); payers];
			let draft = Draft::with_policies(&payers, &[using], &[coin, coin]).unwrap();
			draft.as_bytes().len()
		};
		let most = Rules::DEFAULT.max_tx;
		assert!(length(20, 32, 0) <= most && length(19, 32, 1) <= most);
		assert!(length(21, 32, 0) > most);
		assert!((most / 2 + 1..most).contains(&length(11, 15, 0)));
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

	/// The signatures are checked before it's held to the state, and not once more after.
	#[test]
	fn what_was_held_to_the_state_is_not_checked_again() {
		let mut world = world();
		let mut bytes = world.paying(COIN / 2);
		let id = Transaction::read(&bytes).unwrap().commitment(&DEV);
		let asked = (&id, host(1));
		assert_eq!(world.pool.begin(&bytes, asked, 1000).unwrap(), None);
		// (So nobody would know, if this weren't the same one.)
		*bytes.last_mut().unwrap() ^= 1;
		let refused = world.pool.begin(&bytes, asked, 1000).unwrap();
		assert_eq!(refused, Some(Err(Refusal::Unsigned)));
		let offered = world.pool.offer_held(&bytes, asked, 1000, Held::Holds);
		assert_eq!(offered.unwrap(), Ok(id));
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
			pool.offer(&signed, Some((&[7; 32], host(1))), 0, &mut unspent)
				.unwrap(),
			Err(Refusal::NotAsked)
		);
		assert_eq!(
			(pool.offer(&signed, Some((&id, host(1))), 0, &mut unspent)).unwrap(),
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
		let floor = 25 * (6_344 + 48);
		let stamped = |world: &mut World, fee: u64| {
			let at = world.coin(0, COIN);
			let draft = world.draft(&[(0, at)], &[(1, COIN - fee)]);
			let mut draft = draft.stamped(&[9; 32]);
			draft.sign(&DEV, &world.keys[0]);
			draft.as_bytes().to_vec()
		};
		let bytes = stamped(&mut world, floor);
		let id = world.offer(&bytes).unwrap();
		assert_eq!(world.pool.get(&id).as_deref(), Some(&bytes[..]));
		let low = stamped(&mut world, floor - 1);
		assert_eq!(world.offer(&low), Err(Refusal::FeeTooLow));
		// Undone with its block, it's back with its stamp.
		let spent: Vec<u64> = Transaction::read(&bytes).unwrap().positions().collect();
		world.taken(spent);
		assert_eq!(world.pool.get(&id).as_deref(), None);
		let next = world.next;
		world.undone(next);
		assert_eq!(world.pool.get(&id).as_deref(), Some(&bytes[..]));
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
		let bytes = world.paying(25 * 6_344);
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
		// own 6,374 bytes.
		let floor = 25 * 6_374;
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
		let mut world = World::new(Rules::DEFAULT, 3 * 6_344);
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
		assert_eq!(world.best(), [ids[2], ids[0], more]);
		world.check();
	}

	#[test]
	fn cells_are_used_again_as_they_go() {
		// Room for 8, and many more through it: what's held stays as it was,
		// and no cell is lost.
		let mut world = World::new(Rules::DEFAULT, 8 * 6_344 + 100);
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
				world.taken([at]);
			}
			world.check();
			for (id, bytes) in &held {
				assert!(world.pool.get(id).is_none_or(|there| *there == bytes[..]));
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
		world.taken([spent[0], 100]);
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

	/// What peers are told of, by place: each keeps its own as a block takes
	/// others and as more come, so whoever has been told of some of the pool is
	/// told of the rest.
	#[test]
	fn each_keeps_its_place_while_others_go_and_come() {
		use crate::relay::Held;
		let mut world = world();
		let places = |world: &World| {
			let mut from = 0;
			let next = || {
				let (at, id, len) = world.pool.next(from)?;
				assert_eq!(len as usize, world.pool.get(&id).unwrap().len());
				from = at + 1;
				Some((at, id))
			};
			std::iter::from_fn(next).collect::<Vec<_>>()
		};
		assert_eq!(places(&world), []);
		// (The first pay the most: so in the heap they're moved by each that comes.)
		let each: Vec<(u64, Hash)> = (0..20)
			.map(|n| {
				let id = world.pays(COIN / 10 - n * COIN / 1_000).unwrap();
				(world.next - 1, id)
			})
			.collect();
		let before = places(&world);
		assert_eq!(before.len(), 20);
		let gone = [0, 3, 4, 11, 19].map(|n| each[n]);
		for (position, _) in gone {
			world.state.remove(&position);
		}
		world.taken(gone.map(|(position, _)| position));
		let mut stay = before.clone();
		stay.retain(|(_, id)| gone.iter().all(|(_, gone)| gone != id));
		assert_eq!(places(&world), stay);
		// New ones take the places left.
		let new = [(); 3].map(|()| world.pays(COIN / 10).unwrap());
		let mut after = places(&world);
		assert_eq!(after.len(), 18);
		after.retain(|(_, id)| !new.contains(id));
		assert_eq!(after, stay);
		world.check();
	}

	impl World {
		fn pool_bytes_of(&self, id: &Hash) -> Vec<u8> {
			self.pool.get(id).unwrap()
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
		world.taken([0]);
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
			shelf.put([n; 32], &vec![n; third], 0);
			assert_eq!(shelf.kept.back().unwrap().id, [n; 32]);
			let mut before = None;
			for &Shelved { at, len, .. } in &shelf.kept {
				assert!(
					before.is_none_or(|(b, blen): (usize, usize)| b + blen <= at || at + len <= b)
				);
				before = Some((at, len));
			}
			let &Shelved { at, len, .. } = shelf.kept.back().unwrap();
			assert!(shelf.bytes[at..at + len].iter().all(|b| *b == n));
			for &Shelved { at, len, .. } in &shelf.kept {
				assert_eq!(len, third);
				assert!(shelf.bytes[at] + 2 >= n, "only the last two are kept");
			}
		}
		assert_eq!(shelf.kept.len(), 2);
	}

	/// Nor for policies, or what comes early.
	#[test]
	fn nothing_allocates_for_policies() {
		let mut world = World::new(Rules::DEFAULT, 4 * 6_344);
		let keys = [world.address(0)];
		let older = [Way {
			older: 10,
			..Way::signed(1, &keys)
		}];
		let held: Vec<_> = (0..6)
			.map(|at| world.using(Policy(&older), None, COIN / 10 + at))
			.collect();
		let slot = Slot::begun(world.next, 21);
		world.slots.insert(slots::of(21), slot);
		let id = |bytes: &Vec<u8>| Transaction::read(bytes).unwrap().commitment(&DEV);
		let ids: Vec<Hash> = held.iter().map(id).collect();
		let mut pool = Pool::<Quick>::new(DEV, Rules::DEFAULT, 4 * 6_344);
		let mut told = 0;
		let allocated = allocations_during(|| {
			world.height = 29;
			for (bytes, id) in held.iter().zip(&ids) {
				let asked = Some((id, host(1)));
				let offered = pool.offer(bytes, asked, 0, &mut Ahead(&world));
				assert_eq!(offered.unwrap(), Err(Refusal::TooYoung));
			}
			world.height = 30;
			pool.now_at(&[1; 32]);
			let mut tell = |_: &Hash, _| told += 1;
			while (pool.ready(0, &mut Ahead(&world), &mut tell)).unwrap() {}
		});
		// (With a key and its signature, there's room for three.)
		assert_eq!((allocated, told, pool.len()), (0, 6, 3));
	}

	#[test]
	fn nothing_allocates() {
		let mut world = World::new(Rules::DEFAULT, 4 * 6_344);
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
			let state = pool.now_at(&[1; 32]);
			for position in 0..4 {
				pool.taken(position, state);
			}
			let state = pool.now_at(&[2; 32]);
			let looked = pool.look_through(0, 0, &mut unspent).unwrap();
			assert_eq!(looked, None);
			while pool.back(0, &mut unspent).unwrap() {}
			pool.follows(&[2; 32], state);
			pool.expire(EXPIRY);
		});
		assert_eq!(allocated, 0);
	}

	/// A thread that reads transactions as they come, make room for others and
	/// go: each is whole or not there.
	#[test]
	fn another_thread_reads_it_as_it_changes() {
		use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
		// Room for a few, so their cells are soon another's.
		let mut world = World::new(Rules::DEFAULT, 8 * 6_344);
		let texts = world.pool.texts();
		let (send, ids) = std::sync::mpsc::channel::<Hash>();
		let (over, found) = (AtomicBool::new(false), AtomicUsize::new(0));
		std::thread::scope(|scope| {
			let (over, found) = (&over, &found);
			let reader = scope.spawn(move || {
				let mut known = Vec::new();
				let mut out = vec![0; crate::packet::TX_MOST];
				while !over.load(Ordering::Relaxed) {
					known.extend(ids.try_iter());
					for id in known.iter().rev().take(8) {
						if let Some(len) = texts.read(id, &mut out) {
							let read = Transaction::read(&out[..len]).expect("whole");
							assert_eq!(read.commitment(&DEV), *id);
							found.fetch_add(1, Ordering::Relaxed);
						}
					}
				}
			});
			let mut n = 0;
			crate::test_support::wait_until("transactions to be read", || {
				// Of one input or three, so they're of more cells and of fewer.
				for inputs in [1, 3, 1, 1, 3] {
					n += 1;
					let spends: Vec<_> = (0..inputs).map(|_| (0, world.coin(0, COIN))).collect();
					let fee = COIN / 10 + n * COIN / 1000;
					let bytes = world.pay(&spends, &[(1, inputs * COIN - fee * inputs)]);
					if let Ok(id) = world.offer(&bytes) {
						send.send(id).unwrap();
					}
				}
				world.check();
				(n > 300 && found.load(Ordering::Relaxed) > 1000) || reader.is_finished()
			});
			over.store(true, Ordering::Relaxed);
			reader.join().unwrap();
		});
	}

	/// What the pool took once the tip had moved is held to the state there: it
	/// isn't touched by what the pool has still to do for that.
	#[test]
	fn what_comes_as_a_block_is_followed_isnt_touched_by_it() {
		let (mut world, _) = named();
		world.owners.insert(place("free"), world.address(0));
		let fee = COIN / 10;
		let to = world.address(0);
		let update = |name| Op::Update {
			record: record(name, to),
		};
		let before = world.naming(&[update("free")], &[], fee);
		let before = world.offer(&before).unwrap();
		let its = world.next - 1;
		assert!(world.pool.is_done());
		let state = world.moved();
		assert!(!world.pool.is_done() && !world.pool.has_between());
		let after = world.naming(&[update("taken")], &[1], fee);
		let after = world.offer(&after).unwrap();
		let at = world.next - 1;
		// (As if the block spent both, and changed both names.)
		assert!(!world.pool.taken(at, state) && !world.pool.named(place("taken"), state));
		let coins = [its, at].map(|at| (at, world.state.remove(&at).unwrap()));
		let mut pool = std::mem::replace(&mut world.pool, Pool::new(DEV, Rules::DEFAULT, 1));
		goes(&mut pool, at, &mut Ahead(&world));
		assert!(pool.get(&after).is_some() && pool.get(&before).is_some());
		assert!(pool.taken(its, state) && !pool.taken(its, state));
		assert!(pool.get(&before).is_none());
		pool.follows(&[1; 32], state);
		// The next block undoes that one: what it took is back, held to the state
		// there is, and it's not held to it again.
		world.state.insert(its, coins[0].1);
		pool.now_at(&[2; 32]);
		goes(&mut pool, its, &mut Ahead(&world));
		assert_eq!((pool.len(), pool.get(&after)), (0, None));
		assert!(pool.back(2000, &mut Ahead(&world)).unwrap());
		assert!(!pool.back(2000, &mut Ahead(&world)).unwrap());
		assert!(pool.get(&before).is_some());
		pool.holds_together();
		// The same tip again is the same state; another's a later one.
		let state = pool.now_at(&[7; 32]);
		assert_eq!(pool.now_at(&[7; 32]), state);
		assert_eq!(pool.now_at(&[8; 32]), state + 1);
		assert_eq!(pool.now_at(&[7; 32]), state + 2);
		// It says which it has done all for.
		assert_eq!(pool.texts().follows(), [1; 32]);
		pool.follows(&[7; 32], state + 2);
		assert_eq!(pool.texts().follows(), [7; 32]);
	}

	/// What was held to a tip that the pool never followed, as the chain went
	/// another way before it looked, is held to the state there is instead: what
	/// it spends may be spent there, or not made, and its names another's.
	#[test]
	fn what_was_held_to_a_tip_not_followed_is_held_again() {
		let (mut world, reveal) = named();
		let fee = COIN / 10;
		let to = world.address(2);
		let update = Op::Update {
			record: record("taken", to),
		};
		let first = world.moved();
		world.followed(first);
		// Held to the tip that goes: all but the last isn't as it was after.
		world.moved();
		assert!(!world.pool.has_between());
		let pays = [
			world.paying(fee),
			world.naming(&[update], &[1], fee),
			world.naming(&[reveal], &[], fee),
			world.paying(fee),
		];
		let ids = pays.map(|bytes| world.offer(&bytes).unwrap());
		let next = world.next;
		world.state.remove(&(next - 4));
		world.owners.insert(place("taken"), to);
		world.owners.insert(place("free"), to);
		let state = world.moved();
		assert!(world.pool.has_between());
		// (A block on the way that changed what they change says nothing of them.)
		assert!(!world.pool.taken(next - 1, state) && !world.pool.named(place("free"), state));
		let mut pool = std::mem::replace(&mut world.pool, Pool::new(DEV, Rules::DEFAULT, 1));
		goes(&mut pool, u64::MAX, &mut Ahead(&world));
		assert_eq!(
			ids.map(|id| pool.get(&id).is_some()),
			[false, false, false, true]
		);
		// They may come back, once blocks are undone.
		pool.follows(&[9; 32], state);
		pool.now_at(&[10; 32]);
		world.owners.insert(place("taken"), world.address(1));
		while pool.back(2000, &mut Ahead(&world)).unwrap() {}
		assert_eq!(
			ids.map(|id| pool.get(&id).is_some()),
			[false, true, false, true]
		);
		world.pool = pool;
		world.check();
	}

	/// What spends undone blocks' outputs is looked for a few entries at a time,
	/// and all are looked at. What's there again stays.
	#[test]
	fn a_large_pool_is_looked_through_in_parts() {
		let mut world = world();
		let open = [Way::OPEN];
		let each: Vec<_> = (0..2 * LOOKED_AT + 10)
			.map(|_| {
				let bytes = world.using(Policy(&open), None, COIN / 10);
				(world.next - 1, world.offer(&bytes).unwrap())
			})
			.collect();
		let from = each[each.len() / 3].0;
		world.moved();
		world.state.retain(|at, _| *at < from || at % 5 == 0);
		let mut pool = std::mem::replace(&mut world.pool, Pool::new(DEV, Rules::DEFAULT, 1));
		let (mut at, mut parts) = (Some(0), 0);
		while let Some(next) = at {
			let view = &mut Ahead(&world);
			at = pool.look_through(next, from, view).unwrap();
			parts += 1;
			let gone = each.iter().filter(|(_, id)| !pool.texts.has(id));
			assert!(gone.count() <= parts * LOOKED_UP);
		}
		// (Its entries by how many are looked at, and those that are there to be
		// looked up by how many of them are.)
		let least = pool.entries.len().div_ceil(LOOKED_AT);
		assert!((least + 3..least + 9).contains(&parts), "{parts}");
		for (position, id) in &each {
			let stays = *position < from || position % 5 == 0;
			assert_eq!(pool.texts.has(id), stays, "{position}");
		}
		// They're not for the shelf: it has those that blocks took.
		assert!(pool.shelf.kept.is_empty());
		world.pool = pool;
		world.check();
	}

	/// While the pool has still what a block took, what stands in the way of
	/// another may be that: so it isn't refused for good, but waits a moment.
	#[test]
	fn what_a_block_took_doesnt_stand_in_the_way() {
		let mut world = world();
		world.owners.insert(place("taken"), world.address(1));
		let to = world.address(1);
		let update = Op::Update {
			record: record("taken", to),
		};
		let fee = COIN / 10;
		let held = world.naming(&[update], &[1], fee);
		world.offer(&held).unwrap();
		let its = world.next - 1;
		let stays = world.pays(fee).unwrap();
		let against = world.pay(&[(0, world.next - 1)], &[(2, COIN - fee)]);
		let next = world.naming(&[update], &[1], fee);
		let cheap = world.paying(fee / 3);
		let mut false_copy = cheap.clone();
		*false_copy.last_mut().unwrap() ^= 1;
		let more = world.paying(fee / 3);
		let id = |bytes: &[u8]| Transaction::read(bytes).unwrap().commitment(&DEV);
		// A block takes the first: what that's in the way of waits, if it's
		// signed.
		let state = world.moved();
		world.state.remove(&its);
		let room = std::mem::replace(&mut world.pool.size, world.pool.held);
		assert!(world.pool.may_pass(Refusal::Full) && !world.pool.may_pass(Refusal::Dust));
		assert_eq!(world.sent(&next), Err(Refusal::ReplacementTooCheap));
		assert_eq!(world.sent(&against), Err(Refusal::ReplacementTooCheap));
		assert_eq!(world.sent(&false_copy), Err(Refusal::Unsigned));
		assert_eq!(world.sent(&cheap), Err(Refusal::Full));
		assert_eq!(world.pool.early.kept.len(), 3);
		// Ours is told no: whoever offered it may ask again.
		assert_eq!(world.offer(&more), Err(Refusal::Full));
		assert!(!world.pool.knows(&id(&more)));
		world.pool.size = room;
		let mut pool = std::mem::replace(&mut world.pool, Pool::new(DEV, Rules::DEFAULT, 1));
		assert!(pool.taken(its, state));
		let mut told = Vec::new();
		let mut tell = |id: &Hash, _| told.push(*id);
		while pool.ready(2000, &mut Ahead(&world), &mut tell).unwrap() {}
		assert_eq!(told, [id(&next), id(&cheap)]);
		assert!(pool.get(&stays).is_some() && pool.len() == 3);
		pool.follows(&[9; 32], state);
		// What's refused then is, for good: nothing's to go any more.
		assert!(!pool.may_pass(Refusal::Full));
		assert!(pool.early.kept.is_empty() && pool.knows(&id(&against)));
		world.pool = pool;
		assert_eq!(world.sent(&against), Err(Refusal::Known));
		let too_cheap = world.pay(&[(0, world.next - 1)], &[(2, COIN - fee / 3)]);
		world.offer(&more).unwrap();
		assert_eq!(world.sent(&too_cheap), Err(Refusal::ReplacementTooCheap));
		assert!(!world.pool.early.has(&id(&too_cheap)) && world.pool.knows(&id(&too_cheap)));
		world.check();
	}

	/// The cells, against a plain map of what was put in them: full again and
	/// again, by transactions of any length.
	#[test]
	fn cells_hold_whatever_comes_and_goes() {
		const SIZE: usize = 40 * PAYMENT;
		let mut rng = FuzzRng::new(5);
		let texts = Texts::new(SIZE);
		let mut plain: BTreeMap<Hash, (Vec<u8>, Worth)> = BTreeMap::new();
		let mut most = 0;
		for n in 0..3_000u32 {
			let len = match rng.below(4) {
				0 => 1 + rng.below(CELL),
				1 => CELL * (1 + rng.below(8)),
				2 => PAYMENT,
				_ => 1 + rng.below(SIZE / 4),
			};
			let held = |plain: &BTreeMap<Hash, (Vec<u8>, Worth)>| -> usize {
				plain.values().map(|(bytes, _)| bytes.len()).sum()
			};
			while plain.len() == texts.most() || held(&plain) + len > SIZE {
				let id = *plain.keys().nth(rng.below(plain.len())).unwrap();
				plain.remove(&id);
				texts.change().remove(&id);
			}
			most = most.max(plain.len() + 1);
			let mut id = [0; 32];
			rng.fill(&mut id);
			let mut bytes = vec![0; len];
			rng.fill(&mut bytes);
			let worth = Worth {
				fee: rng.below(50) as u64 * counted(len) as u64,
				len,
				arrived: u64::from(n / 3),
			};
			texts.change().put(id, &bytes, worth);
			plain.insert(id, (bytes, worth));
			assert_eq!(texts.held(), (plain.len(), held(&plain)));
			if n % 16 == 0 {
				texts.room().check();
				for (id, (bytes, _)) in &plain {
					assert_eq!(texts.get(id).as_ref(), Some(bytes));
				}
				let mut ids = texts.ids();
				ids.sort_unstable();
				assert!(ids.iter().eq(plain.keys()));
				let mut best = Vec::new();
				texts.best(&mut best);
				assert_eq!(best.len(), plain.len());
				assert!(best.iter().all(|(id, worth)| plain[id].1 == *worth));
				for pair in best.windows(2) {
					let [(a, its), (b, others)] = pair else {
						unreachable!()
					};
					assert!(!its.below(others));
					assert!(others.below(its) || a < b);
				}
			}
		}
		assert_eq!(most, texts.most());
		// One that isn't held.
		let mut out = [0; 8];
		assert_eq!((texts.read(&[1; 32], &mut out), out), (None, [0; 8]));
		texts.change().remove(&[1; 32]);
		texts.room().check();
	}

	/// Random payments, replacements, blocks taken and undone, and
	/// expiry, on a small pool: it always holds together.
	fn round(seed: u64) {
		let mut rng = FuzzRng::new(seed);
		let size = 6_344 * (1 + rng.below(10)) + rng.below(6_344);
		let mut world = World::new(Rules::DEFAULT, size);
		let coins: Vec<_> = (0..16).map(|i| world.coin(i % 2, COIN)).collect();
		let keys = [world.address(3)];
		for step in 0..40u64 {
			match rng.below(12) {
				0 => {
					let at = coins[rng.below(coins.len())];
					world.state.remove(&at);
					world.taken([at]);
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
				3 => {
					// The next block, or one undone.
					world.height = (world.height + 2).saturating_sub(rng.below(3) as u32 / 2 * 3);
					world.ready();
				}
				4..=6 => {
					let way = Way {
						after: rng.below(20) as u32,
						..[Way::OPEN, Way::signed(1, &keys)][rng.below(2)]
					};
					let fee = 160_000 + rng.below(COIN as usize / 2) as u64;
					let bytes = world.using(Policy(&[way]), None, fee);
					let _ = world.sent(&bytes);
				}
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
