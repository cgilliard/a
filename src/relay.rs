//! Passing transactions between nodes: telling peers what the pool takes
//! (`HAVE`), and asking for what they tell of (`GET_TX`, answered by
//! `TX_FRAGMENT`s, or `NO_BLOCK`). See `docs/protocol.md`, "Transactions
//! between nodes".
//!
//! Only the logic: no sockets, no clock and no pool of its own. It's told
//! what comes and when, sends through [`serve::Out`], and reads what the
//! pool holds through [`Held`]. Everything is made at the start: nothing
//! allocates after.
//!
//! - **Telling:** what the pool takes is told to every connected peer that
//!   doesn't know of it, every [`HAVE_EVERY`]; a peer that connects is told
//!   of all the pool holds, a few packets at a time. For each peer the last
//!   [`KNOWN`] ids it was told of, or told us of, are kept (as 8 bytes of a
//!   keyed hash), so nothing is told twice.
//! - **Asking:** an id told of waits to be asked of a peer that told it, and
//!   if that one sends nothing for [`ASK_TIME`] ([`SOON`], if there's another
//!   to ask), hasn't sent it whole in [`WHOLE_TIME`], or answers `NO_BLOCK`,
//!   of another. At most [`ROOMS`] are fetched at once, [`ROOMS_EACH`] of any
//!   one peer; at most [`WAITING`] wait, [`WAITING_EACH`] first told by any
//!   one peer. A transaction's parts all come from one peer: if it's asked of
//!   another, it's begun again.
//! - **Who's asked:** anyone can be the first to tell of a payment, and then
//!   not give it. So a peer is trusted once it gave one that the pool took
//!   ([`Relay::gave`]), and is asked for as many at once as it gave. Each time
//!   it fails to give one, or gives one that doesn't hold
//!   ([`Relay::failed`]), that's halved, down to none. The others are asked
//!   only for what no trusted peer told of, one at a time each; and those that
//!   failed, only for what nobody else told of for [`GRACE`]. They never have
//!   more than half of the rooms and of the places to wait, of which each has
//!   its own.
//! - **Whole:** it's the caller's to offer to the pool, which says whether
//!   its sender is to be banned; then it's no longer waited for, unless it
//!   was refused for what's wrong with that copy alone: then it's asked of
//!   the next that told of it.

use crate::blake3;
use crate::domain::Hash;
use crate::fetch::{MILLI, Micros, SECOND};
use crate::packet::{
	self, Asked, GetBlock, HAVE_MOST, Header, MAX_PACKET_SIZE, MAX_RUNS, PART_SIZE, Run, TX_MOST,
	TX_PARTS,
};
use crate::serve;
use crate::table::Table;
use crate::touch;
use std::collections::VecDeque;
use std::hash::{BuildHasher, RandomState};

/// Ids kept for each peer, of what it knows of.
pub const KNOWN: usize = 4096;
/// Slots of a peer's index of them, and an empty one.
const SLOTS: usize = 2 * KNOWN;
const EMPTY: u16 = u16::MAX;
const _: () = assert!(SLOTS.is_power_of_two() && KNOWN < EMPTY as usize);
/// Transactions fetched at once, each a room of [`TX_MOST`] bytes; and of
/// any one peer.
pub const ROOMS: usize = 32;
pub const ROOMS_EACH: u8 = 4;
/// The same for those that aren't trusted, all of them.
const ROOMS_DOUBTFUL: usize = ROOMS / 2;
/// Ids waiting to be asked for, or being fetched; and first told of by any
/// one peer.
pub const WAITING: usize = 4096;
pub const WAITING_EACH: u16 = 64;
/// The same for those that aren't trusted: of all, shared out by how many peers there may
/// be, so that none can take another's; and of any one at the most.
const WAITING_DOUBTFUL: usize = WAITING / 2;
const WAITING_DOUBTFUL_EACH: usize = 16;
/// How often what's new is told.
pub const HAVE_EVERY: Micros = 250 * MILLI;
/// How long an ask is waited for, with nothing coming, before the next
/// peer is asked.
pub const ASK_TIME: Micros = 2 * SECOND;
/// How long a transaction may take to come whole, from when it's asked for: the
/// longest does at 14 KB a second.
pub const WHOLE_TIME: Micros = 10 * SECOND;
/// How long a peer that's asked may send nothing, if another told of it too that hasn't
/// failed: some round trips.
pub const SOON: Micros = SECOND / 2;
/// How long an id that only peers told of that failed waits for another to. (Each tells
/// what's new to it every [`HAVE_EVERY`].)
pub const GRACE: Micros = SECOND;
/// `HAVE`s sent a peer that's being told of the whole pool, each time.
const CATCH_UP: usize = 8;
/// What's new, to be told: the most kept between tellings.
const FRESH: usize = 4096;
/// How fast a peer is asked to send a transaction (bytes a second), and
/// the most packets back to back: a payment's few parts at once.
const RATE: u32 = 1 << 20;
const BURST: u16 = 8;

/// What the pool holds, as telling needs it.
pub trait Held {
	/// The first it holds from the place `from` on, if any: its place, id and
	/// length. Each keeps its place for as long as it's held, whatever else
	/// comes and goes.
	fn next(&self, from: usize) -> Option<(usize, Hash, u32)>;
	/// Whether it holds `id`.
	fn holds(&self, id: &Hash) -> bool;
}

/// What came of a `TX_FRAGMENT`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Came {
	/// Nothing to do: not one asked for, or not whole yet.
	Nothing,
	/// The transaction of this room is whole ([`Relay::whole`]).
	Whole(usize),
	/// Its sender sent what no honest node does: to be banned.
	Ban,
}

/// A peer, as relaying has it.
#[derive(Clone, Copy)]
struct Peer {
	on: bool,
	/// Which connection of the slot: a new one each time.
	epoch: u16,
	challenge: [u8; 16],
	/// Of its known ids: where the next goes, and how many there are.
	next: u16,
	known: u16,
	/// Ids it was first to tell of, waiting; and asks of it out.
	waiting: u16,
	fetching: u8,
	/// How many it gave that the pool took, up to [`ROOMS_EACH`], the most it's asked
	/// for at once: half of it goes each time it fails to.
	given: u8,
	/// Whether it failed to since it last gave one.
	failed: bool,
	/// Being told of the whole pool: from this place of it on.
	catching_up: Option<usize>,
}

impl Peer {
	const OFF: Self = Self {
		on: false,
		epoch: 0,
		challenge: [0; 16],
		next: 0,
		known: 0,
		waiting: 0,
		fetching: 0,
		given: 0,
		failed: false,
		catching_up: None,
	};

	fn is_trusted(&self) -> bool {
		self.given > 0
	}

	/// Whether it may be asked for one more.
	fn is_free(&self) -> bool {
		self.fetching < self.given.max(1)
	}
}

/// A peer of a connection: its slot and epoch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Who {
	peer: u16,
	epoch: u16,
}

/// An id told of, waiting to be fetched or being fetched. (Who told of it is in
/// [`Relay::tellers`].)
#[derive(Clone, Copy)]
struct Wait {
	id: Hash,
	/// Who told of it first, and when.
	first: Who,
	since: Micros,
	/// The room it's being fetched in.
	room: Option<u8>,
}

/// Who's next to be asked for something.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Next {
	/// This peer, which is trusted, or isn't.
	Ask(usize),
	Doubtful(usize),
	/// Nobody yet: those that told of it are busy.
	Busy,
	/// Nobody that told of it is left.
	Nobody,
}

impl Wait {
	const NONE: Self = Self {
		id: [0; 32],
		first: Who { peer: 0, epoch: 0 },
		since: 0,
		room: None,
	};
}

/// A transaction being fetched: of which wait, from whom, by what ask.
#[derive(Clone, Copy)]
struct Room {
	wait: u16,
	from: Who,
	ask: [u8; 16],
	/// Its parts, once one's come; which have; and its length, once the
	/// last has.
	count: u16,
	got: u128,
	len: usize,
	/// When it was asked, and when something last came for it.
	asked: Micros,
	heard: Micros,
}

impl Room {
	/// Whether all its parts have come: then it's the caller's, for as long as it
	/// takes.
	fn is_whole(&self) -> bool {
		self.count > 0 && self.got.count_ones() == u32::from(self.count)
	}

	/// When it's given up, if nothing more comes: `another` is whether there's one to ask
	/// instead.
	fn over(&self, another: bool) -> Micros {
		match self.count {
			0 if another => self.asked + SOON,
			_ => (self.heard + ASK_TIME).min(self.asked + WHOLE_TIME),
		}
	}
}

const _: () = assert!(TX_PARTS as usize <= u128::BITS as usize);

pub struct Relay {
	peers: Vec<Peer>,
	/// Each peer's known ids: [`KNOWN`] of them a peer, in the order they
	/// came; and an index of them, [`SLOTS`] a peer, each the place of one
	/// in the first, or [`EMPTY`].
	known: Vec<u64>,
	slots: Vec<u16>,
	keys: RandomState,
	waits: Vec<Wait>,
	free_waits: Vec<u16>,
	index: Table<Hash, u16>,
	/// Who told of each wait, and wasn't asked for it since: a bit for each peer
	/// slot, [`Relay::words`] a wait.
	tellers: Vec<u64>,
	words: usize,
	/// How many ids first told of by one peer may wait that isn't trusted.
	doubtful_each: u16,
	/// Waits not being fetched, in the order told of: those that a trusted peer told
	/// of; and the others.
	queue: VecDeque<u16>,
	doubtful: VecDeque<u16>,
	rooms: Vec<Option<Room>>,
	bytes: Vec<u8>,
	/// Asks sent: so each has its own id. And what the ids are made with:
	/// nobody who can't see an ask can say what answers it.
	asks: u64,
	key: [u8; 32],
	fresh: VecDeque<(Hash, u32)>,
	/// When what's new is next told.
	have_at: Micros,
	/// Room for a `HAVE`'s entries.
	entries: Vec<(Hash, u32)>,
}

impl Relay {
	/// Room for `peers` peer slots, and asks' ids made with the secret `key`.
	/// Allocates: made once.
	pub fn new(peers: usize, key: &[u8; 32]) -> Self {
		let mut known = Vec::with_capacity(peers * KNOWN);
		touch::vec(&mut known, 0);
		known.resize(peers * KNOWN, 0);
		let mut slots = Vec::with_capacity(peers * SLOTS);
		touch::vec(&mut slots, EMPTY);
		slots.resize(peers * SLOTS, EMPTY);
		let mut bytes = Vec::with_capacity(ROOMS * TX_MOST);
		touch::vec(&mut bytes, 0);
		bytes.resize(ROOMS * TX_MOST, 0);
		let words = peers.div_ceil(u64::BITS as usize);
		Self {
			peers: vec![Peer::OFF; peers],
			known,
			slots,
			keys: RandomState::new(),
			waits: vec![Wait::NONE; WAITING],
			free_waits: (0..WAITING as u16).rev().collect(),
			index: Table::new(WAITING, ([0; 32], 0)),
			tellers: touch::full(WAITING * words, 0),
			words,
			doubtful_each: (WAITING_DOUBTFUL / peers.max(1)).clamp(1, WAITING_DOUBTFUL_EACH) as u16,
			queue: touch::deque(WAITING, 0),
			doubtful: touch::deque(WAITING, 0),
			rooms: vec![None; ROOMS],
			bytes,
			asks: 0,
			// (Not the one others make their ids with, if they have it too.)
			key: blake3::derive_key("tabminer 2026-12-29 ids of asks for transactions", key),
			fresh: touch::deque(FRESH, ([0; 32], 0)),
			have_at: 0,
			entries: Vec::with_capacity(HAVE_MOST),
		}
	}

	/// How many ids wait, or are being fetched.
	pub fn waiting(&self) -> usize {
		self.index.len()
	}

	/// The peer `peer`, whose challenge is `challenge`, is connected: it's
	/// to be told of the whole pool.
	pub fn connect(&mut self, peer: usize, challenge: [u8; 16]) {
		self.disconnect(peer);
		let p = &mut self.peers[peer];
		*p = Peer {
			on: true,
			epoch: p.epoch.wrapping_add(1),
			challenge,
			catching_up: Some(0),
			..Peer::OFF
		};
		self.slots[peer * SLOTS..(peer + 1) * SLOTS].fill(EMPTY);
	}

	/// The peer `peer` is gone: what it was sending is asked of the next.
	pub fn disconnect(&mut self, peer: usize) {
		if !self.peers[peer].on {
			return;
		}
		for wait in 0..WAITING {
			self.tells(wait as u16, peer, false);
		}
		for room in 0..ROOMS {
			if self.rooms[room].is_some_and(|r| usize::from(r.from.peer) == peer) {
				self.give_up(room);
			}
		}
		self.peers[peer].on = false;
		let gone = Who {
			peer: peer as u16,
			epoch: self.peers[peer].epoch,
		};
		for _ in 0..self.queue.len() {
			let wait = self.queue.pop_front().expect("one of so many");
			if self.goes_on(wait, gone) {
				self.queue.push_back(wait);
			}
		}
		for _ in 0..self.doubtful.len() {
			let wait = self.doubtful.pop_front().expect("one of so many");
			if self.goes_on(wait, gone) {
				self.doubtful.push_back(wait);
			}
		}
	}

	/// Whether `wait` still waits, now that `gone` is: if that one told of it first, it's
	/// another's from now on that told of it, and has a place for it. Otherwise it ends. (Or
	/// two could fill all places, one that stays and one that comes again and again.)
	fn goes_on(&mut self, wait: u16, gone: Who) -> bool {
		let has_place = |peer: &usize| self.peers[*peer].waiting < self.may_wait(*peer);
		let heir = match self.waits[usize::from(wait)].first == gone {
			true => self.tellers(wait).find(has_place),
			false => return true,
		};
		let Some(heir) = heir else {
			self.end(wait);
			return false;
		};
		let peer = &mut self.peers[heir];
		peer.waiting += 1;
		self.waits[usize::from(wait)].first = Who {
			peer: heir as u16,
			epoch: peer.epoch,
		};
		true
	}

	/// Whether `peer` gave what the pool took, and hasn't failed since.
	pub fn trusts(&self, peer: usize) -> bool {
		self.peers[peer].is_trusted()
	}

	/// The pool took one that `peer` gave. If it wasn't trusted before, what it told of
	/// waits no longer than what others did that are.
	pub fn gave(&mut self, peer: usize) {
		let p = &mut self.peers[peer];
		(p.given, p.failed) = ((p.given + 1).min(ROOMS_EACH), false);
		if p.given > 1 {
			return;
		}
		for _ in 0..self.doubtful.len() {
			let wait = self.doubtful.pop_front().expect("one of so many");
			match self.told_by(wait, peer) {
				true => self.queue.push_back(wait),
				false => self.doubtful.push_back(wait),
			}
		}
	}

	/// `peer` didn't give what it told of, or gave one that doesn't hold.
	pub fn failed(&mut self, peer: usize) {
		let peer = &mut self.peers[peer];
		(peer.given, peer.failed) = (peer.given / 2, true);
	}

	/// Whether `peer` told of `wait`, and wasn't asked for it since.
	fn told_by(&self, wait: u16, peer: usize) -> bool {
		let word = self.tellers[usize::from(wait) * self.words + peer / 64];
		word & 1 << (peer % 64) != 0
	}

	/// Notes that `peer` told of `wait`, or that it's not to be asked for it.
	fn tells(&mut self, wait: u16, peer: usize, tells: bool) {
		let word = &mut self.tellers[usize::from(wait) * self.words + peer / 64];
		let bit = 1 << (peer % 64);
		*word = if tells { *word | bit } else { *word & !bit };
	}

	/// The peers that told of `wait`, and weren't asked for it since.
	fn tellers(&self, wait: u16) -> impl Iterator<Item = usize> + '_ {
		let from = usize::from(wait) * self.words;
		let words = self.tellers[from..from + self.words].iter().enumerate();
		words.flat_map(|(n, &word)| {
			let next = |left: &u64| Some(left & (left - 1)).filter(|left| *left > 0);
			let bits = std::iter::successors(Some(word).filter(|word| *word > 0), next);
			bits.map(move |left| n * 64 + left.trailing_zeros() as usize)
		})
	}

	/// The pool took `id`, of `len` bytes: it's told, and not waited for.
	pub fn taken(&mut self, id: &Hash, len: u32) {
		if self.fresh.len() == FRESH {
			self.fresh.pop_front();
		}
		self.fresh.push_back((*id, len));
		if let Some(wait) = self.index.get(id)
			&& self.waits[usize::from(wait)].room.is_none()
		{
			self.queue.retain(|w| *w != wait);
			self.doubtful.retain(|w| *w != wait);
			self.end(wait);
		}
	}

	/// The `HAVE` from `peer`, of `entries`, at `now`: each it knows of, and each
	/// that isn't `known` already, of a length up to `max_tx`, waits to be
	/// asked for.
	pub fn have(
		&mut self,
		peer: usize,
		entries: impl Iterator<Item = (Hash, u32)>,
		known: impl Fn(&Hash) -> bool,
		max_tx: usize,
		now: Micros,
	) {
		let first = Who {
			peer: peer as u16,
			epoch: self.peers[peer].epoch,
		};
		let trusted = self.peers[peer].is_trusted();
		let most = self.may_wait(peer);
		for (id, len) in entries {
			self.know(peer, &id);
			let len = len as usize;
			if known(&id) || !(crate::pool::SMALLEST..=max_tx.min(TX_MOST)).contains(&len) {
				continue;
			}
			if let Some(wait) = self.index.get(&id) {
				self.tells(wait, peer, true);
				if trusted && let Some(at) = self.doubtful.iter().position(|w| *w == wait) {
					self.doubtful.remove(at);
					self.queue.push_back(wait);
				}
				continue;
			}
			if self.peers[peer].waiting >= most {
				continue;
			}
			let Some(wait) = self.free_waits.pop() else {
				continue;
			};
			self.waits[usize::from(wait)] = Wait {
				id,
				first,
				since: now,
				room: None,
			};
			self.tells(wait, peer, true);
			self.index.insert(id, wait);
			match trusted {
				true => self.queue.push_back(wait),
				false => self.doubtful.push_back(wait),
			}
			self.peers[peer].waiting += 1;
		}
	}

	/// How many ids first told of by `peer` may wait, now.
	fn may_wait(&self, peer: usize) -> u16 {
		match self.peers[peer].is_trusted() {
			true => WAITING_EACH,
			false => self.doubtful_each,
		}
	}

	/// The `TX_FRAGMENT` `bytes`, of the header `header`, from `peer`, at
	/// `now`.
	pub fn fragment(&mut self, peer: usize, header: &Header, bytes: &[u8], now: Micros) -> Came {
		let Some(at) = self.room_of(peer, &header.id) else {
			return Came::Nothing;
		};
		let Some(part) = packet::fragment_bytes(header, bytes) else {
			return Came::Ban;
		};
		let room = self.rooms[at].as_mut().expect("a room asked");
		if room.is_whole() {
			return Came::Nothing;
		}
		if room.count == 0 {
			room.count = header.count;
		}
		if room.count != header.count {
			return Came::Ban;
		}
		let seq = usize::from(header.seq);
		let from = at * TX_MOST + seq * PART_SIZE;
		self.bytes[from..from + part.len()].copy_from_slice(part);
		room.got |= 1 << seq;
		room.heard = now;
		if header.seq + 1 == header.count {
			room.len = seq * PART_SIZE + part.len();
		}
		match room.is_whole() {
			true => Came::Whole(at),
			false => Came::Nothing,
		}
	}

	/// The transaction whole in `room`: the id it was asked by, and its
	/// bytes.
	pub fn whole(&self, room: usize) -> (&Hash, &[u8]) {
		let r = self.rooms[room].as_ref().expect("a room whole");
		let bytes = &self.bytes[room * TX_MOST..room * TX_MOST + r.len];
		(&self.waits[usize::from(r.wait)].id, bytes)
	}

	/// The transaction whole in `room` was offered: it's no longer waited
	/// for, whatever came of it.
	pub fn offered(&mut self, room: usize) {
		let r = self.rooms[room].take().expect("a room whole");
		self.peers[usize::from(r.from.peer)].fetching -= 1;
		self.end(r.wait);
	}

	/// The transaction whole in `room` was refused for what another peer's
	/// copy may not have: the next that told of it is asked.
	pub fn ask_another(&mut self, room: usize) {
		self.give_up(room);
	}

	/// A `NO_BLOCK` from `peer`, answering `id`: whether it was of an ask
	/// of ours, which then goes to the next that told of it.
	pub fn no_block(&mut self, peer: usize, id: &[u8; 16]) -> bool {
		let Some(room) = self.room_of(peer, id) else {
			return false;
		};
		self.give_up(room);
		true
	}

	/// What's due at `now`: asks not answered in time go to the next peer,
	/// what waits is asked for as there's room, and what's new is told, of
	/// what `held` holds. When it's to be called again, at the latest.
	pub fn poll(&mut self, now: Micros, held: &impl Held, out: &mut impl serve::Out) -> Micros {
		for room in 0..ROOMS {
			if let Some(r) = self.rooms[room]
				&& !r.is_whole()
				&& now >= self.over(&r)
			{
				self.failed(usize::from(r.from.peer));
				self.give_up(room);
			}
		}
		let mut wake = self.ask(now, out);
		for room in self.rooms.iter().flatten() {
			if !room.is_whole() {
				wake = wake.min(self.over(room));
			}
		}
		let telling = !self.fresh.is_empty() || self.peers.iter().any(|p| p.catching_up.is_some());
		if telling && now >= self.have_at {
			self.tell(held, out);
			self.have_at = now + HAVE_EVERY;
		}
		let telling = !self.fresh.is_empty() || self.peers.iter().any(|p| p.catching_up.is_some());
		if telling {
			wake = wake.min(self.have_at);
		}
		wake
	}

	/// When `room` is given up, if nothing more comes.
	fn over(&self, room: &Room) -> Micros {
		let mut others = self.tellers(room.wait);
		room.over(others.any(|peer| !self.peers[peer].failed))
	}

	/// Asks for what waits, as there are rooms, each of a peer that told of it and
	/// isn't busy. One that no peer is left to be asked for goes. When there's more
	/// to ask for, if that's only a matter of time.
	fn ask(&mut self, now: Micros, out: &mut impl serve::Out) -> Micros {
		let mut looked = 0;
		while looked < self.queue.len() {
			let Some(room) = self.rooms.iter().position(Option::is_none) else {
				return Micros::MAX;
			};
			let wait = self.queue[looked];
			let next = self.next_teller(wait);
			if next == Next::Busy {
				looked += 1;
				continue;
			}
			self.queue.remove(looked);
			match next {
				Next::Ask(peer) => self.send_ask(room, wait, peer, now, out),
				// (Those it was trusted for failed since.)
				Next::Doubtful(_) => self.doubtful.push_front(wait),
				_ => self.end(wait),
			}
		}
		let doubtful = |peer: u16| !self.peers[usize::from(peer)].is_trusted();
		let taken = self.rooms.iter().flatten();
		let mut taken = taken.filter(|r| doubtful(r.from.peer)).count();
		let mut wake = Micros::MAX;
		// (Those that failed have what the others leave: or whoever never gives what it
		// tells of would keep them waiting.)
		for failed in [false, true] {
			let grace = if failed { GRACE } else { 0 };
			looked = 0;
			while looked < self.doubtful.len() && taken < ROOMS_DOUBTFUL {
				let Some(room) = self.rooms.iter().position(Option::is_none) else {
					return wake;
				};
				let wait = self.doubtful[looked];
				let from = self.waits[usize::from(wait)].since + grace;
				if now < from {
					wake = from;
					break;
				}
				let next = self.next_teller(wait);
				let later = |peer: usize| self.peers[peer].failed && !failed;
				if next == Next::Busy || matches!(next, Next::Doubtful(peer) if later(peer)) {
					looked += 1;
					continue;
				}
				self.doubtful.remove(looked);
				match next {
					Next::Ask(peer) => self.send_ask(room, wait, peer, now, out),
					Next::Doubtful(peer) => {
						self.send_ask(room, wait, peer, now, out);
						taken += 1;
					}
					_ => self.end(wait),
				}
			}
		}
		wake
	}

	/// Who's next to ask for `wait`: a trusted peer that told of it, if there is one, and
	/// else another. Of those that aren't busy, one that hasn't failed, and that's asked for
	/// the least; or the first that told of it, of as much.
	fn next_teller(&self, wait: u16) -> Next {
		let first = usize::from(self.waits[usize::from(wait)].first.peer);
		let order = |peer: &usize| {
			let p = &self.peers[*peer];
			(p.failed, p.fetching, *peer != first)
		};
		let of = |trusted: bool| {
			let tellers = self.tellers(wait);
			tellers.filter(move |peer| self.peers[*peer].is_trusted() == trusted)
		};
		let free = |trusted| of(trusted).filter(|peer| self.peers[*peer].is_free());
		if let Some(peer) = free(true).min_by_key(order) {
			Next::Ask(peer)
		} else if of(true).next().is_some() {
			Next::Busy
		} else if let Some(peer) = free(false).min_by_key(order) {
			Next::Doubtful(peer)
		} else if of(false).next().is_some() {
			Next::Busy
		} else {
			Next::Nobody
		}
	}

	fn send_ask(
		&mut self,
		room: usize,
		wait: u16,
		from: usize,
		now: Micros,
		out: &mut impl serve::Out,
	) {
		self.asks += 1;
		self.tells(wait, from, false);
		let ask = self.id_of(room);
		let peer = &mut self.peers[from];
		peer.fetching += 1;
		let mut runs = [Run::default(); MAX_RUNS];
		runs[0] = Run {
			first: 0,
			count: TX_PARTS,
		};
		let get = GetBlock {
			asked: Asked::Tx,
			challenge: peer.challenge,
			block: self.waits[usize::from(wait)].id,
			height: 0,
			rate: RATE,
			burst: BURST,
			runs,
			len: 1,
		};
		let mut packet = [0; MAX_PACKET_SIZE];
		let len = packet::get_block(ask, &get, &mut packet);
		out.send(from, &packet[..len]);
		self.waits[usize::from(wait)].room = Some(room as u8);
		self.rooms[room] = Some(Room {
			wait,
			from: Who {
				peer: from as u16,
				epoch: self.peers[from].epoch,
			},
			ask,
			count: 0,
			got: 0,
			len: 0,
			asked: now,
			heard: now,
		});
	}

	/// The id of the last ask, which `room` is for: which room, then what only
	/// the key makes. An answer to an ask can ban who sent it, so nobody else
	/// is to be able to make one up.
	fn id_of(&self, room: usize) -> [u8; 16] {
		let made = blake3::keyed_hash(&self.key, &self.asks.to_le_bytes());
		let mut id = [0; 16];
		id[0] = room as u8;
		id[1..].copy_from_slice(&made[..15]);
		id
	}

	/// The room of the ask `id` to `peer`, if there's one.
	fn room_of(&self, peer: usize, id: &[u8; 16]) -> Option<usize> {
		let epoch = self.peers[peer].epoch;
		let room = usize::from(id[0]);
		let r = self.rooms.get(room)?.as_ref()?;
		let of = r.ask == *id
			&& r.from
				== (Who {
					peer: peer as u16,
					epoch,
				});
		of.then_some(room)
	}

	/// The ask in `room` is given up: its wait goes to the front of the
	/// queue, to be asked of another that told of it.
	fn give_up(&mut self, room: usize) {
		let r = self.rooms[room].take().expect("a room asked");
		self.peers[usize::from(r.from.peer)].fetching -= 1;
		self.waits[usize::from(r.wait)].room = None;
		self.queue.push_front(r.wait);
	}

	/// `wait` is over: it's freed, and counted out of its first teller's.
	fn end(&mut self, wait: u16) {
		let w = self.waits[usize::from(wait)];
		self.index.remove(&w.id);
		let from = usize::from(wait) * self.words;
		self.tellers[from..from + self.words].fill(0);
		let peer = &mut self.peers[usize::from(w.first.peer)];
		if peer.epoch == w.first.epoch && peer.waiting > 0 {
			peer.waiting -= 1;
		}
		self.free_waits.push(wait);
	}

	/// Tells each peer what's new that it doesn't know of, and some of the
	/// pool to each catching up.
	fn tell(&mut self, held: &impl Held, out: &mut impl serve::Out) {
		for peer in 0..self.peers.len() {
			if !self.peers[peer].on {
				continue;
			}
			self.entries.clear();
			for at in 0..self.fresh.len() {
				let (id, len) = self.fresh[at];
				if held.holds(&id) && !self.knows(peer, &id) {
					self.know(peer, &id);
					self.push_entry(peer, (id, len), out);
				}
			}
			if let Some(from) = self.peers[peer].catching_up {
				// (By place, as a block may take some out of the pool before the
				// next turn: were the rest to move, some would never be told of.)
				let mut next = held.next(from);
				let mut sent = 0;
				while sent < CATCH_UP * HAVE_MOST
					&& let Some((at, id, len)) = next
				{
					if !self.knows(peer, &id) {
						self.know(peer, &id);
						self.push_entry(peer, (id, len), out);
						sent += 1;
					}
					next = held.next(at + 1);
				}
				self.peers[peer].catching_up = next.map(|(at, ..)| at);
			}
			self.flush(peer, out);
		}
		self.fresh.clear();
	}

	fn push_entry(&mut self, peer: usize, entry: (Hash, u32), out: &mut impl serve::Out) {
		self.entries.push(entry);
		if self.entries.len() == HAVE_MOST {
			self.flush(peer, out);
		}
	}

	fn flush(&mut self, peer: usize, out: &mut impl serve::Out) {
		if self.entries.is_empty() {
			return;
		}
		let mut packet = [0; MAX_PACKET_SIZE];
		let len = packet::have(self.peers[peer].challenge, &self.entries, &mut packet);
		out.send(peer, &packet[..len]);
		self.entries.clear();
	}

	fn short(&self, id: &Hash) -> u64 {
		self.keys.hash_one(id)
	}

	fn knows(&self, peer: usize, id: &Hash) -> bool {
		self.find(peer, self.short(id)).is_some()
	}

	/// Where in `peer`'s index `short` is, if it's there.
	fn find(&self, peer: usize, short: u64) -> Option<usize> {
		let slots = &self.slots[peer * SLOTS..(peer + 1) * SLOTS];
		let mut at = short as usize & (SLOTS - 1);
		loop {
			let slot = slots[at];
			if slot == EMPTY {
				return None;
			}
			if self.known[peer * KNOWN + usize::from(slot)] == short {
				return Some(at);
			}
			at = (at + 1) & (SLOTS - 1);
		}
	}

	fn know(&mut self, peer: usize, id: &Hash) {
		let short = self.short(id);
		if self.find(peer, short).is_some() {
			return;
		}
		let p = self.peers[peer];
		let place = usize::from(p.next);
		if usize::from(p.known) == KNOWN {
			// The oldest goes from the index: those after it that it was
			// in the way of are moved back.
			let oldest = self.known[peer * KNOWN + place];
			let mut hole = self.find(peer, oldest).expect("an id kept is indexed");
			let mut at = hole;
			loop {
				at = (at + 1) & (SLOTS - 1);
				let slot = self.slots[peer * SLOTS + at];
				if slot == EMPTY {
					break;
				}
				let home = self.known[peer * KNOWN + usize::from(slot)] as usize & (SLOTS - 1);
				// Whether its home is outside (hole, at], going round.
				let after_hole = (home.wrapping_sub(hole + 1) & (SLOTS - 1))
					< (at.wrapping_sub(hole) & (SLOTS - 1));
				if !after_hole {
					self.slots[peer * SLOTS + hole] = slot;
					hole = at;
				}
			}
			self.slots[peer * SLOTS + hole] = EMPTY;
		}
		self.known[peer * KNOWN + place] = short;
		let mut at = short as usize & (SLOTS - 1);
		while self.slots[peer * SLOTS + at] != EMPTY {
			at = (at + 1) & (SLOTS - 1);
		}
		self.slots[peer * SLOTS + at] = place as u16;
		let p = &mut self.peers[peer];
		p.next = ((place + 1) % KNOWN) as u16;
		p.known = (usize::from(p.known) + 1).min(KNOWN) as u16;
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::allocations_during;

	/// A pool, as telling sees it. (One of length 0 is a place with none.)
	struct Pool(Vec<(Hash, u32)>);

	impl Held for Pool {
		fn next(&self, from: usize) -> Option<(usize, Hash, u32)> {
			let mut places = self.0.iter().enumerate().skip(from);
			places.find_map(|(at, &(id, len))| (len > 0).then_some((at, id, len)))
		}

		fn holds(&self, id: &Hash) -> bool {
			self.0.iter().any(|(held, _)| held == id)
		}
	}

	/// What was sent, to whom.
	#[derive(Default)]
	struct Sent(Vec<(usize, Vec<u8>)>);

	impl serve::Out for Sent {
		fn send(&mut self, peer: usize, packet: &[u8]) {
			self.0.push((peer, packet.to_vec()));
		}
	}

	impl Sent {
		/// The `GET_TX`s sent: to whom, of what, by which id.
		fn asks(&mut self) -> Vec<(usize, Hash, [u8; 16])> {
			let asks = self.0.iter().filter_map(|(peer, packet)| {
				let header = Header::parse(packet).unwrap();
				let get = packet::read_get_block(packet).filter(|g| g.asked == Asked::Tx)?;
				assert_eq!(get.challenge, challenge(*peer));
				Some((*peer, get.block, header.id))
			});
			let asks = asks.collect();
			self.0.clear();
			asks
		}

		/// The ids told each peer, in `HAVE`s.
		fn told(&mut self) -> Vec<(usize, Vec<Hash>)> {
			let told = self.0.iter().filter_map(|(peer, packet)| {
				let header = Header::parse(packet).unwrap();
				(header.kind == Type::Have).then(|| {
					assert_eq!(header.id, challenge(*peer));
					(
						*peer,
						packet::read_have(packet)
							.unwrap()
							.map(|(id, _)| id)
							.collect(),
					)
				})
			});
			let told = told.collect();
			self.0.clear();
			told
		}
	}

	use crate::packet::Type;

	fn challenge(peer: usize) -> [u8; 16] {
		[peer as u8 + 1; 16]
	}

	fn id(n: usize) -> Hash {
		let mut id = [0; 32];
		id[..8].copy_from_slice(&(n as u64).to_le_bytes());
		id
	}

	const LEN: u32 = 6_400;
	const NOTHING: Pool = Pool(Vec::new());

	fn relay(peers: usize) -> Relay {
		let mut relay = Relay::new(peers, &[1; 32]);
		for peer in 0..peers {
			relay.connect(peer, challenge(peer));
		}
		relay
	}

	fn told(relay: &mut Relay, peer: usize, ids: &[Hash]) {
		told_at(relay, peer, ids, 0);
	}

	fn told_at(relay: &mut Relay, peer: usize, ids: &[Hash], now: Micros) {
		let entries = ids.iter().map(|id| (*id, LEN));
		relay.have(peer, entries, |_| false, 65_536, now);
	}

	/// `peer` has given as many as make it trusted with the most at once.
	fn trust(relay: &mut Relay, peer: usize) {
		(0..ROOMS_EACH).for_each(|_| relay.gave(peer));
	}

	/// The parts of `tx` answering `ask`.
	fn parts(ask: [u8; 16], tx: &[u8]) -> Vec<(Header, Vec<u8>)> {
		(0..packet::parts_of(tx.len()))
			.map(|seq| {
				let mut out = [0; MAX_PACKET_SIZE];
				let len = packet::tx_fragment(ask, tx, seq, &mut out);
				(Header::parse(&out[..len]).unwrap(), out[..len].to_vec())
			})
			.collect()
	}

	#[test]
	fn what_is_told_of_is_asked_for_and_comes_whole() {
		let mut relay = relay(2);
		let mut sent = Sent::default();
		told(&mut relay, 1, &[id(1)]);
		// Told again, by the same and another: still one wait.
		told(&mut relay, 1, &[id(1)]);
		told(&mut relay, 0, &[id(1)]);
		assert_eq!(relay.waiting(), 1);
		relay.poll(0, &NOTHING, &mut sent);
		let asks = sent.asks();
		assert_eq!(asks.len(), 1);
		let (peer, of, ask) = asks[0];
		assert_eq!((peer, of), (1, id(1)));
		let tx = vec![5; LEN as usize];
		let parts = parts(ask, &tx);
		// Only of the peer asked.
		assert_eq!(
			relay.fragment(0, &parts[0].0, &parts[0].1, 1),
			Came::Nothing
		);
		for (header, bytes) in &parts[..parts.len() - 1] {
			assert_eq!(relay.fragment(1, header, bytes, 1), Came::Nothing);
		}
		let (header, bytes) = parts.last().unwrap();
		let Came::Whole(room) = relay.fragment(1, header, bytes, 1) else {
			panic!("whole");
		};
		assert_eq!(relay.whole(room), (&id(1), &tx[..]));
		// Refused for what's wrong with that copy: the next is asked.
		relay.ask_another(room);
		relay.poll(1, &NOTHING, &mut sent);
		let [(0, of, ask)] = sent.asks()[..] else {
			panic!("asked of the other");
		};
		assert_eq!(of, id(1));
		let mut came = Came::Nothing;
		for (header, bytes) in &self::parts(ask, &tx) {
			came = relay.fragment(0, header, bytes, 1);
		}
		assert_eq!(came, Came::Whole(room));
		relay.offered(room);
		assert_eq!(relay.waiting(), 0);
		relay.poll(2, &NOTHING, &mut sent);
		assert!(sent.asks().is_empty());
	}

	/// A false answer bans the peer it's from, and anyone can send one in a
	/// peer's name: so an ask's id can't be known from how many there were,
	/// nor from another's.
	#[test]
	fn what_answers_an_ask_cant_be_guessed() {
		let ids = |key: u8| {
			let mut relay = relay(1);
			relay.key = Relay::new(1, &[key; 32]).key;
			trust(&mut relay, 0);
			let mut sent = Sent::default();
			told(&mut relay, 0, &[id(1), id(2), id(3)]);
			relay.poll(0, &NOTHING, &mut sent);
			let asks: Vec<_> = sent.asks().into_iter().map(|(_, _, ask)| ask).collect();
			assert_eq!(asks.len(), 3);
			(relay, asks)
		};
		let ((mut relay, asks), (_, others)) = (ids(1), ids(2));
		for (n, ask) in asks.iter().enumerate() {
			// But for which room it is, nothing's as another's is.
			let same = |other: &[u8; 16]| {
				ask[1..]
					.iter()
					.zip(&other[1..])
					.filter(|(a, b)| a == b)
					.count()
			};
			let rest = asks.iter().enumerate().filter(|(other, _)| *other != n);
			for other in rest.map(|(_, ask)| ask).chain(&others).chain(&[[0; 16]]) {
				assert!(same(other) < 5, "{ask:?} {other:?}");
			}
			let mut guess = *ask;
			guess[15] ^= 1;
			// Of a length no part has: it would ban, if it were an answer.
			let forged = Header {
				count: 2,
				..Header::single(Type::TxFragment, guess)
			};
			assert_eq!(
				relay.fragment(0, &forged, &forged.to_bytes(), 1),
				Came::Nothing
			);
			let real = Header { id: *ask, ..forged };
			assert_eq!(relay.fragment(0, &real, &real.to_bytes(), 1), Came::Ban);
		}
	}

	#[test]
	fn the_longest_comes_in_all_its_parts() {
		// As many parts as there may be, the last first: whole only once each
		// has come, and none counted twice.
		let mut relay = relay(1);
		let mut sent = Sent::default();
		let longest: Vec<u8> = (0..TX_MOST).map(|at| (at / 7) as u8).collect();
		let longest_of = |n| [(id(n), TX_MOST as u32)].into_iter();
		relay.have(0, longest_of(1), |_| false, TX_MOST, 0);
		relay.poll(0, &NOTHING, &mut sent);
		let [(0, _, ask)] = sent.asks()[..] else {
			panic!("asked");
		};
		let mut parts = parts(ask, &longest);
		assert_eq!(parts.len(), usize::from(TX_PARTS));
		parts.reverse();
		let (last, before) = parts.split_last().unwrap();
		for (header, bytes) in before.iter().chain(before) {
			assert_eq!(relay.fragment(0, header, bytes, 1), Came::Nothing);
		}
		let Came::Whole(room) = relay.fragment(0, &last.0, &last.1, 1) else {
			panic!("whole");
		};
		assert_eq!(relay.whole(room), (&id(1), &longest[..]));
		// Longer than a node's rules let one be, it isn't asked for.
		relay.offered(room);
		relay.have(0, longest_of(2), |_| false, TX_MOST - 1, 0);
		assert_eq!(relay.waiting(), 0);
	}

	#[test]
	fn an_ask_not_answered_goes_to_the_next_that_told() {
		let mut relay = relay(3);
		let mut sent = Sent::default();
		for peer in [2, 0, 1] {
			told(&mut relay, peer, &[id(7)]);
		}
		relay.poll(0, &NOTHING, &mut sent);
		let [(2, _, ask)] = sent.asks()[..] else {
			panic!("asked of the first");
		};
		// Some parts came, then nothing: in time, the next is asked, and
		// what came is let go.
		let tx = vec![1; 3 * PART_SIZE];
		let parts = parts(ask, &tx);
		relay.fragment(2, &parts[0].0, &parts[0].1, SECOND);
		assert_eq!(relay.poll(SECOND, &NOTHING, &mut sent), SECOND + ASK_TIME);
		assert!(sent.asks().is_empty());
		relay.poll(SECOND + ASK_TIME, &NOTHING, &mut sent);
		let [(0, _, ask)] = sent.asks()[..] else {
			panic!("asked of the second");
		};
		assert_eq!(
			relay.fragment(2, &parts[1].0, &parts[1].1, SECOND),
			Came::Nothing
		);
		// It hasn't the one: a NO_BLOCK, and the third is asked.
		assert!(relay.no_block(0, &ask));
		assert!(!relay.no_block(0, &ask));
		relay.poll(SECOND + ASK_TIME, &NOTHING, &mut sent);
		let [(1, _, ask)] = sent.asks()[..] else {
			panic!("asked of the third");
		};
		// It goes: and with nobody left, it's no longer waited for.
		relay.disconnect(1);
		relay.poll(SECOND + ASK_TIME, &NOTHING, &mut sent);
		assert!(sent.asks().is_empty());
		assert_eq!(relay.waiting(), 0);
		assert_eq!(
			relay.fragment(1, &parts[0].0, &parts[0].1, 0),
			Came::Nothing
		);
		let _ = ask;
	}

	/// Gives all of `tx` that `ask` asks of `peer`, and the pool takes it.
	fn gives(relay: &mut Relay, (peer, ask): (usize, [u8; 16]), now: Micros) {
		let mut came = Came::Nothing;
		for (header, bytes) in &parts(ask, &vec![5; LEN as usize]) {
			came = relay.fragment(peer, header, bytes, now);
		}
		let Came::Whole(room) = came else {
			panic!("whole");
		};
		relay.gave(peer);
		relay.offered(room);
	}

	/// More hosts than there are rooms tell of each payment first, and never give one. Each
	/// of them is asked once, and then a trusted peer is, as soon as it tells of it too.
	#[test]
	fn who_tells_first_and_gives_nothing_holds_up_little() {
		let hosts = ROOMS + 8;
		let mut relay = relay(1 + hosts);
		let mut sent = Sent::default();
		trust(&mut relay, 0);
		for n in 0..300 {
			let now = n as Micros * SECOND;
			for peer in 1..=hosts {
				told_at(&mut relay, peer, &[id(n)], now);
			}
			relay.poll(now, &NOTHING, &mut sent);
			let asks = sent.asks();
			assert_eq!(asks.len(), usize::from(n < hosts), "{n}");
			assert!(asks.iter().all(|(peer, ..)| *peer != 0));
			let told = now + 20 * MILLI;
			told_at(&mut relay, 0, &[id(n)], told);
			let mut at = told;
			let mut wake = relay.poll(at, &NOTHING, &mut sent);
			if n < hosts {
				assert!(sent.asks().is_empty());
				assert_eq!(wake, now + SOON);
				at = wake;
				wake = relay.poll(at, &NOTHING, &mut sent);
			}
			// (Of the others, all have failed by the end.)
			assert_eq!(wake, at + if n + 1 < hosts { SOON } else { ASK_TIME });
			let [(0, of, ask)] = sent.asks()[..] else {
				panic!("asked of the trusted one");
			};
			assert_eq!(of, id(n));
			gives(&mut relay, (0, ask), at + 5 * MILLI);
		}
		assert_eq!(relay.waiting(), 0);
	}

	/// What only peers tell of that aren't trusted is asked for too: one each, and no more
	/// than half of the rooms, and of the places to wait. So made-up ids, never
	/// given, leave a trusted peer all it may have.
	#[test]
	fn those_not_trusted_have_half_at_the_most() {
		let peers = 250;
		let mut relay = relay(peers);
		let mut sent = Sent::default();
		trust(&mut relay, 0);
		let ids = |peer: usize| (0..100).map(|n| id(peer * 1_000 + n)).collect::<Vec<_>>();
		for peer in 1..peers {
			told(&mut relay, peer, &ids(peer));
		}
		let all = (peers - 1) * usize::from(relay.doubtful_each);
		assert_eq!((relay.waiting(), relay.doubtful_each), (all, 8));
		assert!(all <= WAITING_DOUBTFUL);
		// (Each that isn't answered fails its peer, and the next are asked.)
		let mut now = 0;
		for _ in 0..3 {
			assert_eq!(relay.poll(now, &NOTHING, &mut sent), now + ASK_TIME);
			let asked: Vec<usize> = sent.asks().iter().map(|(peer, ..)| *peer).collect();
			assert_eq!(asked.len(), ROOMS_DOUBTFUL);
			assert!(asked.is_sorted_by(|a, b| a < b), "one each: {asked:?}");
			now += ASK_TIME;
		}
		told_at(&mut relay, 0, &ids(0), now);
		assert_eq!(
			relay.waiting(),
			all - 2 * ROOMS_DOUBTFUL + usize::from(WAITING_EACH)
		);
		relay.poll(now - 1, &NOTHING, &mut sent);
		let asked = sent.asks();
		assert_eq!(asked.len(), usize::from(ROOMS_EACH));
		assert!(asked.iter().all(|(peer, ..)| *peer == 0));
	}

	/// With nobody trusted yet, as when a node starts, nothing waits for one that is.
	#[test]
	fn with_nobody_trusted_all_are_asked_at_once() {
		let mut relay = relay(3);
		let mut sent = Sent::default();
		for peer in 0..3 {
			told(&mut relay, peer, &[id(peer), id(10 + peer)]);
		}
		relay.poll(0, &NOTHING, &mut sent);
		let asks = sent.asks();
		assert_eq!(asks.iter().map(|ask| ask.0).collect::<Vec<_>>(), [0, 1, 2]);
		// One that gives one is trusted, and asked for its other.
		gives(&mut relay, (1, asks[1].2), 1);
		relay.poll(1, &NOTHING, &mut sent);
		assert_eq!(sent.asks()[0].0, 1);
		assert!(relay.trusts(1) && !relay.trusts(0));
	}

	/// What several told of is asked of each in turn, and not as much as may be of one.
	#[test]
	fn what_several_told_of_is_spread_over_them() {
		let mut relay = relay(3);
		let mut sent = Sent::default();
		let ids: Vec<Hash> = (0..6).map(id).collect();
		for peer in 0..3 {
			trust(&mut relay, peer);
			told(&mut relay, peer, &ids);
		}
		relay.poll(0, &NOTHING, &mut sent);
		let asked: Vec<(usize, Hash)> = sent.asks().iter().map(|ask| (ask.0, ask.1)).collect();
		let turns: Vec<(usize, Hash)> = (0..6).map(|n| (n % 3, id(n))).collect();
		assert_eq!(asked, turns);
	}

	/// What a peer told of before it gave anything waits no longer with what only others did
	/// that gave nothing: with all the rooms there are for those taken, it's asked for.
	#[test]
	fn once_trusted_it_waits_for_no_room_of_the_others() {
		let others = ROOMS_DOUBTFUL + 4;
		let mut relay = relay(1 + others);
		let mut sent = Sent::default();
		told(&mut relay, 0, &[id(0)]);
		for peer in 1..=others {
			told(&mut relay, peer, &[id(100 + peer)]);
		}
		told(&mut relay, 0, &[id(1), id(2)]);
		relay.poll(0, &NOTHING, &mut sent);
		let asks = sent.asks();
		let asked: Vec<usize> = asks.iter().map(|ask| ask.0).collect();
		assert_eq!(asked, (0..ROOMS_DOUBTFUL).collect::<Vec<_>>());
		gives(&mut relay, (0, asks[0].2), 1);
		relay.poll(1, &NOTHING, &mut sent);
		// (And the room it had is another's.)
		let asked: Vec<(usize, Hash)> = sent.asks().iter().map(|ask| (ask.0, ask.1)).collect();
		let next = (ROOMS_DOUBTFUL, id(100 + ROOMS_DOUBTFUL));
		assert_eq!(asked, [(0, id(1)), next]);
	}

	/// A peer is asked for as many at once as it gave, up to the most; and once it fails to
	/// give as many, it's trusted no more: what others told of too is asked of them.
	#[test]
	fn who_fails_to_give_one_is_trusted_no_more() {
		let mut relay = relay(2);
		let mut sent = Sent::default();
		let mut next = 0;
		for most in 1..=usize::from(ROOMS_EACH) + 1 {
			relay.gave(0);
			let ids: Vec<Hash> = (next..next + 10).map(id).collect();
			next += 10;
			told(&mut relay, 0, &ids);
			relay.poll(0, &NOTHING, &mut sent);
			let asks = sent.asks();
			assert_eq!(asks.len(), most.min(ROOMS_EACH.into()));
			for (_, _, ask) in asks {
				assert!(relay.no_block(0, &ask));
			}
			ids.iter().for_each(|id| relay.taken(id, LEN));
			assert_eq!(relay.waiting(), 0);
		}
		// (To say that it hasn't one is no failure: a block may have taken it.)
		assert!(relay.trusts(0));
		let ids: Vec<Hash> = (1000..1010).map(id).collect();
		told(&mut relay, 0, &ids);
		relay.poll(0, &NOTHING, &mut sent);
		assert_eq!(sent.asks().len(), ROOMS_EACH.into());
		relay.gave(1);
		told_at(&mut relay, 1, &ids, SECOND);
		relay.poll(ASK_TIME, &NOTHING, &mut sent);
		assert!(!relay.trusts(0));
		for _ in 0..10 {
			let [(1, _, ask)] = sent.asks()[..] else {
				panic!("asked of the other");
			};
			gives(&mut relay, (1, ask), ASK_TIME);
			relay.peers[1].given = 1;
			relay.poll(ASK_TIME, &NOTHING, &mut sent);
		}
		assert_eq!(relay.waiting(), 0);
	}

	/// A node that starts trusts nobody, and then hundreds may tell it of what there isn't,
	/// before one that's honest tells it of anything. Each of them is asked once; then it's
	/// that one's turn, however much the others tell of.
	#[test]
	fn those_that_failed_come_last() {
		let peers = 201;
		let mut relay = relay(peers);
		let mut sent = Sent::default();
		let mut made_up = 0;
		let mut asked = None;
		for round in 0.. {
			let now = round * ASK_TIME;
			for peer in 1..peers {
				let ids: Vec<Hash> = (0..38).map(|n| id(1_000_000 + made_up + n)).collect();
				made_up += 38;
				told_at(&mut relay, peer, &ids, now);
			}
			relay.poll(now, &NOTHING, &mut sent);
			if round == 1 {
				told_at(&mut relay, 0, &[id(1)], now);
			}
			let asks = sent.asks();
			assert_eq!(asks.len(), ROOMS_DOUBTFUL);
			if let Some((_, _, ask)) = asks.iter().find(|(peer, ..)| *peer == 0) {
				asked = Some((round, *ask, now));
				break;
			}
		}
		let (round, ask, now) = asked.expect("asked");
		assert_eq!(round as usize, (peers - 1) / ROOMS_DOUBTFUL);
		gives(&mut relay, (0, ask), now);
		assert!(relay.trusts(0));
	}

	/// A peer that stays and one that comes again and again, each time with other ids, have no
	/// more places than two; and what a third told of too isn't lost as the second goes.
	#[test]
	fn who_comes_again_has_no_more_places() {
		let mut relay = relay(3);
		let each = usize::from(relay.doubtful_each);
		told(&mut relay, 1, &[id(7)]);
		told(&mut relay, 0, &[id(7), id(8)]);
		for n in 1..100 {
			let ids: Vec<Hash> = (0..38).map(|at| id(1_000 * n + at)).collect();
			told(&mut relay, 1, &ids);
			told(&mut relay, 2, &ids);
			relay.disconnect(1);
			assert!(relay.waiting() <= 2 + each, "{n}");
			assert_eq!(relay.doubtful.len(), relay.waiting());
			relay.connect(1, challenge(1));
		}
		relay.disconnect(2);
		assert_eq!(relay.waiting(), 2);
		let mut sent = Sent::default();
		for n in [7, 8] {
			relay.poll(0, &NOTHING, &mut sent);
			let [(0, of, ask)] = sent.asks()[..] else {
				panic!("asked of the one left");
			};
			assert_eq!(of, id(n));
			gives(&mut relay, (0, ask), 0);
		}
		assert_eq!((relay.waiting(), relay.peers[0].waiting), (0, 0));
		assert!(relay.tellers.iter().all(|word| *word == 0));
	}

	/// One that fails once isn't asked for as much, but is still trusted.
	#[test]
	fn trust_goes_by_halves() {
		let mut relay = relay(1);
		for (gave, trusted) in [(1, 1), (2, 2), (4, 3), (100, 3)] {
			relay.connect(0, challenge(0));
			(0..gave).for_each(|_| relay.gave(0));
			let failures = (1..).find(|_| {
				relay.failed(0);
				!relay.trusts(0)
			});
			assert_eq!(failures, Some(trusted), "{gave}");
		}
		relay.gave(0);
		assert!(relay.trusts(0) && !relay.peers[0].failed);
	}

	/// One that failed is asked only for what nobody else tells of for a while.
	#[test]
	fn one_that_failed_waits_for_another_to_tell() {
		let mut relay = relay(2);
		let mut sent = Sent::default();
		relay.failed(0);
		told_at(&mut relay, 0, &[id(1), id(2)], 5);
		assert_eq!(relay.poll(5, &NOTHING, &mut sent), 5 + GRACE);
		told_at(&mut relay, 1, &[id(1)], 6);
		relay.poll(6, &NOTHING, &mut sent);
		let [(1, of, ask)] = sent.asks()[..] else {
			panic!("asked of the other");
		};
		assert_eq!(of, id(1));
		gives(&mut relay, (1, ask), 7);
		assert_eq!(relay.poll(7, &NOTHING, &mut sent), 5 + GRACE);
		assert!(sent.asks().is_empty());
		relay.poll(5 + GRACE, &NOTHING, &mut sent);
		let [(0, of, ask)] = sent.asks()[..] else {
			panic!("asked of the one that has it");
		};
		assert_eq!(of, id(2));
		gives(&mut relay, (0, ask), 5 + GRACE);
		assert_eq!(relay.waiting(), 0);
	}

	/// However many told of one and don't give it, whoever does is asked in the end.
	#[test]
	fn all_that_told_are_asked_in_turn() {
		let mut relay = relay(70);
		let mut sent = Sent::default();
		for peer in 0..70 {
			told(&mut relay, peer, &[id(7)]);
		}
		let mut asked = Vec::new();
		for n in 0..70 {
			relay.poll(n * ASK_TIME, &NOTHING, &mut sent);
			let [(peer, _, ask)] = sent.asks()[..] else {
				panic!("one is asked");
			};
			asked.push(peer);
			if n == 69 {
				gives(&mut relay, (peer, ask), n * ASK_TIME);
			}
		}
		asked.sort_unstable();
		assert_eq!(asked, (0..70).collect::<Vec<_>>());
		assert_eq!(relay.waiting(), 0);
		// One whose slot another has now isn't asked.
		for peer in 0..3 {
			told(&mut relay, peer, &[id(8)]);
		}
		(1..3).for_each(|peer| relay.connect(peer, challenge(peer)));
		relay.poll(GRACE, &NOTHING, &mut sent);
		let [(0, _, ask)] = sent.asks()[..] else {
			panic!("asked of the one left");
		};
		relay.no_block(0, &ask);
		relay.poll(GRACE, &NOTHING, &mut sent);
		assert!(sent.asks().is_empty() && relay.waiting() == 0);
	}

	/// A peer that gives a part now and then has a room only for so long; and one that's
	/// whole is kept until the pool has looked at it.
	#[test]
	fn what_drips_in_is_given_up() {
		let mut relay = relay(2);
		let mut sent = Sent::default();
		(0..2).for_each(|peer| told(&mut relay, peer, &[id(1)]));
		relay.poll(0, &NOTHING, &mut sent);
		let [(0, _, ask)] = sent.asks()[..] else {
			panic!("asked of the first");
		};
		let tx = vec![5; 90 * PART_SIZE];
		for (n, (header, bytes)) in (1..).zip(&parts(ask, &tx)) {
			let now = n * (ASK_TIME - 1);
			if now >= WHOLE_TIME {
				break;
			}
			assert_eq!(relay.fragment(0, header, bytes, now), Came::Nothing);
			relay.poll(now, &NOTHING, &mut sent);
			assert!(sent.asks().is_empty());
		}
		relay.poll(WHOLE_TIME, &NOTHING, &mut sent);
		let [(1, _, ask)] = sent.asks()[..] else {
			panic!("asked of the other");
		};
		let mut came = Came::Nothing;
		for (header, bytes) in &parts(ask, &tx) {
			came = relay.fragment(1, header, bytes, WHOLE_TIME);
		}
		let Came::Whole(room) = came else {
			panic!("whole");
		};
		let long = WHOLE_TIME + 100 * SECOND;
		assert_eq!(relay.poll(long, &NOTHING, &mut sent), Micros::MAX);
		assert_eq!(relay.whole(room), (&id(1), &tx[..]));
		// Nothing more is taken for it.
		let (header, bytes) = &parts(ask, &tx)[0];
		assert_eq!(relay.fragment(1, header, bytes, long), Came::Nothing);
		relay.offered(room);
		assert_eq!(relay.waiting(), 0);
	}

	#[test]
	fn what_no_honest_node_sends_bans() {
		let mut relay = relay(1);
		let mut sent = Sent::default();
		trust(&mut relay, 0);
		told(&mut relay, 0, &[id(1), id(2)]);
		relay.poll(0, &NOTHING, &mut sent);
		let asks = sent.asks();
		let tx = vec![1; 2 * PART_SIZE];
		// A part not of a part's length.
		let (header, bytes) = &parts(asks[0].2, &tx)[0];
		assert_eq!(relay.fragment(0, header, &bytes[..100], 0), Came::Ban);
		// Parts of counts that don't agree.
		let (header, bytes) = &parts(asks[1].2, &tx)[0];
		assert_eq!(relay.fragment(0, header, bytes, 0), Came::Nothing);
		let (header, bytes) = &parts(asks[1].2, &vec![1; 3 * PART_SIZE])[1];
		assert_eq!(relay.fragment(0, header, bytes, 0), Came::Ban);
	}

	#[test]
	fn asks_and_waits_are_held_to_their_limits() {
		let mut relay = relay(2);
		let mut sent = Sent::default();
		(0..2).for_each(|peer| trust(&mut relay, peer));
		// What's known, or of a length not relayed, isn't asked for.
		relay.have(0, [(id(1), LEN)].into_iter(), |_| true, 65_536, 0);
		let short = (crate::pool::SMALLEST - 1) as u32;
		relay.have(
			0,
			[(id(2), short), (id(3), 7_000)].into_iter(),
			|_| false,
			6_999,
			0,
		);
		assert_eq!(relay.waiting(), 0);
		// Of one peer: so many wait, so many are asked at once.
		let ids: Vec<Hash> = (0..100).map(id).collect();
		told(&mut relay, 0, &ids);
		assert_eq!(relay.waiting(), usize::from(WAITING_EACH));
		relay.poll(0, &NOTHING, &mut sent);
		assert_eq!(sent.asks().len(), usize::from(ROOMS_EACH));
		// Another peer's are asked besides, as there are rooms.
		let more: Vec<Hash> = (100..200).map(id).collect();
		told(&mut relay, 1, &more);
		relay.poll(0, &NOTHING, &mut sent);
		let asks = sent.asks();
		assert_eq!(asks.len(), usize::from(ROOMS_EACH));
		assert!(asks.iter().all(|(peer, _, _)| *peer == 1));
		// One taken by the pool meanwhile isn't asked for.
		relay.taken(&id(10), LEN);
		assert_eq!(relay.waiting(), 2 * usize::from(WAITING_EACH) - 1);
	}

	#[test]
	fn so_many_wait_and_are_fetched_of_all() {
		// Of many peers, each its most: the most that wait, of all, and
		// the rooms filled.
		let peers = WAITING / usize::from(WAITING_EACH) + 6;
		let mut relay = relay(peers);
		let mut sent = Sent::default();
		for peer in 0..peers {
			trust(&mut relay, peer);
			let ids: Vec<Hash> = (0..64).map(|n| id(peer * 1_000 + n)).collect();
			told(&mut relay, peer, &ids);
		}
		assert_eq!(relay.waiting(), WAITING);
		// The first's are told of by nobody connected: they go as they come
		// up, and others are asked.
		relay.disconnect(0);
		relay.poll(0, &NOTHING, &mut sent);
		let asks = sent.asks();
		assert_eq!(asks.len(), ROOMS);
		assert!(asks.iter().all(|(peer, _, _)| *peer != 0));
		assert_eq!(relay.waiting(), WAITING - usize::from(WAITING_EACH));
	}

	/// A peer that connects as a block comes is told of all that stays in the
	/// pool, whatever the block takes out of it between two turns.
	#[test]
	fn all_that_stays_is_told_while_a_block_takes_some() {
		let turn = CATCH_UP * HAVE_MOST;
		let all: Vec<Hash> = (0..3 * turn).map(id).collect();
		// Of those told already and of those not yet: the first of each, the
		// last, the next to be told, and some between.
		let gone = [0, 5, turn - 1, turn, turn + 1, 2 * turn - 1, 3 * turn - 1];
		let mut relay = relay(1);
		let mut sent = Sent::default();
		let mut pool = Pool(all.iter().map(|id| (*id, LEN)).collect());
		let mut told = Vec::new();
		for at in 0..4 {
			relay.poll(at * HAVE_EVERY, &pool, &mut sent);
			told.extend(sent.told().into_iter().flat_map(|(_, ids)| ids));
			if at == 0 {
				assert_eq!(told, all[..turn]);
				for at in gone {
					pool.0[at].1 = 0;
				}
			}
		}
		let stays = |(at, id): (usize, &Hash)| (at < turn || !gone.contains(&at)).then_some(*id);
		let stay: Vec<Hash> = all.iter().enumerate().filter_map(stays).collect();
		assert_eq!(told, stay);
		assert!(relay.peers[0].catching_up.is_none());
	}

	#[test]
	fn the_pool_is_told_once_to_each_that_doesnt_know_of_it() {
		let mut relay = relay(2);
		let mut sent = Sent::default();
		let pool = Pool((0..100).map(|n| (id(n), LEN)).collect());
		// Each is told of all the pool as it connects, but what it told us.
		relay.have(1, [(id(3), LEN)].into_iter(), |_| true, 65_536, 0);
		let mut all: Vec<Vec<Hash>> = vec![Vec::new(); 2];
		let mut now = 0;
		while relay.peers.iter().any(|p| p.catching_up.is_some()) {
			relay.poll(now, &pool, &mut sent);
			for (peer, ids) in sent.told() {
				all[peer].extend(ids);
			}
			now += HAVE_EVERY;
		}
		assert_eq!(all[0], (0..100).map(id).collect::<Vec<_>>());
		assert_eq!(all[1].len(), 99);
		assert!(!all[1].contains(&id(3)));
		// What's new is told, once, at the next turn.
		let mut pool = pool;
		pool.0.push((id(500), LEN));
		relay.taken(&id(500), LEN);
		relay.taken(&id(500), LEN);
		relay.taken(&id(501), LEN);
		assert_eq!(relay.poll(now, &pool, &mut sent), Micros::MAX);
		assert_eq!(sent.told(), [(0, vec![id(500)]), (1, vec![id(500)])]);
		// Not again; and what's new is told no sooner than a turn after.
		relay.taken(&id(500), LEN);
		pool.0.push((id(502), LEN));
		relay.taken(&id(502), LEN);
		assert_eq!(relay.poll(now + 1, &pool, &mut sent), now + HAVE_EVERY);
		assert!(sent.told().is_empty());
		relay.poll(now + HAVE_EVERY, &pool, &mut sent);
		assert_eq!(sent.told(), [(0, vec![id(502)]), (1, vec![id(502)])]);
		// With nothing to tell, nothing's due.
		assert_eq!(
			relay.poll(now + 2 * HAVE_EVERY, &pool, &mut sent),
			Micros::MAX
		);
	}

	/// What was sent, into room made first.
	struct Quiet(Vec<(usize, usize, [u8; MAX_PACKET_SIZE])>);

	impl serve::Out for Quiet {
		fn send(&mut self, peer: usize, packet: &[u8]) {
			let mut bytes = [0; MAX_PACKET_SIZE];
			bytes[..packet.len()].copy_from_slice(packet);
			assert!(self.0.len() < self.0.capacity());
			self.0.push((peer, packet.len(), bytes));
		}
	}

	#[test]
	fn a_peer_knows_the_last_it_was_told_or_told_of() {
		// Past [`KNOWN`], the oldest are forgotten: the index holds to the
		// list, as ids go round it again and again.
		let mut relay = relay(2);
		for n in 0..3 * KNOWN + 100 {
			relay.know(1, &id(n));
			relay.know(1, &id(n));
			if n % 509 == 0 || n == 3 * KNOWN + 99 {
				let kept = n + 1 - (n + 1).min(KNOWN);
				for old in kept.saturating_sub(300)..kept {
					assert!(!relay.knows(1, &id(old)), "{old} at {n}");
				}
				for new in kept..=n {
					assert!(relay.knows(1, &id(new)), "{new} at {n}");
				}
				let used = relay.slots[SLOTS..].iter().filter(|s| **s != EMPTY).count();
				assert_eq!(used, n + 1 - kept);
			}
		}
		// The other's apart, and one that connects again knows nothing.
		assert!(!relay.knows(0, &id(3 * KNOWN)));
		relay.connect(1, challenge(1));
		assert!(!relay.knows(1, &id(3 * KNOWN)));
		relay.know(1, &id(0));
		assert!(relay.knows(1, &id(0)));
	}

	#[test]
	fn nothing_allocates() {
		// Told of, asking, fetching whole, telling, and a peer gone and
		// back, told of the pool again.
		let mut relay = relay(2);
		let mut sent = Quiet(Vec::with_capacity(1024));
		let pool = Pool((0..50).map(|n| (id(n), LEN)).collect());
		let ids: Vec<Hash> = (100..150).map(id).collect();
		let tx = vec![3; LEN as usize];
		let mut whole = 0;
		trust(&mut relay, 1);
		let n = allocations_during(|| {
			for round in 0..4 {
				let now = round * HAVE_EVERY;
				// (By one that isn't trusted too, which fails to give one.)
				told(&mut relay, 0, &ids[40..]);
				relay.failed(0);
				told(&mut relay, 1, &ids);
				relay.poll(now, &pool, &mut sent);
				for &(peer, len, packet) in &sent.0 {
					let Some(ask) = packet::read_get_block(&packet[..len]) else {
						continue;
					};
					let header = Header::parse(&packet[..len]).unwrap();
					assert_eq!(ask.asked, Asked::Tx);
					for seq in 0..packet::parts_of(tx.len()) {
						let mut part = [0; MAX_PACKET_SIZE];
						let len = packet::tx_fragment(header.id, &tx, seq, &mut part);
						let part_header = Header::parse(&part[..len]).unwrap();
						if let Came::Whole(room) =
							relay.fragment(peer, &part_header, &part[..len], now)
						{
							relay.offered(room);
							whole += 1;
						}
					}
				}
				sent.0.clear();
				relay.taken(&id(round as usize), LEN);
				relay.disconnect(0);
				relay.connect(0, challenge(0));
			}
		});
		assert_eq!(n, 0);
		assert_eq!(whole, 4 * usize::from(ROOMS_EACH));
	}
}
