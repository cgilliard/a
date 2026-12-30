//! Fetching blocks, and batches of headers, from peers: which parts to ask
//! for, of whom, how fast, and when to ask again. See `docs/protocol.md`,
//! "Blocks between nodes" and "Header sync".
//!
//! Only the logic: no sockets and no clock. It's told what comes (`TIP`s,
//! parts, `NO_BLOCK`s) and when, and through [`Net`] it sends `GET_BLOCK`s,
//! hands over blocks that are whole, and says whom to ban. Everything is
//! made at the start: nothing allocates after.
//!
//! - A block is wanted, with the lists of section hashes peers sent for it
//!   (`TIP`s), or with none (a block fetched back through `before`).
//! - The top two lists of a block get a room each, as rooms are free; a
//!   block with no list gets one. A room is a block's bytes, which parts
//!   have come, and who sent each.
//! - A room's block is asked of its crew: the peers that back its list,
//!   outbound first, at most [`Sizes::crew`]; one peer at a time for a
//!   block with no list. A list nobody backs any more (each told of a later
//!   tip since) is asked of every connected peer that hasn't said it hasn't
//!   the block, as a batch is.
//! - The parts not asked for are shared out evenly among the crew, an ask
//!   no longer than what the peer sends in a couple of round trips. A peer
//!   that's done, with nothing left that nobody has been asked for, takes
//!   over the end of the slowest ask.
//! - Each section is checked against the room's list as soon as it's
//!   whole: one that doesn't match bans its sender, or, of parts from
//!   several, is asked again whole of one peer, and who sent a part
//!   different from that copy is banned.
//! - How fast each peer is asked to send follows what it delivers, not what's
//!   lost: doubled while that grows, then the best of the last asks, a
//!   quarter more one ask in eight and a quarter less the next, to find
//!   more room and empty what that queued. A lost part is only asked for
//!   again.
//! - A batch of headers ([`packet::BATCH`]) is fetched as a block with no
//!   list is, but of a crew as a listed block is: every connected peer that
//!   hasn't said it isn't on the tip's chain. It's checked whole, through
//!   [`Net::batch`], which may say to wait (for the batch above it), or
//!   which header is false: its part's sender is banned, and the part
//!   asked for again.
//! - A unit of the state at a sync point (`state_unit`) is fetched as a
//!   block with no list is: of one peer at a time, the least busy, each
//!   that answers `NO_STATE` not asked again for it, in a room for units
//!   ([`UNIT_ROOMS`]) apart from the blocks'. Units are small, so many are
//!   asked at once: their asks are counted apart from blocks' (up to
//!   `UNIT_ASKS` a peer), and their bytes are in a pool shared by their
//!   rooms, taken in chunks as parts are asked. It's checked whole,
//!   through [`Net::unit`], which may say to wait (for the batch being
//!   put): one that isn't bans the peer that sent it all, if one did, and
//!   it's asked of another.

use crate::blake3;
use crate::block_bytes;
use crate::domain::Hash;
use crate::packet::{
	self, Asked, GetBlock, HEADERS_A_PART, Header, MAX_ASKED, MAX_BLOCK_FRAGMENTS, MAX_PACKET_SIZE,
	MAX_RUNS, MAX_SECTIONS, PART_SIZE, Run, SECTION_PARTS, SECTION_SIZE, SectionHash, Tip,
};
use crate::state_unit::{self, Unit};
use crate::touch;
use std::ops::Range;

/// A moment, in microseconds from any start the caller likes.
pub type Micros = u64;

pub const MILLI: Micros = 1_000;
pub const SECOND: Micros = 1_000_000;

/// The most parts a block has.
const PARTS: usize = MAX_BLOCK_FRAGMENTS as usize;
/// Words of a bitmap of a block's parts.
const WORDS: usize = PARTS.div_ceil(64);
/// Parts of a section.
const SPAN: usize = SECTION_PARTS as usize;
/// Asks for blocks out to a peer at once: the one it's sending, and the
/// next two, so an ask lost on the way leaves it something to send.
const ASKS: usize = 3;
/// Asks for units of the state out to a peer at once, besides: a unit is
/// small (a piece about 19 KB, as the scale test's are), so it takes many
/// to keep a long way full. How many go out is the window's to say (see
/// `ready`); this is the most.
const UNIT_ASKS: usize = 64;
/// Asks for units out at once, of all peers.
const ALL_UNIT_ASKS: usize = 2 * UNIT_ROOMS;
/// The most asks a peer has out of us at once: what a server keeps of a
/// host's (`serve::Sizes::jobs_each`), so none is dropped.
pub const ASKS_EACH: usize = ASKS + UNIT_ASKS;
/// Lists kept for a block: more are refused.
const LISTS: usize = 4;
/// Rooms a block may have: its top two lists.
const ROOMS_A_BLOCK: usize = 2;
/// No peer.
const NOBODY: u16 = u16::MAX;
/// A room for a block with no list.
const NO_LIST: u8 = u8::MAX;
/// Rooms for units of the state, besides the blocks'. As many units are
/// asked at once, or as their bytes fill the pool.
pub const UNIT_ROOMS: usize = 256;
/// Units' bytes are kept in a pool shared by their rooms, in chunks of a
/// few parts, taken as a unit's parts are asked: so what's in flight is
/// bounded by bytes, not by rooms of a unit's most (100 KiB). 8 MiB: 680
/// pieces as the scale test's are, 81 at their most, 4,000 lists.
const CHUNK_PARTS: usize = 4;
const CHUNK: usize = CHUNK_PARTS * PART_SIZE;
const POOL_CHUNKS: usize = (8 << 20) / CHUNK;
/// The parts of a unit at the most, and its chunks.
const UNIT_PARTS: usize = packet::STATE_PARTS as usize;
const UNIT_CHUNKS: usize = UNIT_PARTS.div_ceil(CHUNK_PARTS);
const _: () = assert!(UNIT_CHUNKS <= POOL_CHUNKS && POOL_CHUNKS < NOBODY as usize);
// A unit's parts but the last fit its chunks, as many as a `STATE` may
// have; the last is held to the unit's most bytes as it comes.
const _: () = assert!((UNIT_PARTS - 1) * PART_SIZE <= state_unit::MOST);
const _: () = assert!(UNIT_CHUNKS * CHUNK >= state_unit::MOST);
// A room's sections are bits of a `u64` (`verified`, `whole_from_one`).
const _: () = assert!(packet::MAX_SECTIONS <= u64::BITS as usize);
/// What a unit of unknown length is first taken to be, in parts, till
/// some are seen: about a piece as the scale test's are (410 outputs).
const FIRST_UNIT_PARTS: usize = 14;

/// What's kept of who has pieces of how many things at once: a block's
/// leaves or a file for the operator, and one of each under the rules.
const SOURCES: usize = 4;
/// What a peer said of a thing whose pieces are fetched: that it has it, or
/// a piece; or that it hasn't one.
const HAS: u8 = 1;
const LACKS: u8 = 2;

/// The kinds asks are counted by: the blocks' and the headers', the units'
/// of the state, and the pieces' of leaves and files.
const KINDS: usize = 3;
fn kind_of(asked: Asked) -> usize {
	match asked {
		Asked::Block | Asked::Headers | Asked::Tx => 0,
		Asked::State(_) => 1,
		Asked::Leaves(_) | Asked::File(_) => 2,
	}
}

/// How a unit of the state is asked for: its kind, with the unit.
fn state_ask(unit: Unit) -> (Asked, u32) {
	(Asked::State(unit), 0)
}

/// The fewest parts an ask is, unless fewer are left.
const LEAST_ASK: usize = 8;
/// How fast a peer is first asked to send (2 Mbit/s): a slow way is found
/// in an ask, a fast one in a few doublings.
const FIRST_RATE: u32 = 256 * 1024;
/// Never slower than a part a second.
const LEAST_RATE: u32 = PART_SIZE as u32;
/// Nor faster than 2 Gbit/s.
const MOST_RATE: u32 = 250_000_000;
/// The round trip taken for a peer's until one is seen.
pub const FIRST_RTT: Micros = SECOND;
/// The least an ask is waited for with nothing coming, and the most.
const LEAST_SILENCE: Micros = 100 * MILLI;
const MOST_SILENCE: Micros = 10 * SECOND;
/// The most parts of the first ask to a peer: doubled for each ask that
/// came while starting, so a slow way isn't flooded before it's known.
const FIRST_ASK: usize = 16;
/// The least time an ask is sized to take, whatever the round trip.
const LEAST_ASK_TIME: Micros = 10 * MILLI;
/// How long a peer that sent nothing waits first, and at most.
const FIRST_BACKOFF: Micros = 500 * MILLI;
const MOST_BACKOFF: Micros = 60 * SECOND;
/// How long a burst lasts at the rate, and the most packets in one.
const BURST_TIME: Micros = 4 * MILLI;
const MOST_BURST: u16 = 128;
/// How long the least round trip seen is kept.
const RTT_MEMORY: Micros = 10 * SECOND;

/// How much there's room for: all made at the start.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sizes {
	/// Blocks fetched at once (`--fetch-rooms`), each a room of
	/// `block_bytes::MOST` bytes.
	pub rooms: usize,
	/// Peer slots: a peer is a number below this, the caller's to choose.
	pub peers: usize,
	/// The most peers a block is asked of at once (`--fetch-peers`).
	pub crew: usize,
	/// Blocks wanted at once: being fetched, or waiting for a room.
	pub wants: usize,
}

/// What fetching does to the world.
pub trait Net {
	/// Sends `packet` to the peer `peer`.
	fn send(&mut self, peer: usize, packet: &[u8]);
	/// Bans the peer `peer` for a while: it sent other than it said. It's
	/// gone from here too, as if disconnected.
	fn ban(&mut self, peer: usize);
	/// The block `id` is whole: whether it holds (`block_check`), and then
	/// it's the caller's to keep.
	fn whole(&mut self, id: &Hash, block: &[u8]) -> bool;
	/// No list of the block `id` held: there's no block to it.
	fn bad(&mut self, id: &Hash);
	/// The batch of the headers from `first` of the chain to the tip `tip`
	/// is whole: `headers`, the lowest first. Whether they're the chain's.
	fn batch(&mut self, tip: &Hash, first: u32, headers: &[u8]) -> Batch;
	/// The unit `unit` of the state at the sync point `point` is whole:
	/// `bytes`, all from `from` if from one connection. `Held` if it's taken
	/// (it's no longer wanted: the caller may still find it false, and ban
	/// `from` with [`Fetch::ban_sender`]), `Wait` to be told again later,
	/// `False` if it isn't the one.
	fn unit(&mut self, point: &Hash, unit: Unit, bytes: &[u8], from: Option<Who>) -> Batch;
	/// The piece `asked` ([`Asked::Leaves`] or [`Asked::File`]) of `id` is
	/// whole: `bytes`. Whether it holds; if not, its sender is banned, and
	/// it's asked for again.
	fn piece(&mut self, id: &Hash, asked: Asked, bytes: &[u8]) -> bool;
}

/// What a batch of headers, or a unit of the state, that came whole is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Batch {
	/// The chain's, and the caller's to keep: it's no longer wanted.
	Held,
	/// Not to be told yet: it's kept, and asked again later.
	Wait,
	/// Its header `at` (from the lowest) isn't the chain's: whoever sent it
	/// is banned, and it's asked for again. (A unit's `at` is 0.)
	False(usize),
}

/// Who sent a part: the peer's slot, and which of its connections, so a
/// slot used again isn't blamed for its last peer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Who(u32);

impl Who {
	const NOBODY: Self = Self(u32::MAX);

	fn new(peer: usize, epoch: u16) -> Self {
		Self(u32::from(epoch) << 16 | peer as u32)
	}

	fn peer(self) -> usize {
		(self.0 & 0xFFFF) as usize
	}

	fn epoch(self) -> u16 {
		(self.0 >> 16) as u16
	}
}

/// A bit for each part of a block.
#[derive(Clone, Copy)]
struct Bits([u64; WORDS]);

impl Bits {
	const NONE: Self = Self([0; WORDS]);

	fn get(&self, at: usize) -> bool {
		self.0[at / 64] >> (at % 64) & 1 == 1
	}

	fn set(&mut self, at: usize) {
		self.0[at / 64] |= 1 << (at % 64);
	}

	fn unset(&mut self, at: usize) {
		self.0[at / 64] &= !(1 << (at % 64));
	}

	fn all(&self, parts: Range<usize>) -> bool {
		parts.into_iter().all(|at| self.get(at))
	}
}

/// Asks whose rate is kept: the best of them is what the way delivers.
const SAMPLES: usize = 10;

/// How fast to ask for, against the best delivered, ask by ask once going:
/// a quarter more for one, to find more room, then a quarter less, to empty
/// what that queued on the way, then the best for six.
const CYCLE: [(u64, u64); 8] = [
	(5, 4),
	(3, 4),
	(1, 1),
	(1, 1),
	(1, 1),
	(1, 1),
	(1, 1),
	(1, 1),
];

/// What's known of the way to a peer, kept from one block to the next. By
/// what comes, not by what's lost: on Wi-Fi or a cellular way parts are
/// lost whatever the rate, and slowing for each would leave room unused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Link {
	/// How fast to ask it to send, bytes a second.
	rate: u32,
	/// How fast the last asks came, and where the next goes.
	came: [u32; SAMPLES],
	next: u8,
	/// Doubling the rate while what comes grows; how many asks it hasn't
	/// grown a quarter, and from what.
	startup: bool,
	flat: u8,
	grown_to: u32,
	/// Where in [`CYCLE`] it is; and whether an ask was sent at the rate that
	/// makes: at the faster one it stays till one is, or it might never be
	/// tried.
	cycle: u8,
	tried: bool,
	/// Asks seen to come, up to a few.
	seen: u8,
	/// The round trip: the last seen, and the least seen lately.
	rtt: Micros,
	least_rtt: Micros,
	least_at: Micros,
}

impl Link {
	const FIRST: Self = Self {
		rate: FIRST_RATE,
		came: [0; SAMPLES],
		next: 0,
		startup: true,
		flat: 0,
		grown_to: 0,
		cycle: 0,
		tried: false,
		seen: 0,
		rtt: FIRST_RTT,
		least_rtt: FIRST_RTT,
		least_at: 0,
	};

	fn new(rtt: Micros) -> Self {
		let rtt = rtt.max(1);
		Self {
			rtt,
			least_rtt: rtt,
			..Self::FIRST
		}
	}

	/// A round trip seen: from an ask to its first part.
	fn round_trip(&mut self, rtt: Micros, now: Micros) {
		self.rtt = rtt.max(1);
		if self.rtt <= self.least_rtt || now >= self.least_at + RTT_MEMORY {
			self.least_rtt = self.rtt;
			self.least_at = now;
		}
	}

	/// The most delivered lately.
	fn best(&self) -> u64 {
		u64::from(self.came.iter().copied().max().unwrap_or(0))
	}

	/// An ask that was to come at `asked` bytes a second came at `came`.
	fn delivered(&mut self, came: u64, asked: u32) {
		self.came[usize::from(self.next)] = came.min(u64::from(MOST_RATE)) as u32;
		self.next = (self.next + 1) % SAMPLES as u8;
		self.seen = (self.seen + 1).min(8);
		let best = self.best();
		let next = if self.startup {
			if best * 4 >= u64::from(self.grown_to) * 5 {
				self.grown_to = best as u32;
				self.flat = 0;
			} else if came * 4 < u64::from(asked) * 3 {
				// (One that came as fast as it was asked to, sent before the
				// last doubling, says nothing of what the way bears.)
				self.flat += 1;
			}
			if self.flat >= 3 {
				// Going: first, empty what the doubling queued.
				self.startup = false;
				self.cycle = 1;
				best * 3 / 4
			} else {
				best * 2
			}
		} else {
			if std::mem::take(&mut self.tried) || self.cycle != 0 {
				self.cycle = (self.cycle + 1) % CYCLE.len() as u8;
			}
			let (times, over) = CYCLE[usize::from(self.cycle)];
			best * times / over
		};
		self.rate = next.clamp(u64::from(LEAST_RATE), u64::from(MOST_RATE)) as u32;
	}

	/// How long `parts` take at the rate.
	fn time_for(&self, parts: usize) -> Micros {
		parts as u64 * PART_SIZE as u64 * SECOND / u64::from(self.rate)
	}

	/// How long to wait with nothing coming before an ask is over: twice the
	/// round trip, and a few parts' time.
	fn silence(&self) -> Micros {
		(2 * self.rtt.max(self.least_rtt) + self.time_for(4)).clamp(LEAST_SILENCE, MOST_SILENCE)
	}

	/// The most parts to ask for at once: what comes in a couple of round
	/// trips, so the rate is seen again soon.
	fn most_parts(&self) -> usize {
		let time = (2 * self.least_rtt).max(LEAST_ASK_TIME);
		let parts = u64::from(self.rate) * time / SECOND / PART_SIZE as u64;
		let parts = match self.startup {
			true => (parts as usize).min(FIRST_ASK << self.seen),
			false => parts as usize,
		};
		parts.clamp(LEAST_ASK, usize::from(MAX_ASKED))
	}

	/// The most packets to be sent back to back.
	fn burst(&self) -> u16 {
		let packets = u64::from(self.rate) * BURST_TIME / SECOND / MAX_PACKET_SIZE as u64;
		packets.clamp(1, u64::from(MOST_BURST)) as u16
	}
}

#[derive(Clone, Copy)]
struct Peer {
	on: bool,
	outbound: bool,
	/// Which connection of this slot: a new one for each.
	epoch: u16,
	/// Its challenge, for what we send it.
	challenge: [u8; 16],
	link: Link,
	/// Its asks out, for blocks and units, or `NOBODY`.
	asks: [u16; ASKS_EACH],
	/// Not asked again before this, after asks it didn't answer.
	quiet_until: Micros,
	backoff: Micros,
	/// When a part last came from it.
	heard_at: Micros,
	/// The block, and list of it, its `TIP` said.
	backs: Option<(u16, u8)>,
}

impl Peer {
	const OFF: Self = Self {
		on: false,
		outbound: false,
		epoch: 0,
		challenge: [0; 16],
		link: Link::FIRST,
		asks: [NOBODY; ASKS_EACH],
		quiet_until: 0,
		backoff: 0,
		heard_at: 0,
		backs: None,
	};

	fn who(&self, peer: usize) -> Who {
		Who::new(peer, self.epoch)
	}

	fn asks_out(&self) -> usize {
		self.asks.iter().filter(|&&a| a != NOBODY).count()
	}
}

/// A `GET_BLOCK` out.
#[derive(Clone, Copy)]
struct Ask {
	live: bool,
	/// A new one each time the slot is used, for the ID.
	generation: u32,
	/// Which ask it is of all: the peer sends its asks in this order.
	order: u64,
	id: [u8; 16],
	peer: u16,
	room: u16,
	runs: [Run; MAX_RUNS],
	len: u8,
	/// Parts asked for, and parts that came for it.
	asked: u16,
	got: u16,
	/// The rate it was asked at.
	rate: u32,
	sent: Micros,
	/// When it could first have begun coming: when it was sent, or when the
	/// ask before it to the same peer was over.
	since: Micros,
	first_at: Option<Micros>,
	last_at: Micros,
	/// Bytes that came after the first part: for the rate.
	bytes: u64,
	/// No other ask was out to the peer: its round trip is one.
	alone: bool,
	/// Of leaves or a file: a peer sends those after all else it's asked
	/// for ([`crate::serve`]).
	last: bool,
}

impl Ask {
	const NONE: Self = Self {
		live: false,
		generation: 0,
		order: 0,
		id: [0; 16],
		peer: NOBODY,
		room: 0,
		runs: [Run { first: 0, count: 0 }; MAX_RUNS],
		len: 0,
		asked: 0,
		got: 0,
		rate: 0,
		sent: 0,
		since: 0,
		first_at: None,
		last_at: 0,
		bytes: 0,
		alone: false,
		last: false,
	};

	fn runs(&self) -> &[Run] {
		&self.runs[..usize::from(self.len)]
	}

	fn has(&self, part: u16) -> bool {
		self.runs()
			.iter()
			.any(|run| (run.first..run.first + run.count).contains(&part))
	}

	fn parts(&self) -> impl Iterator<Item = usize> + '_ {
		self.runs()
			.iter()
			.flat_map(|run| usize::from(run.first)..usize::from(run.first + run.count))
	}

	/// Its last part, of a block of `count` parts.
	fn last(&self, count: u16) -> u16 {
		let run = self.runs()[usize::from(self.len) - 1];
		(run.first + run.count - 1).min(count.saturating_sub(1))
	}
}

/// A list of section hashes a peer said a block has.
#[derive(Clone, Copy)]
struct List {
	hashes: [SectionHash; MAX_SECTIONS],
	len: usize,
	/// Peers that back it: all of them, and outbound.
	backers: u16,
	outbound: u16,
	order: u64,
	failed: bool,
}

impl List {
	const NONE: Self = Self {
		hashes: [[0; packet::SECTION_HASH]; MAX_SECTIONS],
		len: 0,
		backers: 0,
		outbound: 0,
		order: 0,
		failed: false,
	};

	fn hashes(&self) -> &[SectionHash] {
		&self.hashes[..packet::sections_of(self.len)]
	}
}

/// A block wanted, or a batch of headers.
#[derive(Clone, Copy)]
struct Want {
	live: bool,
	asked: Asked,
	/// The block's id and height; or the tip's id, and the batch's first
	/// height.
	id: Hash,
	height: u32,
	/// How many bytes it is, if that's known: a batch's.
	len: usize,
	order: u64,
	lists: [List; LISTS],
	lists_len: u8,
}

impl Want {
	const NONE: Self = Self {
		live: false,
		asked: Asked::Block,
		id: [0; 32],
		height: 0,
		len: 0,
		order: 0,
		lists: [List::NONE; LISTS],
		lists_len: 0,
	};
}

/// A section that didn't match, of parts from several peers: kept until a
/// copy that matches says whose parts were false.
struct Doubt {
	live: bool,
	section: usize,
	bytes: Vec<u8>,
	from: [Who; SPAN],
}

/// Where a block is put together.
struct Room {
	live: bool,
	want: u16,
	/// The list it's fetched against, or `NO_LIST`.
	list: u8,
	/// Its bytes: a block's own; a unit's in chunks of the pool, those
	/// taken in order (`chunks`), for the parts they hold.
	bytes: Vec<u8>,
	chunks: Vec<u16>,
	pooled: bool,
	/// The most bytes it may hold.
	most: usize,
	/// The bytes of each part but the last.
	size: usize,
	/// Its length and parts: 0 until known, for a block with no list.
	len: usize,
	count: u16,
	got: Bits,
	/// Asks out for each part.
	asked: Vec<u8>,
	from: Vec<Who>,
	/// Sections that matched their hash; sections to be asked whole of one
	/// peer.
	verified: u64,
	whole_from_one: u64,
	doubt: Doubt,
	/// For a block with no list: the peer it's asked of.
	solo: u16,
	/// Its asks out.
	out: u16,
}

impl Room {
	/// A room for a block, of `block_bytes::MOST`.
	fn block() -> Self {
		// Written all over now, so the memory is the node's from the start.
		let bytes = touch::zeros(block_bytes::MOST);
		let doubt = touch::zeros(SECTION_SIZE);
		Self::of(bytes, Vec::new(), false, block_bytes::MOST, PARTS, doubt)
	}

	/// A room for a unit: its bytes in the pool. (It has no list, so no
	/// section is doubted.)
	fn unit() -> Self {
		let chunks = Vec::with_capacity(UNIT_CHUNKS);
		Self::of(
			Vec::new(),
			chunks,
			true,
			state_unit::MOST,
			UNIT_PARTS,
			Vec::new(),
		)
	}

	fn of(
		bytes: Vec<u8>,
		chunks: Vec<u16>,
		pooled: bool,
		most: usize,
		parts: usize,
		doubt: Vec<u8>,
	) -> Self {
		Self {
			live: false,
			want: 0,
			list: NO_LIST,
			bytes,
			chunks,
			pooled,
			most,
			size: PART_SIZE,
			len: 0,
			count: 0,
			got: Bits::NONE,
			asked: vec![0; parts],
			from: vec![Who::NOBODY; parts],
			verified: 0,
			whole_from_one: 0,
			doubt: Doubt {
				live: false,
				section: 0,
				bytes: doubt,
				from: [Who::NOBODY; SPAN],
			},
			solo: NOBODY,
			out: 0,
		}
	}

	/// Empty, for the want `want`, of the list `list` of `len` bytes (0 if
	/// not known), in parts of `size`.
	fn begin(&mut self, want: u16, list: u8, len: usize, size: usize) {
		self.live = true;
		self.want = want;
		self.list = list;
		self.size = size;
		self.clear(len);
	}

	fn clear(&mut self, len: usize) {
		self.len = len;
		self.count = len.div_ceil(self.size) as u16;
		self.got = Bits::NONE;
		self.asked.fill(0);
		self.from.fill(Who::NOBODY);
		self.verified = 0;
		self.whole_from_one = 0;
		self.doubt.live = false;
		self.solo = NOBODY;
	}

	fn parts_of_section(&self, section: usize) -> Range<usize> {
		section * SPAN..((section + 1) * SPAN).min(usize::from(self.count))
	}

	fn bytes_of_section(&self, section: usize) -> Range<usize> {
		section * SECTION_SIZE..((section + 1) * SECTION_SIZE).min(self.len)
	}

	fn bytes_of_part(&self, part: usize) -> Range<usize> {
		part * self.size..((part + 1) * self.size).min(self.len)
	}

	fn sections(&self) -> usize {
		usize::from(self.count).div_ceil(SPAN)
	}

	/// The parts it has bytes for: a unit's, its chunks' (but no more than
	/// a unit has: its last chunk may be more than its last parts).
	fn held(&self) -> usize {
		match self.pooled {
			true => (self.chunks.len() * CHUNK_PARTS).min(self.asked.len()),
			false => self.asked.len(),
		}
	}
}

/// Parts picked for an ask: runs, rising, none touching the next.
struct Pick {
	runs: [Run; MAX_RUNS],
	len: usize,
	parts: usize,
}

impl Pick {
	fn new() -> Self {
		Self {
			runs: [Run::default(); MAX_RUNS],
			len: 0,
			parts: 0,
		}
	}

	/// Adds `part`, above all before it: false if it would take a run more
	/// than there's room for.
	fn add(&mut self, part: usize) -> bool {
		let part = part as u16;
		if let Some(run) = self.runs[..self.len].last_mut()
			&& run.first + run.count == part
		{
			run.count += 1;
		} else if self.len < MAX_RUNS {
			self.runs[self.len] = Run {
				first: part,
				count: 1,
			};
			self.len += 1;
		} else {
			return false;
		}
		self.parts += 1;
		true
	}
}

/// How an ask came to be over.
#[derive(Clone, Copy, PartialEq, Eq)]
enum End {
	/// Its last part came.
	Done,
	/// Nothing came for too long.
	Silent,
	/// The peer is gone, or doesn't have the block, or the room is gone.
	Dropped,
}

/// What each peer said of having `id`'s pieces: [`HAS`], [`LACKS`] or
/// neither.
struct Source {
	id: Hash,
	said: Vec<u8>,
}

/// Fetching blocks; see the module's doc.
pub struct Fetch {
	sizes: Sizes,
	/// For request IDs: so nobody else can guess them.
	key: [u8; 32],
	peers: Vec<Peer>,
	asks: Vec<Ask>,
	wants: Vec<Want>,
	rooms: Vec<Room>,
	/// For each block wanted, a bit for each peer that said it hasn't it.
	refused: Vec<u64>,
	order: u64,
	/// Where to look for a free ask first, for blocks and for units: round,
	/// so an ID isn't soon made again for the same slot. Asks for blocks
	/// are the first `block_asks`, for units the rest.
	next_ask: [usize; 2],
	block_asks: usize,
	/// Whether an ask was over since the wake was last reckoned.
	over: bool,
	/// Parts of batches of headers that have come, in all.
	headers_came: u64,
	/// Units' bytes, and its chunks not taken.
	pool: Vec<u8>,
	free_chunks: Vec<u16>,
	/// Parts a unit is about, as they've come: what one of unknown length
	/// is taken to be.
	unit_parts: usize,
	/// A whole unit, its chunks put together.
	whole: Vec<u8>,
	/// For each want, whether it has a room for units: room to work in.
	has_unit: Vec<bool>,
	/// The peers connected, in order.
	online: Vec<u16>,
	/// For each peer, for each of [`KINDS`], whether it was found not ready
	/// this poll.
	unready: Vec<u64>,
	/// Who has the things pieces are fetched of.
	sources: Vec<Source>,
	/// Room to work in.
	crew: Vec<u16>,
	queue: Vec<u16>,
	packet: [u8; MAX_PACKET_SIZE],
}

impl Fetch {
	/// Room for `sizes`, and request IDs made with the secret `key`.
	pub fn new(sizes: Sizes, key: [u8; 32]) -> Self {
		assert!(sizes.rooms >= 1 && sizes.crew >= 1, "no rooms or crew");
		assert!(
			sizes.peers < usize::from(NOBODY) && sizes.wants < usize::from(NOBODY),
			"too many to tell apart"
		);
		assert!(
			sizes.rooms + UNIT_ROOMS < usize::from(NOBODY),
			"too many rooms"
		);
		let words = sizes.peers.div_ceil(64);
		// An ask's ID says which it is in 16 bits.
		let asks = sizes.peers * ASKS + ALL_UNIT_ASKS;
		assert!(asks <= 1 << 16, "too many asks to tell apart");
		let pool = touch::zeros(POOL_CHUNKS * CHUNK);
		let whole = touch::zeros(state_unit::MOST);
		Self {
			sizes,
			key,
			peers: vec![Peer::OFF; sizes.peers],
			asks: vec![Ask::NONE; asks],
			wants: vec![Want::NONE; sizes.wants],
			rooms: ((0..sizes.rooms).map(|_| Room::block()))
				.chain((0..UNIT_ROOMS).map(|_| Room::unit()))
				.collect(),
			refused: vec![0; sizes.wants * words],
			order: 0,
			next_ask: [0; 2],
			block_asks: sizes.peers * ASKS,
			over: false,
			headers_came: 0,
			pool,
			free_chunks: (0..POOL_CHUNKS as u16).rev().collect(),
			unit_parts: FIRST_UNIT_PARTS,
			whole,
			has_unit: vec![false; sizes.wants],
			online: Vec::with_capacity(sizes.peers),
			unready: vec![0; (KINDS * sizes.peers).div_ceil(64)],
			sources: (0..SOURCES)
				.map(|_| Source {
					id: [0; 32],
					said: vec![0; sizes.peers],
				})
				.collect(),
			crew: Vec::with_capacity(sizes.peers),
			queue: Vec::with_capacity(sizes.wants),
			packet: [0; MAX_PACKET_SIZE],
		}
	}

	/// The peer `peer` is connected, with the challenge to send it,
	/// whether we dialed it, and its round trip as far as it's known.
	pub fn connect(&mut self, peer: usize, challenge: [u8; 16], outbound: bool, rtt: Micros) {
		self.disconnect(peer);
		let slot = &mut self.peers[peer];
		*slot = Peer {
			on: true,
			outbound,
			epoch: slot.epoch.wrapping_add(1),
			challenge,
			link: Link::new(rtt),
			..Peer::OFF
		};
		// What the slot's last peer said it hasn't, this one may have.
		let words = self.sizes.peers.div_ceil(64);
		for word in self.refused.iter_mut().skip(peer / 64).step_by(words) {
			*word &= !(1 << (peer % 64));
		}
		for source in &mut self.sources {
			source.said[peer] = 0;
		}
		let at = self.online.partition_point(|&p| usize::from(p) < peer);
		self.online.insert(at, peer as u16);
	}

	/// The peer `peer` is gone.
	pub fn disconnect(&mut self, peer: usize) {
		for at in 0..ASKS_EACH {
			let ask = self.peers[peer].asks[at];
			if ask != NOBODY {
				self.end_ask(usize::from(ask), 0, End::Dropped);
			}
		}
		self.unback(peer);
		self.peers[peer].on = false;
		self.online.retain(|&p| usize::from(p) != peer);
	}

	/// The peer `peer` sent the `TIP` `tip`, of a block we don't have, its
	/// work checked: it's wanted, and the peer backs its list. False if
	/// there's no room for it: too many blocks wanted, or lists of it.
	pub fn offer(&mut self, peer: usize, tip: &Tip) -> bool {
		if !self.peers[peer].on {
			return false;
		}
		let Some(w) = self.want_of(Asked::Block, &tip.header.id(), tip.header.height, 0) else {
			return false;
		};
		let want = &mut self.wants[w];
		let lists = usize::from(want.lists_len);
		let found = want.lists[..lists]
			.iter()
			.position(|list| list.len == tip.len && list.hashes() == tip.hashes);
		let l = match found {
			Some(l) => l,
			None if lists < LISTS => {
				let list = &mut want.lists[lists];
				*list = List::NONE;
				list.len = tip.len;
				list.hashes[..tip.hashes.len()].copy_from_slice(tip.hashes);
				self.order += 1;
				list.order = self.order;
				want.lists_len += 1;
				lists
			}
			None => return false,
		};
		self.unback(peer);
		let list = &mut self.wants[w].lists[l];
		list.backers += 1;
		list.outbound += u16::from(self.peers[peer].outbound);
		self.peers[peer].backs = Some((w as u16, l as u8));
		true
	}

	/// The block `id`, at `height`, is wanted, with no list: say, one a
	/// branch needs. It's asked of the connected peers one at a time.
	/// False if there's no room for it.
	pub fn want(&mut self, id: &Hash, height: u32) -> bool {
		self.want_of(Asked::Block, id, height, 0).is_some()
	}

	/// The batch of headers from `first` of the chain to the tip `tip`, of
	/// `headers` headers ([`packet::batch_of`]), is wanted. False if there's
	/// no room for it.
	pub fn want_headers(&mut self, tip: &Hash, first: u32, headers: u32) -> bool {
		let len = headers as usize * crate::header::BYTES;
		assert!(
			first.is_multiple_of(packet::BATCH) && (1..=packet::BATCH).contains(&headers),
			"a batch"
		);
		self.want_of(Asked::Headers, tip, first, len).is_some()
	}

	/// The unit `unit` of the state at the sync point `point` is wanted.
	/// False if there's no room for it.
	pub fn want_unit(&mut self, point: &Hash, unit: Unit) -> bool {
		let (asked, index) = state_ask(unit);
		self.want_of(asked, point, index, 0).is_some()
	}

	/// Whether the unit `unit` of the state at `point` is wanted.
	pub fn wanted_unit(&self, point: &Hash, unit: Unit) -> bool {
		let (asked, index) = state_ask(unit);
		self.find_want(asked, point, index).is_some()
	}

	/// No unit of the state at the sync point `point` is wanted any more.
	pub fn forget_units(&mut self, point: &Hash) {
		for w in 0..self.wants.len() {
			let want = &self.wants[w];
			if want.live && matches!(want.asked, Asked::State(_)) && want.id == *point {
				self.drop_want(w);
			}
		}
	}

	/// The piece `asked` ([`Asked::Leaves`] or [`Asked::File`]) of `id`, of
	/// `len` bytes (0 if that's not known), is wanted. False if there's no
	/// room for it.
	pub fn want_piece(&mut self, asked: Asked, id: &Hash, len: usize) -> bool {
		assert!(kind_of(asked) == 2 && len <= state_unit::MOST, "a piece");
		if self.want_of(asked, id, 0, len).is_none() {
			return false;
		}
		if self.source(id).is_none() {
			// In place of one nothing's wanted of.
			let idle = |source: &Source| {
				let mut wants = self.wants.iter().filter(|want| want.live);
				!wants.any(|want| want.id == source.id)
			};
			if let Some(s) = self.sources.iter().position(idle) {
				let source = &mut self.sources[s];
				source.id = *id;
				source.said.fill(0);
			}
		}
		true
	}

	fn source(&self, id: &Hash) -> Option<usize> {
		self.sources.iter().position(|source| source.id == *id)
	}

	/// The piece `asked` of `id` isn't wanted any more.
	pub fn forget_piece(&mut self, asked: Asked, id: &Hash) {
		if let Some(w) = self.find_want(asked, id, 0) {
			self.drop_want(w);
		}
	}

	/// Whether every peer there is said it hasn't the piece `asked` of `id`.
	pub fn is_lacking(&self, asked: Asked, id: &Hash) -> bool {
		self.find_want(asked, id, 0).is_some_and(|w| {
			let mut online = self.online.iter();
			online.all(|&peer| self.refused(w, usize::from(peer)))
		})
	}

	/// The pieces wanted of `id` are asked again of those that said they
	/// haven't them.
	pub fn ask_again(&mut self, id: &Hash) {
		let words = self.sizes.peers.div_ceil(64);
		for (w, want) in self.wants.iter().enumerate() {
			if want.live && want.id == *id && kind_of(want.asked) == 2 {
				self.refused[w * words..(w + 1) * words].fill(0);
			}
		}
		if let Some(s) = self.source(id) {
			self.sources[s].said.fill(0);
		}
	}

	/// `peer` says it has pieces of `id`: it's asked for them.
	pub fn has_pieces(&mut self, id: &Hash, peer: usize) {
		let words = self.sizes.peers.div_ceil(64);
		for (w, want) in self.wants.iter().enumerate() {
			if want.live && want.id == *id && kind_of(want.asked) == 2 {
				self.refused[w * words + peer / 64] &= !(1 << (peer % 64));
			}
		}
		if let Some(s) = self.source(id) {
			self.sources[s].said[peer] = HAS;
		}
	}

	/// The block `id` isn't wanted any more.
	pub fn forget(&mut self, id: &Hash) {
		if let Some(w) = self.find_want(Asked::Block, id, 0) {
			self.drop_want(w);
		}
	}

	/// No batch of the chain to the tip `tip` is wanted any more.
	pub fn forget_headers(&mut self, tip: &Hash) {
		for w in 0..self.wants.len() {
			let want = &self.wants[w];
			if want.live && want.asked == Asked::Headers && want.id == *tip {
				self.drop_want(w);
			}
		}
	}

	/// Whether the block `id` is wanted.
	pub fn wanted(&self, id: &Hash) -> bool {
		self.find_want(Asked::Block, id, 0).is_some()
	}

	/// Whether the batch from `first` of the chain to `tip` is wanted.
	pub fn wanted_headers(&self, tip: &Hash, first: u32) -> bool {
		self.find_want(Asked::Headers, tip, first).is_some()
	}

	/// How many parts of batches of headers have come, in all: while that grows,
	/// some are coming.
	pub fn headers_came(&self) -> u64 {
		self.headers_came
	}

	/// Whether every peer connected has said it isn't on the chain to `tip`, asked
	/// for a batch of its headers. (Not if none is connected.)
	pub fn nobody_has_headers(&self, tip: &Hash) -> bool {
		let nobody = |w: usize| (self.online.iter()).all(|&p| self.refused(w, usize::from(p)));
		let its = |want: &Want| want.live && want.asked == Asked::Headers && want.id == *tip;
		!self.online.is_empty()
			&& (self.wants.iter().enumerate()).any(|(w, want)| its(want) && nobody(w))
	}

	/// A `BLOCK_FRAGMENT` or `HEADERS` from `peer`, its header `header`
	/// parsed. Returns whether to [`poll`](Self::poll) soon: an ask is over,
	/// or a section, block or batch was checked.
	pub fn fragment(
		&mut self,
		peer: usize,
		header: &Header,
		packet: &[u8],
		now: Micros,
		net: &mut impl Net,
	) -> bool {
		let Some(a) = self.ask_of(peer, &header.id) else {
			return false;
		};
		let Some(bytes) = packet::fragment_bytes(header, packet) else {
			return false;
		};
		if !self.asks[a].has(header.seq) {
			return false;
		}
		let r = usize::from(self.asks[a].room);
		let asked = self.wants[usize::from(self.rooms[r].want)].asked;
		if header.kind != asked.parts() {
			return false;
		}
		let seq = usize::from(header.seq);
		let room = &mut self.rooms[r];
		if room.count == 0 {
			// A block with no list, or a unit: its first part says how many.
			if usize::from(header.count) > room.asked.len() {
				return false;
			}
			room.count = header.count;
			if room.pooled {
				// What a unit is about, a quarter this one; and chunks it
				// hasn't parts for given back.
				let count = usize::from(header.count);
				if kind_of(asked) == 1 {
					self.unit_parts = (3 * self.unit_parts + count).div_ceil(4);
				}
				self.release(r, count);
			}
		} else if header.count != room.count {
			return false;
		}
		let room = &mut self.rooms[r];
		if header.seq + 1 == header.count {
			let len = seq * room.size + bytes.len();
			if len > room.most || (room.len != 0 && len != room.len) {
				return false;
			}
			room.len = len;
		}
		let count = room.count;
		let mut changed = self.count_part(a, peer, header.seq, count, bytes.len(), now);

		let room = &mut self.rooms[r];
		if room.got.get(seq) {
			return changed;
		}
		match room.pooled {
			false => {
				let at = seq * room.size;
				room.bytes[at..at + bytes.len()].copy_from_slice(bytes);
			}
			true => {
				// Only parts it has chunks for are asked.
				let Some(&chunk) = room.chunks.get(seq / CHUNK_PARTS) else {
					return changed;
				};
				let at = usize::from(chunk) * CHUNK + seq % CHUNK_PARTS * PART_SIZE;
				self.pool[at..at + bytes.len()].copy_from_slice(bytes);
			}
		}
		room.got.set(seq);
		room.from[seq] = self.peers[peer].who(peer);
		self.headers_came += u64::from(asked == Asked::Headers);
		let room = &self.rooms[r];
		if room.list != NO_LIST {
			changed |= self.check_section(r, seq / SPAN, net);
		}
		// A section matched may have made the other room whole, as well.
		let sibling = self.sibling(r);
		changed |= self.check_whole(r, net);
		if let Some(other) = sibling {
			changed |= self.check_whole(other, net);
		}
		changed
	}

	/// A part `seq` of `len` bytes came for the live ask `a` from `peer`:
	/// it's counted, and the ask is over with its last part. And any ask to
	/// the peer before it, as the peer sends its asks in turn. Returns
	/// whether an ask is over.
	fn count_part(
		&mut self,
		a: usize,
		peer: usize,
		seq: u16,
		count: u16,
		len: usize,
		now: Micros,
	) -> bool {
		let mut changed = false;
		self.peers[peer].heard_at = now;
		let ask = &mut self.asks[a];
		ask.got += 1;
		ask.last_at = now;
		match ask.first_at {
			None => {
				ask.first_at = Some(now);
				if ask.alone {
					let rtt = now.saturating_sub(ask.sent);
					self.peers[peer].link.round_trip(rtt, now);
				}
			}
			Some(_) => ask.bytes += len as u64,
		}
		if ask.got == 1 {
			let (order, last) = (ask.order, ask.last);
			let link = &self.peers[peer].link;
			let two_trips = 2 * link.rtt.max(link.least_rtt);
			for slot in 0..ASKS_EACH {
				let before = self.peers[peer].asks[slot];
				if before != NOBODY && usize::from(before) != a {
					let before = usize::from(before);
					// (Leaves and files come after all else the peer has been
					// asked for: but those on their way as a block's asked for
					// come before it.)
					let before_ask = &self.asks[before];
					let is_before = match (before_ask.last, last) {
						(true, false) => false,
						(false, true) if before_ask.order > order => {
							now >= before_ask.sent + two_trips
						}
						_ => before_ask.order < order,
					};
					if is_before {
						self.end_ask(before, now, End::Done);
						changed = true;
					}
				}
			}
		}
		if seq == self.asks[a].last(count) {
			self.end_ask(a, now, End::Done);
			changed = true;
		}
		changed
	}

	/// The peer `peer` says its tip is the block `tip`, at `height`; and that's of our
	/// chain if `ours`. What it said it hasn't of the chain there it may have by now, as
	/// a node on its way from one chain to another has neither's: so it's asked again,
	/// for that block and for headers to it; and for those below it, if it's ours.
	pub fn is_at(&mut self, peer: usize, (tip, height): (&Hash, u32), ours: bool) {
		let words = self.sizes.peers.div_ceil(64);
		for (w, want) in self.wants.iter().enumerate() {
			let may_have = match want.asked {
				Asked::Block => want.id == *tip || (ours && want.height <= height),
				Asked::Headers => want.id == *tip,
				_ => false,
			};
			if want.live && may_have {
				self.refused[w * words + peer / 64] &= !(1 << (peer % 64));
			}
		}
	}

	/// A `NO_BLOCK` from `peer`, with the request ID `id`: it hasn't the
	/// block, and isn't asked for it again, unless it may have it by now
	/// ([`Fetch::is_at`]). Returns whether to poll soon.
	pub fn no_block(&mut self, peer: usize, id: &[u8; 16], now: Micros) -> bool {
		let Some(a) = self.ask_of(peer, id) else {
			return false;
		};
		let r = usize::from(self.asks[a].room);
		let w = usize::from(self.rooms[r].want);
		self.refuse(w, peer);
		let want = &self.wants[w];
		if kind_of(want.asked) == 2
			&& let Some(s) = self.source(&want.id)
		{
			self.sources[s].said[peer] = LACKS;
		}
		self.end_ask(a, now, End::Dropped);
		let room = &mut self.rooms[r];
		if room.solo == peer as u16 {
			room.solo = NOBODY;
		}
		true
	}

	/// Does what's due at `now`: asks that are over, rooms for blocks
	/// wanted, and asks to send. Returns when to be called again at the
	/// latest.
	pub fn poll(&mut self, now: Micros, net: &mut impl Net) -> Micros {
		let mut wake = now + SECOND;
		self.over = false;
		for a in 0..self.asks.len() {
			let ask = &self.asks[a];
			if !ask.live {
				continue;
			}
			let due = self.due(ask);
			if now >= due {
				self.end_ask(a, now, End::Silent);
			} else {
				wake = wake.min(due);
			}
		}
		self.give_rooms();
		self.unready.fill(0);
		for r in 0..self.rooms.len() {
			// A batch told to wait is told again.
			self.check_whole(r, net);
			if self.rooms[r].live {
				self.ask_for(r, now, net, &mut wake);
			}
		}
		// Those after an ask that's over are now waited for.
		if self.over {
			for ask in self.asks.iter().filter(|ask| ask.live) {
				wake = wake.min(self.due(ask));
			}
		}
		wake
	}

	/// When the ask `ask` is over if nothing comes for it. Never while an
	/// ask to the same peer before it is out: the peer sends them in turn,
	/// and one lost is over when a part of the next comes.
	fn due(&self, ask: &Ask) -> Micros {
		let p = &self.peers[usize::from(ask.peer)];
		let behind = p.asks.iter().filter(|&&a| a != NOBODY).any(|&a| {
			let other = &self.asks[usize::from(a)];
			match (other.last, ask.last) {
				// Leaves and files come after all else, asked before or since.
				(false, true) => true,
				(true, false) => false,
				_ => ask.first_at.is_none() && other.order < ask.order,
			}
		});
		if behind {
			return Micros::MAX;
		}
		let link = &p.link;
		match ask.first_at {
			Some(_) if ask.last => ask.last_at.max(ask.since) + link.silence(),
			Some(_) => ask.last_at + link.silence(),
			// Its first part is due a round trip after it was sent, or soon
			// after the ask before it is over, which ever is later: if it
			// hasn't come, the ask was lost.
			None => {
				let after = ask.since + link.time_for(8) + LEAST_SILENCE;
				let rtt = ask.sent + 2 * link.rtt.max(link.least_rtt);
				after.max(rtt).min(ask.since + MOST_SILENCE)
			}
		}
	}

	/// The want of the block `id`; or of the batch from `height` of the
	/// chain to `id`.
	fn find_want(&self, asked: Asked, id: &Hash, height: u32) -> Option<usize> {
		self.wants.iter().position(|want| {
			want.live
				&& want.asked == asked
				&& want.id == *id
				&& (asked == Asked::Block || want.height == height)
		})
	}

	/// The want's slot, made if it isn't wanted yet.
	fn want_of(&mut self, asked: Asked, id: &Hash, height: u32, len: usize) -> Option<usize> {
		if let Some(w) = self.find_want(asked, id, height) {
			return Some(w);
		}
		let w = self.wants.iter().position(|want| !want.live)?;
		self.order += 1;
		self.wants[w] = Want {
			live: true,
			asked,
			id: *id,
			height,
			len,
			order: self.order,
			..Want::NONE
		};
		let words = self.sizes.peers.div_ceil(64);
		self.refused[w * words..(w + 1) * words].fill(0);
		Some(w)
	}

	fn drop_want(&mut self, w: usize) {
		for r in 0..self.rooms.len() {
			if self.rooms[r].live && usize::from(self.rooms[r].want) == w {
				self.free_room(r);
			}
		}
		for peer in 0..self.peers.len() {
			if self.peers[peer]
				.backs
				.is_some_and(|(at, _)| usize::from(at) == w)
			{
				self.unback(peer);
			}
		}
		self.wants[w].live = false;
	}

	fn unback(&mut self, peer: usize) {
		if let Some((w, l)) = self.peers[peer].backs.take() {
			let list = &mut self.wants[usize::from(w)].lists[usize::from(l)];
			list.backers -= 1;
			list.outbound -= u16::from(self.peers[peer].outbound);
		}
	}

	fn refuse(&mut self, w: usize, peer: usize) {
		let words = self.sizes.peers.div_ceil(64);
		self.refused[w * words + peer / 64] |= 1 << (peer % 64);
	}

	fn refused(&self, w: usize, peer: usize) -> bool {
		let words = self.sizes.peers.div_ceil(64);
		self.refused[w * words + peer / 64] >> (peer % 64) & 1 == 1
	}

	/// Which ask an ID from `peer` is, if any: the first two bytes say
	/// which, and the rest must be what was sent.
	fn ask_of(&self, peer: usize, id: &[u8; 16]) -> Option<usize> {
		let a = usize::from(u16::from_le_bytes([id[0], id[1]]));
		let ask = self.asks.get(a)?;
		(ask.live && ask.id == *id && usize::from(ask.peer) == peer).then_some(a)
	}

	/// The ID of the ask `a`, its `generation`th: which ask, then what only
	/// the key makes.
	fn id_of(&self, a: usize, generation: u32) -> [u8; 16] {
		let mut what = [0; 8];
		what[..4].copy_from_slice(&(a as u32).to_le_bytes());
		what[4..].copy_from_slice(&generation.to_le_bytes());
		let made = blake3::keyed_hash(&self.key, &what);
		let mut id = [0; 16];
		id[..2].copy_from_slice(&(a as u16).to_le_bytes());
		id[2..].copy_from_slice(&made[..14]);
		id
	}

	fn end_ask(&mut self, a: usize, now: Micros, end: End) {
		let ask = self.asks[a];
		if !ask.live {
			return;
		}
		self.asks[a].live = false;
		self.over = true;
		let r = usize::from(ask.room);
		self.rooms[r].out -= 1;
		for part in ask.parts() {
			let asked = &mut self.rooms[r].asked[part];
			*asked = asked.saturating_sub(1);
		}
		let peer = usize::from(ask.peer);
		let p = &mut self.peers[peer];
		for slot in &mut p.asks {
			if usize::from(*slot) == a {
				*slot = NOBODY;
			} else if *slot != NOBODY {
				// The next ask to it begins coming now.
				let next = &mut self.asks[usize::from(*slot)];
				next.since = next.since.max(now);
			}
		}
		if end == End::Dropped {
			return;
		}
		if ask.got == 0 {
			// Lost on the way, if the peer had been heard from lately as it was
			// asked; otherwise it's asked again after longer each time.
			if end == End::Done || ask.sent < p.heard_at + p.link.silence() {
				return;
			}
			p.backoff = (p.backoff * 2).clamp(FIRST_BACKOFF, MOST_BACKOFF);
			p.quiet_until = now + p.backoff;
			let room = &mut self.rooms[r];
			if room.solo == ask.peer {
				room.solo = NOBODY;
			}
			return;
		}
		p.backoff = 0;
		if ask.got >= 2 {
			let first = ask.first_at.unwrap_or(ask.last_at);
			let took = ask.last_at - first;
			let came = match took {
				0 => u64::from(ask.rate),
				took => ask.bytes * SECOND / took,
			};
			p.link.delivered(came, ask.rate);
		}
	}

	/// Gives rooms to blocks wanted, the first wanted first: the top two
	/// lists of each, or one for a block with no list.
	fn give_rooms(&mut self) {
		self.queue.clear();
		for (w, want) in self.wants.iter().enumerate() {
			if want.live {
				self.queue.push(w as u16);
			}
		}
		let wants = &self.wants;
		self.queue
			.sort_unstable_by_key(|&w| wants[usize::from(w)].order);
		// A unit of the state in a room for units, anything else in a
		// block's. A unit has one room, so one that has it is passed over:
		// there are many, so they aren't each looked for.
		let blocks = self.sizes.rooms;
		let unit_rooms = blocks..self.rooms.len();
		self.has_unit.fill(false);
		for room in self.rooms[unit_rooms.clone()]
			.iter()
			.filter(|room| room.live)
		{
			self.has_unit[usize::from(room.want)] = true;
		}
		// Rooms of each kind all taken.
		let mut full = [false; 2];
		for q in 0..self.queue.len() {
			let w = usize::from(self.queue[q]);
			let units = kind_of(self.wants[w].asked) != 0;
			if full[usize::from(units)] || (units && self.has_unit[w]) {
				continue;
			}
			let mut has = 0;
			let mut taken = [NO_LIST; ROOMS_A_BLOCK];
			if !units {
				for room in self.rooms[..blocks].iter().filter(|room| room.live) {
					if usize::from(room.want) == w && has < ROOMS_A_BLOCK {
						taken[has] = room.list;
						has += 1;
					}
				}
			}
			let want = &self.wants[w];
			let mut ranked = [0u8; LISTS];
			let mut lists = 0;
			for (l, list) in want.lists[..usize::from(want.lists_len)].iter().enumerate() {
				if !list.failed && list.backers > 0 {
					ranked[lists] = l as u8;
					lists += 1;
				}
			}
			let ranked = &mut ranked[..lists];
			ranked.sort_unstable_by_key(|&l| {
				let list = &want.lists[usize::from(l)];
				(
					std::cmp::Reverse(list.backers),
					std::cmp::Reverse(list.outbound),
					list.order,
				)
			});
			// The top two lists; a block with none, a room with none.
			let mut targets = [NO_LIST; ROOMS_A_BLOCK];
			let mut count = usize::from(want.lists_len == 0);
			for &l in ranked.iter().take(ROOMS_A_BLOCK) {
				targets[count] = l;
				count += 1;
			}
			for &target in &targets[..count] {
				if has >= ROOMS_A_BLOCK || taken[..has].contains(&target) {
					continue;
				}
				let mut of_kind = if units { unit_rooms.clone() } else { 0..blocks };
				let Some(r) = of_kind.find(|&r| !self.rooms[r].live) else {
					full[usize::from(units)] = true;
					break;
				};
				let want = &self.wants[w];
				let len = match target {
					NO_LIST => want.len,
					l => want.lists[usize::from(l)].len,
				};
				let size = want.asked.part_size();
				self.rooms[r].begin(w as u16, target, len, size);
				taken[has] = target;
				has += 1;
			}
		}
	}

	fn free_room(&mut self, r: usize) {
		self.end_asks_of(r);
		self.release(r, 0);
		self.rooms[r].live = false;
	}

	/// Whether room `r` is a unit's, its bytes in the pool.
	fn pooled(&self, r: usize) -> bool {
		r >= self.sizes.rooms
	}

	/// The asks of room `r`'s kind: a unit's, or a block's.
	fn asks_of_kind(&self, r: usize) -> Range<usize> {
		match self.pooled(r) {
			true => self.block_asks..self.asks.len(),
			false => 0..self.block_asks,
		}
	}

	/// Room `r`'s asks out are let go.
	fn end_asks_of(&mut self, r: usize) {
		if self.rooms[r].out == 0 {
			return;
		}
		for a in self.asks_of_kind(r) {
			if self.asks[a].live && usize::from(self.asks[a].room) == r {
				self.end_ask(a, 0, End::Dropped);
			}
		}
	}

	/// Chunks of the pool for the parts of room `r` below `parts`, as far
	/// as there are chunks free. Returns how many of its parts have them.
	fn reserve(&mut self, r: usize, parts: usize) -> usize {
		let room = &mut self.rooms[r];
		let chunks = parts.div_ceil(CHUNK_PARTS).min(UNIT_CHUNKS);
		while room.chunks.len() < chunks {
			let Some(chunk) = self.free_chunks.pop() else {
				break;
			};
			room.chunks.push(chunk);
		}
		room.held()
	}

	/// Room `r`'s chunks given back, but those for its parts below `parts`.
	fn release(&mut self, r: usize, parts: usize) {
		let room = &mut self.rooms[r];
		while room.chunks.len() > parts.div_ceil(CHUNK_PARTS) {
			self.free_chunks.extend(room.chunks.pop());
		}
	}

	/// The other room of the same block, if any.
	fn sibling(&self, r: usize) -> Option<usize> {
		let want = self.rooms[r].want;
		(0..self.rooms.len())
			.find(|&other| other != r && self.rooms[other].live && self.rooms[other].want == want)
	}

	/// Whether the section `section` of room `r` has the same hash in its
	/// sibling `other`'s list.
	fn agrees(&self, r: usize, other: usize, section: usize) -> bool {
		let (a, b) = (&self.rooms[r], &self.rooms[other]);
		if a.list == NO_LIST || b.list == NO_LIST {
			return false;
		}
		let want = &self.wants[usize::from(a.want)];
		let (la, lb) = (
			&want.lists[usize::from(a.list)],
			&want.lists[usize::from(b.list)],
		);
		la.len == lb.len && la.hashes[section] == lb.hashes[section]
	}

	/// Checks the section `section` of room `r` if all its parts have
	/// come. Returns whether it was checked.
	fn check_section(&mut self, r: usize, section: usize, net: &mut impl Net) -> bool {
		let room = &self.rooms[r];
		let parts = room.parts_of_section(section);
		if room.verified >> section & 1 == 1 || !room.got.all(parts.clone()) {
			return false;
		}
		let list = &self.wants[usize::from(room.want)].lists[usize::from(room.list)];
		let hash = packet::section_hash(&room.bytes[room.bytes_of_section(section)]);
		if hash == list.hashes[section] {
			self.matched(r, section, net);
			return true;
		}
		let room = &mut self.rooms[r];
		let first = room.from[parts.start];
		let one = parts.clone().all(|part| room.from[part] == first);
		if !one && !room.doubt.live {
			let bytes = room.bytes_of_section(section);
			let len = bytes.len();
			room.doubt.bytes[..len].copy_from_slice(&room.bytes[bytes]);
			room.doubt.from[..parts.len()].copy_from_slice(&room.from[parts.clone()]);
			room.doubt.section = section;
			room.doubt.live = true;
		}
		for part in parts {
			room.got.unset(part);
			room.from[part] = Who::NOBODY;
		}
		if one {
			self.ban(first, net);
		} else {
			self.rooms[r].whole_from_one |= 1 << section;
		}
		true
	}

	/// The section `section` of room `r` matched: whoever's parts in the
	/// doubted copy differ is banned, and the room of the same block with
	/// the same hash for it gets it too.
	fn matched(&mut self, r: usize, section: usize, net: &mut impl Net) {
		let room = &mut self.rooms[r];
		room.verified |= 1 << section;
		room.whole_from_one &= !(1 << section);
		if room.doubt.live && room.doubt.section == section {
			room.doubt.live = false;
			let parts = room.parts_of_section(section);
			let start = section * SECTION_SIZE;
			let mut false_ = [Who::NOBODY; SPAN];
			for (at, part) in parts.enumerate() {
				let bytes = room.bytes_of_part(part);
				let doubted = bytes.start - start..bytes.end - start;
				if room.doubt.bytes[doubted] != room.bytes[bytes] {
					false_[at] = room.doubt.from[at];
				}
			}
			for who in false_ {
				self.ban(who, net);
			}
		}
		let Some(other) = self.sibling(r) else {
			return;
		};
		if !self.agrees(r, other, section) || self.rooms[other].verified >> section & 1 == 1 {
			return;
		}
		let [from, to] = self
			.rooms
			.get_disjoint_mut([r, other])
			.expect("a sibling is another room");

		let bytes = from.bytes_of_section(section);
		to.bytes[bytes.clone()].copy_from_slice(&from.bytes[bytes]);
		for part in from.parts_of_section(section) {
			to.got.set(part);
			to.from[part] = from.from[part];
		}
		to.verified |= 1 << section;
		to.whole_from_one &= !(1 << section);
	}

	/// Hands over room `r`'s block or batch if it's whole. Returns whether
	/// it was.
	fn check_whole(&mut self, r: usize, net: &mut impl Net) -> bool {
		let room = &self.rooms[r];
		if !room.live || room.count == 0 || room.len == 0 {
			return false;
		}
		let w = usize::from(room.want);
		let (asked, id, height) = {
			let want = &self.wants[w];
			(want.asked, want.id, want.height)
		};
		if asked == Asked::Headers {
			if !room.got.all(0..usize::from(room.count)) {
				return false;
			}
			match net.batch(&id, height, &room.bytes[..room.len]) {
				Batch::Held => self.drop_want(w),
				Batch::Wait => return false,
				Batch::False(at) => {
					let part = at / HEADERS_A_PART;
					let room = &mut self.rooms[r];
					let who = room.from[part];
					room.got.unset(part);
					room.from[part] = Who::NOBODY;
					self.ban(who, net);
				}
			}
			return true;
		}
		let whole = match room.list {
			NO_LIST => room.got.all(0..usize::from(room.count)),
			_ => room.verified.count_ones() as usize == room.sections(),
		};
		if !whole {
			return false;
		}
		let held = match asked {
			Asked::State(unit) => {
				let first = room.from[0];
				let parts = 0..usize::from(room.count);
				let one = parts.into_iter().all(|part| room.from[part] == first);
				let from = one.then_some(first);
				let len = room.len;
				self.put_together(r, len);
				match net.unit(&id, unit, &self.whole[..len], from) {
					Batch::Held => true,
					Batch::Wait => return false,
					Batch::False(_) => false,
				}
			}
			Asked::Leaves(_) | Asked::File(_) => {
				let len = room.len;
				self.put_together(r, len);
				let held = net.piece(&id, asked, &self.whole[..len]);
				if held
					&& let Some(s) = self.source(&id)
					&& let Some(said) = self.sources[s].said.get_mut(self.rooms[r].from[0].peer())
				{
					*said = HAS;
				}
				held
			}
			_ => net.whole(&id, &room.bytes[..room.len]),
		};
		if held {
			let list = self.rooms[r].list;
			self.held(w, list, net);
			return true;
		}
		self.failed(r, net);
		// Its sibling may be whole by now, with what it was given.
		if let Some(other) = self.sibling(r) {
			self.check_whole(other, net);
		}
		true
	}

	/// The `len` bytes of room `r`'s unit, its chunks put together, into
	/// `whole`.
	fn put_together(&mut self, r: usize, len: usize) {
		let chunks = self.rooms[r].chunks.iter().take(len.div_ceil(CHUNK));
		for (c, &chunk) in chunks.enumerate() {
			let to = c * CHUNK..((c + 1) * CHUNK).min(len);
			let at = usize::from(chunk) * CHUNK;
			self.whole[to.clone()].copy_from_slice(&self.pool[at..at + to.len()]);
		}
	}

	/// The block `w` held, fetched against the list `list`: whoever sent
	/// another list is banned, and it's no longer wanted.
	fn held(&mut self, w: usize, list: u8, net: &mut impl Net) {
		if list != NO_LIST {
			for peer in 0..self.peers.len() {
				let p = &self.peers[peer];
				if p.backs
					.is_some_and(|(at, l)| usize::from(at) == w && l != list)
				{
					let who = p.who(peer);
					self.ban(who, net);
				}
			}
		}
		self.drop_want(w);
	}

	/// Room `r`'s block didn't hold. Against a list: the list is false, its
	/// backers banned, and the room goes to the next. With no list: the one
	/// peer that sent it all is banned, and it's asked again of another.
	fn failed(&mut self, r: usize, net: &mut impl Net) {
		let w = usize::from(self.rooms[r].want);
		let list = self.rooms[r].list;
		if list == NO_LIST {
			let room = &self.rooms[r];
			let first = room.from[0];
			let one = (0..usize::from(room.count)).all(|part| room.from[part] == first);
			if one {
				self.ban(first, net);
			}
			self.end_asks_of(r);
			self.release(r, 0);
			let room = &mut self.rooms[r];
			room.clear(0);
			return;
		}
		self.wants[w].lists[usize::from(list)].failed = true;
		for peer in 0..self.peers.len() {
			let p = &self.peers[peer];
			if p.backs == Some((w as u16, list)) {
				let who = p.who(peer);
				self.ban(who, net);
			}
		}
		self.free_room(r);
		let want = &self.wants[w];
		if want.lists[..usize::from(want.lists_len)]
			.iter()
			.all(|list| list.failed)
		{
			net.bad(&want.id);
			self.drop_want(w);
		}
	}

	/// What `from` sent, taken, turned out not to be: it's let go as `ban`
	/// lets go, if it's still the connection that sent it. Returns its peer,
	/// then, for the caller to ban as `Net::ban` would.
	pub fn ban_sender(&mut self, from: Who) -> Option<usize> {
		let peer = from.peer();
		let p = self.peers.get(peer)?;
		if !(p.on && p.epoch == from.epoch()) {
			return None;
		}
		self.disconnect(peer);
		for room in self.rooms.iter_mut().filter(|room| room.live) {
			for part in 0..usize::from(room.count) {
				let checked = room.list != NO_LIST && room.verified >> (part / SPAN) & 1 == 1;
				if room.from[part] == from && !checked {
					room.got.unset(part);
					room.from[part] = Who::NOBODY;
				}
			}
		}
		Some(peer)
	}

	/// Bans whoever `who` is, if they're still connected: and what they sent
	/// that wasn't checked is dropped, in every room, to be asked of others.
	fn ban(&mut self, who: Who, net: &mut impl Net) {
		if let Some(peer) = self.ban_sender(who) {
			net.ban(peer);
		}
	}

	/// Whether any piece of `id` is wanted.
	#[cfg(test)]
	pub fn wants_any(&self, id: &Hash) -> bool {
		self.wants.iter().any(|want| want.live && want.id == *id)
	}

	/// Who `peer` is now, for tests that tell what came from it.
	#[cfg(test)]
	pub fn who_of(&self, peer: usize) -> Who {
		self.peers[peer].who(peer)
	}

	/// Whether the peer `peer` may be sent another ask at `now`; if not,
	/// when it may at the soonest, into `wake`.
	/// For a unit or piece if `kind` ([`kind_of`]) isn't 0: their asks are
	/// counted apart from a block's, so neither waits for the other's.
	fn ready(&self, peer: usize, kind: usize, now: Micros, wake: &mut Micros) -> bool {
		let units = kind != 0;
		let p = &self.peers[peer];
		if now < p.quiet_until {
			*wake = (*wake).min(p.quiet_until);
			return false;
		}
		let most = if units { UNIT_ASKS } else { ASKS };
		let of_kind = |&&a: &&u16| a != NOBODY && (usize::from(a) >= self.block_asks) == units;
		if p.asks.iter().filter(of_kind).count() >= most {
			return false;
		}
		// The next ask goes out while what's still on the way to come would
		// take two round trips: one for the ask to get there, and one more
		// should an ask be lost.
		let mut ends = now;
		for &a in p.asks.iter().filter(|&&a| a != NOBODY) {
			let ask = &self.asks[usize::from(a)];
			if ask.last && kind != 2 {
				// It's sent after what's asked now.
				continue;
			}
			let left = (p.link).time_for(usize::from(ask.asked.saturating_sub(ask.got)));
			let start = match ask.first_at {
				Some(_) => ask.last_at,
				None => ask.since.max(ask.sent + p.link.rtt),
			};
			ends = ends.max(start) + left;
		}
		let at = ends.saturating_sub(2 * p.link.rtt);
		if at <= now {
			true
		} else {
			*wake = (*wake).min(at);
			false
		}
	}

	/// The crew of room `r`, into `self.crew`.
	fn gather_crew(&mut self, r: usize, now: Micros) {
		self.crew.clear();
		let room = &self.rooms[r];
		let w = usize::from(room.want);
		if self.wants[w].asked == Asked::Headers {
			// A batch: of every peer that hasn't said it isn't on the chain.
			for &peer in &self.online {
				let peer = usize::from(peer);
				if self.peers[peer].on && !self.refused(w, peer) {
					self.crew.push(peer as u16);
				}
			}
		} else if room.list == NO_LIST {
			let solo = usize::from(room.solo);
			if room.solo != NOBODY && self.peers[solo].on && !self.refused(w, solo) {
				self.crew.push(room.solo);
				return;
			}
			// Asked of the least busy peer, so the blocks are spread over
			// them all; of one gone quiet last.
			for &peer in &self.online {
				let peer = usize::from(peer);
				if self.peers[peer].on && !self.refused(w, peer) {
					self.crew.push(peer as u16);
				}
			}
			// A piece, of one that said it hasn't another of the same thing
			// only if there's nobody else; and first of one that has.
			let peers = &self.peers;
			let source = match kind_of(self.wants[w].asked) {
				2 => self.source(&self.wants[w].id),
				_ => None,
			};
			let said = source.map(|s| &self.sources[s].said);
			let pick = self.crew.iter().copied().min_by_key(|&p| {
				let said = said.map_or(0, |said| said[usize::from(p)]);
				let p = &peers[usize::from(p)];
				(
					now < p.quiet_until,
					said == LACKS,
					p.asks_out() == ASKS_EACH,
					p.asks_out(),
					said != HAS,
					!p.outbound,
				)
			});
			// It's the room's once it's asked: see `send_ask`.
			self.crew.clear();
			self.crew.extend(pick);
			return;
		} else {
			let list = room.list;
			for &peer in &self.online {
				let peer = usize::from(peer);
				let p = &self.peers[peer];
				if p.on && p.backs == Some((w as u16, list)) && !self.refused(w, peer) {
					self.crew.push(peer as u16);
				}
			}
			// Nobody backs the list now: each who did told of a later tip
			// since, whose chain may well have the block. So it's asked of
			// every connected peer that hasn't said it hasn't, its parts
			// checked against the list as ever; else a room part-fetched
			// would wait for good, and the blocks after it too.
			if self.crew.is_empty() {
				for &peer in &self.online {
					let peer = usize::from(peer);
					if self.peers[peer].on && !self.refused(w, peer) {
						self.crew.push(peer as u16);
					}
				}
			}
		}
		let peers = &self.peers;
		self.crew
			.sort_unstable_by_key(|&p| (!peers[usize::from(p)].outbound, p));
		self.crew.truncate(self.sizes.crew);
	}

	/// Whether part `part` of room `r` is one to ask for, nobody having
	/// been asked for it.
	fn open(&self, r: usize, part: usize, sibling: Option<usize>) -> bool {
		let room = &self.rooms[r];
		if part >= room.held() || room.got.get(part) || room.asked[part] > 0 {
			return false;
		}
		let section = part / SPAN;
		// A section both rooms agree on is the first room's to fetch.
		!sibling.is_some_and(|other| other < r && self.agrees(r, other, section))
	}

	fn ask_for(&mut self, r: usize, now: Micros, net: &mut impl Net, wake: &mut Micros) {
		// A unit asked, with nothing more to ask: there are many, so it's
		// passed over at once.
		let room = &self.rooms[r];
		if room.pooled && room.out > 0 {
			let count = usize::from(room.count);
			let asked = |part| room.got.get(part) || room.asked[part] > 0;
			if count == 0 || (0..count).all(asked) {
				return;
			}
		}
		self.gather_crew(r, now);
		let units = self.pooled(r);
		let asked = self.wants[usize::from(self.rooms[r].want)].asked;
		let kind = kind_of(asked);
		let mut ready = 0;
		for at in 0..self.crew.len() {
			let peer = usize::from(self.crew[at]);
			// Not ready this poll, for any room of the kind: none of its
			// asks is over meanwhile.
			let slot = kind * self.peers.len() + peer;
			let (word, bit) = (slot / 64, slot % 64);
			if self.unready[word] >> bit & 1 == 1 {
				continue;
			}
			if self.ready(peer, kind, now, wake) {
				ready += 1;
			} else {
				self.unready[word] |= 1 << bit;
			}
		}
		if ready == 0 {
			return;
		}
		let room = &self.rooms[r];
		if room.count == 0 {
			// A block with no list, or a unit, its length not known: its
			// first parts.
			if room.out == 0 {
				let peer = usize::from(self.crew[0]);
				// A unit: as many parts as one's about, and a half more, as
				// the pool has room. A piece: all it may have, as one's a few
				// leaves and the next two thousand.
				let most = match kind {
					0 => PARTS,
					1 => self.reserve(r, self.unit_parts * 3 / 2),
					_ => self.reserve(r, UNIT_PARTS),
				};
				let mut pick = Pick::new();
				for part in 0..self.peers[peer].link.most_parts().min(most) {
					pick.add(part);
				}
				if pick.parts > 0 {
					self.send_ask((peer, r), &pick, now, net, wake);
				}
			}
			return;
		}
		let count = usize::from(room.count);
		if units {
			self.reserve(r, count);
		}
		let sibling = self.sibling(r);
		let mut open = (0..count)
			.filter(|&part| self.open(r, part, sibling))
			.count();
		for at in 0..self.crew.len() {
			let peer = usize::from(self.crew[at]);
			let mut later = Micros::MAX;
			if !self.ready(peer, kind, now, &mut later) {
				continue;
			}
			// An even share of what's left among those left to ask, in whole
			// sections where it's more than one.
			let share = match open {
				0 => 0,
				open => {
					let even = open.div_ceil(ready).max(LEAST_ASK);
					let even = if even > SPAN {
						even.next_multiple_of(SPAN)
					} else {
						even
					};
					even.min(usize::from(MAX_ASKED))
				}
			};
			ready -= 1;
			let most = share.min(self.peers[peer].link.most_parts());
			let mut pick = Pick::new();
			if most > 0 {
				self.pick_open(r, sibling, most, &mut pick);
			}
			open = open.saturating_sub(pick.parts);
			if pick.parts == 0 {
				self.pick_stolen(r, peer, now, &mut pick);
			}
			if pick.parts > 0 {
				self.send_ask((peer, r), &pick, now, net, wake);
			}
		}
	}

	/// Up to `most` parts nobody has been asked for, the first first. A
	/// section to be asked whole of one peer is taken whole, or not at all.
	fn pick_open(&self, r: usize, sibling: Option<usize>, most: usize, pick: &mut Pick) {
		let room = &self.rooms[r];
		let mut part = 0;
		while part < usize::from(room.count) && pick.parts < most {
			let section = part / SPAN;
			if room.whole_from_one >> section & 1 == 1 {
				let parts = room.parts_of_section(section);
				let free = parts.clone().all(|p| room.asked[p] == 0);
				if free && self.open_section(r, parts.clone(), sibling) {
					for p in parts.clone().filter(|&p| !room.got.get(p)) {
						if !pick.add(p) {
							return;
						}
					}
				}
				part = parts.end;
				continue;
			}
			if self.open(r, part, sibling) && !pick.add(part) {
				return;
			}
			part += 1;
		}
	}

	fn open_section(&self, r: usize, parts: Range<usize>, sibling: Option<usize>) -> bool {
		let section = parts.start / SPAN;
		!sibling.is_some_and(|other| other < r && self.agrees(r, other, section))
	}

	/// What's missing at the end of the slowest ask of another peer, if
	/// `peer` would have it sooner: half of it. How slow an ask is, is how
	/// fast its parts come, once they do; a peer's rate is only a guess
	/// until it's measured.
	fn pick_stolen(&self, r: usize, peer: usize, now: Micros, pick: &mut Pick) {
		let room = &self.rooms[r];
		let stealable = |ask: &Ask, part: usize| {
			!room.got.get(part)
				&& room.asked[part] == 1
				&& room.whole_from_one >> (part / SPAN) & 1 == 0
				&& usize::from(ask.peer) != peer
		};
		let mut slowest = None;
		let mut longest = 0;
		let asks = match room.out {
			0 => &[][..],
			_ => &self.asks[self.asks_of_kind(r)],
		};
		for ask in asks {
			if !ask.live || usize::from(ask.room) != r || usize::from(ask.peer) == peer {
				continue;
			}
			let missing = ask.parts().filter(|&part| stealable(ask, part)).count();
			let link = &self.peers[usize::from(ask.peer)].link;
			let left = match ask.first_at {
				Some(first) if ask.got >= 2 => {
					missing as u64 * (ask.last_at - first) / u64::from(ask.got - 1)
				}
				// Nothing yet, well past a round trip: as slow as can be.
				None if now > ask.sent + 2 * link.rtt => Micros::MAX / 2,
				_ => link.time_for(missing),
			};
			if missing > 0 && left > longest {
				longest = left;
				slowest = Some((ask, missing));
			}
		}
		let Some((ask, missing)) = slowest else {
			return;
		};
		let take = (missing / 2).max(1).min(usize::from(MAX_ASKED));
		let link = &self.peers[peer].link;
		if link.rtt + link.time_for(take) >= longest {
			return;
		}
		// The last `take` of them, from the end the slow one comes to last.
		let mut skip = missing - take;
		for part in ask.parts().filter(|&part| stealable(ask, part)) {
			if skip > 0 {
				skip -= 1;
				continue;
			}
			if !pick.add(part) {
				return;
			}
		}
	}

	/// Asks `peer` for `pick` of the room `r`; and when that's over, if
	/// nothing comes, into `wake`.
	fn send_ask(
		&mut self,
		(peer, r): (usize, usize),
		pick: &Pick,
		now: Micros,
		net: &mut impl Net,
		wake: &mut Micros,
	) {
		let units = self.pooled(r);
		let (first, asks) = match units {
			false => (0, self.block_asks),
			true => (self.block_asks, self.asks.len() - self.block_asks),
		};
		let next = &mut self.next_ask[usize::from(units)];
		let Some(at) = (0..asks)
			.map(|at| (*next + at) % asks)
			.find(|&at| !self.asks[first + at].live)
		else {
			return;
		};
		*next = (at + 1) % asks;
		let a = first + at;
		let Some(slot) = self.peers[peer].asks.iter().position(|&a| a == NOBODY) else {
			return;
		};
		self.order += 1;
		let p = &self.peers[peer];
		let generation = self.asks[a].generation.wrapping_add(1);
		let id = self.id_of(a, generation);
		let ask = Ask {
			live: true,
			generation,
			order: self.order,
			id,
			peer: peer as u16,
			room: r as u16,
			runs: pick.runs,
			len: pick.len as u8,
			asked: pick.parts as u16,
			got: 0,
			rate: p.link.rate,
			sent: now,
			since: now,
			first_at: None,
			last_at: now,
			bytes: 0,
			alone: p.asks_out() == 0,
			last: kind_of(self.wants[usize::from(self.rooms[r].want)].asked) == 2,
		};
		let want = &self.wants[usize::from(self.rooms[r].want)];
		let get = GetBlock {
			asked: want.asked,
			challenge: p.challenge,
			block: want.id,
			height: want.height,
			rate: p.link.rate,
			burst: p.link.burst(),
			runs: pick.runs,
			len: pick.len as u8,
		};
		self.asks[a] = ask;
		self.peers[peer].asks[slot] = a as u16;
		*wake = (*wake).min(self.due(&self.asks[a]));
		self.peers[peer].link.tried = true;
		let room = &mut self.rooms[r];
		room.out += 1;
		if room.list == NO_LIST {
			room.solo = peer as u16;
		}
		for part in self.asks[a].parts() {
			room.asked[part] = room.asked[part].saturating_add(1);
		}
		let len = packet::get_block(id, &get, &mut self.packet);
		net.send(peer, &self.packet[..len]);
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::header::Header as BlockHeader;
	use crate::header_sync::tests::{self as header_sync, TestChain};
	use crate::header_sync::{HeaderSync, Told};
	use crate::packet::{MAX_SECTIONS, SECTION_HASH, Type};
	use crate::serve::{self, Serve};
	use crate::test_support::{FuzzRng, allocations_during};
	use std::cmp::Reverse;
	use std::collections::BinaryHeap;

	/// A way packets go one way: how fast, how long they take, how much
	/// waits in it before more are lost, how many are lost at random (in a
	/// million), and when it's down.
	#[derive(Clone)]
	struct Way {
		rate: u64,
		delay: Micros,
		holds: u64,
		loss: u64,
		down: Vec<Range<Micros>>,
		free_at: Micros,
	}

	impl Way {
		fn new(bits: u64, rtt: Micros, loss: u64) -> Self {
			let rate = bits / 8;
			Self {
				rate,
				delay: rtt / 2,
				// What comes in about 50 ms, or 64 packets at the least.
				holds: (rate / 20).max(64 * MAX_PACKET_SIZE as u64),
				loss,
				down: Vec::new(),
				free_at: 0,
			}
		}

		/// When a packet of `size` sent at `now` comes, if it does.
		fn carry(&mut self, now: Micros, size: usize, rng: &mut FuzzRng) -> Option<Micros> {
			let waiting = self.free_at.saturating_sub(now) * self.rate / SECOND;
			if waiting > self.holds {
				return None;
			}
			let start = self.free_at.max(now);
			self.free_at = start + (size as u64 * SECOND / self.rate).max(1);
			let at = self.free_at + self.delay;
			let down = self
				.down
				.iter()
				.any(|down| down.contains(&now) || down.contains(&at));
			(!down && rng.below(1_000_000) as u64 >= self.loss).then_some(at)
		}
	}

	#[derive(Clone, Copy, PartialEq, Eq, Debug)]
	enum Lie {
		None,
		/// Sends a false part `seq`, under the true list.
		Part(u16),
		/// Sends every part false.
		Every,
		/// Sends the last part of a unit 200 bytes longer.
		Long,
	}

	/// A peer: its ways, the block it serves, what it's sending.
	struct Node {
		to: Way,
		from: Way,
		challenge: [u8; 16],
		outbound: bool,
		/// The block it tells of, if any, and blocks it has besides.
		block: Option<Vec<u8>>,
		more: Vec<Vec<u8>>,
		/// Batches of headers it has: the tip's id, the first height, and
		/// the headers.
		batches: Vec<(Hash, u32, Vec<u8>)>,
		/// Units of the state it serves: the point, the unit, its bytes.
		units: Vec<(Hash, Unit, Vec<u8>)>,
		/// Pieces of leaves and files it serves: of what, which, its bytes.
		pieces: std::rc::Rc<Vec<(Hash, Asked, Vec<u8>)>>,
		lie: Lie,
		/// What it serves, as a node does, and when it's to be woken for it.
		serve: Serve,
		waking: Option<Micros>,
		/// Parts it sent, and asks it got.
		parts_sent: usize,
		asks_got: usize,
	}

	/// A peer's blocks and batches, as what it serves.
	struct Shelf<'a> {
		block: &'a Option<Vec<u8>>,
		more: &'a [Vec<u8>],
		batches: &'a [(Hash, u32, Vec<u8>)],
		units: &'a [(Hash, Unit, Vec<u8>)],
		pieces: &'a [(Hash, Asked, Vec<u8>)],
	}

	impl Shelf<'_> {
		fn find(&self, what: &serve::What) -> Option<&[u8]> {
			match what.asked {
				packet::Asked::Block => (self.block.iter().chain(self.more))
					.find(|block| id_of(block) == what.id)
					.map(Vec::as_slice),
				packet::Asked::Headers => (self.batches.iter())
					.find(|(tip, first, _)| *tip == what.id && *first == what.height)
					.map(|(_, _, headers)| headers.as_slice()),
				packet::Asked::State(of) => (self.units.iter())
					.find(|(point, unit, _)| *point == what.id && *unit == of)
					.map(|(_, _, bytes)| bytes.as_slice()),
				packet::Asked::Tx => None,
				packet::Asked::Leaves(_) | packet::Asked::File(_) => (self.pieces.iter())
					.find(|(id, asked, _)| *id == what.id && *asked == what.asked)
					.map(|(_, _, bytes)| bytes.as_slice()),
			}
		}
	}

	impl serve::Source for Shelf<'_> {
		fn has(&mut self, what: &serve::What) -> Result<bool, crate::error::Error> {
			Ok(self.find(what).is_some())
		}

		fn read(
			&mut self,
			mut read: serve::Read,
		) -> Result<Option<serve::Read>, crate::error::Error> {
			read.len = self.find(&read.what).map(|bytes| {
				read.bytes[..bytes.len()].copy_from_slice(bytes);
				bytes.len()
			});
			Ok(Some(read))
		}
	}

	/// What a peer sends us, on its way: parts false if it lies.
	struct Carry<'a> {
		from: &'a mut Way,
		rng: &'a mut FuzzRng,
		now: Micros,
		lie: Lie,
		parts_sent: &'a mut usize,
		arrivals: &'a mut Vec<(Micros, Vec<u8>)>,
	}

	impl serve::Out for Carry<'_> {
		fn send(&mut self, _: usize, packet: &[u8]) {
			let mut packet = packet.to_vec();
			let header = Header::parse(&packet).unwrap();
			if matches!(
				header.kind,
				Type::BlockFragment | Type::Headers | Type::State | Type::Leaves | Type::File
			) {
				*self.parts_sent += 1;
				if self.lie == Lie::Part(header.seq) || self.lie == Lie::Every {
					*packet.last_mut().unwrap() ^= 0xFF;
				}
				if self.lie == Lie::Long && header.seq + 1 == header.count {
					packet.extend([0; 200]);
				}
			}
			if let Some(at) = self.from.carry(self.now, packet.len(), self.rng) {
				self.arrivals.push((at, packet));
			}
		}
	}

	/// How much a peer serves: us alone.
	const SERVE: serve::Sizes = serve::Sizes {
		hosts: 1,
		jobs_each: ASKS_EACH,
		at_once: 1,
	};

	enum What {
		ToPeer(usize, Vec<u8>),
		ToUs(usize, Vec<u8>),
		Send(usize),
		Wake,
	}

	struct Event {
		at: Micros,
		seq: u64,
		what: What,
	}

	impl PartialEq for Event {
		fn eq(&self, other: &Self) -> bool {
			(self.at, self.seq) == (other.at, other.seq)
		}
	}
	impl Eq for Event {}
	impl PartialOrd for Event {
		fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
			Some(self.cmp(other))
		}
	}
	impl Ord for Event {
		fn cmp(&self, other: &Self) -> std::cmp::Ordering {
			(self.at, self.seq).cmp(&(other.at, other.seq))
		}
	}

	/// What fetching did: with room made beforehand, so what fetching does
	/// through it allocates nothing.
	struct World {
		sent: Vec<(usize, usize, [u8; MAX_PACKET_SIZE])>,
		banned: Vec<usize>,
		bad: Vec<Hash>,
		/// Blocks that held, and when.
		held: Vec<(Hash, Micros)>,
		/// Blocks that didn't.
		failed: usize,
		truth: Vec<(Hash, Vec<u8>)>,
		/// The true batches, which held and when, and until when they're
		/// told to wait.
		true_batches: Vec<(Hash, u32, Vec<u8>)>,
		batches_held: Vec<(Hash, u32, Micros)>,
		wait_until: Micros,
		/// Header sync, when it's what's fetched for, and its chain.
		sync: Option<(HeaderSync, TestChain)>,
		/// The true units of the state, and those that held.
		true_units: Vec<(Hash, Unit, Vec<u8>)>,
		units_held: Vec<(Hash, Unit)>,
		/// Whom each unit told of came from, if one connection.
		froms: Vec<Option<Who>>,
		/// The true pieces, and those that held; or what they're fetched for.
		true_pieces: std::rc::Rc<Vec<(Hash, Asked, Vec<u8>)>>,
		pieces_held: Vec<Asked>,
		get: Option<crate::aux_get::Get>,
		file: Option<crate::aux_file::FileGet>,
		over: Option<Micros>,
		now: Micros,
	}

	impl World {
		fn new() -> Self {
			Self {
				sent: Vec::with_capacity(1_024),
				banned: Vec::with_capacity(64),
				bad: Vec::with_capacity(8),
				held: Vec::with_capacity(8),
				failed: 0,
				truth: Vec::new(),
				true_batches: Vec::new(),
				batches_held: Vec::with_capacity(8),
				wait_until: 0,
				sync: None,
				true_units: Vec::new(),
				units_held: Vec::with_capacity(64),
				froms: Vec::with_capacity(64),
				true_pieces: Default::default(),
				pieces_held: Vec::new(),
				get: None,
				file: None,
				over: None,
				now: 0,
			}
		}
	}

	impl Net for World {
		fn send(&mut self, peer: usize, packet: &[u8]) {
			let mut bytes = [0; MAX_PACKET_SIZE];
			bytes[..packet.len()].copy_from_slice(packet);
			self.sent.push((peer, packet.len(), bytes));
		}

		fn ban(&mut self, peer: usize) {
			self.banned.push(peer);
			if let Some((sync, _)) = &mut self.sync {
				sync.disconnect(peer);
			}
		}

		fn whole(&mut self, id: &Hash, block: &[u8]) -> bool {
			if let Some((sync, chain)) = &mut self.sync
				&& let Some(holds) = sync.block(id, block, chain)
			{
				match holds {
					true => self.held.push((*id, self.now)),
					false => self.failed += 1,
				}
				return holds;
			}
			let holds = self
				.truth
				.iter()
				.any(|(at, bytes)| at == id && bytes == block);
			if holds {
				self.held.push((*id, self.now));
			} else {
				self.failed += 1;
			}
			holds
		}

		fn bad(&mut self, id: &Hash) {
			self.bad.push(*id);
		}

		/// As header sync checks one: from the top down, the first header
		/// that isn't the true one is false.
		fn batch(&mut self, tip: &Hash, first: u32, headers: &[u8]) -> Batch {
			if let Some((sync, chain)) = &mut self.sync {
				return sync.batch(tip, first, headers, chain);
			}
			if self.now < self.wait_until {
				return Batch::Wait;
			}
			let (_, _, truth) = self
				.true_batches
				.iter()
				.find(|(at, from, _)| at == tip && *from == first)
				.expect("a true batch");
			let size = crate::header::BYTES;
			assert_eq!(truth.len(), headers.len());
			for at in (0..headers.len() / size).rev() {
				let range = at * size..(at + 1) * size;
				if truth[range.clone()] != headers[range] {
					return Batch::False(at);
				}
			}
			self.batches_held.push((*tip, first, self.now));
			Batch::Held
		}

		fn unit(&mut self, point: &Hash, unit: Unit, bytes: &[u8], from: Option<Who>) -> Batch {
			if self.froms.len() < self.froms.capacity() {
				self.froms.push(from);
			}
			let held = (self.true_units.iter())
				.any(|(at, u, truth)| at == point && *u == unit && truth == bytes);
			match held {
				true => {
					self.units_held.push((*point, unit));
					Batch::Held
				}
				false => {
					self.failed += 1;
					Batch::False(0)
				}
			}
		}

		fn piece(&mut self, id: &Hash, asked: Asked, bytes: &[u8]) -> bool {
			if let (Some(get), Asked::Leaves(at)) = (&mut self.get, asked) {
				let answer = crate::aux_tree::Answer::read(bytes).unwrap();
				return get.came(at, &answer).unwrap();
			}
			if let (Some(file), Asked::File(part)) = (&mut self.file, asked) {
				return file.came(part, bytes).unwrap().unwrap();
			}
			let holds = (self.true_pieces.iter())
				.any(|(at, piece, truth)| at == id && *piece == asked && truth == bytes);
			match holds {
				true => self.pieces_held.push(asked),
				false => self.failed += 1,
			}
			holds
		}
	}

	impl World {
		/// What the leaves or the file being fetched need next.
		fn aux(&mut self, fetch: &mut Fetch) {
			use crate::{aux_file, aux_get};
			let now = self.now;
			let done = match (&mut self.get, &mut self.file) {
				(Some(get), _) => match get.next(now, fetch) {
					aux_get::Next::Wait(_) => false,
					aux_get::Next::Done => true,
					next => panic!("{next:?}"),
				},
				(_, Some(file)) => match file.next(now, fetch) {
					aux_file::Next::Wait(_) => false,
					aux_file::Next::Done => true,
					next => panic!("{next:?}"),
				},
				_ => false,
			};
			if done {
				self.over.get_or_insert(now);
			}
		}
	}

	struct Sim {
		now: Micros,
		seq: u64,
		rng: FuzzRng,
		events: BinaryHeap<Reverse<Event>>,
		nodes: Vec<Node>,
		fetch: Fetch,
		world: World,
		/// Allocations fetching made.
		allocations: usize,
		/// When fetching is next to be polled.
		wake_at: Micros,
	}

	const SIZES: Sizes = Sizes {
		rooms: 4,
		peers: 16,
		crew: 8,
		wants: 8,
	};

	/// A block of `len` bytes: a header that's `seed`'s, then bytes.
	fn block(len: usize, seed: u8) -> Vec<u8> {
		let header = BlockHeader {
			height: 9,
			nonce: [seed; 32],
			..BlockHeader::default()
		};
		let mut bytes = header.to_bytes().to_vec();
		bytes.extend((0..len - bytes.len()).map(|at| (at as u8).wrapping_mul(31) ^ seed));
		bytes
	}

	fn header_of(block: &[u8]) -> BlockHeader {
		BlockHeader::from_bytes(block[..crate::header::BYTES].try_into().unwrap())
	}

	fn id_of(block: &[u8]) -> Hash {
		header_of(block).id()
	}

	impl Sim {
		fn new(sizes: Sizes) -> Self {
			Self {
				now: 0,
				seq: 0,
				rng: FuzzRng::new(7),
				events: BinaryHeap::new(),
				nodes: Vec::new(),
				fetch: Fetch::new(sizes, [5; 32]),
				world: World::new(),
				allocations: 0,
				wake_at: 0,
			}
		}

		/// A peer, connected, over `to` and `from`.
		fn peer(&mut self, to: Way, from: Way, block: Option<&[u8]>) -> usize {
			let peer = self.nodes.len();
			let challenge = [peer as u8 + 1; 16];
			self.nodes.push(Node {
				to,
				from,
				challenge,
				outbound: peer.is_multiple_of(2),
				block: block.map(<[u8]>::to_vec),
				more: Vec::new(),
				batches: Vec::new(),
				units: Vec::new(),
				pieces: Default::default(),
				lie: Lie::None,
				serve: Serve::new(SERVE, None),
				waking: None,
				parts_sent: 0,
				asks_got: 0,
			});
			let rtt = self.nodes[peer].to.delay + self.nodes[peer].from.delay;
			let outbound = self.nodes[peer].outbound;
			self.fetch.connect(peer, challenge, outbound, rtt);
			peer
		}

		/// `count` peers alike, with the block.
		fn peers(&mut self, count: usize, way: &Way, block: &[u8]) {
			for _ in 0..count {
				self.peer(way.clone(), way.clone(), Some(block));
			}
		}

		/// Each peer with a block tells of it, with its list.
		fn tips(&mut self) {
			for peer in 0..self.nodes.len() {
				if let Some(block) = &self.nodes[peer].block {
					let mut list = [[0; SECTION_HASH]; MAX_SECTIONS];
					let tip = Tip {
						header: header_of(block),
						len: block.len(),
						next: 0,
						work: 0,
						hashes: packet::section_hashes(block, &mut list),
					};
					assert!(self.fetch.offer(peer, &tip));
				}
			}
		}

		fn at(&mut self, at: Micros, what: What) {
			self.seq += 1;
			self.events.push(Reverse(Event {
				at,
				seq: self.seq,
				what,
			}));
		}

		fn poll(&mut self) {
			let now = self.now;
			let (fetch, world) = (&mut self.fetch, &mut self.world);
			if let Some((sync, chain)) = &mut world.sync {
				self.allocations +=
					allocations_during(|| sync.poll((now, header_sync::NOW), fetch, chain));
				for peer in sync.bans() {
					world.banned.push(peer);
					fetch.disconnect(peer);
				}
			}
			world.aux(fetch);
			let mut wake = 0;
			self.allocations += allocations_during(|| wake = fetch.poll(now, world));
			// As the network thread has it: polled next when it was last told, and
			// not when it was told before.
			if wake != self.wake_at {
				self.wake_at = wake;
				self.at(wake, What::Wake);
			}
			self.carry_sent();
		}

		fn carry_sent(&mut self) {
			let sent = self.world.sent.clone();
			self.world.sent.clear();
			for (peer, len, bytes) in sent {
				let packet = bytes[..len].to_vec();
				let node = &mut self.nodes[peer];
				if let Some(at) = node.to.carry(self.now, packet.len(), &mut self.rng) {
					self.at(at, What::ToPeer(peer, packet));
				}
			}
		}

		/// Runs until the blocks `ids` are held, or until `limit`: when they
		/// were.
		fn run(&mut self, ids: &[Hash], limit: Micros) -> Option<Micros> {
			let done = |world: &World| {
				let all = ids
					.iter()
					.all(|id| world.held.iter().any(|(at, _)| at == id));
				all.then(|| world.held.iter().map(|&(_, at)| at).max().unwrap_or(0))
			};
			self.run_until(limit, done)
		}

		/// Runs until `done` says when it was, or until `limit`.
		fn run_until(
			&mut self,
			limit: Micros,
			done: impl Fn(&World) -> Option<Micros>,
		) -> Option<Micros> {
			self.poll();
			while let Some(Reverse(event)) = self.events.peek() {
				if event.at > limit {
					return None;
				}
				let Reverse(event) = self.events.pop().unwrap();
				self.now = event.at;
				self.world.now = event.at;
				let poll = match event.what {
					What::Wake => event.at == self.wake_at,
					What::ToPeer(peer, packet) => {
						self.serve(peer, &packet);
						false
					}
					What::Send(peer) => {
						if self.nodes[peer].waking == Some(event.at) {
							self.nodes[peer].waking = None;
							self.send(peer);
						}
						false
					}
					What::ToUs(peer, packet) => self.receive(peer, &packet),
				};
				if poll {
					self.poll();
				}
				self.carry_sent();
				if let Some(at) = done(&self.world) {
					return Some(at);
				}
			}
			None
		}

		fn receive(&mut self, peer: usize, packet: &[u8]) -> bool {
			let header = Header::parse(packet).unwrap();
			let now = self.now;
			let (fetch, world) = (&mut self.fetch, &mut self.world);
			let mut poll = false;
			self.allocations += allocations_during(|| {
				poll = match header.kind {
					Type::BlockFragment
					| Type::Headers
					| Type::State
					| Type::Leaves
					| Type::File => fetch.fragment(peer, &header, packet, now, world),
					Type::NoBlock => fetch.no_block(peer, &header.id, now),
					_ => false,
				};
			});
			poll
		}

		/// A peer gets a `GET_BLOCK` or `GET_HEADERS`.
		fn serve(&mut self, peer: usize, packet: &[u8]) {
			let header = Header::parse(packet).unwrap();
			assert!(matches!(
				header.kind,
				Type::GetBlock
					| Type::GetHeaders
					| Type::GetState
					| Type::GetLeaves
					| Type::GetFile
			));
			let ask = packet::read_get_block(packet).unwrap();
			assert_eq!(ask.challenge, self.nodes[peer].challenge);
			self.nodes[peer].asks_got += 1;
			let us = (std::net::IpAddr::from([10, 0, 0, 1]), 0);
			self.served(peer, |serve, shelf, carry, now| {
				serve.ask((0, us), header.id, &ask, now, shelf, carry)
			});
		}

		/// A peer sends what's due of what it was asked for.
		fn send(&mut self, peer: usize) {
			self.served(peer, |serve, shelf, carry, now| {
				serve.poll(now, shelf, carry)
			});
		}

		/// `peer`'s `Serve` does `what`; what it sends is carried to us; and
		/// it's woken when it's next due.
		fn served(
			&mut self,
			peer: usize,
			what: impl FnOnce(
				&mut Serve,
				&mut Shelf,
				&mut Carry,
				Micros,
			) -> Result<(), crate::error::Error>,
		) {
			let now = self.now;
			let mut arrivals = Vec::new();
			let node = &mut self.nodes[peer];
			let mut shelf = Shelf {
				block: &node.block,
				more: &node.more,
				batches: &node.batches,
				units: &node.units,
				pieces: &node.pieces,
			};
			let mut carry = Carry {
				from: &mut node.from,
				rng: &mut self.rng,
				now,
				lie: node.lie,
				parts_sent: &mut node.parts_sent,
				arrivals: &mut arrivals,
			};
			what(&mut node.serve, &mut shelf, &mut carry, now).unwrap();
			let wake = node.serve.wake().map(|at| at.max(now));
			if let Some(at) = wake.filter(|&at| node.waking.is_none_or(|was| at < was)) {
				node.waking = Some(at);
				self.at(at, What::Send(peer));
			}
			for (at, packet) in arrivals {
				self.at(at, What::ToUs(peer, packet));
			}
		}
	}

	fn mbit(n: u64) -> u64 {
		n * 1_000_000
	}

	/// One block from peers alike over `way`: when it came.
	fn fetch_from(peers: usize, way: &Way, len: usize, limit: Micros) -> (Sim, Option<Micros>) {
		fetch_by(Sim::new(SIZES), peers, way, len, limit)
	}

	fn fetch_by(
		mut sim: Sim,
		peers: usize,
		way: &Way,
		len: usize,
		limit: Micros,
	) -> (Sim, Option<Micros>) {
		let truth = block(len, 1);
		let id = id_of(&truth);
		sim.world.truth.push((id, truth.clone()));
		sim.peers(peers, way, &truth);
		sim.tips();
		let at = sim.run(&[id], limit);
		// (A block's parts are no headers.)
		assert_eq!(sim.fetch.headers_came(), 0);
		(sim, at)
	}

	/// Units of the state at the point `[8; 32]`: `sizes` bytes each, the
	/// `n`th a piece at `n`.
	fn units(sizes: &[usize]) -> Vec<(Hash, Unit, Vec<u8>)> {
		let unit = |n: usize| Unit::new(crate::state_unit::Tree::Outputs, 11, n as u128).unwrap();
		let bytes = |n: usize, len: usize| (0..len).map(|at| (at * 7 + n) as u8).collect();
		(sizes.iter().enumerate())
			.map(|(n, &len)| ([8; 32], unit(n), bytes(n, len)))
			.collect()
	}

	/// A sim of `peers` peers over `way`, each with `units`, and all of
	/// them wanted.
	fn units_from(peers: usize, way: &Way, units: &[(Hash, Unit, Vec<u8>)]) -> Sim {
		let wants = SIZES.wants.max(units.len() + 1);
		let mut sim = Sim::new(Sizes { wants, ..SIZES });
		sim.world.true_units = units.to_vec();
		sim.world.units_held.reserve(units.len());
		for _ in 0..peers {
			let peer = sim.peer(way.clone(), way.clone(), None);
			sim.nodes[peer].units = units.to_vec();
		}
		for (point, unit, _) in units {
			assert!(sim.fetch.want_unit(point, *unit));
			assert!(sim.fetch.wanted_unit(point, *unit));
		}
		sim
	}

	fn units_held(sim: &mut Sim, units: usize, limit: Micros) -> Option<Micros> {
		let now = |world: &World| world.now;
		sim.run_until(limit, |world| {
			(world.units_held.len() == units).then(|| now(world))
		})
	}

	/// Pieces of the file `[7; 32]`, `sizes` bytes each.
	fn pieces(sizes: &[usize]) -> Vec<(Hash, Asked, Vec<u8>)> {
		let part = |n: usize| crate::aux_file::Part {
			start: 64 * n as u64,
			count: 64,
		};
		let bytes = |n: usize, len: usize| (0..len).map(|at| (at * 7 + n) as u8).collect();
		(sizes.iter().enumerate())
			.map(|(n, &len)| ([7; 32], Asked::File(part(n)), bytes(n, len)))
			.collect()
	}

	/// A sim of `peers` peers over `way`, those of `having` with `pieces`,
	/// all of them wanted.
	fn pieces_from(
		peers: usize,
		having: &[usize],
		way: &Way,
		pieces: &[(Hash, Asked, Vec<u8>)],
	) -> Sim {
		let wants = SIZES.wants.max(pieces.len() + 2);
		let mut sim = Sim::new(Sizes { wants, ..SIZES });
		let pieces = std::rc::Rc::new(pieces.to_vec());
		sim.world.true_pieces = pieces.clone();
		for peer in 0..peers {
			sim.peer(way.clone(), way.clone(), None);
			if having.contains(&peer) {
				sim.nodes[peer].pieces = pieces.clone();
			}
		}
		for (id, asked, _) in pieces.iter() {
			assert!(sim.fetch.want_piece(*asked, id, 0));
		}
		sim
	}

	fn pieces_held(sim: &mut Sim, pieces: usize, limit: Micros) -> Option<Micros> {
		sim.run_until(limit, |world| {
			(world.pieces_held.len() == pieces).then_some(world.now)
		})
	}

	/// Of eight peers one has the file: it's found, each of the others asked
	/// for a piece or so, not for each; and it's fetched of that one.
	#[test]
	fn pieces_are_fetched_of_whoever_has_them() {
		let way = Way::new(mbit(100), 50 * MILLI, 0);
		let truth = pieces(&[65_536; 16]);
		let mut sim = pieces_from(8, &[5], &way, &truth);
		let at = pieces_held(&mut sim, 16, 10 * SECOND).expect("they came");
		assert!(at < 1_500 * MILLI, "{at}");
		assert!(sim.world.banned.is_empty());
		let lacking = |sim: &Sim, peer: usize| {
			let s = sim.fetch.source(&[7; 32]).unwrap();
			sim.fetch.sources[s].said[peer]
		};
		assert_eq!(lacking(&sim, 5), HAS);
		// One that hasn't it was asked for two, before it could say so, and
		// for no more after.
		for (peer, node) in sim.nodes.iter().enumerate().filter(|&(peer, _)| peer != 5) {
			assert!(node.asks_got <= 2, "{peer}: {}", node.asks_got);
			assert!(node.asks_got == 0 || lacking(&sim, peer) == LACKS);
		}
		sim.fetch.connect(0, [1; 16], true, 50 * MILLI);
		sim.fetch.connect(5, [6; 16], true, 50 * MILLI);
		assert_eq!((lacking(&sim, 0), lacking(&sim, 5)), (0, 0));
		// How large pieces are says nothing of units of the state.
		let unit_parts = Fetch::new(SIZES, [5; 32]).unit_parts;
		assert_eq!(sim.fetch.unit_parts, unit_parts);
		// One known to have it is asked first, all else alike.
		let mut sim = pieces_from(2, &[0, 1], &way, &truth[..1]);
		sim.fetch.has_pieces(&[7; 32], 1);
		assert!(pieces_held(&mut sim, 1, 10 * SECOND).is_some());
		assert_eq!((sim.nodes[0].asks_got, sim.nodes[0].parts_sent), (0, 0));
		// All have it: shared among them.
		let all: Vec<usize> = (0..8).collect();
		let mut sim = pieces_from(8, &all, &way, &truth);
		assert!(pieces_held(&mut sim, 16, 10 * SECOND).is_some());
		assert!(sim.nodes.iter().all(|node| node.parts_sent > 0));
	}

	/// Nobody has it: said to be so once each has said so, till they're asked
	/// again; one that says it has it is asked at once, and so is a peer in
	/// another's place.
	#[test]
	fn a_piece_nobody_has_is_lacking_till_asked_again() {
		let way = Way::new(mbit(100), 50 * MILLI, 0);
		let truth = pieces(&[1_000]);
		let (id, asked, _) = truth[0];
		let mut sim = pieces_from(3, &[], &way, &truth);
		assert!(!sim.fetch.is_lacking(asked, &id));
		assert!(pieces_held(&mut sim, 1, SECOND).is_none());
		assert!(sim.fetch.is_lacking(asked, &id));
		// Peer 2 has it by now, but isn't asked, till it says so.
		sim.nodes[2].pieces = sim.world.true_pieces.clone();
		assert!(pieces_held(&mut sim, 1, 5 * SECOND).is_none());
		sim.fetch.has_pieces(&id, 2);
		assert!(!sim.fetch.is_lacking(asked, &id));
		assert!(pieces_held(&mut sim, 1, 7 * SECOND).is_some());
		// Asked again, all are.
		let mut sim = pieces_from(3, &[], &way, &truth);
		assert!(pieces_held(&mut sim, 1, SECOND).is_none());
		sim.nodes[1].pieces = sim.world.true_pieces.clone();
		sim.fetch.ask_again(&id);
		assert!(!sim.fetch.is_lacking(asked, &id));
		let s = sim.fetch.source(&id).unwrap();
		assert_eq!(sim.fetch.sources[s].said[..3], [0; 3]);
		assert!(pieces_held(&mut sim, 1, 3 * SECOND).is_some());
		// A new peer in a slot whose last said it hasn't it.
		let mut sim = pieces_from(1, &[], &way, &truth);
		assert!(pieces_held(&mut sim, 1, SECOND).is_none());
		sim.nodes[0].pieces = sim.world.true_pieces.clone();
		sim.fetch.connect(0, [1; 16], true, 50 * MILLI);
		assert!(!sim.fetch.is_lacking(asked, &id));
		assert!(pieces_held(&mut sim, 1, 3 * SECOND).is_some());
		// Nobody there at all is as if all had said so.
		let mut sim = pieces_from(1, &[], &way, &truth);
		sim.fetch.disconnect(0);
		assert!(sim.fetch.is_lacking(asked, &id));
		// No longer wanted: it's neither.
		sim.fetch.forget_piece(asked, &id);
		assert!(!sim.fetch.is_lacking(asked, &id));
	}

	#[test]
	fn a_false_piece_bans_its_sender_and_is_asked_of_another() {
		let way = Way::new(mbit(100), 20 * MILLI, 0);
		let truth = pieces(&[65_536; 4]);
		let mut sim = pieces_from(2, &[0, 1], &way, &truth);
		sim.nodes[0].lie = Lie::Part(3);
		assert!(pieces_held(&mut sim, 4, 10 * SECOND).is_some());
		assert_eq!(sim.world.banned, [0]);
	}

	/// Who has what is kept of a few things at once: one nothing's wanted of
	/// gives its place up, and with none to spare pieces come all the same.
	#[test]
	fn what_peers_have_is_kept_of_a_few_things_at_once() {
		let mut fetch = Fetch::new(Sizes { wants: 32, ..SIZES }, [5; 32]);
		let asked = Asked::File(crate::aux_file::Part::ROOT);
		for n in 1..=SOURCES as u8 + 1 {
			assert!(fetch.want_piece(asked, &[n; 32], 0));
		}
		assert!(fetch.source(&[4; 32]).is_some() && fetch.source(&[5; 32]).is_none());
		fetch.forget_piece(asked, &[2; 32]);
		assert!(fetch.want_piece(asked, &[5; 32], 0));
		assert!(fetch.source(&[5; 32]).is_some() && fetch.source(&[2; 32]).is_none());
	}

	/// A block told of while the only peer is busy sending a large file comes
	/// about as soon as if it weren't.
	#[test]
	fn a_block_comes_before_a_file_being_fetched() {
		let way = Way::new(mbit(50), 100 * MILLI, 0);
		let truth = block(1_000_000, 1);
		let id = id_of(&truth);
		let took = |busy: bool| {
			let pieces = pieces(&[65_536; 200]);
			let mut sim = pieces_from(1, &[0], &way, &pieces);
			// The way's been found, either way.
			let begun = |world: &World| (world.pieces_held.len() >= 100).then_some(world.now);
			let begun = sim.run_until(60 * SECOND, begun).unwrap();
			if !busy {
				for (id, asked, _) in &pieces {
					sim.fetch.forget_piece(*asked, id);
				}
			}
			sim.nodes[0].block = Some(truth.clone());
			sim.world.truth.push((id, truth.clone()));
			sim.tips();
			let before = sim.nodes[0].parts_sent;
			if busy {
				// As its first part comes, the pieces asked for before it are
				// still to come.
				let first = |sim: &Sim| {
					let mut asks = sim.fetch.asks.iter();
					let of_block = asks.find(|ask| ask.live && !ask.last && ask.got > 0);
					of_block.map(|ask| ask.order)
				};
				let order = (1..2_000).find_map(|n| {
					sim.run_until(begun + n * MILLI, |_| None);
					first(&sim)
				});
				let order = order.expect("the block began to come");
				let mut asks = sim.fetch.asks.iter();
				assert!(asks.any(|ask| ask.live && ask.last && ask.order < order));
			}
			let took = sim.run(&[id], begun + 60 * SECOND).unwrap() - begun;
			if busy {
				// The pieces asked for before it weren't taken as lost, though
				// it came first, nor was it as those on their way came: nothing
				// is sent twice. (Some pieces were on their way already.)
				assert!(pieces_held(&mut sim, 200, begun + 120 * SECOND).is_some());
				let most = 100 * packet::parts_of(65_536) + packet::parts_of(truth.len());
				let sent = sim.nodes[0].parts_sent - before;
				eprintln!("{sent} parts sent, of {most} at the most");
				assert!(sent <= usize::from(most), "{sent} {most}");
				// Nor in all, but for what the way dropped as its rate was
				// found: it isn't asked for more than it carries for long.
				let sent = sim.nodes[0].parts_sent;
				let most = usize::from(most + 100 * packet::parts_of(65_536));
				assert!(sent <= most * 105 / 100, "{sent} {most}");
			}
			took
		};
		let (alone, busy) = (took(false), took(true));
		eprintln!("a block alone: {alone} us; beside a file: {busy} us");
		assert!(busy <= alone * 3 / 2 + 100 * MILLI, "{alone} {busy}");
	}

	/// While a large file comes, each rate of the cycle is had in turn, though
	/// many asks are out at once.
	#[test]
	fn the_rate_is_tried_faster_and_slower_as_pieces_come() {
		let way = Way::new(mbit(50), 100 * MILLI, 0);
		let mut sim = pieces_from(1, &[0], &way, &pieces(&[65_536; 200]));
		let begun = |world: &World| (world.pieces_held.len() >= 100).then_some(world.now);
		let begun = sim.run_until(60 * SECOND, begun).unwrap();
		let mut had = [false; CYCLE.len()];
		for n in 1..500 {
			sim.run_until(begun + n * MILLI, |_| None);
			let link = &sim.fetch.peers[0].link;
			assert!(!link.startup);
			had[usize::from(link.cycle)] = true;
		}
		assert_eq!(had, [true; CYCLE.len()]);
	}

	/// The answers of `leaves`, of the block `[1; 32]`: as pieces.
	fn answers(leaves: &[crate::aux_tree::Leaf]) -> Vec<(Hash, Asked, Vec<u8>)> {
		use crate::aux_tree::{ANSWER_BYTES, Answer, Position};
		let mut next = vec![Position::ROOT];
		let mut out = Vec::new();
		while let Some(at) = next.pop() {
			let answer = Answer::of(leaves, at);
			next.extend(answer.below(at).map(|(at, _)| at));
			let mut bytes = vec![0; ANSWER_BYTES];
			let len = answer.write(&mut bytes);
			bytes.truncate(len);
			out.push(([1; 32], Asked::Leaves(at), bytes));
		}
		out
	}

	/// How long the stamps of a block with `count` take over `way`, of `peers`
	/// peers that sent a block of 1 MB before them.
	fn stamps_took(count: u32, peers: usize, way: &Way, warm: bool) -> Micros {
		use crate::aux_get::Get;
		use crate::aux_tree::{self, Leaf, Position};
		let leaves: Vec<Leaf> = (0..count)
			.map(|k| {
				let mut value = [7; 32];
				value[..4].copy_from_slice(&k.to_le_bytes());
				let at = Position::new(19, (15 << 15) | k).unwrap();
				Leaf { at, value }
			})
			.collect();
		let (mut sim, begun) = after_a_block(peers, way, answers(&leaves), warm);
		let aux = aux_tree::root(&leaves);
		sim.world.get = Some(Get::new(([1; 32], 5), aux, crate::stamp::BRANCH));
		let over = sim
			.run_until(begun + 120 * SECOND, |world| world.over)
			.expect("they came");
		let get = sim.world.get.as_ref().unwrap();
		assert_eq!(get.leaves, count as usize);
		assert!(sim.world.banned.is_empty());
		over - begun
	}

	/// A sim of `peers` peers over `way`, with `pieces`, that a block of 1 MB
	/// just came from; and when.
	fn after_a_block(
		peers: usize,
		way: &Way,
		pieces: Vec<(Hash, Asked, Vec<u8>)>,
		warm: bool,
	) -> (Sim, Micros) {
		let mut sim = Sim::new(Sizes { wants: 80, ..SIZES });
		let truth = block(1_000_000, 1);
		sim.world.truth.push((id_of(&truth), truth.clone()));
		sim.peers(peers, way, &truth);
		if warm {
			sim.tips();
		}
		let begun = match warm {
			true => sim.run(&[id_of(&truth)], 120 * SECOND).expect("it came"),
			false => 0,
		};
		let pieces = std::rc::Rc::new(pieces);
		for node in &mut sim.nodes {
			node.pieces = pieces.clone();
		}
		(sim, begun)
	}

	/// A file, its hash, and all the answers there are of it.
	struct Kept {
		file: Vec<u8>,
		hash: Hash,
		pieces: Vec<(Hash, Asked, Vec<u8>)>,
	}

	/// One of `len` bytes.
	fn kept(len: usize) -> Kept {
		use crate::aux_file::{Files, Part, Why, import};
		let dir = crate::test_support::temp_dir(&format!("fetch-kept-{len}"));
		let file: Vec<u8> = (0..len).map(|k| (k * k % 251) as u8).collect();
		let source = dir.join("source");
		std::fs::write(&source, &file).unwrap();
		let mut files = Files::open(&dir).unwrap();
		let (hash, _) = import(files.dir(), &source).unwrap();
		files.adopt(&hash, Why::Added, 0).unwrap();
		let mut pieces = Vec::new();
		let mut next = vec![Part::ROOT];
		while let Some(part) = next.pop() {
			let mut bytes = vec![0; crate::state_unit::MOST];
			let size = files
				.reader()
				.answer(&hash, part, &mut bytes)
				.unwrap()
				.unwrap();
			bytes.truncate(size);
			pieces.push((hash, Asked::File(part), bytes));
			let whole = match part == Part::ROOT {
				true => Part::root(len as u64),
				false => part,
			};
			if !whole.is_section() {
				next.extend(whole.below());
			}
		}
		std::fs::remove_dir_all(&dir).unwrap();
		Kept { file, hash, pieces }
	}

	/// How long the file `kept` takes, as [`stamps_took`].
	fn file_took(kept: &Kept, peers: usize, way: &Way, warm: bool) -> Micros {
		let len = kept.file.len();
		let dir =
			crate::test_support::temp_dir(&format!("fetch-file-{len}-{peers}-{}-{warm}", way.loss));
		let (mut sim, begun) = after_a_block(peers, way, kept.pieces.clone(), warm);
		sim.world.file = Some(crate::aux_file::FileGet::new(&dir, &kept.hash, u64::MAX, 3));
		let over = sim
			.run_until(begun + 120 * SECOND, |world| world.over)
			.expect("it came");
		assert_eq!(sim.world.file.take().unwrap().finish().unwrap(), kept.hash);
		let hex = crate::mining::Hex(&kept.hash).to_string();
		assert!(std::fs::read(dir.join(hex)).unwrap() == kept.file);
		std::fs::remove_dir_all(&dir).unwrap();
		over - begun
	}

	/// A block's leaves and a file come about as soon as a block of as many
	/// bytes does, but for the round trips to know what's in them.
	#[test]
	fn leaves_and_files_come_as_fast_as_blocks() {
		let far = Way::new(mbit(100), 100 * MILLI, 10_000);
		let near = Way::new(mbit(100), 20 * MILLI, 0);
		let one = kept(1_000_000);
		for (way, name) in [(&far, "100 ms, 1% lost"), (&near, "20 ms")] {
			for (peers, warm) in [(1, true), (4, true), (1, false), (4, false)] {
				let few = stamps_took(40, peers, way, warm);
				let full = stamps_took((1 << 20) / 37, peers, way, warm);
				let file = file_took(&one, peers, way, warm);
				eprintln!(
					"{name}, {peers} peers, warm {warm}: 40 stamps {few} us, a full 1 MB {full}, a 1 MB file {file}"
				);
				assert!(few < 1_500 * MILLI && full < 2 * SECOND);
				assert!(file < 2 * SECOND);
			}
		}
	}

	/// And a file of 20 MB.
	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_a_large_file_comes_as_fast_as_blocks() {
		let far = Way::new(mbit(100), 100 * MILLI, 10_000);
		let near = Way::new(mbit(100), 20 * MILLI, 0);
		let large = kept(20_000_000);
		for (way, name) in [(&far, "100 ms, 1% lost"), (&near, "20 ms")] {
			for (peers, warm) in [(1, true), (4, true), (1, false), (4, false)] {
				let took = file_took(&large, peers, way, warm);
				eprintln!("{name}, {peers} peers, warm {warm}: a 20 MB file {took} us");
				assert!(took < 4 * SECOND);
			}
		}
	}

	/// Units come whole, each of one peer (so a bad one says whose it is),
	/// spread over the peers; the most a unit is, 96 parts, in one ask on a
	/// fast way. A unit held is no longer wanted.
	#[test]
	fn units_of_the_state_from_one_peer_each() {
		let way = Way::new(mbit(1_000), 5 * MILLI, 0);
		let truth = units(&[1, 2, packet::PART_SIZE + 1, crate::state_unit::MOST, 59_394]);
		let mut sim = units_from(3, &way, &truth);
		let at = units_held(&mut sim, truth.len(), 10 * SECOND);
		assert!(at.is_some(), "the units came");
		assert!(sim.world.banned.is_empty() && sim.world.failed == 0);
		assert_eq!(sim.allocations, 0, "fetching allocated");
		for (point, unit, _) in &truth {
			assert!(!sim.fetch.wanted_unit(point, *unit));
		}
		let sent: Vec<usize> = sim.nodes.iter().map(|node| node.parts_sent).collect();
		assert!(sent.iter().filter(|&&n| n > 0).count() >= 2, "{sent:?}");
		// Forgotten, none of that point's is asked for: another's are.
		assert!(sim.fetch.want_unit(&[8; 32], truth[0].1));
		assert!(sim.fetch.want_unit(&[9; 32], truth[0].1));
		sim.fetch.forget_units(&[8; 32]);
		assert!(!sim.fetch.wanted_unit(&[8; 32], truth[0].1));
		assert!(sim.fetch.wanted_unit(&[9; 32], truth[0].1));
	}

	/// Units have rooms of their own, as many as `UNIT_ROOMS`, beside the
	/// blocks': neither takes the other's.
	#[test]
	fn units_and_blocks_have_rooms_apart() {
		let truth = units(&[3_000; UNIT_ROOMS + 2]);
		let mut sim = units_from(1, &Way::new(mbit(100), 10 * MILLI, 0), &truth);
		assert!(sim.fetch.want(&[5; 32], 7));
		sim.fetch.give_rooms();
		let blocks = SIZES.rooms;
		let fetch = &sim.fetch;
		let unit = |r: usize| {
			matches!(
				fetch.wants[usize::from(fetch.rooms[r].want)].asked,
				Asked::State(_)
			)
		};
		assert_eq!(fetch.rooms.len(), blocks + UNIT_ROOMS);
		assert!(
			fetch.rooms[..blocks]
				.iter()
				.all(|room| room.bytes.len() == block_bytes::MOST)
		);
		assert!(
			fetch.rooms[blocks..]
				.iter()
				.all(|room| room.pooled && room.bytes.is_empty() && room.most == state_unit::MOST)
		);
		assert_eq!(fetch.pool.len(), POOL_CHUNKS * CHUNK);
		let live: Vec<usize> = (0..fetch.rooms.len())
			.filter(|&r| fetch.rooms[r].live)
			.collect();
		assert_eq!(live.len(), 1 + UNIT_ROOMS, "{live:?}");
		assert!(live.iter().all(|&r| unit(r) == (r >= blocks)), "{live:?}");
	}

	/// Over a long way, many units are out at once, of many peers: as
	/// many as there are rooms for units (here more than four), so a
	/// state isn't held to a round trip a unit or two.
	#[test]
	fn units_are_fetched_many_at_once_over_a_long_way() {
		let way = Way::new(mbit(1_000), 50 * MILLI, 0);
		let truth = units(&[60_000; 64]);
		let mut sim = units_from(8, &way, &truth);
		let at = units_held(&mut sim, truth.len(), 60 * SECOND).expect("the units came");
		// 749 ms with 16 rooms; 1,155 with 4.
		assert!(at < 950 * MILLI, "{at}");
		assert_eq!(sim.allocations, 0, "fetching allocated");
	}

	/// Pieces of the state, small as most are (12 KB), from a peer far
	/// away: as many asked at once as what's on the way is worth, not three
	/// a round trip. With three, and a unit of unknown length asked for as
	/// all of its most: 17.6 s from one peer 50 ms away, 34.7 s 100 ms
	/// away; 3.5 s and 6.6 s from eight. Now 1.8 s, 2.7 s, 0.58 s and 1.3 s
	/// (the first second or so the rate rising, as it does for a block).
	#[test]
	fn small_units_fill_the_way() {
		for (peers, rtt, most) in [
			(1, 50, 2_300),
			(1, 100, 3_400),
			(8, 50, 800),
			(8, 100, 1_700),
		] {
			let way = Way::new(mbit(100), rtt * MILLI, 0);
			let truth = units(&[12_000; 1024]);
			let mut sim = units_from(peers, &way, &truth);
			let at = units_held(&mut sim, truth.len(), 120 * SECOND).expect("the units came");
			assert!(at < most * MILLI, "{peers} peers, {rtt} ms: {at}");
			assert!(sim.world.banned.is_empty() && sim.world.failed == 0);
			assert_eq!(sim.allocations, 0, "fetching allocated");
			assert_eq!(
				sim.fetch.free_chunks.len(),
				POOL_CHUNKS,
				"the pool is given back"
			);
		}
	}

	/// Units, more than the pool holds at once (here lists, of a unit's
	/// most), wait for its chunks: none is put past them, and all come.
	#[test]
	fn units_wait_for_room_in_the_pool() {
		let way = Way::new(mbit(1_000), 20 * MILLI, 0);
		let truth = units(&[state_unit::MOST; 160]);
		const { assert!(160 * state_unit::MOST > POOL_CHUNKS * CHUNK) };
		let mut sim = units_from(4, &way, &truth);
		let held =
			|n: usize| move |world: &World| (world.units_held.len() >= n).then_some(world.now);
		sim.run_until(60 * SECOND, held(8)).expect("units came");
		// Not room for another, while rooms wait.
		let fetch = &sim.fetch;
		assert!(
			fetch.free_chunks.len() < UNIT_CHUNKS,
			"{}",
			fetch.free_chunks.len()
		);
		let rooms = &fetch.rooms[SIZES.rooms..];
		assert!(rooms.iter().any(|room| room.live && room.chunks.is_empty()));
		sim.run_until(60 * SECOND, held(truth.len()))
			.expect("the units came");
		assert!(sim.world.banned.is_empty() && sim.world.failed == 0);
		assert_eq!(sim.allocations, 0, "fetching allocated");
		assert_eq!(
			sim.fetch.free_chunks.len(),
			POOL_CHUNKS,
			"the pool is given back"
		);
		// None asked without room for it, so none sent twice.
		let sent: usize = sim.nodes.iter().map(|node| node.parts_sent).sum();
		assert_eq!(sent, truth.len() * UNIT_PARTS, "{sent}");
	}

	/// A unit's chunks past its parts are given back as its length is
	/// known: here, small ones (one chunk) first asked for more, with
	/// lists among them (all a unit may have).
	#[test]
	fn a_unit_gives_back_chunks_it_doesnt_need() {
		let way = Way::new(mbit(100), 20 * MILLI, 0);
		let mut sizes = vec![state_unit::MOST; 8];
		sizes.extend([3_000; 200]);
		let truth = units(&sizes);
		let mut sim = units_from(4, &way, &truth);
		let held =
			|n: usize| move |world: &World| (world.units_held.len() >= n).then_some(world.now);
		fn known(fetch: &Fetch) -> impl Iterator<Item = &Room> {
			let rooms = fetch.rooms.iter();
			rooms.filter(|room| room.pooled && room.live && room.count > 0)
		}
		let fit = |room: &Room| room.chunks.len() == usize::from(room.count).div_ceil(CHUNK_PARTS);
		let (mut most, mut seen) = (0, 0);
		for n in 9..60 {
			sim.run_until(60 * SECOND, held(n)).expect("units came");
			assert!(known(&sim.fetch).all(fit));
			seen += known(&sim.fetch).filter(|room| room.count < 4).count();
			let rooms = &sim.fetch.rooms;
			most = most.max(rooms.iter().map(|room| room.chunks.len()).max().unwrap());
		}
		assert_eq!(most, UNIT_CHUNKS);
		assert!(seen > 0, "a small one seen partway");
		sim.run_until(60 * SECOND, held(truth.len()))
			.expect("the units came");
		assert_eq!(sim.fetch.free_chunks.len(), POOL_CHUNKS);
	}

	/// Units no longer wanted while they're asked: their asks go, and
	/// what they had of the pool. A part that comes later is of no ask.
	#[test]
	fn units_forgotten_while_asked_give_all_back() {
		let way = Way::new(mbit(100), 50 * MILLI, 0);
		let truth = units(&[12_000; 512]);
		let mut sim = units_from(2, &way, &truth);
		let held = |world: &World| (world.units_held.len() >= 64).then_some(world.now);
		sim.run_until(60 * SECOND, held).expect("units came");
		let fetch = &sim.fetch;
		let unit_asks = &fetch.asks[fetch.block_asks..];
		assert!(unit_asks.iter().any(|ask| ask.live));
		sim.fetch.forget_units(&truth[0].0);
		let fetch = &sim.fetch;
		assert!(fetch.asks.iter().all(|ask| !ask.live));
		assert!(fetch.rooms.iter().all(|room| !room.live && room.out == 0));
		assert_eq!(fetch.free_chunks.len(), POOL_CHUNKS);
		let count = sim.world.units_held.len();
		sim.run_until(sim.now + SECOND, |_| None);
		assert_eq!(sim.world.units_held.len(), count);
		assert_eq!(sim.allocations, 0, "fetching allocated");
	}

	/// The peers connected are kept in order, each once, as they come and
	/// go.
	#[test]
	fn the_peers_online_are_kept() {
		let mut fetch = Fetch::new(SIZES, [0; 32]);
		for peer in [3, 1, 2] {
			fetch.connect(peer, [0; 16], true, MILLI);
		}
		fetch.disconnect(1);
		fetch.connect(3, [0; 16], true, MILLI);
		fetch.connect(0, [0; 16], true, MILLI);
		assert_eq!(fetch.online, [0, 2, 3]);
		fetch.disconnect(5);
		assert_eq!(fetch.online, [0, 2, 3]);
	}

	/// A peer busy with units, as many asks as it may have, is still
	/// asked for a block: its asks for units don't count against it.
	#[test]
	fn a_peer_busy_with_units_is_asked_for_a_block() {
		let way = Way::new(mbit(100), 50 * MILLI, 0);
		let truth = units(&[12_000; 2048]);
		let mut sim = units_from(1, &way, &truth);
		let units = |world: &World| (world.units_held.len() > 256).then_some(world.now);
		sim.run_until(60 * SECOND, units).expect("units came");
		let out = |sim: &Sim| {
			let asks = &sim.fetch.peers[0].asks;
			asks.iter().filter(|&&a| a != NOBODY).count()
		};
		assert!(out(&sim) > ASKS, "{}", out(&sim));
		let block = block(25_000, 1);
		let id = id_of(&block);
		sim.world.truth.push((id, block.clone()));
		sim.nodes[0].block = Some(block);
		sim.tips();
		let since = sim.now;
		let at = sim.run(&[id], 60 * SECOND).expect("the block came");
		assert!(sim.world.units_held.len() < truth.len(), "before the units");
		assert!(at - since < 500 * MILLI, "{}", at - since);
	}

	/// A unit longer than a unit is, from a peer, is let go: never put
	/// past its room.
	#[test]
	fn a_unit_longer_than_its_room_is_let_go() {
		let way = Way::new(mbit(100), 10 * MILLI, 0);
		let truth = units(&[state_unit::MOST]);
		let mut sim = units_from(1, &way, &truth);
		sim.nodes[0].lie = Lie::Long;
		assert!(units_held(&mut sim, 1, 3 * SECOND).is_none());
		assert!(sim.nodes[0].parts_sent > 0);
		assert_eq!(sim.allocations, 0, "fetching allocated");
		// Forgotten, its chunks are given back.
		sim.fetch.forget_units(&truth[0].0);
		assert_eq!(sim.fetch.free_chunks.len(), POOL_CHUNKS);
	}

	/// A peer that doesn't serve the point answers `NO_STATE`, and isn't
	/// asked again for that unit: the others are.
	#[test]
	fn a_peer_without_the_point_isnt_asked_again() {
		let way = Way::new(mbit(100), 10 * MILLI, 0);
		let truth = units(&[3_000, 3_000, 3_000]);
		let mut sim = units_from(2, &way, &truth);
		sim.nodes[0].units.clear();
		assert!(units_held(&mut sim, truth.len(), 10 * SECOND).is_some());
		assert_eq!(sim.nodes[0].parts_sent, 0);
		assert!(sim.world.banned.is_empty());
	}

	/// A unit that isn't the one, all of one peer, bans that peer: and it's
	/// asked of another.
	/// A unit all of one connection says so; one whose parts came from two
	/// (the first went quiet partway), says it's of nobody in particular.
	#[test]
	fn a_unit_says_who_sent_it_if_one_did() {
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		let truth = units(&[crate::state_unit::MOST]);
		let mut sim = units_from(2, &way, &truth);
		assert!(units_held(&mut sim, 1, 20 * SECOND).is_some());
		assert_eq!(sim.world.froms, [Some(sim.fetch.who_of(0))]);
		let mut sim = units_from(2, &way, &truth);
		sim.nodes[0].to.down.push(30 * MILLI..3_600 * SECOND);
		assert!(units_held(&mut sim, 1, 60 * SECOND).is_some());
		let sent: Vec<usize> = sim.nodes.iter().map(|node| node.parts_sent).collect();
		assert!(sent.iter().all(|&n| n > 0), "{sent:?}");
		assert_eq!(sim.world.froms, [None]);
	}

	#[test]
	fn a_false_unit_bans_its_sender() {
		let way = Way::new(mbit(100), 10 * MILLI, 0);
		let truth = units(&[3_000, 3_000, 3_000, 3_000]);
		let mut sim = units_from(3, &way, &truth);
		sim.nodes[1].lie = Lie::Every;
		assert!(units_held(&mut sim, truth.len(), 20 * SECOND).is_some());
		assert_eq!(sim.world.banned, [1]);
		assert!(sim.world.failed > 0);
		assert_eq!(
			sim.fetch.free_chunks.len(),
			POOL_CHUNKS,
			"the pool is given back"
		);
	}

	#[test]
	fn a_block_from_one_peer_on_a_good_way() {
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		let (sim, at) = fetch_from(1, &way, 420_000, 10 * SECOND);
		// 420 KB at 10 Mbit/s is 0.34 s, after a few doublings.
		let at = at.expect("the block came");
		assert!(at < 600 * MILLI, "{at}");
		assert!(sim.world.banned.is_empty());
		assert_eq!(sim.allocations, 0, "fetching allocated");
	}

	#[test]
	fn what_is_lost_is_asked_again_at_once() {
		// The way is down for a moment, at any moment of a block's coming: so
		// the end of an ask is lost, or the ask itself, or its beginning.
		// Whatever it was, it's asked again as soon as it's seen to be lost:
		// a round trip or two and the least silence, and not when there's
		// next something else to do.
		let way = Way::new(mbit(100), 20 * MILLI, 0);
		let (_, whole) = fetch_from(1, &way, 420_000, 10 * SECOND);
		let whole = whole.expect("the block came");
		let late = |from: Micros, down: Micros, first: usize| {
			let mut way = way.clone();
			way.down.push(from..from + down);
			let mut sim = Sim::new(SIZES);
			sim.fetch.next_ask[0] = first;
			let (sim, at) = fetch_by(sim, 1, &way, 420_000, 10 * SECOND);
			assert!(sim.world.banned.is_empty());
			at.expect("the block came").saturating_sub(whole)
		};
		let moments = |step: Micros| (0..whole).step_by((step * MILLI) as usize);
		let worst = moments(2)
			.map(|from| late(from, 5 * MILLI, 0))
			.max()
			.unwrap();
		assert!(worst < 250 * MILLI, "{worst}");
		// Down for longer, all that's out is lost, and what's asked again: one
		// ask after another is then seen to be, wherever they are among the
		// asks: here the table's last, and those after them its first.
		let last = SIZES.peers * ASKS - 1;
		let worst = moments(10)
			.flat_map(|from| (0..ASKS).map(move |before| (from, last - before)))
			.map(|(from, first)| late(from, 300 * MILLI, first))
			.max();
		assert!(worst.unwrap() < 1_800 * MILLI, "{worst:?}");
	}

	#[test]
	fn a_crew_of_eight_is_faster_than_one() {
		let way = Way::new(mbit(10), 50 * MILLI, 0);
		let (_, one) = fetch_from(1, &way, block_bytes::MOST, 30 * SECOND);
		let (sim, eight) = fetch_from(8, &way, block_bytes::MOST, 30 * SECOND);
		let (one, eight) = (one.unwrap(), eight.unwrap());
		// 2 MB at 10 Mbit/s is 1.6 s from one peer.
		assert!(one < 2_300 * MILLI, "{one}");
		assert!(
			eight < 800 * MILLI && eight * 2 < one,
			"{eight} against {one}"
		);
		assert!(sim.world.banned.is_empty());
	}

	#[test]
	fn a_slow_way_that_comes_and_goes() {
		// 56 kbit/s, 2 s round trips, 10% lost, and down for 5 minutes.
		let mut way = Way::new(56_000, 2 * SECOND, 100_000);
		way.down.push(30 * SECOND..330 * SECOND);
		let (sim, at) = fetch_from(1, &way, 420_000, 1_200 * SECOND);
		// About 60 s of sending, and the outage: it isn't given up.
		let at = at.expect("the block came");
		assert!(at > 330 * SECOND && at < 480 * SECOND, "{at}");
		assert!(sim.world.banned.is_empty());
		assert_eq!(sim.allocations, 0, "fetching allocated");
	}

	#[test]
	fn the_most_a_block_is_on_a_slow_way() {
		let way = Way::new(56_000, 2 * SECOND, 100_000);
		let (_, at) = fetch_from(1, &way, block_bytes::MOST, 1_200 * SECOND);
		// About 320 s at what the way carries with 10% lost.
		let at = at.expect("the block came");
		assert!(at < 400 * SECOND, "{at}");
	}

	#[test]
	fn satellite_and_wi_fi() {
		// 20 Mbit/s with 600 ms round trips, 1% lost.
		let way = Way::new(mbit(20), 600 * MILLI, 10_000);
		let (_, at) = fetch_from(3, &way, block_bytes::MOST, 60 * SECOND);
		let at = at.expect("the block came");
		assert!(at < 5 * SECOND, "{at}");
		// 50 Mbit/s with 5 ms, 3% lost: loss doesn't slow it much.
		let way = Way::new(mbit(50), 5 * MILLI, 30_000);
		let (_, at) = fetch_from(4, &way, block_bytes::MOST, 60 * SECOND);
		let at = at.expect("the block came");
		assert!(at < 330 * MILLI, "{at}");
	}

	#[test]
	fn a_fast_way_is_used_near_its_most() {
		let way = Way::new(mbit(1_000), MILLI, 0);
		let mut sim = Sim::new(SIZES);
		let first = block(block_bytes::MOST, 1);
		let second = block(block_bytes::MOST, 2);
		for block in [&first, &second] {
			sim.world.truth.push((id_of(block), block.clone()));
		}
		sim.peers(8, &way, &first);
		sim.tips();
		let at = sim.run(&[id_of(&first)], 10 * SECOND).unwrap();
		assert!(at < 250 * MILLI, "{at}");
		// The second, what's known of the ways kept: 2 MB over 8 Gbit/s
		// in all is 2 ms, and a round trip, and a few asks.
		for node in &mut sim.nodes {
			node.block = Some(second.clone());
		}
		sim.tips();
		let start = sim.now;
		let at = sim.run(&[id_of(&second)], start + 10 * SECOND).unwrap();
		assert!(at - start < 15 * MILLI, "{}", at - start);
		assert_eq!(sim.allocations, 0, "fetching allocated");
	}

	#[test]
	fn a_way_slower_after_a_while_is_followed() {
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		let mut sim = Sim::new(SIZES);
		let (first, second) = (block(420_000, 1), block(420_000, 2));
		for block in [&first, &second] {
			sim.world.truth.push((id_of(block), block.clone()));
		}
		sim.peers(1, &way, &first);
		sim.tips();
		sim.run(&[id_of(&first)], 10 * SECOND).unwrap();
		// Ten minutes on, the way is a tenth as fast.
		let start = sim.now + 600 * SECOND;
		sim.now = start;
		let slow = Way::new(mbit(1), 20 * MILLI, 0);
		sim.nodes[0].to = slow.clone();
		sim.nodes[0].from = slow;
		sim.nodes[0].block = Some(second.clone());
		sim.nodes[0].parts_sent = 0;
		sim.tips();
		let at = sim.run(&[id_of(&second)], start + 60 * SECOND).unwrap();
		// 420 KB at 1 Mbit/s is 3.4 s. Asked at the old pace at first, more
		// is sent than comes, until what comes says how fast the way is now.
		assert!(at - start < 4 * SECOND, "{}", at - start);
		let parts = usize::from(packet::parts_of(second.len()));
		assert!(
			sim.nodes[0].parts_sent < parts * 3 / 2,
			"{}",
			sim.nodes[0].parts_sent
		);
	}

	#[test]
	fn a_slow_peer_doesnt_hold_the_block_up() {
		let mut sim = Sim::new(SIZES);
		let truth = block(420_000, 1);
		let id = id_of(&truth);
		sim.world.truth.push((id, truth.clone()));
		let fast = Way::new(mbit(10), 20 * MILLI, 0);
		let slow = Way::new(256_000, 20 * MILLI, 0);
		sim.peer(slow.clone(), slow, Some(&truth));
		sim.peers(2, &fast, &truth);
		sim.tips();
		// The slow one alone would take 13 s; the fast ones take over.
		let at = sim.run(&[id], 30 * SECOND).unwrap();
		assert!(at < 450 * MILLI, "{at}");
	}

	#[test]
	fn a_peer_that_sends_a_false_part_is_banned() {
		let mut sim = Sim::new(SIZES);
		let truth = block(420_000, 1);
		let id = id_of(&truth);
		sim.world.truth.push((id, truth.clone()));
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		sim.peers(3, &way, &truth);
		// Each part a lie somewhere in what it's asked for.
		sim.nodes[1].lie = Lie::Part(0);
		sim.nodes[0].lie = Lie::Part(0);
		sim.nodes[2].lie = Lie::None;
		sim.tips();
		let at = sim.run(&[id], 30 * SECOND);
		assert!(at.is_some());
		let mut banned = sim.world.banned.clone();
		banned.sort();
		// Whoever sent part 0 false; the honest one never.
		assert!(!banned.is_empty() && !banned.contains(&2), "{banned:?}");
		assert_eq!(sim.world.failed, 0);
	}

	#[test]
	fn a_false_list_backed_by_more_loses_to_the_block() {
		let mut sim = Sim::new(SIZES);
		let truth = block(420_000, 1);
		let id = id_of(&truth);
		sim.world.truth.push((id, truth.clone()));
		// The same header, a section of it false, and a list to match.
		let mut false_block = truth.clone();
		false_block[5 * SECTION_SIZE + 7] ^= 1;
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		sim.peers(3, &way, &false_block);
		let honest = sim.peer(way.clone(), way, Some(&truth));
		sim.tips();
		let at = sim.run(&[id], 30 * SECOND);
		assert!(at.is_some());
		let mut banned = sim.world.banned.clone();
		banned.sort();
		assert_eq!(banned, [0, 1, 2]);
		assert!(!banned.contains(&honest));
		assert!(sim.world.bad.is_empty());
		// The honest one's room took what the lists agree on from the
		// other: it was asked only for the section they don't.
		assert!(
			sim.nodes[honest].parts_sent <= SPAN,
			"{}",
			sim.nodes[honest].parts_sent
		);
	}

	#[test]
	fn when_no_list_holds_the_block_is_bad() {
		let mut sim = Sim::new(SIZES);
		let truth = block(100_000, 1);
		let id = id_of(&truth);
		// Nothing holds.
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		sim.peers(2, &way, &truth);
		sim.tips();
		assert!(sim.run(&[id], 5 * SECOND).is_none());
		assert_eq!(sim.world.bad, [id]);
		assert_eq!(sim.world.banned.len(), 2);
		assert!(!sim.fetch.wanted(&id));
	}

	#[test]
	fn a_block_with_no_list_from_one_peer_at_a_time() {
		let mut sim = Sim::new(SIZES);
		let truth = block(300_000, 1);
		let id = id_of(&truth);
		sim.world.truth.push((id, truth.clone()));
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		// One without it says so; then the outbound one, which sends a false
		// block; then the inbound one, which has it.
		sim.peer(way.clone(), way.clone(), None);
		sim.peer(way.clone(), way.clone(), Some(&truth));
		let liar = sim.peer(way.clone(), way, Some(&truth));
		sim.nodes[liar].lie = Lie::Part(3);
		assert!(sim.fetch.want(&id, 9));
		let at = sim.run(&[id], 30 * SECOND);
		assert!(at.is_some());
		assert_eq!(sim.world.banned, [liar]);
		assert_eq!(sim.world.failed, 1);
	}

	/// What a peer said it hasn't it's asked for again once its tip is one that comes
	/// after it, and not before.
	#[test]
	fn what_a_peer_hadnt_its_asked_for_once_it_may_have_it() {
		let mut sim = Sim::new(SIZES);
		let truth = block(50_000, 1);
		let id = id_of(&truth);
		let (tip, batch) = ([4; 32], vec![1; 2 * crate::header::BYTES]);
		sim.world.truth.push((id, truth.clone()));
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		for _ in 0..2 {
			sim.peer(way.clone(), way.clone(), None);
		}
		assert!(sim.fetch.want(&id, 9) && sim.fetch.want_headers(&tip, 0, 2));
		assert!(sim.run(&[id], 2 * SECOND).is_none());
		let asks = |sim: &Sim| [0, 1].map(|peer| sim.nodes[peer].asks_got);
		let refused = |sim: &Sim| {
			let find = |asked, id, height| sim.fetch.find_want(asked, id, height).unwrap();
			let wants = [find(Asked::Block, &id, 9), find(Asked::Headers, &tip, 0)];
			[0, 1].map(|peer| wants.map(|w| sim.fetch.refused(w, peer)))
		};
		assert_eq!((asks(&sim), refused(&sim)), ([2, 2], [[true; 2]; 2]));
		// They have both by now. It's not known of a tip below it, nor of one that
		// isn't of our chain.
		sim.nodes[1].more.push(truth.clone());
		for node in &mut sim.nodes {
			node.batches.push((tip, 0, batch.clone()));
		}
		sim.world.true_batches.push((tip, 0, batch));
		sim.fetch.is_at(1, (&[8; 32], 8), true);
		sim.fetch.is_at(1, (&[9; 32], 20), false);
		assert_eq!(refused(&sim), [[true; 2]; 2]);
		sim.fetch.is_at(0, (&tip, 20), false);
		assert_eq!(refused(&sim), [[true, false], [true; 2]]);
		sim.fetch.is_at(1, (&[9; 32], 9), true);
		assert_eq!(refused(&sim), [[true, false], [false, true]]);
		let at = sim.run(&[id], 4 * SECOND);
		assert!(at.is_some() && sim.world.banned.is_empty());
		// Of the block itself, whoever's chain it's on.
		assert!(sim.fetch.want(&id, 9));
		let w = sim.fetch.find_want(Asked::Block, &id, 9).unwrap();
		sim.fetch.refuse(w, 0);
		sim.fetch.is_at(1, (&id, 9), false);
		assert!(sim.fetch.refused(w, 0));
		sim.fetch.is_at(0, (&id, 9), false);
		assert!(!sim.fetch.refused(w, 0));
	}

	#[test]
	fn a_part_of_no_ask_is_dropped() {
		let mut sim = Sim::new(SIZES);
		let truth = block(100_000, 1);
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		sim.peers(2, &way, &truth);
		sim.tips();
		sim.poll();
		let (peer, ask) = sim
			.events
			.iter()
			.find_map(|Reverse(event)| match &event.what {
				What::ToPeer(peer, packet) => Some((*peer, packet.clone())),
				_ => None,
			})
			.unwrap();
		let id = Header::parse(&ask).unwrap().id;
		let first = usize::from(packet::read_get_block(&ask).unwrap().runs()[0].first);
		let mut world = World::new();
		let mut out = [0; MAX_PACKET_SIZE];
		let part = |seq: u16, out: &mut [u8; MAX_PACKET_SIZE]| {
			let len = packet::block_fragment(id, &truth, seq, out);
			(Header::parse(&out[..len]).unwrap(), len)
		};
		let (header, len) = part(first as u16, &mut out);
		let got = |fetch: &Fetch, seq: usize| fetch.rooms.iter().any(|room| room.got.get(seq));
		// From another peer, or with another ID, or short, or of another
		// count: not taken.
		assert!(
			!sim.fetch
				.fragment(1 - peer, &header, &out[..len], 0, &mut world)
		);
		let mut other = header;
		other.id[5] ^= 1;
		assert!(!sim.fetch.fragment(peer, &other, &out[..len], 0, &mut world));
		assert!(
			!sim.fetch
				.fragment(peer, &header, &out[..len - 1], 0, &mut world)
		);
		let wrong = Header {
			count: header.count + 1,
			..header
		};
		assert!(!sim.fetch.fragment(peer, &wrong, &out[..len], 0, &mut world));
		assert!(!got(&sim.fetch, first));
		// A part not asked for: not taken.
		let (far, len) = part(70, &mut out);
		assert!(!sim.fetch.fragment(peer, &far, &out[..len], 0, &mut world));
		assert!(!got(&sim.fetch, 70));
		// And the part asked for, from the peer asked, is.
		let (header, len) = part(first as u16, &mut out);
		sim.fetch
			.fragment(peer, &header, &out[..len], 0, &mut world);
		assert!(got(&sim.fetch, first));
		// A NO_BLOCK of no ask is nothing.
		assert!(!sim.fetch.no_block(peer, &[9; 16], 0));
		assert!(world.sent.is_empty() && world.banned.is_empty());
	}

	#[test]
	fn a_peer_that_goes_is_done_without() {
		let mut sim = Sim::new(SIZES);
		let truth = block(420_000, 1);
		let id = id_of(&truth);
		sim.world.truth.push((id, truth.clone()));
		let way = Way::new(mbit(1), 20 * MILLI, 0);
		sim.peers(3, &way, &truth);
		sim.tips();
		assert!(sim.run(&[id], 300 * MILLI).is_none());
		// Two go: the last one has it all to send.
		sim.fetch.disconnect(0);
		sim.fetch.disconnect(1);
		let at = sim.run(&[id], 30 * SECOND).unwrap();
		assert!(sim.world.banned.is_empty());
		// 420 KB at 1 Mbit/s is 3.4 s, a third of it sent before.
		assert!(at < 4 * SECOND, "{at}");
		assert!(
			sim.fetch.peers[0..2]
				.iter()
				.all(|p| !p.on && p.asks_out() == 0)
		);
	}

	#[test]
	fn blocks_wait_for_a_room_and_one_forgotten_frees_it() {
		let mut sim = Sim::new(Sizes { rooms: 1, ..SIZES });
		let (first, second) = (block(50_000, 1), block(50_000, 2));
		let (a, b) = (id_of(&first), id_of(&second));
		sim.world.truth.push((b, second.clone()));
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		// Nobody has the first: it holds the one room, asked of each in turn.
		sim.peers(2, &way, &second);
		assert!(sim.fetch.want(&a, 9) && sim.fetch.want(&b, 9));
		assert!(sim.fetch.want(&a, 9), "wanted already");
		assert!(sim.run(&[b], 2 * SECOND).is_none());
		assert!(sim.fetch.wanted(&a) && sim.fetch.wanted(&b));
		sim.fetch.forget(&a);
		assert!(!sim.fetch.wanted(&a));
		assert!(sim.run(&[b], 4 * SECOND).is_some());
		assert!(!sim.fetch.wanted(&b));
		// Forgetting what isn't wanted does nothing.
		sim.fetch.forget(&a);
	}

	#[test]
	fn what_there_is_no_room_for_is_refused() {
		let mut fetch = Fetch::new(
			Sizes {
				rooms: 1,
				peers: 8,
				crew: 2,
				wants: 2,
			},
			[1; 32],
		);
		let mut list = [[0; SECTION_HASH]; MAX_SECTIONS];
		let tip_of = |seed: u8, list: &mut [SectionHash; MAX_SECTIONS]| {
			let truth = block(50_000, seed);
			let hashes = packet::section_hashes(&truth, list).len();
			(header_of(&truth), truth.len(), hashes)
		};
		let (header, len, hashes) = tip_of(1, &mut list);
		// Not from a peer that isn't connected.
		let tip = Tip {
			header,
			len,
			next: 0,
			work: 0,
			hashes: &list[..hashes],
		};
		assert!(!fetch.offer(0, &tip));
		for peer in 0..8 {
			fetch.connect(peer, [1; 16], true, MILLI);
		}
		// Four lists of a block, and no more.
		for peer in 0..4 {
			list[0][0] = peer as u8;
			let tip = Tip {
				header,
				len,
				next: 0,
				work: 0,
				hashes: &list[..hashes],
			};
			assert!(fetch.offer(peer, &tip));
		}
		list[0][0] = 9;
		let fifth = Tip {
			header,
			len,
			next: 0,
			work: 0,
			hashes: &list[..hashes],
		};
		assert!(!fetch.offer(4, &fifth));
		// Backing another list of it leaves the first.
		list[0][0] = 1;
		let tip = Tip {
			header,
			len,
			next: 0,
			work: 0,
			hashes: &list[..hashes],
		};
		assert!(fetch.offer(0, &tip));
		let want = &fetch.wants[0];
		let backers: Vec<u16> = want.lists[..4].iter().map(|list| list.backers).collect();
		assert_eq!(backers, [0, 2, 1, 1]);
		// Two blocks wanted, and no more.
		assert!(fetch.want(&[7; 32], 1));
		assert!(!fetch.want(&[8; 32], 1));
		let (other, len, hashes) = tip_of(2, &mut list);
		let tip = Tip {
			header: other,
			len,
			next: 0,
			work: 0,
			hashes: &list[..hashes],
		};
		assert!(!fetch.offer(5, &tip));
	}

	#[test]
	fn a_slot_used_again_isnt_blamed_for_its_last_peer() {
		let mut fetch = Fetch::new(SIZES, [1; 32]);
		let mut world = World::new();
		fetch.connect(3, [1; 16], true, MILLI);
		let before = fetch.peers[3].who(3);
		fetch.connect(3, [2; 16], false, MILLI);
		fetch.ban(before, &mut world);
		assert!(world.banned.is_empty() && fetch.peers[3].on);
		let now = fetch.peers[3].who(3);
		fetch.ban(now, &mut world);
		assert_eq!(world.banned, [3]);
		assert!(!fetch.peers[3].on);
		// Nor anyone, for a part nobody sent.
		fetch.ban(Who::NOBODY, &mut world);
		assert_eq!(world.banned, [3]);
	}

	#[test]
	fn a_block_with_no_list_is_no_more_than_a_block_may_be() {
		let mut fetch = Fetch::new(SIZES, [1; 32]);
		let mut world = World::new();
		fetch.connect(0, [1; 16], true, MILLI);
		assert!(fetch.want(&[7; 32], 1));
		fetch.poll(0, &mut world);
		let (peer, len, ask) = world.sent[0];
		let id = Header::parse(&ask[..len]).unwrap().id;
		assert_eq!(peer, 0);
		// The first parts, of a block of the most parts: a full last part
		// would be more than a block may be.
		let mut out = [0u8; MAX_PACKET_SIZE];
		let header = Header {
			kind: Type::BlockFragment,
			id,
			seq: 0,
			count: MAX_BLOCK_FRAGMENTS,
		};
		out[..packet::HEADER_SIZE].copy_from_slice(&header.to_bytes());
		let packet = &out[..MAX_PACKET_SIZE];
		assert!(!fetch.fragment(0, &header, packet, 10, &mut world));
		assert_eq!(fetch.rooms[0].count, MAX_BLOCK_FRAGMENTS);
		// The last part, full: refused, and the room not written past.
		let last = Header {
			seq: MAX_BLOCK_FRAGMENTS - 1,
			..header
		};
		let ask = &mut fetch.asks[usize::from(u16::from_le_bytes([id[0], id[1]]))];
		ask.runs[0] = Run {
			first: 0,
			count: MAX_BLOCK_FRAGMENTS,
		};
		out[..packet::HEADER_SIZE].copy_from_slice(&last.to_bytes());
		assert!(!fetch.fragment(0, &last, &out[..MAX_PACKET_SIZE], 20, &mut world));
		assert_eq!(fetch.rooms[0].len, 0);
		// One that ends at the most is taken, and its ask is over.
		let end = block_bytes::MOST - usize::from(MAX_BLOCK_FRAGMENTS - 1) * PART_SIZE;
		let len = packet::HEADER_SIZE + end;
		assert!(fetch.fragment(0, &last, &out[..len], 30, &mut world));
		assert_eq!(fetch.rooms[0].len, block_bytes::MOST);
		assert!(world.banned.is_empty());
	}

	#[test]
	fn the_first_asks_share_the_block_evenly() {
		let mut fetch = Fetch::new(SIZES, [1; 32]);
		let mut world = World::new();
		let truth = block(420_000, 1);
		let mut list = [[0; SECTION_HASH]; MAX_SECTIONS];
		let tip = Tip {
			header: header_of(&truth),
			len: truth.len(),
			next: 0,
			work: 0,
			hashes: packet::section_hashes(&truth, &mut list),
		};
		for peer in 0..3 {
			fetch.connect(peer, [1; 16], true, 50 * MILLI);
			// Fast ways, known: what each is asked isn't held by its rate.
			let link = &mut fetch.peers[peer].link;
			link.rate = 100_000_000;
			link.startup = false;
			assert!(fetch.offer(peer, &tip));
		}
		fetch.poll(0, &mut world);
		let asked: Vec<(usize, Vec<Run>)> = world
			.sent
			.iter()
			.map(|(peer, len, packet)| {
				let ask = packet::read_get_block(&packet[..*len]).unwrap();
				(*peer, ask.runs().to_vec())
			})
			.collect();
		// 305 parts, 10 sections: 4, 3 and 3 of them, a run to each.
		let run = |first, count| vec![Run { first, count }];
		assert_eq!(
			asked,
			[(0, run(0, 128)), (1, run(128, 96)), (2, run(224, 81))]
		);
	}

	#[test]
	fn a_false_part_in_a_section_of_two_senders_is_found() {
		let mut sim = Sim::new(SIZES);
		let truth = block(420_000, 1);
		let id = id_of(&truth);
		sim.world.truth.push((id, truth.clone()));
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		sim.peers(3, &way, &truth);
		// Starting, each is asked 16 parts: the first section is two peers'.
		sim.nodes[1].lie = Lie::Part(20);
		sim.tips();
		assert!(sim.run(&[id], 30 * SECOND).is_some());
		assert_eq!(sim.world.banned, [1]);
		assert_eq!(sim.world.failed, 0);
	}

	#[test]
	fn a_list_of_fewer_is_banned_when_the_block_holds() {
		let mut sim = Sim::new(SIZES);
		let truth = block(420_000, 1);
		let id = id_of(&truth);
		sim.world.truth.push((id, truth.clone()));
		let mut false_block = truth.clone();
		false_block[2 * SECTION_SIZE] ^= 1;
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		sim.peers(2, &way, &truth);
		let liar = sim.peer(way.clone(), way, Some(&false_block));
		sim.tips();
		assert!(sim.run(&[id], 30 * SECOND).is_some());
		assert_eq!(sim.world.banned, [liar]);
		assert_eq!(sim.world.failed, 0);
	}

	#[test]
	fn a_block_with_no_list_goes_to_the_next_peer_when_one_is_quiet() {
		let mut sim = Sim::new(SIZES);
		let truth = block(100_000, 1);
		let id = id_of(&truth);
		sim.world.truth.push((id, truth.clone()));
		let mut down = Way::new(mbit(10), 20 * MILLI, 0);
		down.down.push(0..Micros::MAX);
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		sim.peer(down.clone(), down, Some(&truth));
		sim.peer(way.clone(), way, Some(&truth));
		assert!(sim.fetch.want(&id, 9));
		let at = sim.run(&[id], 30 * SECOND).unwrap();
		// The first is asked, and quiet past twice its round trip.
		assert!(at < 2 * SECOND, "{at}");
		assert!(sim.world.banned.is_empty());
	}

	#[test]
	fn a_block_is_asked_of_no_more_than_the_crew() {
		let mut fetch = Fetch::new(Sizes { crew: 2, ..SIZES }, [1; 32]);
		let mut world = World::new();
		let truth = block(420_000, 1);
		let mut list = [[0; SECTION_HASH]; MAX_SECTIONS];
		let tip = Tip {
			header: header_of(&truth),
			len: truth.len(),
			next: 0,
			work: 0,
			hashes: packet::section_hashes(&truth, &mut list),
		};
		// Outbound first, then the rest.
		for peer in 0..4 {
			fetch.connect(peer, [1; 16], peer == 3, 50 * MILLI);
			assert!(fetch.offer(peer, &tip));
		}
		fetch.poll(0, &mut world);
		let mut asked: Vec<usize> = world.sent.iter().map(|&(peer, _, _)| peer).collect();
		asked.dedup();
		assert_eq!(asked, [3, 0]);
	}

	#[test]
	fn blocks_with_no_list_are_spread_over_the_peers() {
		// As in sync: blocks fetched back, a room each, from peers that
		// have them all.
		let mut sim = Sim::new(SIZES);
		let blocks: Vec<Vec<u8>> = (1..=4).map(|seed| block(420_000, seed)).collect();
		for block in &blocks {
			sim.world.truth.push((id_of(block), block.clone()));
		}
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		for _ in 0..4 {
			let peer = sim.peer(way.clone(), way.clone(), None);
			sim.nodes[peer].more = blocks.clone();
		}
		let ids: Vec<Hash> = blocks.iter().map(|block| id_of(block)).collect();
		for id in &ids {
			assert!(sim.fetch.want(id, 9));
		}
		let at = sim.run(&ids, 30 * SECOND).unwrap();
		// Each from its own peer, at once: about as long as one alone takes,
		// not four times as long.
		assert!(at < 600 * MILLI, "{at}");
		let sent: Vec<usize> = sim.nodes.iter().map(|node| node.parts_sent).collect();
		assert!(sent.iter().all(|&parts| parts >= 305), "{sent:?}");
	}

	/// The headers of a batch: `count` of them, made from `seed`.
	fn batch(count: u32, seed: u8) -> Vec<u8> {
		(0..count)
			.flat_map(|height| {
				BlockHeader {
					height,
					nonce: [seed; 32],
					..BlockHeader::default()
				}
				.to_bytes()
			})
			.collect()
	}

	/// The batch `(tip, first)` was held: when.
	fn held_batch(world: &World, tip: &Hash, first: u32) -> Option<Micros> {
		world
			.batches_held
			.iter()
			.find(|(at, from, _)| at == tip && *from == first)
			.map(|&(_, _, at)| at)
	}

	#[test]
	fn a_batch_of_headers_from_every_peer_on_the_chain() {
		let mut sim = Sim::new(SIZES);
		let tip = [7; 32];
		let headers = batch(packet::BATCH, 1);
		sim.world.true_batches.push((tip, 0, headers.clone()));
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		for peer in 0..4 {
			sim.peer(way.clone(), way.clone(), None);
			// One isn't on the chain: it says so, and isn't asked again.
			if peer != 2 {
				sim.nodes[peer].batches.push((tip, 0, headers.clone()));
			}
		}
		assert!(sim.fetch.want_headers(&tip, 0, packet::BATCH));
		assert!(sim.fetch.wanted_headers(&tip, 0));
		assert!(!sim.fetch.wanted_headers(&tip, packet::BATCH));
		assert!(!sim.fetch.wanted(&tip));
		let at = sim.run_until(10 * SECOND, |world| held_batch(world, &tip, 0));
		// 483 KB from three peers at 10 Mbit/s: about 0.13 s, after the
		// first asks.
		let at = at.expect("the batch came");
		assert!(at < 400 * MILLI, "{at}");
		assert!(!sim.fetch.wanted_headers(&tip, 0));
		let sent: Vec<usize> = sim.nodes.iter().map(|node| node.parts_sent).collect();
		assert_eq!(sent[2], 0, "{sent:?}");
		assert!(
			sent.iter().filter(|&&parts| parts > 50).count() == 3,
			"{sent:?}"
		);
		assert!(sim.world.banned.is_empty());
		assert_eq!(sim.allocations, 0, "fetching allocated");
	}

	#[test]
	fn a_false_header_bans_its_sender_and_is_asked_again() {
		let mut sim = Sim::new(SIZES);
		let tip = [7; 32];
		// The top batch: fewer than a batch, up to the tip.
		let headers = batch(1_000, 1);
		sim.world
			.true_batches
			.push((tip, 2 * packet::BATCH, headers.clone()));
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		for _ in 0..3 {
			let peer = sim.peer(way.clone(), way.clone(), None);
			sim.nodes[peer]
				.batches
				.push((tip, 2 * packet::BATCH, headers.clone()));
		}
		sim.nodes[1].lie = Lie::Every;
		assert!(sim.fetch.want_headers(&tip, 2 * packet::BATCH, 1_000));
		let at = sim.run_until(10 * SECOND, |world| {
			held_batch(world, &tip, 2 * packet::BATCH)
		});
		assert!(at.is_some());
		assert_eq!(sim.world.banned, [1]);
		assert_eq!(sim.allocations, 0, "fetching allocated");
	}

	#[test]
	fn a_batch_told_to_wait_is_kept_and_told_again() {
		let mut sim = Sim::new(SIZES);
		let tip = [7; 32];
		let headers = batch(300, 1);
		sim.world.true_batches.push((tip, 0, headers.clone()));
		sim.world.wait_until = 5 * SECOND;
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		let peer = sim.peer(way.clone(), way, None);
		sim.nodes[peer].batches.push((tip, 0, headers.clone()));
		assert!(sim.fetch.want_headers(&tip, 0, 300));
		let at = sim.run_until(30 * SECOND, |world| held_batch(world, &tip, 0));
		// Held at a poll after the wait, and not fetched again for it.
		let at = at.unwrap();
		assert!((5 * SECOND..7 * SECOND).contains(&at), "{at}");
		assert_eq!(sim.nodes[0].parts_sent, 60);
		// Batches of the tip are forgotten all at once.
		assert!(sim.fetch.want_headers(&tip, 0, 300));
		assert!(sim.fetch.want_headers(&tip, packet::BATCH, 10));
		assert!(sim.fetch.want_headers(&[8; 32], 0, 10));
		sim.fetch.forget_headers(&tip);
		assert!(!sim.fetch.wanted_headers(&tip, 0));
		assert!(!sim.fetch.wanted_headers(&tip, packet::BATCH));
		assert!(sim.fetch.wanted_headers(&[8; 32], 0));
	}

	#[test]
	fn a_part_of_a_block_isnt_one_of_a_batch() {
		let mut sim = Sim::new(SIZES);
		let tip = [7; 32];
		let headers = batch(10, 1);
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		sim.peer(way.clone(), way, None);
		assert!(sim.fetch.want_headers(&tip, 0, 10));
		sim.fetch.poll(0, &mut sim.world);
		let (peer, len, bytes) = sim.world.sent[0];
		let ask = packet::read_get_block(&bytes[..len]).unwrap();
		assert_eq!(
			(peer, ask.asked, ask.block, ask.height),
			(0, packet::Asked::Headers, tip, 0)
		);
		let id = Header::parse(&bytes[..len]).unwrap().id;
		let mut out = [0; MAX_PACKET_SIZE];
		// A block's part with the ask's ID isn't taken.
		let len = packet::block_fragment(id, &headers, 0, &mut out);
		let header = Header::parse(&out[..len]).unwrap();
		assert!(
			!sim.fetch
				.fragment(0, &header, &out[..len], 0, &mut sim.world)
		);
		assert!(!sim.fetch.rooms[0].got.get(0));
		assert_eq!(sim.fetch.headers_came(), 0);
		// Its own is.
		let len = packet::headers_fragment(id, &headers, 0, &mut out);
		let header = Header::parse(&out[..len]).unwrap();
		assert!(
			!sim.fetch
				.fragment(0, &header, &out[..len], 0, &mut sim.world)
		);
		assert!(sim.fetch.rooms[0].got.get(0));
		assert_eq!(sim.fetch.headers_came(), 1);
		// And come again, it's no more of them.
		(sim.fetch).fragment(0, &header, &out[..len], 0, &mut sim.world);
		assert_eq!(sim.fetch.headers_came(), 1);
	}

	#[test]
	fn a_false_part_from_a_peer_gone_is_asked_again() {
		let mut sim = Sim::new(SIZES);
		let tip = [7; 32];
		let headers = batch(10, 1);
		sim.world.true_batches.push((tip, 0, headers.clone()));
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		sim.peer(way.clone(), way, None);
		assert!(sim.fetch.want_headers(&tip, 0, 10));
		let mut out = [0; MAX_PACKET_SIZE];
		// Asks to `peer` answered, as `send` has them.
		let mut answer = |sim: &mut Sim, now: Micros, peer: usize, false_: bool| {
			sim.world.sent.clear();
			sim.fetch.poll(now, &mut sim.world);
			let (to, len, bytes) = sim.world.sent[0];
			assert_eq!(to, peer);
			let ask = packet::read_get_block(&bytes[..len]).unwrap();
			let id = Header::parse(&bytes[..len]).unwrap().id;
			for seq in ask
				.runs()
				.iter()
				.flat_map(|run| run.first..run.first + run.count)
			{
				let len = packet::headers_fragment(id, &headers, seq, &mut out);
				if false_ {
					out[len - 1] ^= 1;
				}
				let header = Header::parse(&out[..len]).unwrap();
				sim.fetch
					.fragment(peer, &header, &out[..len], now, &mut sim.world);
				if false_ {
					// It goes before the batch is whole.
					sim.fetch.disconnect(peer);
					return;
				}
			}
		};
		answer(&mut sim, 0, 0, true);
		let way = Way::new(mbit(10), 20 * MILLI, 0);
		sim.peer(way.clone(), way, None);
		answer(&mut sim, MILLI, 1, false);
		// Its part was false, and the one who sent it gone: it's asked again.
		assert!(!sim.fetch.rooms[0].got.get(0));
		assert!(sim.world.banned.is_empty());
		answer(&mut sim, 2 * MILLI, 1, false);
		assert!(held_batch(&sim.world, &tip, 0).is_some());
	}

	#[test]
	#[should_panic(expected = "a batch")]
	fn a_batch_is_wanted_from_a_batch_s_first_height() {
		Fetch::new(SIZES, [0; 32]).want_headers(&[1; 32], 3, 10);
	}

	#[test]
	#[should_panic(expected = "a batch")]
	fn a_batch_is_no_more_than_a_batch() {
		Fetch::new(SIZES, [0; 32]).want_headers(&[1; 32], 0, packet::BATCH + 1);
	}

	/// Syncs the headers of a chain of `height` from genesis, of peers over
	/// `ways`, peer `liar` sending every part false: when it was done.
	fn sync_headers(height: u32, ways: &[Way], liar: Option<usize>) -> (Sim, Option<Micros>) {
		let rules = header_sync::easy();
		let theirs = header_sync::chain_of(height, 1, &rules);
		let tip = *theirs.last().unwrap();
		let mut chain = TestChain::new(&[header_sync::genesis()], rules);
		chain.proven.push(tip.statement);
		let mut sim = Sim::new(SIZES);
		sim.world.sync = Some((HeaderSync::new(SIZES.peers, rules, 4), chain));
		let block = header_sync::block_of(&tip, header_sync::GOOD);
		for way in ways {
			let peer = sim.peer(way.clone(), way.clone(), Some(&block));
			for first in (0..height).step_by(packet::BATCH as usize) {
				let bytes = header_sync::batch_bytes(&theirs, height, first);
				sim.nodes[peer].batches.push((tip.id(), first, bytes));
			}
		}
		if let Some(liar) = liar {
			sim.nodes[liar].lie = Lie::Every;
		}
		let work = header_sync::work_of(&theirs, height, &rules);
		let told = header_sync::tip_of(&theirs, height, work);
		for peer in 0..ways.len() {
			let (sync, chain) = sim.world.sync.as_mut().unwrap();
			assert_eq!(sync.tip(peer, &told, header_sync::NOW, chain), Told::Synced);
		}
		let at = sim.run_until(600 * SECOND, |world| {
			let (_, chain) = world.sync.as_ref().unwrap();
			(!chain.synced.is_empty()).then_some(world.now)
		});
		let (_, chain) = sim.world.sync.as_ref().unwrap();
		if at.is_some() {
			assert_eq!(chain.ours, theirs);
		}
		(sim, at)
	}

	#[test]
	fn the_headers_of_a_chain_from_several_peers() {
		// About 19 weeks of headers, 2.4 MB, from four peers at 10 Mbit/s.
		let way = Way::new(mbit(10), 50 * MILLI, 0);
		let (sim, at) = sync_headers(10_000, &[way.clone(), way.clone(), way.clone(), way], None);
		// 2.4 MB at 40 Mbit/s is 0.47 s, after the block and the first asks.
		let at = at.expect("synced");
		assert!(at < 1_500 * MILLI, "{at}");
		assert!(sim.world.banned.is_empty());
		assert!(sim.nodes.iter().all(|node| node.parts_sent > 300));
		assert_eq!(sim.allocations, 0, "syncing allocated");
	}

	#[test]
	fn headers_with_a_liar_and_a_slow_peer() {
		let (fast, slow) = (
			Way::new(mbit(10), 50 * MILLI, 0),
			Way::new(mbit(1), 300 * MILLI, 10_000),
		);
		let ways = [fast.clone(), slow, fast.clone(), fast];
		let (sim, at) = sync_headers(10_000, &ways, Some(2));
		// The liar banned on its first false header; the slow peer taken
		// over from: about as fast as two fast peers alone.
		let at = at.expect("synced");
		assert!(at < 2_500 * MILLI, "{at}");
		assert_eq!(sim.world.banned, [2]);
		assert_eq!(sim.allocations, 0, "syncing allocated");
	}

	#[test]
	fn headers_on_a_slow_way_that_goes_down() {
		// 56 kbit/s, 2 s, 10% lost, and down for five minutes: slow, but it
		// gets there.
		let mut way = Way::new(56_000, 2 * SECOND, 100_000);
		way.down.push(20 * SECOND..320 * SECOND);
		let (sim, at) = sync_headers(1_000, &[way], None);
		// 236 KB at 7 KB/s is 34 s, and the five minutes.
		let at = at.expect("synced");
		assert!((300 * SECOND..420 * SECOND).contains(&at), "{at}");
		assert!(sim.world.banned.is_empty());
	}

	#[test]
	fn the_rate_follows_what_comes() {
		let mut link = Link::new(50 * MILLI);
		// Doubles what came while it grows by a quarter.
		link.delivered(200_000, link.rate);
		assert_eq!(link.rate, 400_000);
		link.delivered(390_000, link.rate);
		assert_eq!((link.rate, link.startup), (780_000, true));
		// When it stops growing for three asks, going: a quarter less first,
		// to empty the queue.
		for _ in 0..3 {
			link.delivered(400_000, link.rate);
		}
		assert_eq!((link.rate, link.startup, link.flat), (300_000, false, 3));
		// Then the best, but a quarter more one ask in eight. What's lost
		// lowers what came, but not the best of the last ten.
		let mut rates = Vec::new();
		for _ in 0..8 {
			link.tried = true;
			link.delivered(360_000, link.rate);
			rates.push(link.rate);
		}
		assert_eq!(
			rates,
			[
				400_000, 400_000, 400_000, 400_000, 400_000, 400_000, 500_000, 300_000
			]
		);
		// The faster rate stays till an ask has been sent at it.
		link.cycle = 7;
		for _ in 0..3 {
			link.tried = false;
			link.delivered(400_000, link.rate);
			assert_eq!((link.rate, link.cycle), (500_000, 0));
		}
		link.tried = true;
		link.delivered(400_000, link.rate);
		assert_eq!((link.rate, link.cycle), (300_000, 1));
		// Ten asks on, the best is what comes now.
		for _ in 0..10 {
			link.delivered(100_000, link.rate);
		}
		assert_eq!(link.best(), 100_000);
		// Never below a part a second, nor above the most.
		for _ in 0..10 {
			link.delivered(0, link.rate);
		}
		assert_eq!(link.rate, LEAST_RATE);
		assert_eq!(link.burst(), 1);
		link.delivered(u64::MAX, link.rate);
		assert_eq!(link.came[usize::from(link.next) - 1], MOST_RATE);
		assert_eq!(
			Link {
				rate: MOST_RATE,
				..link
			}
			.burst(),
			MOST_BURST
		);
	}
}
