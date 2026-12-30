//! Serving what peers ask for: the parts of blocks, of batches of headers
//! and of units of the state at a sync point (`GET_BLOCK`, `GET_HEADERS`,
//! `GET_STATE`), each ask at the pace its asker set.
//!
//! Each ask is a job, which waits in a line for its host (an address, as
//! two nodes may be behind one). Not every host that waits is served at
//! once, but a few ([`AT_ONCE`]), in the order they began to ask; each
//! until it has had a share ([`SHARE`], a block's parts) or a turn's time
//! ([`TURN`]) while others wait, and then it goes to the back; or until it
//! has nothing more, and a moment after ([`HOLD`]), as it may ask for what
//! follows: but not after a transaction, as those are small and many, and
//! nothing follows one. (So a host that asks to be sent slowly holds a turn
//! for no longer than one that asks quickly.) So where many
//! ask for the same block at once, a few have it soon and can send it on,
//! where all would else have it late and together. A host served sends
//! its first job's parts at the job's pace: its rate, a burst at a time.
//!
//! What the chain needs goes first: a host's asks of leaves and files
//! ([`Asked::Leaves`], [`Asked::File`]) wait behind all else it asks for,
//! and a host that asks for nothing else waits behind those that do, but for
//! no longer than [`YIELD`], has a smaller share ([`PIECE_SHARE`]), and
//! keeps no turn it has nothing for while others wait.
//!
//! What the node sends in all may be held to a rate too (`--serve-rate`);
//! by default it isn't.
//!
//! A host's line holds so many jobs ([`JOBS_EACH`]); an ask past that
//! isn't answered, and its asker asks again, as for parts that were lost.
//! But no place is kept by coming first: an ask of a node that has fewer
//! jobs waiting than another of its host, by more than one, takes the
//! place of that one's newest. A job is only what was asked, so a line is
//! small; the parts are cut as they're sent, from a few blocks and batches
//! read whole ([`AT_ONCE`] of them, about 2 MB each): nearly everyone asks
//! for the same block, read once.
//!
//! Nothing here has a clock or a socket: what's asked is given, and what's
//! due is sent at a time, in microseconds. Nothing is allocated after it's
//! made.

use crate::block_bytes;
use crate::domain::Hash;
use crate::error::Error;
use crate::fetch::{Micros, SECOND};
use crate::header;
use crate::packet::{self, Asked, BATCH, GetBlock, MAX_PACKET_SIZE, MAX_RUNS, Run};
use crate::page_file::Disk;
use crate::state_unit::Unit;
use crate::store::Store;
use crate::touch;
use std::net::{IpAddr, SocketAddr};

/// How many hosts are served at once, at the most.
pub const AT_ONCE: usize = 8;
/// How many jobs of one host wait, at the most: as many asks as a peer
/// has out of it at once.
pub const JOBS_EACH: usize = crate::fetch::ASKS_EACH;
/// How many parts a host is sent in its turn before it goes to the back,
/// if others wait: a block's worth, at the most a block has.
pub const SHARE: u32 = block_bytes::MOST.div_ceil(packet::PART_SIZE) as u32;
/// How long a host's turn lasts at the most, if others wait: so one that
/// asks to be sent slowly can't keep a turn for long. (A block, its
/// `SHARE`, goes in well under it over a fast way.)
pub const TURN: Micros = 2 * SECOND;
/// How many parts a host is sent in its turn while it's of leaves or files:
/// a piece's, at the most a piece has.
pub const PIECE_SHARE: u32 = packet::STATE_PARTS as u32;
/// How long a host that asks only for leaves and files waits behind those
/// that ask for what the chain needs, before it's as they are.
pub const YIELD: Micros = SECOND;
/// How long a host whose line is done keeps its turn.
pub const HOLD: Micros = SECOND;
/// How far sending may fall behind and still catch up: past a thread
/// that wakes late (Windows' clock ticks every 16 ms), but not so far that
/// it bursts into a way after a long pause.
const CATCH_UP: Micros = 50_000;
/// The most bytes of what's served: a block, or a batch of headers.
const ROOM: usize = block_bytes::MOST;
const _: () = assert!(BATCH as usize * header::BYTES <= ROOM);
const _: () = assert!(crate::state_unit::MOST <= ROOM);

/// What a host is: its address; or, on the machine itself, where every
/// node is at one address, the address and its port.
pub type Host = (IpAddr, u16);

/// The host of a peer at `addr`.
pub fn host_of(addr: &SocketAddr) -> Host {
	match addr.ip().is_loopback() {
		true => (addr.ip(), addr.port()),
		false => (addr.ip(), 0),
	}
}

/// What there is to serve.
pub trait Source {
	/// Whether there's what `what` names, now.
	fn has(&mut self, what: &What) -> Result<bool, Error>;
	/// Its bytes, into the front of `buf` (room for a block): how many, or
	/// `None` if it isn't there now.
	fn read(&mut self, what: &What, buf: &mut [u8]) -> Result<Option<usize>, Error>;
}

/// Where packets go: to the peer at a slot.
pub trait Out {
	fn send(&mut self, peer: usize, packet: &[u8]);
}

/// What an ask names: the block `id` at `height`; or the batch from
/// `height` of the chain to the tip `id`; or the unit of the state at the
/// sync point `id` of `asked`'s height, and of the index `height`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct What {
	pub asked: Asked,
	pub id: Hash,
	pub height: u32,
}

impl What {
	/// Whether it's of leaves or a file.
	fn is_piece(&self) -> bool {
		matches!(self.asked, Asked::Leaves(_) | Asked::File(_))
	}

	/// Whether a host that was sent this keeps its turn a moment ([`HOLD`]).
	/// It may ask for what follows a block, a batch or a unit. With a turn
	/// kept for each transaction, only [`AT_ONCE`] hosts a second had one.
	fn holds(&self) -> bool {
		!self.is_piece() && self.asked != Asked::Tx
	}
}

/// The store serves the blocks it keeps, of any branch, batches of the
/// chain to its last headers, and the state at the sync points it keeps
/// pasts of; but no transactions, which are the pool's.
impl<D: Disk> Source for Store<D> {
	fn has(&mut self, what: &What) -> Result<bool, Error> {
		match what.asked {
			Asked::Block => self.has_block(what.height, &what.id),
			Asked::Headers => Ok(self.has_batch(&what.id, what.height)),
			Asked::State(_) => Ok(self.serves_state(&what.id, unit_of(what))),
			// (The pool's, and the aux leaves' and files'.)
			Asked::Tx | Asked::Leaves(_) | Asked::File(_) => Ok(false),
		}
	}

	fn read(&mut self, what: &What, buf: &mut [u8]) -> Result<Option<usize>, Error> {
		let read = match what.asked {
			Asked::Block => self.block_of(what.height, &what.id, buf)?,
			Asked::Headers => self.batch(&what.id, what.height, buf)?,
			Asked::State(_) => return self.state_unit(&what.id, unit_of(what), buf),
			Asked::Tx | Asked::Leaves(_) | Asked::File(_) => None,
		};
		Ok(read.map(<[u8]>::len))
	}
}

/// The unit of the state `what` names. It's one there is: the ask was
/// checked (`GetBlock::holds`).
pub fn unit_of(what: &What) -> Unit {
	let Asked::State(unit) = what.asked else {
		panic!("a unit of the state");
	};
	unit
}

/// How much room there is.
#[derive(Clone, Copy, Debug)]
pub struct Sizes {
	/// Hosts with a line at once: as many as there are peers.
	pub hosts: usize,
	pub jobs_each: usize,
	pub at_once: usize,
}

/// An ask, and how far it's been sent.
#[derive(Clone, Copy, Debug)]
struct Job {
	peer: u16,
	/// The ask's ID, which its parts carry.
	id: [u8; 16],
	what: What,
	runs: [Run; MAX_RUNS],
	len: u8,
	/// The run being sent, and how many of its parts were.
	run: u8,
	done: u16,
	rate: u32,
	burst: u16,
}

/// A host's jobs, the first first, and its turn.
struct Line {
	host: Option<Host>,
	jobs: Vec<Job>,
	/// Its place among those that wait for a turn, if it waits; and since
	/// when.
	place: Option<u64>,
	placed_at: Micros,
	serving: bool,
	/// Parts sent in its turn, and when it began.
	sent: u32,
	began: Micros,
	/// Since when it has had nothing to send, in its turn; and whether it
	/// keeps its turn then, though others wait ([`What::holds`]).
	idle_since: Option<Micros>,
	holds: bool,
	/// When its next burst is due.
	next_at: Micros,
	/// The block or batch its first job's parts are cut from.
	slot: Option<usize>,
}

impl Line {
	/// Whether it waits for nothing but leaves and files: the first is.
	fn yields(&self) -> bool {
		self.jobs.first().is_some_and(|job| job.what.is_piece())
	}
}

/// A block or batch read whole.
struct Slot {
	bytes: Vec<u8>,
	len: usize,
	what: Option<What>,
	/// When it was last used, for which to read over.
	used: u64,
	/// How many lines cut parts from it now.
	users: u16,
}

/// What's served, and how.
pub struct Serve {
	sizes: Sizes,
	/// Bytes a second, in all, if held to a rate; and when the next may go.
	cap: Option<u64>,
	cap_at: Micros,
	lines: Vec<Line>,
	slots: Vec<Slot>,
	/// The next place in the order of waiting, and the next use.
	places: u64,
	uses: u64,
	/// The line that's first to send next, so each has its turn.
	turn: usize,
	/// Asks not answered: no room.
	refused: u64,
}

impl Serve {
	/// Room for `sizes`, sending at most `cap` bytes a second in all, if
	/// it's given.
	pub fn new(sizes: Sizes, cap: Option<u64>) -> Self {
		assert!(sizes.hosts > 0 && sizes.jobs_each > 0 && sizes.at_once > 0);
		assert!(cap.is_none_or(|cap| cap > 0), "a rate");
		let lines = (0..sizes.hosts)
			.map(|_| {
				let mut jobs = Vec::with_capacity(sizes.jobs_each);
				touch::vec(&mut jobs, EMPTY_JOB);
				Line {
					host: None,
					jobs,
					place: None,
					placed_at: 0,
					serving: false,
					sent: 0,
					began: 0,
					idle_since: None,
					holds: true,
					next_at: 0,
					slot: None,
				}
			})
			.collect();
		// One for each host served at once: each cuts from one at a time.
		let slots = (0..sizes.at_once)
			.map(|_| Slot {
				bytes: touch::zeros(ROOM),
				len: 0,
				what: None,
				used: 0,
				users: 0,
			})
			.collect();
		Self {
			sizes,
			cap,
			cap_at: 0,
			lines,
			slots,
			places: 0,
			uses: 0,
			turn: 0,
			refused: 0,
		}
	}

	/// How many asks weren't answered, as there was no room.
	pub fn refused(&self) -> u64 {
		self.refused
	}

	/// How many jobs wait, or are being sent.
	pub fn jobs(&self) -> usize {
		self.lines.iter().map(|line| line.jobs.len()).sum()
	}

	/// `peer`, of `host`, asks for `ask` under the ID `id`, at `now`: what
	/// isn't there is answered `NO_BLOCK` at once; the rest waits its turn.
	pub fn ask(
		&mut self,
		(peer, host): (usize, Host),
		id: [u8; 16],
		ask: &GetBlock,
		now: Micros,
		source: &mut impl Source,
		out: &mut impl Out,
	) -> Result<(), Error> {
		assert!(ask.holds(), "an ask that's one");
		let what = What {
			asked: ask.asked,
			id: ask.block,
			height: ask.height,
		};
		let cached = self.slots.iter().any(|slot| slot.what == Some(what));
		if !cached && !source.has(&what)? {
			out.send(peer, &packet::no_block(id));
			return Ok(());
		}
		let Some(l) = self.line_of(host) else {
			self.refused += 1;
			return Ok(());
		};
		if self.lines[l].jobs.len() == self.sizes.jobs_each && !self.make_room(l, peer) {
			self.refused += 1;
			return Ok(());
		}
		// Before any of leaves and files, unless it's one.
		let line = &mut self.lines[l];
		let at = match what.is_piece() {
			true => line.jobs.len(),
			false => line.jobs.partition_point(|job| !job.what.is_piece()),
		};
		if at == 0 {
			self.release(l);
		}
		let line = &mut self.lines[l];
		let job = Job {
			peer: peer as u16,
			id,
			what,
			runs: ask.runs,
			len: ask.len,
			run: 0,
			done: 0,
			rate: ask.rate,
			burst: ask.burst,
		};
		line.jobs.insert(at, job);
		if !line.serving && line.place.is_none() {
			(line.place, line.placed_at) = (Some(self.places), now);
			self.places += 1;
		}
		if line.serving && line.idle_since.take().is_some() {
			line.next_at = line.next_at.max(now);
		}
		Ok(())
	}

	/// The line of `host`, or a free one for it.
	fn line_of(&mut self, host: Host) -> Option<usize> {
		let at = (self.lines.iter().position(|line| line.host == Some(host)))
			.or_else(|| self.lines.iter().position(|line| line.host.is_none()))?;
		self.lines[at].host = Some(host);
		Some(at)
	}

	/// Room in the full line `l` for an ask of `peer`: the newest job of
	/// the node of the host that has the most waiting, if that's more than
	/// `peer`'s by more than one, goes.
	fn make_room(&mut self, l: usize, peer: usize) -> bool {
		let line = &self.lines[l];
		// The first is being sent, if the line is served.
		let from = usize::from(line.serving);
		let waiting = &line.jobs[from..];
		let count = |of: u16| waiting.iter().filter(|job| job.peer == of).count();
		let mine = count(peer as u16);
		let most = waiting
			.iter()
			.map(|job| job.peer)
			.filter(|&other| usize::from(other) != peer)
			.max_by_key(|&other| (count(other), std::cmp::Reverse(other)));
		let Some(other) = most.filter(|&other| count(other) > mine + 1) else {
			return false;
		};
		let newest = waiting.iter().rposition(|job| job.peer == other);
		let at = from + newest.expect("a job of it");
		self.lines[l].jobs.remove(at);
		true
	}

	/// The jobs of `peer` go: it's gone.
	pub fn disconnect(&mut self, peer: usize) {
		for l in 0..self.lines.len() {
			while let Some(at) =
				(self.lines[l].jobs.iter()).position(|job| usize::from(job.peer) == peer)
			{
				self.drop_job(l, at);
			}
			let line = &mut self.lines[l];
			if line.jobs.is_empty() && !line.serving {
				(line.host, line.place) = (None, None);
			}
		}
	}

	/// Line `l`'s job at `at` goes.
	fn drop_job(&mut self, l: usize, at: usize) {
		let line = &mut self.lines[l];
		line.jobs.remove(at);
		if at == 0 && line.serving {
			self.release(l);
		}
	}

	/// Line `l` cuts from its slot no more.
	fn release(&mut self, l: usize) {
		if let Some(slot) = self.lines[l].slot.take() {
			self.slots[slot].users -= 1;
		}
	}

	/// Who's served, and who waits, at `now`.
	fn turns(&mut self, now: Micros) {
		let waits = self.lines.iter().any(|line| line.place.is_some());
		for l in 0..self.lines.len() {
			let line = &mut self.lines[l];
			if !line.serving {
				continue;
			}
			if line.jobs.is_empty() {
				let since = *line.idle_since.get_or_insert(now);
				if now >= since + HOLD || (waits && !line.holds) {
					line.serving = false;
					line.host = None;
					self.release(l);
				}
				continue;
			}
			let share = match line.yields() {
				true => PIECE_SHARE,
				false => SHARE,
			};
			if waits && (line.sent >= share || now >= line.began + TURN) {
				line.serving = false;
				(line.place, line.placed_at) = (Some(self.places), now);
				self.places += 1;
				self.release(l);
			}
		}
		let mut serving = self.lines.iter().filter(|line| line.serving).count();
		while serving < self.sizes.at_once {
			let next = (self.lines.iter().enumerate())
				.filter_map(|(l, line)| {
					let yields = line.yields() && now < line.placed_at + YIELD;
					line.place.map(|place| (yields, place, l))
				})
				.min();
			let Some((_, _, l)) = next else {
				break;
			};
			let line = &mut self.lines[l];
			(line.place, line.serving, line.sent, line.began) = (None, true, 0, now);
			(line.idle_since, line.next_at) = (None, now);
			serving += 1;
		}
	}

	/// Sends what's due at `now`.
	pub fn poll(
		&mut self,
		now: Micros,
		source: &mut impl Source,
		out: &mut impl Out,
	) -> Result<(), Error> {
		self.turns(now);
		let n = self.lines.len();
		loop {
			// From the line after the last that sent: so each has its turn,
			// though sending stops when what's sent in all is held up.
			let (start, mut sent) = (self.turn, false);
			for k in 0..n {
				let l = (start + k) % n;
				let line = &self.lines[l];
				if !line.serving || line.jobs.is_empty() || line.next_at > now {
					continue;
				}
				if self.cap.is_some() && self.cap_at > now {
					return Ok(());
				}
				self.burst(l, now, source, out)?;
				(self.turn, sent) = ((l + 1) % n, true);
			}
			if !sent {
				return Ok(());
			}
			self.turns(now);
		}
	}

	/// When something is due next, if anything waits: 0 if it's due now.
	pub fn wake(&self) -> Option<Micros> {
		let serving = self.lines.iter().filter(|line| line.serving).count();
		let waits = self.lines.iter().any(|line| line.place.is_some());
		if waits && serving < self.sizes.at_once {
			return Some(0);
		}
		let due = self.lines.iter().filter(|line| line.serving);
		let due = due.map(|line| match line.jobs.is_empty() {
			// (The time it was idle from is set as it's seen to be.)
			true if waits && !line.holds => 0,
			true => line.idle_since.map_or(0, |since| since + HOLD),
			false => {
				let next = match self.cap {
					Some(_) => line.next_at.max(self.cap_at),
					None => line.next_at,
				};
				// Its turn ends, if others wait.
				match waits {
					true => next.min(line.began + TURN),
					false => next,
				}
			}
		});
		due.min()
	}

	/// The slot that has `what`, read into one if none has: `None` if it
	/// isn't there now.
	fn load(&mut self, what: &What, source: &mut impl Source) -> Result<Option<usize>, Error> {
		self.uses += 1;
		if let Some(at) = self.slots.iter().position(|slot| slot.what == Some(*what)) {
			self.slots[at].used = self.uses;
			return Ok(Some(at));
		}
		let free = self
			.slots
			.iter()
			.enumerate()
			.filter(|(_, slot)| slot.users == 0);
		let (at, _) = free
			.min_by_key(|(_, slot)| slot.used)
			.expect("a slot for each line served");
		let slot = &mut self.slots[at];
		slot.what = None;
		let Some(len) = source.read(what, &mut slot.bytes)? else {
			return Ok(None);
		};
		(slot.what, slot.len, slot.used) = (Some(*what), len, self.uses);
		Ok(Some(at))
	}

	/// A burst of line `l`'s first job, at `now`.
	fn burst(
		&mut self,
		l: usize,
		now: Micros,
		source: &mut impl Source,
		out: &mut impl Out,
	) -> Result<(), Error> {
		let job = self.lines[l].jobs[0];
		let slot = match self.lines[l].slot {
			Some(slot) => slot,
			None => {
				let Some(slot) = self.load(&job.what, source)? else {
					// It went since it was asked for.
					out.send(usize::from(job.peer), &packet::no_block(job.id));
					self.drop_job(l, 0);
					return Ok(());
				};
				self.slots[slot].users += 1;
				self.lines[l].slot = Some(slot);
				slot
			}
		};
		let bytes = &self.slots[slot].bytes[..self.slots[slot].len];
		let count = match job.what.asked {
			Asked::Headers => packet::headers_parts_of(bytes.len() / header::BYTES),
			_ => packet::parts_of(bytes.len()),
		};
		let mut packet = [0; MAX_PACKET_SIZE];
		let (mut job, mut sent, mut bytes_sent) = (job, 0, 0u64);
		let mut finished = false;
		while sent < job.burst {
			// (A job's done as its last run is: `run` is one of them.)
			let run = job.runs[usize::from(job.run)];
			let seq = run.first + job.done;
			// The runs rise: none after is of a part there is.
			if seq >= count {
				finished = true;
				break;
			}
			if self.cap.is_some() && self.cap_at > now {
				break;
			}
			let len = match job.what.asked {
				Asked::Block => packet::block_fragment(job.id, bytes, seq, &mut packet),
				Asked::Headers => packet::headers_fragment(job.id, bytes, seq, &mut packet),
				Asked::State(_) => packet::state_fragment(job.id, bytes, seq, &mut packet),
				Asked::Tx => packet::tx_fragment(job.id, bytes, seq, &mut packet),
				Asked::Leaves(_) | Asked::File(_) => {
					let kind = job.what.asked.parts();
					packet::piece_fragment((kind, job.id), bytes, seq, &mut packet)
				}
			};
			out.send(usize::from(job.peer), &packet[..len]);
			(sent, bytes_sent) = (sent + 1, bytes_sent + len as u64);
			if let Some(cap) = self.cap {
				self.cap_at =
					self.cap_at.max(now.saturating_sub(CATCH_UP)) + len as u64 * SECOND / cap;
			}
			job.done += 1;
			if job.done == run.count {
				(job.run, job.done) = (job.run + 1, 0);
				finished = usize::from(job.run) == usize::from(job.len);
				if finished {
					break;
				}
			}
		}
		let line = &mut self.lines[l];
		line.sent += u32::from(sent);
		line.next_at = line.next_at.max(now.saturating_sub(CATCH_UP))
			+ bytes_sent * SECOND / u64::from(job.rate);
		line.jobs[0] = job;
		line.holds = job.what.holds();
		if finished {
			self.drop_job(l, 0);
		}
		Ok(())
	}
}

const EMPTY_JOB: Job = Job {
	peer: 0,
	id: [0; 16],
	what: What {
		asked: Asked::Block,
		id: [0; 32],
		height: 0,
	},
	runs: [Run { first: 0, count: 0 }; MAX_RUNS],
	len: 0,
	run: 0,
	done: 0,
	rate: 1,
	burst: 1,
};

#[cfg(test)]
mod tests {
	use super::*;
	use crate::fetch::MILLI;
	use crate::test_support::allocations_during;
	use std::net::Ipv4Addr;

	/// Blocks and batches, by what they are, and how often each was read.
	struct Kept {
		items: Vec<(What, Vec<u8>)>,
		reads: usize,
		/// Those that go between being asked for and read.
		gone: Vec<What>,
	}

	impl Source for Kept {
		fn has(&mut self, what: &What) -> Result<bool, Error> {
			Ok(self.items.iter().any(|(w, _)| w == what))
		}

		fn read(&mut self, what: &What, buf: &mut [u8]) -> Result<Option<usize>, Error> {
			self.reads += 1;
			if self.gone.contains(what) {
				return Ok(None);
			}
			let found = self.items.iter().find(|(w, _)| w == what);
			Ok(found.map(|(_, bytes)| {
				buf[..bytes.len()].copy_from_slice(bytes);
				bytes.len()
			}))
		}
	}

	/// What was sent: when, to whom, and the packet.
	#[derive(Default)]
	struct Sent {
		now: Micros,
		packets: Vec<(Micros, usize, Vec<u8>)>,
	}

	impl Out for Sent {
		fn send(&mut self, peer: usize, packet: &[u8]) {
			self.packets.push((self.now, peer, packet.to_vec()));
		}
	}

	fn block(n: u8) -> What {
		What {
			asked: Asked::Block,
			id: [n; 32],
			height: u32::from(n),
		}
	}

	fn bytes_of(n: u8, len: usize) -> Vec<u8> {
		(0..len).map(|at| (at as u8).wrapping_mul(7) ^ n).collect()
	}

	/// What's kept: blocks `1..=n` of `len` bytes each.
	fn kept(n: u8, len: usize) -> Kept {
		Kept {
			items: (1..=n).map(|b| (block(b), bytes_of(b, len))).collect(),
			reads: 0,
			gone: Vec::new(),
		}
	}

	fn ask(what: &What, runs: &[(u16, u16)], rate: u32, burst: u16) -> GetBlock {
		let mut ask = GetBlock {
			asked: what.asked,
			challenge: [0; packet::ECHO_SIZE],
			block: what.id,
			height: what.height,
			rate,
			burst,
			runs: [Run { first: 0, count: 0 }; MAX_RUNS],
			len: runs.len() as u8,
		};
		for (at, &(first, count)) in runs.iter().enumerate() {
			ask.runs[at] = Run { first, count };
		}
		assert!(ask.holds());
		ask
	}

	fn host(n: u8) -> Host {
		(IpAddr::V4(Ipv4Addr::new(10, 0, 0, n)), 0)
	}

	const SIZES: Sizes = Sizes {
		hosts: 8,
		jobs_each: 4,
		at_once: 2,
	};

	/// Polls at each time something is due, until nothing is, or `until`.
	fn run(serve: &mut Serve, kept: &mut impl Source, sent: &mut Sent, until: Micros) {
		while let Some(at) = serve.wake() {
			if at > until {
				return;
			}
			sent.now = sent.now.max(at);
			serve.poll(sent.now, kept, sent).unwrap();
		}
	}

	/// The parts `seqs` of `bytes`, as they're sent under `id`.
	fn parts(id: [u8; 16], bytes: &[u8], seqs: impl Iterator<Item = u16>) -> Vec<Vec<u8>> {
		let mut out = [0; MAX_PACKET_SIZE];
		seqs.map(|seq| {
			let len = packet::block_fragment(id, bytes, seq, &mut out);
			out[..len].to_vec()
		})
		.collect()
	}

	fn of(sent: &Sent, peer: usize) -> Vec<Vec<u8>> {
		let to = sent.packets.iter().filter(|(_, p, _)| *p == peer);
		to.map(|(_, _, packet)| packet.clone()).collect()
	}

	#[test]
	fn parts_go_at_the_pace_asked() {
		let len = 100_000;
		let mut kept = kept(1, len);
		let mut serve = Serve::new(SIZES, None);
		let mut sent = Sent::default();
		let what = block(1);
		let ask = ask(&what, &[(0, 20), (30, 30)], 1_000_000, 5);
		serve
			.ask((3, host(1)), [9; 16], &ask, 0, &mut kept, &mut sent)
			.unwrap();
		assert!(sent.packets.is_empty());
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		let seqs = (0..20).chain(30..60);
		assert_eq!(of(&sent, 3), parts([9; 16], &bytes_of(1, len), seqs));
		// Five at a time, each five after the time five take at the rate.
		let times: Vec<Micros> = sent.packets.iter().map(|(at, _, _)| *at).collect();
		let five = 5 * sent.packets[0].2.len() as u64;
		for (n, burst) in times.chunks(5).enumerate() {
			assert!(burst.iter().all(|&at| at == burst[0]), "{n}");
			assert_eq!(burst[0], n as u64 * five, "{n}");
		}
		assert_eq!(serve.jobs(), 0);
		assert_eq!(kept.reads, 1);
		// The line keeps its turn a moment, then lets go.
		let mut serve = Serve::new(SIZES, None);
		let mut sent = Sent::default();
		serve
			.ask((3, host(1)), [9; 16], &ask, 0, &mut kept, &mut sent)
			.unwrap();
		run(&mut serve, &mut kept, &mut sent, times[49]);
		assert_eq!(serve.wake(), Some(times[49] + HOLD));
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		assert_eq!(serve.wake(), None);
	}

	#[test]
	fn parts_past_the_end_aren_t_sent() {
		let len = 10 * packet::PART_SIZE + 5;
		let mut kept = kept(1, len);
		let mut serve = Serve::new(SIZES, None);
		let mut sent = Sent::default();
		let what = block(1);
		let ask = ask(&what, &[(7, 2), (10, 20), (40, 5)], 1_000_000, 4);
		serve
			.ask((0, host(1)), [1; 16], &ask, 0, &mut kept, &mut sent)
			.unwrap();
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		let seqs = [7, 8, 10].into_iter();
		assert_eq!(of(&sent, 0), parts([1; 16], &bytes_of(1, len), seqs));
		// One only of parts past the end: nothing.
		let ask = super::tests::ask(&what, &[(20, 3)], 1_000_000, 4);
		serve
			.ask((0, host(1)), [2; 16], &ask, sent.now, &mut kept, &mut sent)
			.unwrap();
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		assert_eq!(sent.packets.len(), 3);
		assert_eq!(serve.jobs(), 0);
	}

	#[test]
	fn what_isn_t_there_is_answered_no_block() {
		let mut kept = kept(2, 5_000);
		let mut serve = Serve::new(SIZES, None);
		let mut sent = Sent::default();
		let missing = block(7);
		let asked = ask(&missing, &[(0, 1)], 1_000_000, 4);
		serve
			.ask((5, host(1)), [3; 16], &asked, 0, &mut kept, &mut sent)
			.unwrap();
		assert_eq!(sent.packets, [(0, 5, packet::no_block([3; 16]).to_vec())]);
		assert_eq!(serve.jobs(), 0);
		// One that goes before its turn: answered so as it comes.
		kept.gone.push(block(2));
		let asked = ask(&block(2), &[(0, 1)], 1_000_000, 4);
		serve
			.ask((5, host(1)), [4; 16], &asked, 0, &mut kept, &mut sent)
			.unwrap();
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		assert_eq!(sent.packets[1], (0, 5, packet::no_block([4; 16]).to_vec()));
		assert_eq!(serve.jobs(), 0);
	}

	#[test]
	fn a_few_hosts_at_once_and_the_rest_in_turn() {
		let len = 20 * packet::PART_SIZE;
		let mut kept = kept(1, len);
		let mut serve = Serve::new(SIZES, None);
		let mut sent = Sent::default();
		let what = block(1);
		let asked = ask(&what, &[(0, 20)], 100_000_000, 4);
		for peer in 0..4 {
			let id = [peer as u8; 16];
			let host = host(peer as u8);
			serve
				.ask((peer, host), id, &asked, 0, &mut kept, &mut sent)
				.unwrap();
		}
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		let first = |peer: usize| sent.packets.iter().find(|(_, p, _)| *p == peer).unwrap().0;
		let last = |peer: usize| sent.packets.iter().rfind(|(_, p, _)| *p == peer).unwrap().0;
		// Two at once; the others when their turns are let go.
		assert_eq!((first(0), first(1)), (0, 0));
		assert_eq!(first(2), last(0) + HOLD);
		assert_eq!(first(3), last(1) + HOLD);
		for peer in 0..4 {
			assert_eq!(of(&sent, peer).len(), 20);
		}
		// The block was read once.
		assert_eq!(kept.reads, 1);
	}

	#[test]
	fn a_turn_isn_t_kept_after_a_transaction() {
		let tx = What {
			asked: Asked::Tx,
			id: [9; 32],
			height: 0,
		};
		let mut kept = kept(1, 20 * packet::PART_SIZE);
		kept.items.push((tx, bytes_of(9, 5 * packet::PART_SIZE)));
		let sizes = Sizes { hosts: 60, ..SIZES };
		let mut serve = Serve::new(sizes, None);
		let mut sent = Sent::default();
		let rate = 10_000_000;
		let give = |serve: &mut Serve,
		            kept: &mut Kept,
		            sent: &mut Sent,
		            peer: usize,
		            what: &What,
		            parts| {
			let ask = ask(what, &[(0, parts)], rate, 5);
			let asker = (peer, host(peer as u8));
			serve
				.ask(asker, [peer as u8; 16], &ask, sent.now, kept, sent)
				.unwrap();
		};
		// Fifty hosts ask for it at once, and then one for a block, and one
		// more for the transaction.
		for peer in 0..50 {
			give(&mut serve, &mut kept, &mut sent, peer, &tx, 5);
		}
		give(&mut serve, &mut kept, &mut sent, 50, &block(1), 20);
		give(&mut serve, &mut kept, &mut sent, 51, &tx, 5);
		run(&mut serve, &mut kept, &mut sent, HOLD / 10);
		// The last two still have their turns, as nobody waits. One who comes
		// now has that of the one with a transaction, at once.
		sent.now = HOLD / 10;
		give(&mut serve, &mut kept, &mut sent, 52, &tx, 5);
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		let last = |peer: usize| sent.packets.iter().rfind(|(_, p, _)| *p == peer).unwrap().0;
		assert_eq!(last(52), HOLD / 10);
		for peer in 0..53 {
			let parts = if peer == 50 { 20 } else { 5 };
			assert_eq!(of(&sent, peer).len(), parts, "{peer}");
			// None waits for another's turn to run out.
			assert!(last(peer) <= HOLD / 10, "{peer}: {}", last(peer));
		}
	}

	#[test]
	fn a_host_that_has_had_its_share_goes_to_the_back() {
		let len = block_bytes::MOST;
		let mut kept = kept(3, len);
		let sizes = Sizes {
			at_once: 1,
			jobs_each: 8,
			..SIZES
		};
		let mut serve = Serve::new(sizes, None);
		let mut sent = Sent::default();
		let count = packet::parts_of(len);
		// Host 1 asks for part of block 3, and the whole of block 1: more
		// than a share, which ends in the middle of block 1.
		let asked = packet::MAX_ASKED;
		let whole = (0..count)
			.step_by(usize::from(asked))
			.map(|first| (1, first));
		let asks: Vec<(u8, u16)> = [(3, 0)].into_iter().chain(whole).collect();
		for (n, &(b, first)) in asks.iter().enumerate() {
			let ask = ask(&block(b), &[(first, asked.min(count - first))], 1 << 30, 64);
			let id = [n as u8; 16];
			serve
				.ask((0, host(1)), id, &ask, 0, &mut kept, &mut sent)
				.unwrap();
		}
		let ask = super::tests::ask(&block(2), &[(0, 10)], 1 << 30, 64);
		serve
			.ask((1, host(2)), [99; 16], &ask, 0, &mut kept, &mut sent)
			.unwrap();
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		// A share, to the end of its last burst; then the other's; then the
		// rest.
		let firsts = sent.packets.iter().position(|(_, p, _)| *p == 1).unwrap();
		let share = SHARE as usize;
		assert!(firsts >= share && firsts <= share + 64, "{firsts}");
		let others: Vec<usize> = (sent.packets.iter().enumerate())
			.filter(|(_, (_, p, _))| *p == 1)
			.map(|(at, _)| at)
			.collect();
		assert_eq!(others, (firsts..firsts + 10).collect::<Vec<_>>());
		assert!(sent.packets.len() > firsts + 10);
		// Each of its asks' parts, in the order asked, though cut off in
		// the middle.
		let expected = asks.iter().enumerate().flat_map(|(n, &(b, first))| {
			let end = (first + asked).min(count);
			parts([n as u8; 16], &bytes_of(b, len), first..end)
		});
		assert_eq!(of(&sent, 0), expected.collect::<Vec<_>>());
		// The block it was cut off in was read again: 3, 1, 2, 1.
		assert_eq!(kept.reads, 4);
	}

	#[test]
	fn a_host_that_asks_slowly_goes_to_the_back_in_time() {
		let len = 40 * packet::PART_SIZE;
		let mut kept = kept(1, len);
		let sizes = Sizes {
			at_once: 1,
			..SIZES
		};
		let mut serve = Serve::new(sizes, None);
		let mut sent = Sent::default();
		let what = block(1);
		// A part a second, the slowest a node asks: a share would take 24
		// minutes.
		let slow = ask(&what, &[(0, 40)], packet::PART_SIZE as u32, 1);
		serve
			.ask((0, host(1)), [1; 16], &slow, 0, &mut kept, &mut sent)
			.unwrap();
		let fast = ask(&what, &[(0, 10)], 1 << 30, 64);
		serve
			.ask((1, host(2)), [2; 16], &fast, 0, &mut kept, &mut sent)
			.unwrap();
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		let first = |peer: usize| sent.packets.iter().find(|(_, p, _)| *p == peer).unwrap().0;
		// The slow one's turn ends at `TURN`, though it has sent a few.
		assert_eq!(first(1), TURN);
		assert_eq!(of(&sent, 1).len(), 10);
		assert_eq!(of(&sent, 0).len(), 40);
	}

	/// The `n`th piece of a file, so many bytes of it.
	fn piece(n: u8) -> What {
		What {
			asked: Asked::File(crate::aux_file::Part {
				start: 64 * u64::from(n),
				count: 64,
			}),
			id: [77; 32],
			height: 0,
		}
	}

	/// A host's asks for a block go before those for a file it asked for
	/// first, one begun or not; and all of each come.
	#[test]
	fn what_the_chain_needs_goes_before_files() {
		let len = 40 * packet::PART_SIZE;
		let mut kept = kept(3, len);
		kept.items
			.extend((1..=2).map(|n| (piece(n), bytes_of(n, len))));
		let mut serve = Serve::new(SIZES, None);
		let mut sent = Sent::default();
		let mut give = |serve: &mut Serve, sent: &mut Sent, what: &What, id: u8| {
			let ask = ask(what, &[(0, 40)], 1_000_000, 10);
			serve
				.ask((0, host(1)), [id; 16], &ask, sent.now, &mut kept, sent)
				.unwrap();
			serve.poll(sent.now, &mut kept, sent).unwrap();
		};
		give(&mut serve, &mut sent, &piece(1), 1);
		give(&mut serve, &mut sent, &piece(2), 2);
		assert_eq!(sent.packets.len(), 10);
		give(&mut serve, &mut sent, &block(3), 3);
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		let ids: Vec<u8> = sent
			.packets
			.iter()
			.map(|(_, _, packet)| packet[2])
			.collect();
		let mut order = ids.clone();
		order.dedup();
		assert_eq!(order, [1, 3, 1, 2]);
		assert_eq!(&ids[..10], &[1; 10]);
		let whole = |id: u8, bytes: &[u8], kind: crate::packet::Type| {
			let mut out = [0; MAX_PACKET_SIZE];
			(0..40).all(|seq| {
				let len = match kind {
					crate::packet::Type::File => {
						packet::piece_fragment((kind, [id; 16]), bytes, seq, &mut out)
					}
					_ => packet::block_fragment([id; 16], bytes, seq, &mut out),
				};
				sent.packets
					.iter()
					.any(|(_, _, packet)| *packet == out[..len])
			})
		};
		assert!(whole(1, &bytes_of(1, len), crate::packet::Type::File));
		assert!(whole(2, &bytes_of(2, len), crate::packet::Type::File));
		assert!(whole(
			3,
			&bytes_of(3, len),
			crate::packet::Type::BlockFragment
		));
	}

	/// With every turn taken by hosts that ask for files, one that asks for
	/// a block waits for no more than a piece, though others asked for files
	/// before it; and they aren't kept waiting for good by those that ask
	/// for blocks.
	#[test]
	fn a_host_that_asks_for_files_yields_its_turn_but_not_for_good() {
		let len = crate::state_unit::MOST;
		let mut kept = kept(40, len);
		kept.items
			.extend((1..=6).map(|n| (piece(n), bytes_of(n, len))));
		let sizes = Sizes {
			at_once: 1,
			hosts: 45,
			jobs_each: 8,
		};
		let mut serve = Serve::new(sizes, None);
		let mut sent = Sent::default();
		let rate = 1_000_000;
		let burst = 5;
		let give =
			|serve: &mut Serve, kept: &mut Kept, sent: &mut Sent, peer: usize, what: &What| {
				let id = peer as u8;
				let ask = ask(what, &[(0, 75)], rate, burst);
				let asker = (peer, host(peer as u8));
				serve
					.ask(asker, [id; 16], &ask, sent.now, kept, sent)
					.unwrap();
			};
		// Hosts 1 and 2 ask for three pieces each, then 3 for a block.
		for n in 0..3 {
			give(&mut serve, &mut kept, &mut sent, 1, &piece(1 + n));
			give(&mut serve, &mut kept, &mut sent, 2, &piece(4 + n));
		}
		serve.poll(0, &mut kept, &mut sent).unwrap();
		give(&mut serve, &mut kept, &mut sent, 3, &block(1));
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		let peers: Vec<usize> = sent.packets.iter().map(|(_, peer, _)| *peer).collect();
		let mut order = peers.clone();
		order.dedup();
		assert_eq!(&order[..3], &[1, 3, 2]);
		assert_eq!(peers.iter().position(|&p| p == 3).unwrap(), 75);
		assert_eq!(peers.len(), 7 * 75);
		// A host done with its file gives its turn at once: the block's
		// host keeps its a moment.
		let first =
			|sent: &Sent, peer: usize| sent.packets.iter().find(|(_, p, _)| *p == peer).unwrap().0;
		let a_piece = 80 * MAX_PACKET_SIZE as u64;
		assert!(first(&sent, 3) <= a_piece, "{}", first(&sent, 3));
		assert!(first(&sent, 2) >= first(&sent, 3) + HOLD);
		// Host 4 asks for a file as thirty hosts ask for a block each: it
		// isn't last.
		let mut serve = Serve::new(sizes, None);
		let mut sent = Sent::default();
		give(&mut serve, &mut kept, &mut sent, 5, &block(1));
		give(&mut serve, &mut kept, &mut sent, 4, &piece(1));
		for peer in 6..35 {
			give(&mut serve, &mut kept, &mut sent, peer, &block(peer as u8));
		}
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		let mut order: Vec<usize> = sent.packets.iter().map(|(_, peer, _)| *peer).collect();
		order.dedup();
		let at = order.iter().position(|&peer| peer == 4).unwrap();
		assert!((1..5).contains(&at), "{order:?}");
	}

	#[test]
	fn the_store_serves_its_blocks_and_batches() {
		use crate::store::{self, tests as stored};
		let dir = crate::test_support::temp_dir("serve-store");
		let mut store = store::open(&dir, &stored::first(), &stored::rules()).unwrap();
		let mut chain = stored::Chain::new();
		for _ in 0..3 {
			chain.extend(&mut store, 0).unwrap();
		}
		let mut serve = Serve::new(SIZES, None);
		let mut sent = Sent::default();
		let header = chain.headers[2];
		let block = What {
			asked: Asked::Block,
			id: header.id(),
			height: 2,
		};
		let batch = What {
			asked: Asked::Headers,
			id: chain.headers[3].id(),
			height: 0,
		};
		let missing = What { height: 3, ..block };
		for (n, what) in [block, batch, missing].iter().enumerate() {
			let ask = ask(what, &[(0, 1)], 1_000_000, 4);
			serve
				.ask(
					(n, host(n as u8)),
					[n as u8; 16],
					&ask,
					0,
					&mut store,
					&mut sent,
				)
				.unwrap();
		}
		let packet_of = |n: usize| -> Vec<u8> {
			let to = sent.packets.iter().find(|(_, p, _)| *p == n);
			to.map(|(_, _, packet)| packet.clone()).unwrap_or_default()
		};
		assert_eq!(packet_of(2), packet::no_block([2; 16]));
		run(&mut serve, &mut store, &mut sent, u64::MAX);
		let packet_of = |n: usize| {
			sent.packets
				.iter()
				.find(|(_, p, _)| *p == n)
				.unwrap()
				.2
				.clone()
		};
		assert_eq!(packet_of(0), parts([0; 16], &chain.blocks[2], 0..1)[0]);
		let headers: Vec<u8> = chain.headers[..3]
			.iter()
			.flat_map(|h| h.to_bytes())
			.collect();
		let mut out = [0; MAX_PACKET_SIZE];
		let len = packet::headers_fragment([1; 16], &headers, 0, &mut out);
		assert_eq!(packet_of(1), out[..len]);
		drop(store);
		std::fs::remove_dir_all(&dir).unwrap();
	}

	/// The store serves the units of the state at the sync points it keeps
	/// pasts of, by the point's block id, of each of its trees; and answers
	/// `NO_STATE` (`NO_BLOCK`) for others, and for units of the outputs past
	/// the point's last output.
	#[test]
	fn the_store_serves_the_state_at_its_points() {
		use crate::state_unit::{self, Tree, UnitRoom};
		use crate::store::{self, tests as stored};
		let dir = crate::test_support::temp_dir("serve-state");
		let store = store::open(&dir, &stored::first(), &stored::rules()).unwrap();
		let mut store = store.with_sync_points(2);
		let mut chain = stored::Chain::new();
		for _ in 0..5 {
			chain.extend(&mut store, 0).unwrap();
		}
		let point = chain.headers[4].id();
		let state = |tree: Tree, height: u32, index: u128| What {
			asked: Asked::State(Unit::new(tree, height, index).unwrap()),
			id: point,
			height: 0,
		};
		let asks = [
			state(Tree::Outputs, 41, 0),
			state(Tree::Outputs, 11, 0),
			state(Tree::Names, 127, 0),
			state(Tree::Names, 7, 5),
			state(Tree::Slots, 16, 0),
			state(Tree::Outputs, 35, 1),
			What {
				id: [7; 32],
				..state(Tree::Outputs, 41, 0)
			},
			What {
				id: chain.headers[5].id(),
				..state(Tree::Outputs, 41, 0)
			},
		];
		let mut serve = Serve::new(SIZES, None);
		let mut sent = Sent::default();
		for (n, what) in asks.iter().enumerate() {
			let ask = ask(what, &[(0, 1)], 1_000_000, 4);
			assert!(ask.holds());
			let n8 = n as u8;
			serve
				.ask((n, host(n8)), [n8; 16], &ask, 0, &mut store, &mut sent)
				.unwrap();
		}
		run(&mut serve, &mut store, &mut sent, u64::MAX);
		let mut room = UnitRoom::new();
		for (n, what) in asks.iter().enumerate() {
			let packets: Vec<_> = sent.packets.iter().filter(|(_, p, _)| *p == n).collect();
			let [(_, _, packet)] = packets[..] else {
				panic!("{n}: {packets:?}");
			};
			if n >= 5 {
				assert_eq!(*packet, packet::no_block([n as u8; 16]), "{n}");
				continue;
			}
			let mut unit = state_unit::unit_room();
			unit.clear();
			let served = store
				.state()
				.unit(&point, unit_of(what), &mut room, &mut unit);
			assert!(served.unwrap());
			let mut out = [0; MAX_PACKET_SIZE];
			let len = packet::state_fragment([n as u8; 16], &unit, 0, &mut out);
			assert_eq!(*packet, out[..len], "{n}");
		}
		// A point that goes while its ask waits (a reorg undid its block):
		// NO_STATE when its turn comes.
		let ask = ask(&state(Tree::Outputs, 41, 0), &[(0, 1)], 1_000_000, 4);
		let mut sent = Sent::default();
		let mut serve = Serve::new(SIZES, None);
		serve
			.ask((0, host(0)), [9; 16], &ask, 0, &mut store, &mut sent)
			.unwrap();
		store.undo().unwrap();
		store.undo().unwrap();
		assert!(!store.serves_state(&point, Unit::TOP));
		run(&mut serve, &mut store, &mut sent, u64::MAX);
		assert_eq!(sent.packets.len(), 1);
		assert_eq!(sent.packets[0].2, packet::no_block([9; 16]));
		// Reading a unit to serve allocates nothing.
		let mut buf = vec![0; ROOM];
		let full = unit_of(&state(Tree::Outputs, 23, 0));
		let earlier = chain.headers[2].id();
		let allocated = crate::test_support::allocations_during(|| {
			assert!(
				store
					.state_unit(&earlier, full, &mut buf)
					.unwrap()
					.is_some()
			);
		});
		assert_eq!(allocated, 0);
		drop(store);
		std::fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_host_is_an_address_but_on_this_machine() {
		let at = |s: &str| host_of(&s.parse().unwrap());
		assert_eq!(at("10.1.2.3:5"), at("10.1.2.3:6"));
		assert_ne!(at("10.1.2.3:5"), at("10.1.2.4:5"));
		assert_eq!(at("[2001:db8::1]:5"), at("[2001:db8::1]:7"));
		assert_ne!(at("127.0.0.1:5"), at("127.0.0.1:6"));
		assert_ne!(at("[::1]:5"), at("[::1]:6"));
	}

	#[test]
	fn a_node_with_few_waiting_takes_the_place_of_one_with_many() {
		let len = 10 * packet::PART_SIZE;
		let mut kept = kept(1, len);
		let sizes = Sizes {
			at_once: 1,
			..SIZES
		};
		let mut serve = Serve::new(sizes, None);
		let mut sent = Sent::default();
		let what = block(1);
		// Of two parts, so the first is still being sent after a burst.
		let one = |n: u16| ask(&what, &[(n, 2)], 1_000, 1);
		// Two nodes behind one host: the first fills the line.
		for n in 0..4 {
			serve
				.ask(
					(0, host(1)),
					[n as u8; 16],
					&one(n),
					0,
					&mut kept,
					&mut sent,
				)
				.unwrap();
		}
		// The first job is being sent: three wait. The other takes the newest's place.
		serve.poll(0, &mut kept, &mut sent).unwrap();
		serve
			.ask((1, host(1)), [10; 16], &one(5), 0, &mut kept, &mut sent)
			.unwrap();
		assert_eq!((serve.jobs(), serve.refused()), (4, 0));
		// Two to its one: not more than one more. Its next isn't answered;
		// nor one of the first's.
		serve
			.ask((1, host(1)), [11; 16], &one(6), 0, &mut kept, &mut sent)
			.unwrap();
		serve
			.ask((0, host(1)), [12; 16], &one(7), 0, &mut kept, &mut sent)
			.unwrap();
		assert_eq!((serve.jobs(), serve.refused()), (4, 2));
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		let ids: Vec<u8> = sent.packets.iter().map(|(_, _, p)| p[2]).collect();
		assert_eq!(ids, [0, 0, 1, 1, 2, 2, 10, 10]);
		// A host with no line free isn't answered.
		let mut serve = Serve::new(Sizes { hosts: 1, ..sizes }, None);
		serve
			.ask((0, host(1)), [0; 16], &one(0), 0, &mut kept, &mut sent)
			.unwrap();
		serve
			.ask((1, host(2)), [0; 16], &one(0), 0, &mut kept, &mut sent)
			.unwrap();
		assert_eq!((serve.jobs(), serve.refused()), (1, 1));
	}

	#[test]
	fn what_s_sent_in_all_is_held_to_the_rate_given() {
		let len = 300 * packet::PART_SIZE;
		let mut kept = kept(1, len);
		let rate = 1_000_000;
		let mut serve = Serve::new(
			Sizes {
				at_once: 3,
				..SIZES
			},
			Some(rate),
		);
		let mut sent = Sent::default();
		let what = block(1);
		for peer in 0..3 {
			let asked = ask(&what, &[(0, 200)], 10_000_000, 64);
			let host = host(peer as u8);
			serve
				.ask((peer, host), [1; 16], &asked, 0, &mut kept, &mut sent)
				.unwrap();
		}
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		assert_eq!(sent.packets.len(), 600);
		let bytes: usize = sent.packets.iter().map(|(_, _, p)| p.len()).sum();
		let last = sent.packets.last().unwrap().0;
		let took = bytes as u64 * SECOND / rate;
		assert!(last <= took && last + 20 * MILLI >= took, "{last} {took}");
		// Not ahead of the rate at any time, though each asks for bursts of
		// 64: by more than a part, which goes as soon as there's room.
		let mut so_far = 0;
		for (at, _, packet) in &sent.packets {
			so_far += packet.len() as u64;
			let room = at * rate / SECOND + packet.len() as u64;
			assert!(so_far <= room, "{at}: {so_far} {room}");
		}
		// Each host in turn: a third each, as it goes.
		let half: Vec<usize> = (0..3)
			.map(|p| {
				sent.packets[..300]
					.iter()
					.filter(|(_, q, _)| *q == p)
					.count()
			})
			.collect();
		assert!(half.iter().all(|&n| (90..=110).contains(&n)), "{half:?}");
	}

	#[test]
	fn after_a_pause_it_catches_up_only_so_far() {
		let len = 300 * packet::PART_SIZE;
		let mut kept = kept(1, len);
		let mut serve = Serve::new(SIZES, None);
		let mut sent = Sent::default();
		let what = block(1);
		let rate = 1_000_000;
		let asked = ask(&what, &[(0, 250)], rate, 2);
		serve
			.ask((0, host(1)), [1; 16], &asked, 0, &mut kept, &mut sent)
			.unwrap();
		serve.poll(0, &mut kept, &mut sent).unwrap();
		assert_eq!(sent.packets.len(), 2);
		// Woken a second late: what 50 ms take, and no more.
		serve.poll(SECOND, &mut kept, &mut sent).unwrap();
		let part = sent.packets[0].2.len() as u64;
		let caught_up = sent.packets.len() as u64 - 2;
		let most = (CATCH_UP * u64::from(rate) / SECOND).div_ceil(part) + 2;
		assert!(
			caught_up <= most && caught_up + 2 >= most,
			"{caught_up} {most}"
		);
		// Nor what's sent in all, held to a rate: a pause isn't saved up.
		let mut serve = Serve::new(SIZES, Some(u64::from(rate)));
		let mut sent = Sent::default();
		let fast = super::tests::ask(&what, &[(0, 250)], 100 * rate, 64);
		serve
			.ask((0, host(1)), [1; 16], &fast, 0, &mut kept, &mut sent)
			.unwrap();
		serve.poll(0, &mut kept, &mut sent).unwrap();
		assert_eq!(sent.packets.len(), 1);
		serve.poll(SECOND, &mut kept, &mut sent).unwrap();
		let caught_up = sent.packets.len() as u64 - 1;
		let most = (CATCH_UP * u64::from(rate) / SECOND).div_ceil(part) + 1;
		assert!(
			caught_up <= most && caught_up + 2 >= most,
			"{caught_up} {most}"
		);
	}

	#[test]
	fn a_peer_gone_is_sent_nothing_more() {
		let len = 100 * packet::PART_SIZE;
		let mut kept = kept(1, len);
		let mut serve = Serve::new(SIZES, None);
		let mut sent = Sent::default();
		let what = block(1);
		let asked = ask(&what, &[(0, 100)], 1_000_000, 2);
		serve
			.ask((0, host(1)), [1; 16], &asked, 0, &mut kept, &mut sent)
			.unwrap();
		serve
			.ask((0, host(1)), [2; 16], &asked, 0, &mut kept, &mut sent)
			.unwrap();
		serve
			.ask((1, host(2)), [3; 16], &asked, 0, &mut kept, &mut sent)
			.unwrap();
		serve.poll(0, &mut kept, &mut sent).unwrap();
		serve.disconnect(0);
		assert_eq!(serve.jobs(), 1);
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		assert_eq!(of(&sent, 0).len(), 2);
		assert_eq!(of(&sent, 1).len(), 100);
		// Its host's line is free for another.
		let mut serve = Serve::new(
			Sizes {
				hosts: 1,
				at_once: 1,
				..SIZES
			},
			None,
		);
		serve
			.ask((0, host(1)), [1; 16], &asked, 0, &mut kept, &mut sent)
			.unwrap();
		serve.disconnect(0);
		serve
			.ask((1, host(2)), [1; 16], &asked, 0, &mut kept, &mut sent)
			.unwrap();
		assert_eq!((serve.jobs(), serve.refused()), (1, 0));
	}

	#[test]
	fn batches_of_headers_in_parts_of_whole_headers() {
		let len = 100 * header::BYTES;
		let what = What {
			asked: Asked::Headers,
			id: [5; 32],
			height: BATCH,
		};
		let mut kept = Kept {
			items: vec![(what, bytes_of(5, len))],
			reads: 0,
			gone: Vec::new(),
		};
		let mut serve = Serve::new(SIZES, None);
		let mut sent = Sent::default();
		let asked = ask(&what, &[(0, 30)], 1_000_000, 4);
		serve
			.ask((0, host(1)), [7; 16], &asked, 0, &mut kept, &mut sent)
			.unwrap();
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		let mut out = [0; MAX_PACKET_SIZE];
		let expected: Vec<Vec<u8>> = (0..20)
			.map(|seq| {
				let n = packet::headers_fragment([7; 16], &bytes_of(5, len), seq, &mut out);
				out[..n].to_vec()
			})
			.collect();
		assert_eq!(of(&sent, 0), expected);
	}

	#[test]
	fn serving_allocates_nothing() {
		let len = block_bytes::MOST;
		let mut kept = kept(3, len);
		let mut serve = Serve::new(SIZES, Some(10_000_000));
		let mut sent = Sent {
			now: 0,
			packets: Vec::with_capacity(10_000),
		};
		let asks: Vec<GetBlock> = (1..=3)
			.map(|b| ask(&block(b), &[(0, 200), (300, 56)], 5_000_000, 16))
			.collect();
		let mut allocations = 0;
		for (peer, asked) in asks.iter().enumerate() {
			let host = host(peer as u8);
			allocations += allocations_during(|| {
				serve
					.ask((peer, host), [1; 16], asked, 0, &mut kept, &mut sent)
					.unwrap();
			});
		}
		// What was sent isn't counted: the record of it is the test's.
		let mut counting = Counting(0);
		while let Some(at) = serve.wake() {
			allocations += allocations_during(|| serve.poll(at, &mut kept, &mut counting).unwrap());
		}
		assert_eq!(counting.0, 3 * 256);
		allocations += allocations_during(|| serve.disconnect(1));
		assert_eq!(allocations, 0);
		assert_eq!(kept.reads, 3);
	}

	struct Counting(usize);

	impl Out for Counting {
		fn send(&mut self, _: usize, _: &[u8]) {
			self.0 += 1;
		}
	}
}
