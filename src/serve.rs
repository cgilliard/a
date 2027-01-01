//! Serving what peers ask for: the parts of blocks, of batches of headers
//! and of units of the state at a sync point (`GET_BLOCK`, `GET_HEADERS`,
//! `GET_STATE`), each ask at the pace its asker set.
//!
//! What's served is a resource ([`What::resource`]): a block, a transaction, a
//! batch of headers, a unit of the state, a whole file, or all of a block's
//! leaves. Each is sent to a few hosts at a time (`--serve-peers`), in
//! the order they came to it. So where many ask for the same block at once, a
//! few have it soon and can send it on, where all would else have it late and
//! together. Different resources don't wait for each other: a payment isn't
//! held up by a block.
//!
//! Each ask is a job, which waits in a line of its host (an address, as two
//! nodes may be behind one). A host has two: one for what it downloads, and one
//! for transactions. Each line's jobs are sent one after another, as a node
//! that downloads takes a part that comes as a sign that what it asked for
//! before is over; but it asks for transactions apart from all else.
//!
//! A line whose first job's resource has a place free has a turn: until it has
//! had a share ([`SHARE`], a block's parts) or a turn's time ([`TURN`]) while
//! others wait, and then it goes to the back; or until it has nothing more of
//! that resource. (So a host that asks to be sent slowly holds a turn for no
//! longer than one that asks quickly.) One that's nearly done as its time is up
//! may finish first ([`FINISH`]). It may ask for more of it once it has
//! what it was sent. If it does so soon ([`BACK`]), it's the first in line, and
//! goes on with the turn it had; but no place is kept for it meanwhile. In its
//! turn it's sent its first job's parts at the job's pace: its rate, a burst at
//! a time.
//!
//! What the chain needs goes first in a host's line: its asks of leaves and
//! files ([`Asked::Leaves`], [`Asked::File`]) wait behind all else it asks for.
//!
//! What the node sends in all may be held to a rate too (`--serve-rate`);
//! by default it isn't.
//!
//! A host's line holds so many jobs ([`JOBS_EACH`]); an ask past that
//! isn't answered, and its asker asks again, as for parts that were lost.
//! But no place is kept by coming first: an ask of a node that has fewer
//! jobs waiting than another of its host, by more than one, takes the
//! place of that one's newest. A job is only what was asked, so a line is
//! small; the parts are cut as they're sent, from what's read whole: a few
//! blocks and batches (as many as hosts at a time, about 2 MB each), as nearly
//! everyone asks for the same block; and more of the units and pieces, which
//! are small ([`SMALL_EACH`]). With all of those in use, a line waits for one.
//! A transaction is in memory, so it waits for none.
//!
//! Each look at what's due sends only so much of it ([`AT_ONCE`]), and then goes on from
//! there: between two, what was asked meanwhile is taken. Transactions have as much of each
//! as all else has, so they don't wait for that, nor it for them.
//!
//! Reading from a disk may take long, so it's not done here: what's to be read
//! is handed over with the room for it ([`Source::read`]), and is given back
//! once it is ([`Serve::came`]). Only the lines that send that wait for it.
//!
//! Nothing here has a clock or a socket: what's asked is given, and what's
//! due is sent at a time, in microseconds. Nothing is allocated after it's
//! made. The threads are in [`crate::serving`].

use crate::block_bytes;
use crate::domain::Hash;
use crate::error::Error;
use crate::fetch::{Micros, SECOND};
use crate::header;
use crate::packet::{self, Asked, BATCH, GetBlock, MAX_PACKET_SIZE, MAX_RUNS, Run, TX_MOST};
use crate::touch;
use std::net::{IpAddr, SocketAddr};

/// How many jobs wait in a line, at the most: as many asks as a peer has out
/// of a host at once.
pub const JOBS_EACH: usize = crate::fetch::ASKS_EACH;
/// How many parts a host is sent in its turn before it goes to the back,
/// if others wait: a block's worth, at the most a block has.
pub const SHARE: u32 = block_bytes::MOST.div_ceil(packet::PART_SIZE) as u32;
/// How long a host's turn lasts at the most, if others wait: so one that
/// asks to be sent slowly can't keep a turn for long. (A block, its
/// `SHARE`, goes in well under it over a fast way.)
pub const TURN: Micros = 2 * SECOND;
/// How much longer it lasts for a host that's sent all it has asked for by then.
/// Else the last bit of a block waits for the host's next turn, and nobody has
/// the block from it until then.
pub const FINISH: Micros = SECOND / 2;
/// How soon a host that had nothing more has to ask for the same again to be
/// the first in line: longer than it takes a peer anywhere to answer.
pub const BACK: Micros = SECOND;
/// How many units and pieces are held to be sent for each block that is.
pub const SMALL_EACH: usize = 8;
/// How many packets one look at what's due sends of transactions, and as many of all else,
/// but for the end of the last burst, which may be as long. The rest is due still, and goes
/// on once what was asked meanwhile is taken. So nobody who asks for a payment waits for
/// all that's due to everyone, which is a lot when a block and its files go out at once.
pub const AT_ONCE: u16 = 64;
/// How far sending may fall behind and still catch up: past a thread
/// that wakes late (Windows' clock ticks every 16 ms), but not so far that
/// it bursts into a way after a long pause.
const CATCH_UP: Micros = 50_000;
/// The most bytes of what's served: a block, or a batch of headers.
const ROOM: usize = block_bytes::MOST;
const _: () = assert!(BATCH as usize * header::BYTES <= ROOM);
/// The most bytes of a unit of the state, or of an answer of leaves or a file.
const SMALL_ROOM: usize = packet::STATE_PARTS as usize * packet::PART_SIZE;
const _: () = assert!(crate::state_unit::MOST <= SMALL_ROOM);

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
	/// Reads what `read` names. It's given back read, if that takes no time
	/// worth the name, as a transaction has to be; else it's kept, and given
	/// to [`Serve::came`] later.
	fn read(&mut self, read: Read) -> Result<Option<Read>, Error>;
}

/// Something to be read whole, or that has been, and the room for it.
pub struct Read {
	pub what: What,
	/// Its bytes go into the front: it's room for the longest of its kind.
	pub bytes: Vec<u8>,
	/// How many there are, once it's read: `None` if it isn't there now.
	pub len: Option<usize>,
	slot: usize,
}

#[cfg(test)]
impl Read {
	/// One of `what`, into room for `size` bytes.
	pub(crate) fn of(what: What, size: usize) -> Self {
		Self {
			what,
			bytes: vec![0; size],
			len: None,
			slot: 0,
		}
	}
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

	/// The resource it's of: all of a file or of a block's leaves, if it's a piece of
	/// one; else itself.
	fn resource(&self) -> Self {
		match self.asked {
			Asked::File(_) => Self {
				asked: Asked::File(crate::aux_file::Part::ROOT),
				..*self
			},
			Asked::Leaves(_) => Self {
				asked: Asked::Leaves(crate::aux_tree::Position::ROOT),
				..*self
			},
			_ => *self,
		}
	}

	/// What it's held in to be sent.
	fn size(&self) -> Size {
		match self.asked {
			Asked::Block | Asked::Headers => Size::Large,
			Asked::State(_) | Asked::Leaves(_) | Asked::File(_) => Size::Small,
			Asked::Tx => Size::Tx,
		}
	}
}

/// Which of the slots something's read into.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Size {
	Large,
	Small,
	/// The one for transactions, which no line keeps: each is read again if
	/// another was sent in between.
	Tx,
}

/// How much room there is.
#[derive(Clone, Copy, Debug)]
pub struct Sizes {
	/// Hosts with a line at once: as many as there are peers.
	pub hosts: usize,
	pub jobs_each: usize,
	/// Hosts sent one resource at once; and blocks held to be sent.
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

impl Job {
	/// How long the parts not sent yet take, at its pace.
	fn left(&self) -> Micros {
		let runs = &self.runs[usize::from(self.run)..usize::from(self.len)];
		let parts: u64 = runs.iter().map(|run| u64::from(run.count)).sum();
		let bytes = (parts - u64::from(self.done)) * MAX_PACKET_SIZE as u64;
		(bytes * SECOND).div_ceil(u64::from(self.rate))
	}
}

/// A host's jobs, the first first, and its turn.
struct Line {
	host: Option<Host>,
	jobs: Vec<Job>,
	/// The resource its first job's of, while it waits or is served.
	of: What,
	/// Its place among those that wait, if it waits; and since when.
	place: Option<u64>,
	placed_at: Micros,
	serving: bool,
	/// Its turn; or its last, if it may go on with that one ([`BACK`]).
	turn: Option<Turn>,
	/// When its next burst is due.
	next_at: Micros,
	/// What its first job's parts are cut from, while it's served.
	slot: Option<usize>,
}

impl Line {
	fn waits(&self) -> bool {
		self.place.is_some()
	}

	/// Whether its turn has had all it may while others wait, at `now`: if its time is
	/// up, but it's done soon with what it has asked for, it has until then ([`FINISH`]).
	fn is_over(&mut self, now: Micros) -> bool {
		let Some(turn) = self.turn else {
			return false;
		};
		if turn.sent >= SHARE {
			return true;
		}
		if now < turn.until {
			return false;
		}
		let done = self.next_at.max(now) + self.left();
		if done > turn.began + TURN + FINISH {
			return true;
		}
		self.turn = Some(Turn {
			until: done + 1,
			..turn
		});
		false
	}

	/// How long the parts of its resource that it has asked for take yet, at their pace.
	/// (If some of them aren't there, as it didn't know how long it is, it's less.)
	fn left(&self) -> Micros {
		let jobs = self.jobs.iter();
		let jobs = jobs.take_while(|job| job.what.resource() == self.of);
		jobs.map(Job::left).sum()
	}

	/// Whether it goes on with the turn it had, as it waits from `now`.
	fn goes_on(&mut self, now: Micros) -> bool {
		let was =
			|turn: Turn| turn.of == self.of && turn.ended.is_some_and(|ended| now < ended + BACK);
		self.turn.is_some_and(was) && !self.is_over(now)
	}
}

/// A line's turn at a resource.
#[derive(Clone, Copy)]
struct Turn {
	of: What,
	/// The place it waited in for it.
	place: u64,
	began: Micros,
	/// When its time is up: [`TURN`] from then, or a little later.
	until: Micros,
	/// Parts sent in it.
	sent: u32,
	/// When it had nothing more to send.
	ended: Option<Micros>,
}

/// Something read whole, or to be.
struct Slot {
	size: Size,
	bytes: Vec<u8>,
	len: usize,
	what: Option<What>,
	/// Whether it's been read; or is being, and its bytes are away.
	read: bool,
	away: bool,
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
	/// So many for downloads as there are hosts, and then so many for
	/// transactions.
	lines: Vec<Line>,
	slots: Vec<Slot>,
	/// Whether one that waits may have a turn now: a place or a slot that it
	/// waits for was given up.
	look: bool,
	/// The next place in the order of waiting, and the next use.
	places: u64,
	uses: u64,
	/// The line that's first to send next, so each has its turn: of those for
	/// downloads, and of those for transactions; and which of the two is first.
	turn: [usize; 2],
	first: usize,
	/// Asks not answered: no room.
	refused: u64,
}

impl Serve {
	/// Room for `sizes`, sending at most `cap` bytes a second in all, if
	/// it's given.
	pub fn new(sizes: Sizes, cap: Option<u64>) -> Self {
		assert!(sizes.hosts > 0 && sizes.jobs_each > 0 && sizes.at_once > 0);
		assert!(cap.is_none_or(|cap| cap > 0), "a rate");
		let lines = (0..2 * sizes.hosts)
			.map(|_| {
				let mut jobs = Vec::with_capacity(sizes.jobs_each);
				touch::vec(&mut jobs, EMPTY_JOB);
				Line {
					host: None,
					jobs,
					of: EMPTY_JOB.what,
					place: None,
					placed_at: 0,
					serving: false,
					turn: None,
					next_at: 0,
					slot: None,
				}
			})
			.collect();
		let slots = [
			(Size::Large, sizes.at_once, ROOM),
			(Size::Small, sizes.at_once * SMALL_EACH, SMALL_ROOM),
			(Size::Tx, 1, TX_MOST),
		];
		let slots = slots.into_iter().flat_map(|(size, count, room)| {
			(0..count).map(move |_| Slot {
				size,
				bytes: touch::zeros(room),
				len: 0,
				what: None,
				read: false,
				away: false,
				used: 0,
				users: 0,
			})
		});
		let slots = slots.collect();
		Self {
			sizes,
			cap,
			cap_at: 0,
			lines,
			slots,
			look: false,
			places: 0,
			uses: 0,
			turn: [0; 2],
			first: 0,
			refused: 0,
		}
	}

	/// How many reads can be asked for and not have come, at the most.
	pub fn rooms(&self) -> usize {
		self.slots.len()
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
		let mut slots = self.slots.iter();
		let here = slots.any(|slot| (slot.read || slot.away) && slot.what == Some(what));
		if !here && !source.has(&what)? {
			out.send(peer, &packet::no_block(id));
			return Ok(());
		}
		let Some(l) = self.line_of(host, what.asked == Asked::Tx) else {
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
		if line.jobs.is_empty() {
			// It's paced from now: no pause is caught up.
			line.next_at = line.next_at.max(now);
		}
		line.jobs.insert(at, job);
		if at == 0 {
			// The first now, and maybe of another resource.
			if line.serving {
				self.stop(l, now);
			}
			self.wait(l, now);
		}
		Ok(())
	}

	/// The line of `host`, for transactions if `txs`; or a free one for it: of
	/// those, the one whose host was served last the longest ago.
	fn line_of(&mut self, host: Host, txs: bool) -> Option<usize> {
		let from = if txs { self.sizes.hosts } else { 0 };
		let lines = &self.lines[from..from + self.sizes.hosts];
		let at = (lines.iter().position(|line| line.host == Some(host))).or_else(|| {
			let free = lines.iter().enumerate();
			let free = free.filter(|(_, line)| line.jobs.is_empty());
			let last = |line: &Line| line.turn.and_then(|turn| turn.ended);
			free.min_by_key(|(_, line)| last(line)).map(|(at, _)| at)
		})?;
		let line = &mut self.lines[from + at];
		if line.host != Some(host) {
			(line.host, line.turn, line.next_at) = (Some(host), None, 0);
		}
		Some(from + at)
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
				// (Its turn wasn't at an end: no matter, as it's not back.)
				let since = self.lines[l].placed_at;
				self.drop_job(l, at, since);
			}
		}
	}

	/// Line `l`'s job at `at` goes; and with the first, its turn, unless the next
	/// goes on with it.
	fn drop_job(&mut self, l: usize, at: usize, now: Micros) {
		let line = &mut self.lines[l];
		line.jobs.remove(at);
		if at > 0 {
			return;
		}
		if line.serving {
			self.stop(l, now);
		}
		let line = &mut self.lines[l];
		let next = line.jobs.first().map(|job| job.what.resource());
		if next != Some(line.of) {
			line.place = None;
		}
		if next.is_some() && !line.waits() {
			self.wait(l, now);
		}
	}

	/// Line `l` waits from `now` for what its first job is of: at the front, if
	/// it goes on with its turn. If it may have it at once, it does.
	fn wait(&mut self, l: usize, now: Micros) {
		let line = &mut self.lines[l];
		(line.of, line.placed_at) = (line.jobs[0].what.resource(), now);
		if !line.goes_on(now) {
			line.turn = None;
		}
		line.place = Some(line.turn.map_or(self.places, |turn| turn.place));
		self.places += 1;
		// (If there's to be a look, one before it may be first.)
		if !self.look && self.may_begin(l) {
			self.begin(l, now);
		}
	}

	/// Whether line `l`, which waits, may have its turn: there's a place, and a
	/// slot.
	fn may_begin(&self, l: usize) -> bool {
		let line = &self.lines[l];
		let served = |other: &&Line| other.serving && other.of == line.of;
		self.lines.iter().filter(served).count() < self.sizes.at_once
			&& self.slot_for(&line.jobs[0].what).is_some()
	}

	/// The slot that has `what`, or is to; else the free one that was used last
	/// the longest ago.
	fn slot_for(&self, what: &What) -> Option<usize> {
		let has = |slot: &Slot| slot.what == Some(*what);
		self.slots.iter().position(has).or_else(|| {
			let slots = self.slots.iter().enumerate();
			let free = |slot: &Slot| slot.size == what.size() && slot.users == 0 && !slot.away;
			let free = slots.filter(|(_, slot)| free(slot));
			free.min_by_key(|(_, slot)| slot.used).map(|(at, _)| at)
		})
	}

	/// Line `l`, which waits, has its turn from `now`.
	fn begin(&mut self, l: usize, now: Micros) {
		let what = self.lines[l].jobs[0].what;
		if what.size() != Size::Tx {
			let slot = self.take_slot(&what);
			self.slots[slot].users += 1;
			self.lines[l].slot = Some(slot);
		}
		let line = &mut self.lines[l];
		let place = line.place.take().expect("one that waits");
		let turn = line.turn.get_or_insert(Turn {
			of: line.of,
			place,
			began: now,
			until: now + TURN,
			sent: 0,
			ended: None,
		});
		turn.ended = None;
		line.serving = true;
		if line.placed_at < now {
			// Nor is the time it waited caught up.
			line.next_at = line.next_at.max(now);
		}
	}

	/// A slot for `what`, which there is.
	fn take_slot(&mut self, what: &What) -> usize {
		let at = self.slot_for(what).expect("a slot for a line served");
		self.uses += 1;
		let slot = &mut self.slots[at];
		slot.used = self.uses;
		if slot.what != Some(*what) {
			(slot.what, slot.read) = (Some(*what), false);
		}
		at
	}

	/// Line `l` is served no more, from `now`.
	fn stop(&mut self, l: usize, now: Micros) {
		let line = &mut self.lines[l];
		line.serving = false;
		if let Some(turn) = &mut line.turn {
			turn.ended = Some(now);
		}
		let of = line.of;
		let freed = line.slot.take().and_then(|at| {
			let slot = &mut self.slots[at];
			slot.users -= 1;
			(slot.users == 0).then_some(slot.size)
		});
		self.look |= self.lines.iter().any(|line| {
			line.waits() && (line.of == of || freed.is_some_and(|size| size == line.of.size()))
		});
	}

	/// Who's served, and who waits, at `now`.
	fn turns(&mut self, now: Micros) {
		if self.lines.iter().any(Line::waits) {
			for l in 0..self.lines.len() {
				let line = &mut self.lines[l];
				if line.serving && line.is_over(now) {
					// To the back: if nobody waits for what it had, it has it
					// again at once.
					self.stop(l, now);
					self.wait(l, now);
				}
			}
		}
		if !std::mem::take(&mut self.look) {
			return;
		}
		// Each that waits, in order. (One that begins takes from those after it,
		// and gives nothing to those before.)
		let mut from = 0;
		loop {
			let waiting = self.lines.iter().enumerate();
			let waiting = waiting.filter_map(|(l, line)| line.place.map(|place| (place, l)));
			let Some((place, l)) = waiting.filter(|(place, _)| *place >= from).min() else {
				return;
			};
			if self.may_begin(l) {
				self.begin(l, now);
			}
			from = place + 1;
		}
	}

	/// Sends what's due at `now`, but only so much of transactions, and of all else
	/// ([`AT_ONCE`]): what's left is due still ([`Self::wake`]).
	pub fn poll(
		&mut self,
		now: Micros,
		source: &mut impl Source,
		out: &mut impl Out,
	) -> Result<(), Error> {
		self.turns(now);
		let first = self.first;
		if self.send_due(first, now, source, out)? {
			// (When what's sent in all is held up, the second may have sent nothing.)
			self.first = 1 - first;
		}
		self.send_due(1 - first, now, source, out)?;
		Ok(())
	}

	/// Sends what's due at `now` of the lines for downloads, or (`which` is 1) of those
	/// for transactions, but only so much ([`AT_ONCE`]). Whether any had its turn.
	fn send_due(
		&mut self,
		which: usize,
		now: Micros,
		source: &mut impl Source,
		out: &mut impl Out,
	) -> Result<bool, Error> {
		let n = self.sizes.hosts;
		let (mut left, mut any) = (AT_ONCE, false);
		loop {
			// From the line after the last that sent: so each has its turn,
			// though sending stops when it's had enough or is held up.
			let (start, mut sent) = (self.turn[which], false);
			for k in 0..n {
				let at = (start + k) % n;
				let l = which * n + at;
				let line = &self.lines[l];
				if !self.may_send(line) || line.next_at > now {
					continue;
				}
				if left == 0 || self.cap.is_some() && self.cap_at > now {
					return Ok(any);
				}
				left = left.saturating_sub(self.burst(l, now, source, out)?);
				self.turn[which] = (at + 1) % n;
				(sent, any) = (true, true);
			}
			if !sent {
				return Ok(any);
			}
			self.turns(now);
		}
	}

	/// Whether `line` has something to send: not while it's being read.
	fn may_send(&self, line: &Line) -> bool {
		line.serving && line.slot.is_none_or(|slot| !self.slots[slot].away)
	}

	/// When something is due next, if anything waits: 0 if it's due now. What
	/// waits for something to be read isn't: that it's come is another reason to
	/// look.
	pub fn wake(&self) -> Option<Micros> {
		if self.look {
			return Some(0);
		}
		let waits = self.lines.iter().any(Line::waits);
		let serving = self.lines.iter().filter(|line| line.serving);
		let due = serving.map(|line| {
			let next = match self.cap {
				_ if !self.may_send(line) => Micros::MAX,
				Some(_) => line.next_at.max(self.cap_at),
				None => line.next_at,
			};
			// Its turn ends, if others wait.
			match line.turn.filter(|_| waits) {
				Some(turn) => next.min(turn.until),
				None => next,
			}
		});
		due.min().filter(|&at| at < Micros::MAX)
	}

	/// What was to be read has been, at `now`. If it wasn't there, whoever
	/// waits for it is told so.
	pub fn came(&mut self, read: Read, now: Micros, out: &mut impl Out) {
		let slot = &mut self.slots[read.slot];
		(slot.bytes, slot.away) = (read.bytes, false);
		if let Some(len) = read.len {
			(slot.len, slot.read) = (len, true);
		} else {
			// It went since it was asked for.
			slot.what = None;
			for l in 0..self.lines.len() {
				let line = &self.lines[l];
				if line.serving && line.slot == Some(read.slot) {
					let job = line.jobs[0];
					out.send(usize::from(job.peer), &packet::no_block(job.id));
					self.drop_job(l, 0, now);
				}
			}
		}
		// If nobody wants it any more, it's another's to use.
		let slot = &self.slots[read.slot];
		if slot.users == 0 {
			let size = slot.size;
			self.look |= (self.lines.iter()).any(|line| line.waits() && line.of.size() == size);
		}
	}

	/// A burst of line `l`'s first job, at `now`: how many packets. (One longer than
	/// [`AT_ONCE`] is cut, and goes on once what it sent has had its time at its rate.)
	fn burst(
		&mut self,
		l: usize,
		now: Micros,
		source: &mut impl Source,
		out: &mut impl Out,
	) -> Result<u16, Error> {
		let job = self.lines[l].jobs[0];
		let at = match self.lines[l].slot {
			Some(slot) => slot,
			None => self.take_slot(&job.what),
		};
		let slot = &mut self.slots[at];
		if !slot.read {
			slot.away = true;
			let read = source.read(Read {
				what: job.what,
				bytes: std::mem::take(&mut slot.bytes),
				len: None,
				slot: at,
			})?;
			let Some(read) = read else {
				assert!(job.what.size() != Size::Tx, "a transaction is in memory");
				return Ok(0);
			};
			let there = read.len.is_some();
			self.came(read, now, out);
			if !there {
				if job.what.size() == Size::Tx {
					// (No line keeps the slot for transactions.)
					out.send(usize::from(job.peer), &packet::no_block(job.id));
					self.drop_job(l, 0, now);
				}
				return Ok(0);
			}
		}
		let slot = &self.slots[at];
		let bytes = &slot.bytes[..slot.len];
		let count = match job.what.asked {
			Asked::Headers => packet::headers_parts_of(bytes.len() / header::BYTES),
			_ => packet::parts_of(bytes.len()),
		};
		let mut packet = [0; MAX_PACKET_SIZE];
		let (mut job, mut sent, mut bytes_sent) = (job, 0, 0u64);
		let mut finished = false;
		while sent < job.burst.min(AT_ONCE) {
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
		if let Some(turn) = &mut line.turn {
			turn.sent += u32::from(sent);
		}
		line.next_at = line.next_at.max(now.saturating_sub(CATCH_UP))
			+ bytes_sent * SECOND / u64::from(job.rate);
		line.jobs[0] = job;
		if finished {
			self.drop_job(l, 0, now);
		}
		Ok(sent)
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
	use crate::serving::tests::AtOnce;
	use crate::state_unit::Unit;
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

		fn read(&mut self, mut read: Read) -> Result<Option<Read>, Error> {
			self.reads += 1;
			let there = |what: &What| *what == read.what && !self.gone.contains(what);
			let found = self.items.iter().find(|(what, _)| there(what));
			read.len = found.map(|(_, bytes)| {
				read.bytes[..bytes.len()].copy_from_slice(bytes);
				bytes.len()
			});
			Ok(Some(read))
		}
	}

	/// What's kept, as if on a disk: what's read comes back when the test says.
	struct Later {
		kept: Kept,
		away: Vec<Read>,
	}

	impl Source for Later {
		fn has(&mut self, what: &What) -> Result<bool, Error> {
			self.kept.has(what)
		}

		fn read(&mut self, read: Read) -> Result<Option<Read>, Error> {
			if read.what.size() == Size::Tx {
				return self.kept.read(read);
			}
			self.away.push(read);
			Ok(None)
		}
	}

	impl Later {
		fn new(kept: Kept) -> Self {
			let away = Vec::with_capacity(16);
			Self { kept, away }
		}

		/// What was asked for `at`-th of those still away, read.
		fn back(&mut self, at: usize) -> Read {
			let read = self.away.remove(at);
			self.kept.read(read).unwrap().unwrap()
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
		// Nothing more to send: nothing more is due.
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
		// Two at once; each of the others as one of those has it all.
		assert_eq!((first(0), first(1)), (0, 0));
		assert!(last(0) > 0);
		assert_eq!(first(2), last(0));
		assert_eq!(first(3), last(1));
		for peer in 0..4 {
			assert_eq!(of(&sent, peer).len(), 20);
		}
		// The block was read once.
		assert_eq!(kept.reads, 1);
	}

	fn tx(n: u8) -> What {
		What {
			asked: Asked::Tx,
			id: [n; 32],
			height: 0,
		}
	}

	/// `peer`, a host of its own, asks for `parts` of `what` now.
	fn give(
		serve: &mut Serve,
		(kept, sent): (&mut impl Source, &mut Sent),
		peer: usize,
		what: &What,
		parts: (u16, u16),
	) {
		let ask = ask(what, &[parts], 1_000_000, 5);
		let asker = (peer, host(peer as u8));
		serve
			.ask(asker, [peer as u8; 16], &ask, sent.now, kept, sent)
			.unwrap();
	}

	fn first(sent: &Sent, peer: usize) -> Micros {
		sent.packets.iter().find(|(_, p, _)| *p == peer).unwrap().0
	}

	fn last(sent: &Sent, peer: usize) -> Micros {
		sent.packets.iter().rfind(|(_, p, _)| *p == peer).unwrap().0
	}

	/// Payments aren't held up by a block, however many wait for it: nor to a
	/// host that's being sent it, or waits for it.
	#[test]
	fn different_resources_don_t_wait_for_each_other() {
		let len = 1_000 * packet::PART_SIZE;
		let mut kept = kept(1, len);
		for n in 2..=4 {
			kept.items.push((tx(n), bytes_of(n, 5 * packet::PART_SIZE)));
		}
		let sizes = Sizes { hosts: 60, ..SIZES };
		let mut serve = Serve::new(sizes, None);
		let mut sent = Sent::default();
		for peer in 0..10 {
			give(
				&mut serve,
				(&mut kept, &mut sent),
				peer,
				&block(1),
				(0, 200),
			);
		}
		serve.poll(0, &mut kept, &mut sent).unwrap();
		sent.now = 100;
		let before = sent.packets.len();
		// Of one, the hosts have it a few at a time: but each at once, as it's
		// sent in one burst.
		for n in 2..=4 {
			for peer in 0..60 {
				give(&mut serve, (&mut kept, &mut sent), peer, &tx(n), (0, 5));
			}
		}
		while serve.wake().is_some_and(|at| at <= 100) {
			serve.poll(100, &mut kept, &mut sent).unwrap();
		}
		let paid = |sent: &Sent, peer: usize| {
			let of_tx = (sent.packets[before..].iter()).filter(|(at, p, packet)| {
				let header = packet::Header::parse(packet).unwrap();
				*at == 100 && *p == peer && header.kind == packet::Type::TxFragment
			});
			of_tx.count()
		};
		for peer in 0..60 {
			// The first of the three: the others at the pace asked.
			assert_eq!(paid(&sent, peer), 5, "{peer}");
		}
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		for peer in 0..60 {
			let parts = if peer < 10 { 200 } else { 0 };
			assert_eq!(of(&sent, peer).len(), 15 + parts, "{peer}");
		}
	}

	#[test]
	fn a_payment_doesnt_wait_for_all_thats_due() {
		let most = usize::from(AT_ONCE);
		let sizes = Sizes {
			at_once: 6,
			..SIZES
		};
		let mut kept = kept(1, 200 * packet::PART_SIZE);
		kept.items.push((tx(1), bytes_of(1, 6_400)));
		let mut serve = Serve::new(sizes, None);
		let mut sent = Sent::default();
		// Six hosts are to be sent the block, as fast as it goes.
		let all = ask(&block(1), &[(0, 200)], u32::MAX, 200);
		for peer in 0..6 {
			let (id, host) = ([peer as u8; 16], host(peer as u8));
			let asker = (peer, host);
			serve.ask(asker, id, &all, 0, &mut kept, &mut sent).unwrap();
		}
		// Each time it's only so much, and the rest is due still.
		sent.now = SECOND;
		for looks in 1..=3 {
			serve.poll(SECOND, &mut kept, &mut sent).unwrap();
			assert_eq!(sent.packets.len(), looks * most);
			assert!(serve.wake().is_some_and(|at| at <= SECOND));
		}
		// What's asked for meanwhile goes at the next look, whoever else is to have more.
		give(&mut serve, (&mut kept, &mut sent), 7, &tx(1), (0, 5));
		serve.poll(SECOND, &mut kept, &mut sent).unwrap();
		assert_eq!(of(&sent, 7).len(), 5);
		assert_eq!(sent.packets.len(), 4 * most + 5);
		// It goes on from where it stopped: each has had some.
		assert!((0..6).filter(|&peer| !of(&sent, peer).is_empty()).count() >= 4);
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		for peer in 0..6 {
			let block = bytes_of(1, 200 * packet::PART_SIZE);
			assert_eq!(of(&sent, peer), parts([peer as u8; 16], &block, 0..200));
		}
	}

	#[test]
	fn neither_payments_nor_blocks_keep_the_rate_from_the_other() {
		let mut kept = kept(1, 200 * packet::PART_SIZE);
		kept.items.push((tx(1), bytes_of(1, TX_MOST)));
		// A hundred parts a second, in all.
		let mut serve = Serve::new(SIZES, Some(140_000));
		let mut sent = Sent::default();
		for (peer, what, count) in [(1, block(1), 200), (2, tx(1), packet::TX_PARTS)] {
			give(&mut serve, (&mut kept, &mut sent), peer, &what, (0, count));
		}
		run(&mut serve, &mut kept, &mut sent, SECOND);
		let (blocks, txs) = (of(&sent, 1).len(), of(&sent, 2).len());
		assert!((90..=110).contains(&(blocks + txs)), "{blocks} and {txs}");
		assert!(blocks.abs_diff(txs) <= 2 * 4, "{blocks} and {txs}");
	}

	/// A host that had all it asked for gives its place up. It's the first in
	/// line if it asks for more of the same soon, but not once it's had its
	/// share, nor later.
	#[test]
	fn a_host_that_asks_again_soon_is_first_in_line() {
		let len = block_bytes::MOST;
		let sizes = Sizes {
			at_once: 1,
			jobs_each: 8,
			..SIZES
		};
		// Host 0 is sent `first` parts; then 1, 2 and 3 wait; and after `later`
		// it asks for more. In which order are they sent some?
		let order = |first: u16, later: Micros| {
			let mut kept = kept(1, len);
			let mut serve = Serve::new(sizes, None);
			let mut sent = Sent::default();
			let asked = packet::MAX_ASKED;
			for from in (0..first).step_by(usize::from(asked)) {
				let runs = [(from, asked.min(first - from))];
				let ask = ask(&block(1), &runs, 1 << 30, 128);
				serve
					.ask((0, host(0)), [0; 16], &ask, 0, &mut kept, &mut sent)
					.unwrap();
			}
			run(&mut serve, &mut kept, &mut sent, u64::MAX);
			let before = sent.packets.len();
			assert_eq!(before, usize::from(first));
			sent.now = last(&sent, 0) + later;
			for peer in 1..4 {
				give(
					&mut serve,
					(&mut kept, &mut sent),
					peer,
					&block(1),
					(0, 100),
				);
			}
			// (The first of them has the place that was given up.)
			give(&mut serve, (&mut kept, &mut sent), 0, &block(1), (0, 100));
			run(&mut serve, &mut kept, &mut sent, u64::MAX);
			let mut order: Vec<usize> = sent.packets[before..].iter().map(|sent| sent.1).collect();
			assert_eq!(order.len(), 400);
			order.dedup();
			order
		};
		assert_eq!(order(500, 0), [1, 0, 2, 3]);
		assert_eq!(order(500, BACK - MILLI), [1, 0, 2, 3]);
		assert_eq!(order(500, BACK), [1, 2, 3, 0]);
		// (A burst more, and it's had its share.)
		assert_eq!(order(SHARE as u16 - 1, 0), [1, 0, 2, 3, 0]);
		assert_eq!(order(SHARE as u16, 0), [1, 2, 3, 0]);
	}

	/// What's read whole to be sent is held in so many slots: with all in use,
	/// the next waits for one. Units and pieces have their own.
	#[test]
	fn with_all_slots_in_use_the_next_waits_for_one() {
		let len = 40 * packet::PART_SIZE;
		let mut kept = kept(3, len);
		let small = (SIZES.at_once * SMALL_EACH) as u8;
		// Each of a file of its own.
		let file = |n: u8| What {
			id: [n; 32],
			..piece(1)
		};
		let files = (0..=small).map(|n| (file(n), bytes_of(n, len)));
		kept.items.extend(files);
		let sizes = Sizes { hosts: 40, ..SIZES };
		let mut serve = Serve::new(sizes, None);
		let mut sent = Sent::default();
		for peer in 0..=usize::from(small) {
			let what = file(peer as u8);
			give(&mut serve, (&mut kept, &mut sent), peer, &what, (0, 40));
		}
		for n in 1..=3 {
			let peer = 30 + usize::from(n);
			give(&mut serve, (&mut kept, &mut sent), peer, &block(n), (0, 40));
		}
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		for peer in (0..usize::from(small)).chain([31, 32]) {
			assert_eq!(first(&sent, peer), 0, "{peer}");
		}
		let took = last(&sent, 0);
		assert!(took > 0);
		assert_eq!(first(&sent, usize::from(small)), took);
		assert_eq!(first(&sent, 33), took);
		assert_eq!(kept.reads, usize::from(small) + 1 + 3);
	}

	#[test]
	fn a_host_that_has_had_its_share_goes_to_the_back() {
		let len = block_bytes::MOST;
		let mut kept = kept(1, len);
		let sizes = Sizes {
			at_once: 1,
			jobs_each: 8,
			..SIZES
		};
		let mut serve = Serve::new(sizes, None);
		let mut sent = Sent::default();
		let count = packet::parts_of(len);
		// Host 1 asks for a part of the block, and then for the whole: more
		// than a share, which ends in the middle of the whole.
		let asked = packet::MAX_ASKED;
		let whole = (0..count).step_by(usize::from(asked));
		let asks: Vec<u16> = [0].into_iter().chain(whole).collect();
		for (n, &first) in asks.iter().enumerate() {
			let ask = ask(&block(1), &[(first, asked.min(count - first))], 1 << 30, 64);
			let id = [n as u8; 16];
			serve
				.ask((0, host(1)), id, &ask, 0, &mut kept, &mut sent)
				.unwrap();
		}
		let ask = super::tests::ask(&block(1), &[(0, 10)], 1 << 30, 64);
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
		let expected = asks.iter().enumerate().flat_map(|(n, &first)| {
			let end = (first + asked).min(count);
			parts([n as u8; 16], &bytes_of(1, len), first..end)
		});
		assert_eq!(of(&sent, 0), expected.collect::<Vec<_>>());
		assert_eq!(kept.reads, 1);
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

	/// A host asks for so many parts of a block in each of `asks`, 24 a second, `burst` at
	/// a time, each ask at its time; and then for so many of another block. And another
	/// host waits for the first block from the start. When that one was first sent any,
	/// and how many the first had by then.
	fn until_the_next(asks: &[(Micros, u16)], burst: u16, then: u16) -> (Micros, usize) {
		let mut kept = kept(2, 200 * packet::PART_SIZE);
		let sizes = Sizes {
			at_once: 1,
			jobs_each: 8,
			..SIZES
		};
		let (mut serve, mut sent) = (Serve::new(sizes, None), Sent::default());
		let what = block(1);
		let mut first = 0;
		for (n, &(at, count)) in asks.iter().enumerate() {
			run(&mut serve, &mut kept, &mut sent, at);
			let ask = ask(&what, &[(first, count)], 24 * MAX_PACKET_SIZE as u32, burst);
			first += count;
			serve
				.ask((0, host(1)), [1; 16], &ask, at, &mut kept, &mut sent)
				.unwrap();
			if n == 0 {
				let ask = super::tests::ask(&what, &[(0, 10)], 1 << 30, 64);
				serve
					.ask((1, host(2)), [2; 16], &ask, at, &mut kept, &mut sent)
					.unwrap();
			}
		}
		if then > 0 {
			let ask = ask(&block(2), &[(0, then)], 1 << 20, 1);
			serve
				.ask((0, host(1)), [3; 16], &ask, 0, &mut kept, &mut sent)
				.unwrap();
		}
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		assert_eq!(of(&sent, 0).len(), usize::from(first + then));
		assert_eq!(of(&sent, 1).len(), 10);
		let next = sent.packets.iter().position(|(_, peer, _)| *peer == 1);
		let next = next.unwrap();
		(sent.packets[next].0, next)
	}

	#[test]
	fn a_host_thats_nearly_done_as_its_time_is_up_finishes() {
		// In its time it's sent 49. One more, or nine, and it's done.
		for count in [50, 58] {
			// (What it waits for after that is no matter.)
			for then in [0, 200] {
				let (at, had) = until_the_next(&[(0, count)], 1, then);
				assert_eq!(had, usize::from(count));
				assert!((TURN..TURN + FINISH).contains(&at), "{at}");
			}
		}
		// So it is if what's left is of several asks.
		let (_, had) = until_the_next(&[(0, 40), (0, 11), (0, 3)], 1, 0);
		assert_eq!(had, 54);
		// With more than it can be sent by then, it's not sent a part more, whether it's
		// of one ask or of several.
		for asks in [&[(0, 80)][..], &[(0, 50), (0, 30)]] {
			assert_eq!(until_the_next(asks, 1, 0), (TURN, 49));
		}
		// Nor does it keep its place if the last few aren't due by then: it's sent 40 at
		// once, and the next after 1.7 s, and after 3.3 s.
		assert_eq!(until_the_next(&[(0, 85)], 40, 0), (TURN, 80));
	}

	#[test]
	fn a_host_whose_asks_are_still_being_read_isnt_waited_for_longer() {
		let len = 40 * packet::PART_SIZE;
		let mut kept = kept(0, 0);
		kept.items
			.extend((1..=2).map(|n| (piece(n), bytes_of(n, len))));
		let mut later = Later::new(kept);
		let sizes = Sizes {
			at_once: 1,
			..SIZES
		};
		let (mut serve, mut sent) = (Serve::new(sizes, None), Sent::default());
		// Two pieces of one file. The disk doesn't give the first.
		for n in 1..=2 {
			let ask = ask(&piece(n), &[(0, 40)], 1_000_000, 10);
			let peer = (usize::from(n), host(n));
			serve
				.ask(peer, [n; 16], &ask, 0, &mut later, &mut sent)
				.unwrap();
		}
		let mut now = 0;
		for _ in 0..100 {
			now = serve.wake().unwrap().max(now);
			serve.poll(now, &mut later, &mut sent).unwrap();
			if later.away.len() == 2 {
				break;
			}
		}
		assert_eq!(later.away.len(), 2, "{now}");
		assert!((TURN..=TURN + FINISH).contains(&now), "{now}");
		// Both come in the end.
		sent.now = now;
		for _ in 0..2 {
			serve.came(later.back(0), now, &mut sent);
		}
		run(&mut serve, &mut later, &mut sent, u64::MAX);
		for peer in 1..=2 {
			assert_eq!(of(&sent, peer).len(), 40);
		}
	}

	#[test]
	fn a_host_that_asks_for_more_as_it_finishes_has_no_longer() {
		// Always with little left, but never nothing: it's let finish, and no longer than
		// that lasts.
		let asks = (0..40).map(|n| (n * SECOND / 8, if n == 0 { 6 } else { 3 }));
		let asks: Vec<(Micros, u16)> = asks.collect();
		let (at, had) = until_the_next(&asks, 1, 0);
		assert!((TURN..=TURN + FINISH).contains(&at), "{at}");
		assert!((49..=62).contains(&had), "{had}");
		// With much more, it's over once what it had asked for before would be.
		let (at, had) = until_the_next(&[(0, 50), (TURN + 1, 30)], 1, 0);
		assert!((TURN..TURN + FINISH).contains(&at), "{at}");
		assert!((49..=51).contains(&had), "{had}");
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

	/// A whole file is one resource, whichever pieces of it are asked for; and
	/// another is another.
	#[test]
	fn a_file_is_sent_to_a_few_hosts_at_once_whatever_the_pieces() {
		let len = 40 * packet::PART_SIZE;
		let mut kept = kept(0, len);
		kept.items
			.extend((0..8).map(|n| (piece(n), bytes_of(n, len))));
		let other = What {
			id: [78; 32],
			..piece(0)
		};
		kept.items.push((other, bytes_of(8, len)));
		let mut serve = Serve::new(SIZES, None);
		let mut sent = Sent::default();
		for peer in 0..3 {
			for n in 0..2 {
				let what = piece(2 * peer as u8 + n);
				give(&mut serve, (&mut kept, &mut sent), peer, &what, (0, 40));
			}
		}
		give(&mut serve, (&mut kept, &mut sent), 3, &other, (0, 40));
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		assert_eq!([0, 1, 3].map(|peer| first(&sent, peer)), [0; 3]);
		// The third when the first has both its pieces.
		assert_eq!(first(&sent, 2), last(&sent, 0));
		assert_eq!(sent.packets.len(), 7 * 40);
		assert_eq!(kept.reads, 7);
	}

	/// So are all of a block's leaves, whatever's asked of them: else each host would have
	/// some of them soon, and none all of them.
	#[test]
	fn a_blocks_leaves_are_sent_to_a_few_hosts_at_once_wherever_they_are() {
		let leaves = |block: u8, index: u32| What {
			asked: Asked::Leaves(crate::aux_tree::Position::new(4, index).unwrap()),
			id: [block; 32],
			height: 0,
		};
		let len = 40 * packet::PART_SIZE;
		let mut kept = kept(0, len);
		let all = (0..6).map(|n| leaves(1, n)).chain([leaves(2, 0)]);
		(kept.items).extend(all.zip((0..).map(|n| bytes_of(n, len))));
		let mut serve = Serve::new(SIZES, None);
		let mut sent = Sent::default();
		for (peer, what) in [(0, 0), (0, 1), (1, 2), (1, 3), (2, 4), (2, 5)] {
			let what = leaves(1, what);
			give(&mut serve, (&mut kept, &mut sent), peer, &what, (0, 40));
		}
		give(
			&mut serve,
			(&mut kept, &mut sent),
			3,
			&leaves(2, 0),
			(0, 40),
		);
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		assert_eq!([0, 1, 3].map(|peer| first(&sent, peer)), [0; 3]);
		assert_eq!(first(&sent, 2), last(&sent, 0));
		assert_eq!(sent.packets.len(), 7 * 40);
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
		let mut source = AtOnce::of_store(&store);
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
					&mut source,
					&mut sent,
				)
				.unwrap();
		}
		let packet_of = |n: usize| -> Vec<u8> {
			let to = sent.packets.iter().find(|(_, p, _)| *p == n);
			to.map(|(_, _, packet)| packet.clone()).unwrap_or_default()
		};
		assert_eq!(packet_of(2), packet::no_block([2; 16]));
		run(&mut serve, &mut source, &mut sent, u64::MAX);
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
		drop((store, source));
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
		let unit = |what: &What| match what.asked {
			Asked::State(unit) => unit,
			_ => panic!("a unit of the state"),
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
		let mut source = AtOnce::of_store(&store);
		let mut serve = Serve::new(SIZES, None);
		let mut sent = Sent::default();
		for (n, what) in asks.iter().enumerate() {
			let ask = ask(what, &[(0, 1)], 1_000_000, 4);
			assert!(ask.holds());
			let n8 = n as u8;
			serve
				.ask((n, host(n8)), [n8; 16], &ask, 0, &mut source, &mut sent)
				.unwrap();
		}
		run(&mut serve, &mut source, &mut sent, u64::MAX);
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
			let mut bytes = state_unit::unit_room();
			bytes.clear();
			let served = store
				.state()
				.unit(&point, unit(what), &mut room, &mut bytes);
			assert!(served.unwrap());
			let mut out = [0; MAX_PACKET_SIZE];
			let len = packet::state_fragment([n as u8; 16], &bytes, 0, &mut out);
			assert_eq!(*packet, out[..len], "{n}");
		}
		// A point that goes while its ask waits (a reorg undid its block):
		// NO_STATE when its turn comes.
		let ask = ask(&state(Tree::Outputs, 41, 0), &[(0, 1)], 1_000_000, 4);
		let mut sent = Sent::default();
		let mut serve = Serve::new(SIZES, None);
		serve
			.ask((0, host(0)), [9; 16], &ask, 0, &mut source, &mut sent)
			.unwrap();
		store.undo().unwrap();
		store.undo().unwrap();
		assert!(!source.reads.store.has_unit(&point, Unit::TOP).unwrap());
		run(&mut serve, &mut source, &mut sent, u64::MAX);
		assert_eq!(sent.packets.len(), 1);
		assert_eq!(sent.packets[0].2, packet::no_block([9; 16]));
		// Reading a unit to serve allocates nothing.
		let mut buf = vec![0; ROOM];
		let full = unit(&state(Tree::Outputs, 23, 0));
		let earlier = chain.headers[2].id();
		let allocated = crate::test_support::allocations_during(|| {
			let store = &mut source.reads.store;
			assert!(store.unit(&earlier, full, &mut buf).unwrap().is_some());
		});
		assert_eq!(allocated, 0);
		drop((store, source));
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

	/// A host that asked for nothing for a while, or waited for its turn, begins
	/// with one burst, as any does.
	#[test]
	fn neither_idling_nor_waiting_is_caught_up() {
		let mut kept = kept(1, 300 * packet::PART_SIZE);
		let sizes = Sizes {
			at_once: 1,
			..SIZES
		};
		let mut serve = Serve::new(sizes, None);
		let mut sent = Sent::default();
		let begins = |sent: &Sent, peer: usize, from: Micros| {
			let of_it = (sent.packets.iter()).filter(|(at, p, _)| *p == peer && *at >= from);
			let first = of_it.clone().map(|(at, _, _)| *at).min().unwrap();
			(first, of_it.filter(|(at, _, _)| *at == first).count())
		};
		give(&mut serve, (&mut kept, &mut sent), 0, &block(1), (0, 100));
		give(&mut serve, (&mut kept, &mut sent), 1, &block(1), (0, 100));
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		assert_eq!(begins(&sent, 0, 0), (0, 5));
		assert_eq!(begins(&sent, 1, 0), (last(&sent, 0), 5));
		sent.now += SECOND / 2;
		let now = sent.now;
		give(&mut serve, (&mut kept, &mut sent), 0, &block(1), (0, 100));
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		assert_eq!(begins(&sent, 0, now), (now, 5));
	}

	/// The one waited for goes with the peer that asked for it: the next in the
	/// line is of another thing, and needn't wait for that.
	#[test]
	fn a_line_waits_only_for_what_s_first_in_it() {
		let mut kept = kept(2, 100 * packet::PART_SIZE);
		let mut serve = Serve::new(SIZES, None);
		let mut sent = Sent::default();
		for peer in 0..3 {
			give(
				&mut serve,
				(&mut kept, &mut sent),
				peer,
				&block(1),
				(0, 100),
			);
		}
		// Another node of the third host, which waits.
		let asked = ask(&block(2), &[(0, 100)], 1_000_000, 5);
		serve
			.ask((3, host(2)), [3; 16], &asked, 0, &mut kept, &mut sent)
			.unwrap();
		serve.poll(0, &mut kept, &mut sent).unwrap();
		assert_eq!(sent.packets.len(), 10);
		serve.disconnect(2);
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		assert_eq!(first(&sent, 3), 0);
		assert_eq!(sent.packets.len(), 300);
	}

	#[test]
	fn what_was_sent_last_is_kept_to_be_sent_again() {
		let mut kept = kept(3, 10 * packet::PART_SIZE);
		let mut serve = Serve::new(SIZES, None);
		let mut sent = Sent::default();
		// Two are held: the third is read over the first.
		for (n, reads) in [(1, 1), (2, 2), (3, 3), (2, 3), (3, 3), (1, 4)] {
			give(&mut serve, (&mut kept, &mut sent), 0, &block(n), (0, 10));
			run(&mut serve, &mut kept, &mut sent, u64::MAX);
			assert_eq!(kept.reads, reads, "{n}");
		}
	}

	/// A new host has the line of the one that was served last the longest ago,
	/// but not that one's place.
	#[test]
	fn a_new_host_has_the_oldest_line_and_a_place_of_its_own() {
		let mut kept = kept(1, 100 * packet::PART_SIZE);
		let sizes = Sizes {
			hosts: 4,
			at_once: 1,
			..SIZES
		};
		let mut serve = Serve::new(sizes, None);
		let mut sent = Sent::default();
		for peer in [0, 1, 0] {
			give(&mut serve, (&mut kept, &mut sent), peer, &block(1), (0, 10));
			run(&mut serve, &mut kept, &mut sent, u64::MAX);
		}
		let before = sent.packets.len();
		// 2 and 3 have the lines nobody had, and 4 that of 1. And 0, back soon,
		// is before those that wait.
		for peer in [2, 3, 4, 0] {
			give(&mut serve, (&mut kept, &mut sent), peer, &block(1), (0, 50));
		}
		run(&mut serve, &mut kept, &mut sent, u64::MAX);
		let mut order: Vec<usize> = sent.packets[before..].iter().map(|sent| sent.1).collect();
		assert_eq!(order.len(), 200);
		order.dedup();
		assert_eq!(order, [2, 0, 3, 4]);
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
	fn what_s_read_later_is_sent_as_it_comes() {
		let len = 10 * packet::PART_SIZE;
		let mut later = Later::new(kept(2, len));
		let mut serve = Serve::new(SIZES, None);
		let mut sent = Sent::default();
		for (peer, n) in [(0, 1), (1, 1), (2, 2)] {
			give(
				&mut serve,
				(&mut later, &mut sent),
				peer,
				&block(n),
				(0, 10),
			);
		}
		serve.poll(0, &mut later, &mut sent).unwrap();
		// Each is read once, for all who want it; and nothing's due, so nobody
		// looks again and again.
		let away: Vec<What> = later.away.iter().map(|read| read.what).collect();
		assert_eq!(away, [block(1), block(2)]);
		assert_eq!((sent.packets.len(), serve.wake()), (0, None));
		// What comes first goes first, whatever was asked for first.
		sent.now = 5 * MILLI;
		serve.came(later.back(1), sent.now, &mut sent);
		run(&mut serve, &mut later, &mut sent, u64::MAX);
		assert_eq!(of(&sent, 2), parts([2; 16], &bytes_of(2, len), 0..10));
		assert_eq!((sent.packets.len(), serve.wake()), (10, None));
		serve.came(later.back(0), sent.now, &mut sent);
		run(&mut serve, &mut later, &mut sent, u64::MAX);
		for peer in [0, 1] {
			let expected = parts([peer as u8; 16], &bytes_of(1, len), 0..10);
			assert_eq!(of(&sent, peer), expected);
		}
		assert_eq!((later.kept.reads, serve.jobs()), (2, 0));
	}

	#[test]
	fn a_peer_gone_as_its_block_is_read_leaves_the_room_to_the_next() {
		let mut later = Later::new(kept(2, 1000));
		let sizes = Sizes {
			at_once: 1,
			..SIZES
		};
		let mut serve = Serve::new(sizes, None);
		let mut sent = Sent::default();
		give(&mut serve, (&mut later, &mut sent), 0, &block(1), (0, 1));
		serve.poll(0, &mut later, &mut sent).unwrap();
		serve.disconnect(0);
		// There's one room, and it's still being read into.
		give(&mut serve, (&mut later, &mut sent), 1, &block(2), (0, 1));
		serve.poll(0, &mut later, &mut sent).unwrap();
		assert_eq!((later.away.len(), serve.wake()), (1, None));
		serve.came(later.back(0), 0, &mut sent);
		run(&mut serve, &mut later, &mut sent, u64::MAX);
		assert_eq!(later.away[0].what, block(2));
		// Another who wants what's being read has it.
		serve.disconnect(1);
		give(&mut serve, (&mut later, &mut sent), 2, &block(2), (0, 1));
		serve.poll(0, &mut later, &mut sent).unwrap();
		assert_eq!(later.away.len(), 1);
		serve.came(later.back(0), 0, &mut sent);
		run(&mut serve, &mut later, &mut sent, u64::MAX);
		assert_eq!(of(&sent, 2), parts([2; 16], &bytes_of(2, 1000), 0..1));
		assert_eq!((sent.packets.len(), later.kept.reads), (1, 2));
	}

	#[test]
	fn what_went_before_it_was_read_is_answered_no_block_to_all() {
		let mut later = Later::new(kept(2, 1000));
		let mut serve = Serve::new(SIZES, None);
		let mut sent = Sent::default();
		for peer in [0, 1] {
			give(&mut serve, (&mut later, &mut sent), peer, &block(1), (0, 1));
		}
		serve.poll(0, &mut later, &mut sent).unwrap();
		later.kept.gone.push(block(1));
		serve.came(later.back(0), 0, &mut sent);
		assert_eq!(of(&sent, 0), [packet::no_block([0; 16])]);
		assert_eq!(of(&sent, 1), [packet::no_block([1; 16])]);
		assert_eq!((serve.jobs(), serve.wake()), (0, None));
		// It isn't taken for one that was read: if it's there again, it's read.
		later.kept.gone.clear();
		give(&mut serve, (&mut later, &mut sent), 2, &block(1), (0, 1));
		serve.poll(0, &mut later, &mut sent).unwrap();
		serve.came(later.back(0), 0, &mut sent);
		run(&mut serve, &mut later, &mut sent, u64::MAX);
		assert_eq!(of(&sent, 2), parts([2; 16], &bytes_of(1, 1000), 0..1));
	}

	/// Asks, peers that go, what's read coming back, all in any order: every ask
	/// of a peer that stays is answered, whole and once.
	fn round(seed: u64) {
		let mut rng = crate::test_support::FuzzRng::new(seed);
		let len = 4 * packet::PART_SIZE;
		let mut later = Later::new(kept(6, len));
		let tx = What {
			asked: Asked::Tx,
			id: [9; 32],
			height: 0,
		};
		later.kept.items.push((tx, bytes_of(9, len)));
		let sizes = Sizes {
			at_once: 1 + rng.below(3),
			..SIZES
		};
		let mut serve = Serve::new(sizes, None);
		let mut sent = Sent::default();
		// Each peer's asks: the id, and what it's of.
		let mut asks: Vec<Vec<(u8, What)>> = vec![Vec::new(); 6];
		let mut id = 0;
		for _ in 0..60 {
			let (peer, now) = (rng.below(6), sent.now);
			match rng.below(8) {
				0..3 if asks[peer].len() < 4 && id < 250 => {
					let what = match rng.below(4) {
						0 => tx,
						_ => block(1 + rng.below(7) as u8),
					};
					id += 1;
					asks[peer].push((id, what));
					let asked = ask(&what, &[(0, 2), (3, 1)], 1_000_000, 1);
					let asker = (peer, host(peer as u8));
					(serve.ask(asker, [id; 16], &asked, now, &mut later, &mut sent)).unwrap();
				}
				3 if rng.one_in(3) => {
					serve.disconnect(peer);
					asks[peer].clear();
				}
				4 => {
					let n = 1 + rng.below(6) as u8;
					match later.kept.gone.pop() {
						Some(_) => {}
						None => later.kept.gone.push(block(n)),
					}
				}
				5 | 6 if !later.away.is_empty() => {
					let at = rng.below(later.away.len());
					serve.came(later.back(at), now, &mut sent);
				}
				_ => {
					sent.now += rng.below(3) as Micros * MILLI;
					serve.poll(sent.now, &mut later, &mut sent).unwrap();
					assert!(serve.wake().is_none_or(|at| at > sent.now), "at once again");
				}
			}
		}
		// (While what's read is away, turns end and begin as time goes by.)
		while serve.jobs() > 0 {
			let wake = serve.wake();
			if !later.away.is_empty() && (wake.is_none() || rng.one_in(3)) {
				let at = rng.below(later.away.len());
				serve.came(later.back(at), sent.now, &mut sent);
			} else {
				sent.now = sent.now.max(wake.expect("jobs, and nothing to come"));
				serve.poll(sent.now, &mut later, &mut sent).unwrap();
			}
		}
		assert_eq!(serve.refused(), 0);
		for (peer, asks) in asks.iter().enumerate() {
			let got = of(&sent, peer);
			for (id, what) in asks {
				let id = [*id; 16];
				let mut out = [0; MAX_PACKET_SIZE];
				let whole: Vec<Vec<u8>> = [0, 1, 3]
					.map(|seq| {
						let bytes = bytes_of(what.id[0], len);
						let len = match what.asked {
							Asked::Tx => packet::tx_fragment(id, &bytes, seq, &mut out),
							_ => packet::block_fragment(id, &bytes, seq, &mut out),
						};
						out[..len].to_vec()
					})
					.into();
				let of_it = |packet: &&Vec<u8>| packet[2..18] == id;
				let answer: Vec<Vec<u8>> = got.iter().filter(of_it).cloned().collect();
				assert!(
					answer == whole || answer == [packet::no_block(id)],
					"{what:?}"
				);
			}
		}
	}

	#[test]
	fn whatever_comes_back_when_all_are_answered() {
		for seed in 0..200 {
			round(seed);
		}
	}

	#[test]
	#[ignore = "fuzz: slow, has its own CI job"]
	#[cfg(not(coverage))]
	fn fuzz_serving() {
		crate::test_support::fuzz("serving", round);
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
		assert_eq!(kept.reads, 3);
		// Nor when what's read comes later.
		let mut later = Later::new(kept);
		for (peer, asked) in asks.iter().enumerate().take(2) {
			let host = host(peer as u8);
			allocations += allocations_during(|| {
				(serve.ask((peer, host), [1; 16], asked, 0, &mut later, &mut counting)).unwrap();
				serve.poll(1 << 40, &mut later, &mut counting).unwrap();
				while !later.away.is_empty() {
					serve.came(later.back(0), 1 << 40, &mut counting);
				}
			});
		}
		assert_eq!(allocations, 0);
		assert!(later.kept.reads > 3, "one at least isn't held");
	}

	struct Counting(usize);

	impl Out for Counting {
		fn send(&mut self, _: usize, _: &[u8]) {
			self.0 += 1;
		}
	}
}
