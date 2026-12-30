//! The address book: every peer address we know, with a little history,
//! kept across restarts in `<data dir>/state/peers.dat`. See
//! `docs/protocol.md`, "Address book (peers.dat)".
//!
//! Its addresses come from connections we make, which make them tried, and
//! from our peers' `PEERS` and `ANNOUNCE`s, untried until we connect; except
//! that a peer announcing the address it's connected to us from vouches for
//! it, which makes it tried too. Not from inbound connections as such: the
//! address a peer connects from may have been rewritten by a NAT, so it
//! isn't necessarily where the peer can be reached (each node advertises
//! its own address, only if it's reachable). The
//! peer table owns the book and changes it under its lock, only on rare
//! events (a connection we made completing or ending, addresses arriving).
//! The timer thread writes it out, through `BookFile`.
//!
//! The file is replaced whole each time: written to `peers.dat.tmp`, synced
//! to disk, then renamed over `peers.dat`. So `peers.dat` is always a whole
//! file, the old one or the new one, even after a crash or a power cut. A
//! checksum covers all of it, and anything wrong with it at startup stops
//! the node (see `AddressBook::decode`).
//!
//! The format, little-endian:
//!
//! ```text
//! header, 40 bytes
//!   0..8    magic "TABPEERS"
//!   8..12   format version (1)
//!   12..16  record size (40)
//!   16..20  record count
//!   20..24  reserved, zero
//!   24..40  checksum: the first 16 bytes of BLAKE3 of bytes 0..24, then
//!           every record
//! record, 40 bytes
//!   0..4    IPv4 address
//!   4..6    port
//!   6       flags: 1 tried, 2 anchor
//!   7       failed attempts since the last success
//!   8..16   last seen (Unix seconds)
//!   16..24  last success (Unix seconds)
//!   24..32  last attempt (Unix seconds, 0 for none)
//!   32..40  reserved, zero
//! ```

use crate::blake3;
use crate::error::{Code, Error, PeersFileProblem};
use crate::ip::{is_local, slash_16};
use crate::platform;
use crate::touch;
use std::collections::HashMap;
use std::ffi::OsString;
use std::fs;
use std::io::{self, Write};
use std::net::{Ipv4Addr, SocketAddrV4};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

/// The most addresses the book holds. Fixed, so it's the same on every run
/// and a file written by one run always fits the next.
pub const MAX_ADDRESSES: usize = 65_536;

/// A connected peer's last-seen time is brought up to date only once it's
/// this far behind, so steady connections don't make every interval
/// rewrite the file. (Bitcoin updates its addresses' times as rarely.)
pub const SEEN_STEP: Duration = Duration::from_secs(20 * 60);

/// An address not heard from in this long is forgotten (see `is_terrible`).
pub const FORGET_AFTER: Duration = Duration::from_secs(30 * 24 * 60 * 60);

/// An address we've never connected to is forgotten after this many failed
/// attempts.
pub const MAX_UNTRIED_FAILURES: u8 = 3;

/// One we have connected to is forgotten after this many failed attempts in
/// a row, once its last success is `FAILURE_WINDOW` old.
pub const MAX_FAILURES: u8 = 10;
pub const FAILURE_WINDOW: Duration = Duration::from_secs(7 * 24 * 60 * 60);

/// After an attempt, the dialer waits at least this long before trying the
/// same address again: so a peer that just dropped isn't redialed at once.
pub const MIN_REDIAL: Duration = Duration::from_secs(60);

/// After each failed attempt in a row the wait doubles, from this...
pub const REDIAL_AFTER_FAILURE: Duration = Duration::from_secs(10 * 60);

/// ...up to this.
pub const MAX_REDIAL: Duration = Duration::from_secs(24 * 60 * 60);

/// A clock before this, the start of 2026, hasn't been set. (Unix seconds.)
const CLOCK_SET: u64 = 1_767_225_600;

/// And no time in a peers file is believed from this on, the year 2106.
const CLOCK_BROKEN: u64 = 1 << 32;

/// An address forgotten because it never answered isn't learned again for
/// this long: otherwise it would be news each time, passed on and dialed all
/// over again.
pub const DEAD_FOR: Duration = Duration::from_secs(24 * 60 * 60);

/// How many of those are remembered, and how many IP addresses where nobody
/// answered (see `pick`). More than the dialer can find in the time that
/// counts, unless it finds nothing else; then they start over.
const MAX_DEAD: usize = 16_384;
const MAX_SILENT: usize = 4096;

/// A vouch (see `vouched`) makes an address tried only while its IP address
/// has fewer tried ones than this, and its /16 network fewer than
/// `MAX_VOUCHED_PER_16`. Otherwise one machine could vouch for port after
/// port, reconnecting, until most of the tried addresses were its own.
pub const MAX_VOUCHED_PER_IP: u32 = 2;
pub const MAX_VOUCHED_PER_16: u32 = 32;

/// When the book is full, a new address replaces the worst of this many,
/// looked at in turn from a cursor that moves on each time (see
/// `make_room`).
const EVICT_WINDOW: usize = 8;

const MAGIC: [u8; 8] = *b"TABPEERS";
const VERSION: u32 = 1;
pub const HEADER_SIZE: usize = 40;
pub const RECORD_SIZE: usize = 40;
/// Where in the header the checksum starts; it runs to the header's end.
const CHECKSUM_AT: usize = 24;

// Record flags.
const TRIED: u8 = 1;
const ANCHOR: u8 = 2;

/// What the book knows about an address. Times are Unix seconds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Entry {
	/// We've completed a handshake with it. Addresses from completed
	/// handshakes are; ones learned from `PEERS` aren't, until we connect.
	pub tried: bool,
	/// One of our outbound connections: now, or (if loaded from the file
	/// and not dialed since) when the file was last written. These are
	/// dialed first after a restart, once each.
	pub anchor: bool,
	/// Failed attempts to connect since the last success.
	pub attempts: u8,
	/// When we last heard from it, to within `SEEN_STEP` while connected; for
	/// one learned from `PEERS`, when we learned it.
	pub last_seen: u64,
	/// When we last completed a handshake with it; 0 for never.
	pub last_success: u64,
	/// When we last tried to connect to it; 0 for never.
	pub last_attempt: u64,
}

impl Entry {
	/// Not worth keeping (Bitcoin's rules, near enough): not heard from in
	/// `FORGET_AFTER`; or never connected to, after `MAX_UNTRIED_FAILURES`
	/// tries; or `MAX_FAILURES` failures in a row, with no success in
	/// `FAILURE_WINDOW`. Never one tried in the last minute, whose outcome
	/// isn't known yet.
	fn is_terrible(&self, now: u64) -> bool {
		let since = |t: u64| now.saturating_sub(t);
		if self.last_attempt != 0 && since(self.last_attempt) < MIN_REDIAL.as_secs() {
			return false;
		}
		since(self.last_seen) >= FORGET_AFTER.as_secs()
			|| (self.last_success == 0 && self.attempts >= MAX_UNTRIED_FAILURES)
			|| (self.attempts >= MAX_FAILURES
				&& since(self.last_success) >= FAILURE_WINDOW.as_secs())
	}

	/// Whether the dialer may try it again: `MIN_REDIAL` after any attempt,
	/// and after failures, `REDIAL_AFTER_FAILURE` doubling with each, up to
	/// `MAX_REDIAL`.
	fn redial_due(&self, now: u64) -> bool {
		if self.last_attempt == 0 {
			return true;
		}
		let wait = match self.attempts {
			0 => MIN_REDIAL,
			n => REDIAL_AFTER_FAILURE
				.saturating_mul(1 << u32::from(n - 1).min(16))
				.min(MAX_REDIAL),
		};
		now.saturating_sub(self.last_attempt) >= wait.as_secs()
	}
}

pub struct AddressBook {
	/// Every address, the tried ones first (`tried` of them), otherwise in
	/// no particular order, so one of either sort can be picked at random by
	/// its position. Kept apart so that however many untried addresses
	/// peers send us, they never hide the tried ones.
	slots: Vec<(SocketAddrV4, Entry)>,
	tried: usize,
	/// Where each address is in `slots`.
	index: HashMap<SocketAddrV4, u32>,
	capacity: usize,
	/// Where the next eviction looks, when the book is full.
	evict_at: usize,
	/// The book's clock: `base` was `base_unix` in Unix seconds. Times come
	/// in as `Instant`s, like everywhere in the peer table (so tests can use
	/// a made-up clock), and are stored as Unix seconds from this.
	base: Instant,
	base_unix: u64,
	/// Something changed since the last `encode`.
	changed: bool,
	/// Addresses that never answered, and when they were forgotten
	/// (`DEAD_FOR`).
	dead: HashMap<SocketAddrV4, u64>,
	/// IP addresses where an untried address didn't answer, and when.
	silent: HashMap<Ipv4Addr, u64>,
	/// How many tried addresses there are at each IP, and in each /16.
	tried_per_ip: HashMap<Ipv4Addr, u32>,
	tried_per_16: Vec<u32>,
	/// How many times an address became tried, ever: when it grows, there
	/// may be something new to share (see `Peers::refresh_shared`).
	became_tried: u64,
}

impl AddressBook {
	/// An empty book with room for `capacity` addresses, allocated now (the
	/// index twice over, as the peer table's map is), so adding and removing
	/// never allocates.
	pub fn new(capacity: usize, now: Instant) -> Self {
		let unix = SystemTime::now()
			.duration_since(UNIX_EPOCH)
			.map_or(0, |d| d.as_secs());
		Self {
			slots: Vec::with_capacity(capacity),
			tried: 0,
			index: HashMap::with_capacity(2 * capacity),
			capacity,
			evict_at: 0,
			base: now,
			base_unix: unix,
			changed: false,
			dead: HashMap::with_capacity(2 * MAX_DEAD),
			silent: HashMap::with_capacity(2 * MAX_SILENT),
			tried_per_ip: HashMap::with_capacity(2 * capacity),
			tried_per_16: vec![0; 1 << 16],
			became_tried: 0,
		}
	}

	pub fn len(&self) -> usize {
		self.slots.len()
	}

	pub fn is_empty(&self) -> bool {
		self.slots.is_empty()
	}

	/// How many of its addresses are tried: connected to, or vouched for.
	pub fn tried_count(&self) -> usize {
		self.tried
	}

	pub fn get(&self, addr: &SocketAddrV4) -> Option<&Entry> {
		let &i = self.index.get(addr)?;
		Some(&self.slots[i as usize].1)
	}

	fn get_mut(&mut self, addr: &SocketAddrV4) -> Option<&mut Entry> {
		let &i = self.index.get(addr)?;
		Some(&mut self.slots[i as usize].1)
	}

	/// At startup, before anything's in the book: uses all its memory once
	/// (see `touch`). Not part of `new`, since it takes tens of milliseconds
	/// for a full-size book, and tests make many.
	pub fn touch(&mut self) {
		debug_assert!(self.slots.is_empty());
		let nobody = SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0);
		let ip = Ipv4Addr::from_bits;
		let addr = |i| SocketAddrV4::new(ip(i), 0);
		touch::vec(&mut self.slots, (nobody, Entry::default()));
		touch::map(&mut self.index, self.capacity, |i| (addr(i), 0));
		touch::map(&mut self.tried_per_ip, self.capacity, |i| (ip(i), 0));
		touch::map(&mut self.dead, MAX_DEAD, |i| (addr(i), 0));
		touch::map(&mut self.silent, MAX_SILENT, |i| (ip(i), 0));
		// Made as zeros, so not written yet.
		self.tried_per_16.fill(1);
		std::hint::black_box(&mut self.tried_per_16);
		self.tried_per_16.fill(0);
	}

	/// Whether something changed since the last `encode`.
	pub fn changed(&self) -> bool {
		self.changed
	}

	/// For tests: everything the book keeps track of agrees with its slots.
	#[cfg(test)]
	pub fn check(&self) {
		assert!(self.slots.len() <= self.capacity);
		assert_eq!(self.index.len(), self.slots.len());
		let mut per_ip = HashMap::new();
		for (i, (addr, entry)) in self.slots.iter().enumerate() {
			assert_eq!(self.index[addr] as usize, i);
			assert_eq!(entry.tried, i < self.tried);
			if entry.tried {
				*per_ip.entry(*addr.ip()).or_insert(0) += 1;
			}
		}
		assert_eq!(self.tried_per_ip, per_ip);
	}

	/// The same for the counts per /16, which takes longer.
	#[cfg(test)]
	pub fn check_networks(&self) {
		let mut per_16 = vec![0; 1 << 16];
		for (addr, _) in &self.slots[..self.tried] {
			per_16[net_16(*addr.ip())] += 1;
		}
		assert!(self.tried_per_16 == per_16);
	}

	/// How many times an address became tried, ever (not counting the
	/// file's, at startup).
	pub fn became_tried(&self) -> u64 {
		self.became_tried
	}

	/// Every address, and its entry: the tried ones first.
	pub fn entries(&self) -> &[(SocketAddrV4, Entry)] {
		&self.slots
	}

	/// `t` in Unix seconds, by the book's clock: as its entries' times are.
	pub fn unix(&self, t: Instant) -> u64 {
		self.base_unix + t.saturating_duration_since(self.base).as_secs()
	}

	/// Adds `addr`, which isn't in the book, if there's room or room can be
	/// made. Returns whether it was added.
	fn add(&mut self, addr: SocketAddrV4, entry: Entry, now: u64) -> bool {
		if self.slots.len() >= self.capacity && !self.make_room(entry.tried, now) {
			return false;
		}
		self.push(addr, entry);
		self.changed = true;
		true
	}

	fn push(&mut self, addr: SocketAddrV4, entry: Entry) {
		let i = self.slots.len();
		self.index.insert(addr, i as u32);
		self.slots.push((addr, entry));
		if entry.tried {
			self.count_tried(i);
		}
	}

	/// Swaps two slots.
	fn swap(&mut self, i: usize, j: usize) {
		self.slots.swap(i, j);
		for k in [i, j] {
			self.index.insert(self.slots[k].0, k as u32);
		}
	}

	/// The address at `slots[i]`, so far among the untried, is tried: it
	/// joins the others, and the counts.
	fn count_tried(&mut self, i: usize) {
		let ip = *self.slots[i].0.ip();
		self.swap(i, self.tried);
		self.tried += 1;
		*self.tried_per_ip.entry(ip).or_insert(0) += 1;
		self.tried_per_16[net_16(ip)] += 1;
	}

	/// One fewer. A count reaching zero is removed, so there are no more of
	/// them than addresses.
	fn uncount_tried(&mut self, ip: Ipv4Addr) {
		if let Some(n) = self.tried_per_ip.get_mut(&ip) {
			*n -= 1;
			if *n == 0 {
				self.tried_per_ip.remove(&ip);
			}
			self.tried_per_16[net_16(ip)] -= 1;
		}
	}

	/// Removes the address at `slots[i]`. The last of its sort takes its
	/// place, so the tried ones stay together.
	fn remove_at(&mut self, mut i: usize) {
		if i < self.tried {
			self.tried -= 1;
			self.swap(i, self.tried);
			i = self.tried;
		}
		let (addr, entry) = self.slots.swap_remove(i);
		self.index.remove(&addr);
		if entry.tried {
			self.uncount_tried(*addr.ip());
		}
		if let Some(&(moved, _)) = self.slots.get(i) {
			self.index.insert(moved, i as u32);
		}
		self.changed = true;
	}

	/// Forgets `addr`, if it's in the book.
	pub fn forget(&mut self, addr: &SocketAddrV4) {
		if let Some(&i) = self.index.get(addr) {
			self.remove_at(i as usize);
		}
	}

	/// The book is full: removes an address to make room for a new one,
	/// looking at the next `EVICT_WINDOW` of either sort (from a cursor that
	/// moves on each time, so evictions spread over the whole book). A
	/// terrible one goes first, tried or not; failing that, the least
	/// recently seen untried one; and if there are no untried ones, and the
	/// new one is `tried`, the least recently seen tried one. An untried
	/// address never pushes out a tried one, and anchors are never pushed
	/// out. Returns whether room was made.
	fn make_room(&mut self, tried: bool, now: u64) -> bool {
		let from = self.evict_at;
		self.evict_at = from.wrapping_add(EVICT_WINDOW);
		let window = |sort: std::ops::Range<usize>| {
			let len = sort.len();
			(0..EVICT_WINDOW.min(len)).map(move |i| sort.start + from.wrapping_add(i) % len)
		};
		let all = self.slots.len();
		let candidates = || {
			window(0..self.tried)
				.chain(window(self.tried..all))
				.filter(|&i| !self.slots[i].1.anchor)
		};
		let mut terrible = candidates().filter(|&i| self.slots[i].1.is_terrible(now));
		let victim = terrible.next().or_else(|| {
			let no_untried = self.tried == all;
			candidates()
				.filter(|&i| i >= self.tried || (tried && no_untried))
				.min_by_key(|&i| self.slots[i].1.last_seen)
		});
		let Some(i) = victim else {
			return false;
		};
		self.remove_at(i);
		true
	}

	/// A connection we made to `addr` completed: it's tried, an anchor
	/// while connected, and seen and successful now, with no failures.
	pub fn connected(&mut self, addr: SocketAddrV4, now: Instant) {
		self.succeeded(addr, true, now);
	}

	/// The peer at `addr`, connected to us from there, announced it as its
	/// own: it vouches that it can be reached there (a node advertises its
	/// address only once its peers agree on it and no NAT rewrote the port),
	/// and the handshake proved it's there. So it's tried, like an address
	/// we connected to, and seen and successful now, with no failures; but
	/// not an anchor (we didn't connect out to it). Returns whether it's new
	/// to the book, like `learned`.
	///
	/// If its IP address or /16 network has its share of tried addresses
	/// (`MAX_VOUCHED_PER_IP`, `MAX_VOUCHED_PER_16`; local ones aside), it's
	/// only `learned`: a connection to it can still make it tried. Either
	/// way it's no longer dead.
	pub fn vouched(&mut self, addr: SocketAddrV4, now: Instant) -> bool {
		self.dead.remove(&addr);
		let ip = *addr.ip();
		let at_ip = self.tried_per_ip.get(&ip).copied().unwrap_or(0);
		let full = !is_local(ip)
			&& (at_ip >= MAX_VOUCHED_PER_IP || self.tried_per_16[net_16(ip)] >= MAX_VOUCHED_PER_16);
		if full && !self.get(&addr).is_some_and(|entry| entry.tried) {
			return self.learned(addr, now);
		}
		self.succeeded(addr, false, now)
	}

	/// `addr` is tried, and seen and successful now; an anchor if `anchor`
	/// (or already one). Counts it in `became_tried` if it's newly tried.
	/// Returns whether it's new to the book.
	fn succeeded(&mut self, addr: SocketAddrV4, anchor: bool, now: Instant) -> bool {
		let t = self.unix(now);
		self.dead.remove(&addr);
		let (newly_tried, new) = match self.get_mut(&addr) {
			Some(entry) => {
				let newly_tried = !entry.tried;
				*entry = Entry {
					tried: true,
					anchor: entry.anchor || anchor,
					attempts: 0,
					last_seen: t,
					last_success: t,
					last_attempt: entry.last_attempt,
				};
				self.changed = true;
				(newly_tried, false)
			}
			None => {
				let entry = Entry {
					tried: true,
					anchor,
					attempts: 0,
					last_seen: t,
					last_success: t,
					last_attempt: 0,
				};
				let added = self.add(addr, entry, t);
				(added, added)
			}
		};
		if newly_tried {
			self.became_tried += 1;
			if !new && let Some(&i) = self.index.get(&addr) {
				self.count_tried(i as usize);
			}
		}
		new
	}

	/// A peer told us about `addr` (in a `PEERS`): added as untried, seen
	/// now, unless it's already in the book. If the book is full, it only
	/// replaces a terrible or untried address. Not if it's lately been given
	/// up as dead (`DEAD_FOR`). Returns whether it was added.
	pub fn learned(&mut self, addr: SocketAddrV4, now: Instant) -> bool {
		if self.index.contains_key(&addr) {
			return false;
		}
		let t = self.unix(now);
		if let Some(&since) = self.dead.get(&addr)
			&& t < since + DEAD_FOR.as_secs()
		{
			return false;
		}
		let entry = Entry {
			last_seen: t,
			..Entry::default()
		};
		self.add(addr, entry, t)
	}

	/// Our outbound connection to `addr` ended: it's no longer an anchor.
	pub fn disconnected(&mut self, addr: &SocketAddrV4) {
		if let Some(entry) = self.get_mut(addr)
			&& entry.anchor
		{
			entry.anchor = false;
			self.changed = true;
		}
	}

	/// We heard from connected peer `addr` at `heard`: its last-seen time
	/// moves up, if it's at least `SEEN_STEP` behind.
	pub fn seen(&mut self, addr: &SocketAddrV4, heard: Instant) {
		let t = self.unix(heard);
		if let Some(entry) = self.get_mut(addr)
			&& t >= entry.last_seen + SEEN_STEP.as_secs()
		{
			entry.last_seen = t;
			self.changed = true;
		}
	}

	/// The dialer started introducing itself to `addr`.
	pub fn attempted(&mut self, addr: &SocketAddrV4, now: Instant) {
		let t = self.unix(now);
		if let Some(entry) = self.get_mut(addr) {
			entry.last_attempt = t;
			self.changed = true;
		}
	}

	/// The dialer gave up on `addr`: no answer. One more failure, and no
	/// longer an anchor (anchors are tried once); forgotten if that makes
	/// it terrible.
	pub fn failed(&mut self, addr: &SocketAddrV4, now: Instant) {
		let t = self.unix(now);
		let Some(&i) = self.index.get(addr) else {
			return;
		};
		let entry = &mut self.slots[i as usize].1;
		if !entry.tried {
			remember(&mut self.silent, MAX_SILENT, *addr.ip(), t);
		}
		entry.attempts = entry.attempts.saturating_add(1);
		entry.last_attempt = t;
		entry.anchor = false;
		// Judged as of a minute on: an attempt that just failed isn't
		// "just tried, outcome unknown".
		let terrible = entry.is_terrible(t + MIN_REDIAL.as_secs());
		self.changed = true;
		if terrible {
			if entry.last_success == 0 {
				remember(&mut self.dead, MAX_DEAD, *addr, t);
			}
			self.remove_at(i as usize);
		}
	}

	/// `addr` answered, but didn't take us as a peer: it's full, most likely.
	/// It waits longer for its next try, and is no longer an anchor, but
	/// isn't forgotten for it: when many nodes are full, a new node would
	/// otherwise soon have no addresses left.
	pub fn refused(&mut self, addr: &SocketAddrV4, now: Instant) {
		self.failed_offline(addr, now);
		self.disconnected(addr);
	}

	/// Like `failed`, but we're hearing from nobody, so it may well be our
	/// own network that's down. The address waits longer for its next try,
	/// but isn't forgotten for it, and stays an anchor: an outage mustn't
	/// cost us the addresses we'll need once it's over.
	pub fn failed_offline(&mut self, addr: &SocketAddrV4, now: Instant) {
		let t = self.unix(now);
		if let Some(entry) = self.get_mut(addr) {
			if entry.attempts < MAX_UNTRIED_FAILURES - 1 {
				entry.attempts += 1;
			}
			entry.last_attempt = t;
			let tried = entry.tried;
			self.changed = true;
			if !tried {
				remember(&mut self.silent, MAX_SILENT, *addr.ip(), t);
			}
		}
	}

	/// The anchors: our outbound connections when the file was written.
	pub fn anchors(&self) -> impl Iterator<Item = SocketAddrV4> + '_ {
		self.slots.iter().filter(|s| s.1.anchor).map(|s| s.0)
	}

	/// The dialer's pick: of the tried addresses at the random positions
	/// `picks`, the first that isn't `skip`ped and is due for another try;
	/// failing that, likewise of the untried ones. So it's a random one. (If
	/// there are no more than `picks`, it looks at all of them.)
	/// Not the most recently seen, or the one that failed least: an attacker
	/// can always make its own addresses the freshest. (Failures count
	/// through `redial_due`'s waits, and `is_terrible`.) Terrible ones it
	/// comes across are forgotten on the way.
	///
	/// After an untried address didn't answer, the others at its IP wait
	/// `REDIAL_AFTER_FAILURE` too: otherwise, listing every port of one
	/// machine would aim the dialers of the whole network at it. (Local ones
	/// aside.)
	pub fn pick(
		&mut self,
		picks: &[u32],
		now: Instant,
		skip: impl Fn(&SocketAddrV4) -> bool,
	) -> Option<SocketAddrV4> {
		let t = self.unix(now);
		for tried in [true, false] {
			for (k, &r) in picks.iter().enumerate() {
				let from = if tried {
					0..self.tried
				} else {
					self.tried..self.slots.len()
				};
				if from.is_empty() {
					break;
				}
				// No more than there are picks: look at every one, from a
				// random start, since random ones would miss some.
				let at = if from.len() <= picks.len() {
					picks[0] as usize % from.len() + k
				} else {
					r as usize
				};
				let i = from.start + at % from.len();
				let (addr, entry) = self.slots[i];
				if entry.is_terrible(t) {
					self.remove_at(i);
				} else if !skip(&addr)
					&& entry.redial_due(t)
					&& (tried || !self.is_silent(*addr.ip(), t))
				{
					return Some(addr);
				}
			}
		}
		None
	}

	/// Whether an untried address at `ip` lately didn't answer.
	fn is_silent(&self, ip: Ipv4Addr, now: u64) -> bool {
		!is_local(ip)
			&& self
				.silent
				.get(&ip)
				.is_some_and(|&t| now < t + REDIAL_AFTER_FAILURE.as_secs())
	}

	/// Fills `out` (emptied first) with up to `max` tried addresses that
	/// aren't terrible, for sharing in `PEERS`: all of them if there are no
	/// more than `max` tried ones, else those at the random positions
	/// `picks` among them, each once. Only tried ones, so an address nobody has
	/// connected to doesn't spread further than the peer that made it up.
	pub fn sample(&self, picks: &[u32], now: Instant, max: usize, out: &mut Vec<SocketAddrV4>) {
		out.clear();
		let t = self.unix(now);
		let tried = &self.slots[..self.tried];
		let shareable = |entry: &Entry| !entry.is_terrible(t);
		if tried.len() <= max {
			out.extend(tried.iter().filter(|s| shareable(&s.1)).map(|s| s.0));
			return;
		}
		for &r in picks {
			if out.len() >= max {
				break;
			}
			let (addr, entry) = &tried[r as usize % tried.len()];
			if shareable(entry) && !out.contains(addr) {
				out.push(*addr);
			}
		}
	}

	/// The most bytes `encode` writes: a full book's file.
	pub fn max_file_size(&self) -> usize {
		HEADER_SIZE + RECORD_SIZE * self.capacity
	}

	/// Puts the file's contents in `out` (emptied first): the header, then a
	/// record per address. The checksum is left as zeros for `seal`, which
	/// runs after the peer table is unlocked. With `max_file_size` room in
	/// `out`, this never allocates.
	pub fn encode(&mut self, out: &mut Vec<u8>) {
		out.clear();
		out.extend_from_slice(&MAGIC);
		out.extend_from_slice(&VERSION.to_le_bytes());
		out.extend_from_slice(&(RECORD_SIZE as u32).to_le_bytes());
		out.extend_from_slice(&(self.slots.len() as u32).to_le_bytes());
		// Reserved, then the checksum.
		out.extend_from_slice(&[0; HEADER_SIZE - 20]);
		for (addr, entry) in &self.slots {
			let mut flags = 0;
			if entry.tried {
				flags |= TRIED;
			}
			if entry.anchor {
				flags |= ANCHOR;
			}
			out.extend_from_slice(&addr.ip().octets());
			out.extend_from_slice(&addr.port().to_le_bytes());
			out.extend_from_slice(&[flags, entry.attempts]);
			out.extend_from_slice(&entry.last_seen.to_le_bytes());
			out.extend_from_slice(&entry.last_success.to_le_bytes());
			out.extend_from_slice(&entry.last_attempt.to_le_bytes());
			out.extend_from_slice(&[0; 8]);
		}
		self.changed = false;
	}

	/// Reads a peers file's contents into this book, which must be empty.
	/// Returns how many addresses it held. Any problem means the file isn't
	/// one we wrote, or was damaged: the node stops rather than guess.
	pub fn decode(&mut self, file: &[u8]) -> Result<usize, PeersFileProblem> {
		use PeersFileProblem::*;
		// The magic first, as far as the file goes: something else that's
		// short is still something else, not a short peers file.
		let start = &file[..file.len().min(MAGIC.len())];
		if *start != MAGIC[..start.len()] {
			return Err(NotAPeersFile);
		}
		let header = file.get(..HEADER_SIZE).ok_or(WrongLength)?;
		let version = u32_at(header, 8);
		if version != VERSION {
			return Err(UnsupportedVersion(version));
		}
		let record_size = u32_at(header, 12);
		if record_size as usize != RECORD_SIZE {
			return Err(WrongRecordSize(record_size));
		}
		let count = u32_at(header, 16);
		if header[20..CHECKSUM_AT] != [0; 4] {
			return Err(BadHeader);
		}
		if file.len() != HEADER_SIZE + RECORD_SIZE * count as usize {
			return Err(WrongLength);
		}
		if count as usize > self.capacity {
			return Err(TooManyAddresses(count));
		}
		if header[CHECKSUM_AT..] != checksum(file) {
			return Err(BadChecksum);
		}
		// The length check above means there's nothing left over.
		let (records, _) = file[HEADER_SIZE..].as_chunks::<RECORD_SIZE>();
		// The clock isn't set (a board with none of its own, before it gets
		// the time from the network): the newest time in the file is nearer.
		// Going by the clock, every address would be saved as last seen in
		// 1970, and be forgotten once it's right.
		if self.base_unix < CLOCK_SET {
			let seen = records.iter().map(|record| u64_at(record, 8));
			let newest = seen.filter(|&t| t < CLOCK_BROKEN).max();
			self.base_unix = self.base_unix.max(newest.unwrap_or(0));
		}
		// A time still to come means the clock was wrong, then or now. Left
		// alone, it would keep the address from being dialed, or forgotten,
		// until then.
		let now = self.base_unix;
		for (i, record) in records.iter().enumerate() {
			let ip = Ipv4Addr::new(record[0], record[1], record[2], record[3]);
			let addr = SocketAddrV4::new(ip, u16::from_le_bytes([record[4], record[5]]));
			let flags = record[6];
			let entry = Entry {
				tried: flags & TRIED != 0,
				anchor: flags & ANCHOR != 0,
				attempts: record[7],
				last_seen: u64_at(record, 8).min(now),
				last_success: u64_at(record, 16).min(now),
				last_attempt: u64_at(record, 24).min(now),
			};
			let valid = flags & !(TRIED | ANCHOR) == 0
				&& record[32..] == [0; 8]
				&& !ip.is_unspecified()
				&& addr.port() != 0;
			// An address already listed is invalid too.
			if !valid || self.index.contains_key(&addr) {
				return Err(BadRecord(i as u32));
			}
			self.push(addr, entry);
		}
		Ok(count as usize)
	}
}

/// Puts `key` in `map`, with `now`. If that would be more than `max`, the map
/// starts over: so it never allocates, and costs next to nothing.
fn remember<K: std::hash::Hash + Eq>(map: &mut HashMap<K, u64>, max: usize, key: K, now: u64) {
	if map.len() >= max {
		map.clear();
	}
	map.insert(key, now);
}

/// `ip`'s /16 network, as a number.
fn net_16(ip: Ipv4Addr) -> usize {
	usize::from(u16::from_be_bytes(slash_16(ip)))
}

/// Fills in the checksum of a file `AddressBook::encode` made.
pub fn seal(file: &mut [u8]) {
	let sum = checksum(file);
	file[CHECKSUM_AT..HEADER_SIZE].copy_from_slice(&sum);
}

/// The first 16 bytes of BLAKE3 of the file, leaving out the checksum.
fn checksum(file: &[u8]) -> [u8; HEADER_SIZE - CHECKSUM_AT] {
	let mut hasher = blake3::Hasher::new();
	hasher
		.update(&file[..CHECKSUM_AT])
		.update(&file[HEADER_SIZE..]);
	let mut sum = [0; HEADER_SIZE - CHECKSUM_AT];
	hasher.finalize_xof(&mut sum);
	sum
}

fn u32_at(bytes: &[u8], at: usize) -> u32 {
	u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

fn u64_at(bytes: &[u8], at: usize) -> u64 {
	let mut b = [0; 8];
	b.copy_from_slice(&bytes[at..at + 8]);
	u64::from_le_bytes(b)
}

/// Where a write goes first: `peers.dat.tmp`, next to `peers.dat`.
pub fn tmp_path(path: &Path) -> PathBuf {
	let mut tmp = OsString::from(path.as_os_str());
	tmp.push(".tmp");
	tmp.into()
}

/// The peers file's contents, or `None` if there isn't one (the first run,
/// or it was moved away). A leftover `peers.dat.tmp`, from a write cut
/// short, is removed first; `peers.dat` itself is whole either way.
pub fn read(path: &Path) -> Result<Option<Vec<u8>>, Error> {
	let _ = fs::remove_file(tmp_path(path));
	// Checked first because OSes report reading a directory differently.
	if path.is_dir() {
		return Err(peers_file_error(path, PeersFileProblem::IsDirectory));
	}
	match fs::read(path) {
		Ok(bytes) => Ok(Some(bytes)),
		Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
		Err(e) => Err(io_error(path, &e)),
	}
}

/// Loads the peers file at `path` into `book`, which must be empty, if
/// there is one, and returns how many addresses it held. A file that's
/// invalid stops the node: `PeersFile`, saying what's wrong with it.
pub fn load(book: &mut AddressBook, path: &Path) -> Result<usize, Error> {
	let Some(file) = read(path)? else {
		return Ok(0);
	};
	book.decode(&file)
		.map_err(|problem| peers_file_error(path, problem))
}

/// The timer thread's end of the peers file: where it goes, how often it's
/// written, and a buffer for its contents.
pub struct BookFile {
	path: PathBuf,
	tmp: PathBuf,
	/// The file's contents: encoded under the peer table's lock, then sealed
	/// and written after. Room for a full book, allocated here.
	buf: Vec<u8>,
	/// `--peers-write-interval`.
	interval: Duration,
	/// When it was last time to write (whether or not anything was).
	last_due: Instant,
	/// The last write failed, so the next one is due even if nothing
	/// changed.
	retry: bool,
}

impl BookFile {
	/// Writes go to `path` every `interval` from `now`, when something
	/// changed. `max_file_size` is the book's (`AddressBook::max_file_size`).
	pub fn new(path: PathBuf, max_file_size: usize, interval: Duration, now: Instant) -> Self {
		Self {
			tmp: tmp_path(&path),
			path,
			buf: Vec::with_capacity(max_file_size),
			interval,
			last_due: now,
			retry: false,
		}
	}

	/// At startup: uses all the buffer's memory once (see `touch`).
	pub fn touch(&mut self) {
		touch::vec(&mut self.buf, 1);
	}

	pub fn path(&self) -> &Path {
		&self.path
	}

	/// Whether it's time to look at the book again: `interval` since last
	/// time.
	pub fn due(&mut self, now: Instant) -> bool {
		if now.saturating_duration_since(self.last_due) < self.interval {
			return false;
		}
		self.last_due = now;
		true
	}

	/// Whether to write even if the book hasn't changed: the last write
	/// failed.
	pub fn retry(&self) -> bool {
		self.retry
	}

	/// The buffer for `AddressBook::encode`.
	pub fn buffer(&mut self) -> &mut Vec<u8> {
		&mut self.buf
	}

	/// Seals what `encode` put in the buffer and writes it: to the temporary
	/// file, synced to disk, then renamed over the real one. Holds no lock.
	/// Allocates only if it fails. After a failure, the real file is as it
	/// was, what's left of the temporary one is removed, and the next
	/// interval writes again. The error names the file that failed.
	pub fn write(&mut self) -> Result<(), Error> {
		seal(&mut self.buf);
		let result = write_synced(&self.tmp, &self.buf)
			.map_err(|e| io_error(&self.tmp, &e))
			.and_then(|()| {
				platform::rename(&self.tmp, &self.path).map_err(|e| io_error(&self.path, &e))
			});
		if result.is_err() {
			let _ = fs::remove_file(&self.tmp);
		}
		self.retry = result.is_err();
		result
	}
}

/// Writes `contents` to a new file at `path`, and syncs it to disk.
fn write_synced(path: &Path, contents: &[u8]) -> io::Result<()> {
	let mut file = platform::create(path)?;
	file.write_all(contents)?;
	// Before the rename: otherwise a power cut could leave `peers.dat`
	// naming a file whose contents never reached the disk.
	platform::sync(&file)
}

fn peers_file_error(path: &Path, problem: PeersFileProblem) -> Error {
	Error::new(Code::PeersFile {
		path: path.into(),
		problem,
	})
}

/// An error reading or writing the peers file at `path`.
fn io_error(path: &Path, e: &io::Error) -> Error {
	let problem = match e.kind() {
		io::ErrorKind::PermissionDenied => PeersFileProblem::PermissionDenied,
		io::ErrorKind::IsADirectory => PeersFileProblem::IsDirectory,
		io::ErrorKind::StorageFull => PeersFileProblem::DiskFull,
		kind => {
			return Error::new(Code::UnknownIOError {
				kind,
				errno: e.raw_os_error(),
			});
		}
	};
	peers_file_error(path, problem)
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::{FuzzRng, allocations_during, fuzz, temp_dir};

	fn addr(last: u8, port: u16) -> SocketAddrV4 {
		SocketAddrV4::new(Ipv4Addr::new(203, 0, 113, last), port)
	}

	fn encoded(book: &mut AddressBook) -> Vec<u8> {
		let mut file = Vec::new();
		book.encode(&mut file);
		seal(&mut file);
		file
	}

	fn decoded(file: &[u8], capacity: usize) -> Result<AddressBook, PeersFileProblem> {
		let mut book = AddressBook::new(capacity, Instant::now());
		// Read a while after it was written, as tests write a few seconds
		// into the future.
		book.base_unix += 60;
		book.decode(file)?;
		Ok(book)
	}

	/// `addr` connected to, then the connection ended: tried, not an anchor.
	fn tried(book: &mut AddressBook, addr: SocketAddrV4, now: Instant) {
		book.connected(addr, now);
		book.disconnected(&addr);
	}

	/// A book of three: a peer we were connected to, one we are (an anchor),
	/// and one that dropped.
	fn three(now: Instant) -> AddressBook {
		let mut book = AddressBook::new(8, now);
		tried(&mut book, addr(1, 3737), now);
		book.connected(addr(2, 4000), now + Duration::from_secs(5));
		book.connected(addr(3, 3737), now);
		book.disconnected(&addr(3, 3737));
		book
	}

	#[test]
	fn connections_add_addresses_as_anchors_while_connected() {
		let now = Instant::now();
		let book = three(now);
		assert_eq!(book.len(), 3);
		let t = book.unix(now);
		let earlier = book.get(&addr(1, 3737)).unwrap();
		assert_eq!(
			*earlier,
			Entry {
				tried: true,
				anchor: false,
				attempts: 0,
				last_seen: t,
				last_success: t,
				last_attempt: 0,
			}
		);
		let fixed_peer = book.get(&addr(2, 4000)).unwrap();
		assert!(fixed_peer.anchor);
		assert_eq!(
			(fixed_peer.last_seen, fixed_peer.last_success),
			(t + 5, t + 5)
		);
		// A fixed peer that dropped is no longer an anchor, but it's remembered.
		assert!(!book.get(&addr(3, 3737)).unwrap().anchor);
		// Connected to again: an anchor again.
		let mut book = book;
		book.connected(addr(3, 3737), now);
		assert!(book.get(&addr(3, 3737)).unwrap().anchor);
		// The book's clock is the wall clock.
		let wall = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
		assert!(t.abs_diff(wall.as_secs()) <= 1, "{t} vs {wall:?}");
	}

	#[test]
	fn a_vouched_address_is_tried_but_not_an_anchor() {
		let now = Instant::now();
		let later = now + Duration::from_secs(90);
		let mut book = AddressBook::new(8, now);
		// New: added tried, not an anchor.
		assert!(book.vouched(addr(1, 3737), now));
		let t = book.unix(now);
		assert_eq!(
			*book.get(&addr(1, 3737)).unwrap(),
			Entry {
				tried: true,
				anchor: false,
				attempts: 0,
				last_seen: t,
				last_success: t,
				last_attempt: 0,
			}
		);
		assert_eq!(book.became_tried(), 1);
		// Known, untried, with a failed dial: now tried and successful.
		book.learned(addr(2, 3737), now);
		book.attempted(&addr(2, 3737), now);
		book.failed(&addr(2, 3737), now);
		assert_eq!(book.became_tried(), 1);
		assert!(!book.vouched(addr(2, 3737), later));
		let entry = book.get(&addr(2, 3737)).unwrap();
		assert!(entry.tried && !entry.anchor);
		assert_eq!((entry.attempts, entry.last_success), (0, t + 90));
		assert_eq!(entry.last_attempt, t);
		assert_eq!(book.became_tried(), 2);
		// An anchor stays one; vouching again isn't newly tried.
		book.connected(addr(3, 3737), now);
		assert_eq!(book.became_tried(), 3);
		assert!(!book.vouched(addr(3, 3737), later));
		assert!(book.get(&addr(3, 3737)).unwrap().anchor);
		assert!(!book.vouched(addr(1, 3737), later));
		assert_eq!(book.became_tried(), 3);
		// Connecting to a vouched address makes it an anchor, not newly tried.
		book.connected(addr(1, 3737), later);
		assert!(book.get(&addr(1, 3737)).unwrap().anchor);
		assert_eq!(book.became_tried(), 3);
	}

	#[test]
	fn vouches_past_a_networks_share_are_only_learned() {
		let now = Instant::now();
		let mut book = AddressBook::new(64, now);
		let is_tried = |book: &AddressBook, a| book.get(&a).unwrap().tried;
		// Two ports of one IP; the third is new, but untried.
		for port in 1..=3 {
			assert!(book.vouched(addr(1, port), now));
			assert_eq!(is_tried(&book, addr(1, port)), port <= 2);
		}
		assert_eq!(book.became_tried(), 2);
		// Vouching again for one that's tried still counts as hearing of it.
		let later = now + Duration::from_secs(90);
		assert!(!book.vouched(addr(1, 1), later));
		assert_eq!(
			book.get(&addr(1, 1)).unwrap().last_success,
			book.unix(later)
		);
		// Connecting to the third makes it tried whatever the share.
		book.connected(addr(1, 3), now);
		assert!(is_tried(&book, addr(1, 3)));
		// One forgotten isn't enough room (it's still 2); two are.
		for (port, tried) in [(1, false), (2, true)] {
			book.forget(&addr(1, port));
			book.forget(&addr(1, 4));
			book.vouched(addr(1, 4), now);
			assert_eq!(is_tried(&book, addr(1, 4)), tried);
		}
		// The rest of the /16's 32, one IP each; then no more.
		for n in 2..=40 {
			book.vouched(addr(n, 1), now);
			assert_eq!(is_tried(&book, addr(n, 1)), n <= 31, "{n}");
		}
	}

	/// As on a board with no clock of its own, until it gets the time from
	/// the network.
	#[test]
	fn a_start_with_the_clock_unset_does_not_cost_the_book() {
		let now = Instant::now();
		let mut book = AddressBook::new(200, now);
		for n in 1..=100 {
			book.vouched(addr(n, 1), now);
		}
		let file = encoded(&mut book);
		let mut unset = AddressBook::new(200, now);
		unset.base_unix = 60;
		unset.decode(&file).unwrap();
		unset.learned(addr(101, 1), now);
		let mut book = decoded(&encoded(&mut unset), 200).unwrap();
		for i in 0..200 {
			book.pick(&[i], now, |_| true);
		}
		assert_eq!(book.len(), 101);
		// A file saying nothing better doesn't set it back, or break it.
		for time in [0, u64::MAX] {
			let mut file = file.clone();
			for record in file[HEADER_SIZE..].chunks_mut(RECORD_SIZE) {
				record[8..16].copy_from_slice(&time.to_le_bytes());
			}
			seal(&mut file);
			let mut unset = AddressBook::new(200, now);
			unset.base_unix = 60;
			unset.decode(&file).unwrap();
			assert!(unset.unix(now + Duration::from_secs(1 << 30)) >= 60);
		}
	}

	#[test]
	fn a_refusal_ends_being_an_anchor_but_never_forgets() {
		let now = Instant::now();
		let mut book = AddressBook::new(8, now);
		book.connected(addr(1, 1), now);
		book.learned(addr(2, 1), now);
		assert_eq!(book.anchors().count(), 1);
		for n in 0..20 {
			let t = now + Duration::from_secs(n * 24 * 60 * 60);
			book.refused(&addr(1, 1), t);
			book.refused(&addr(2, 1), t);
		}
		assert_eq!((book.anchors().count(), book.len()), (0, 2));
	}

	#[test]
	fn vouching_ends_being_dead_even_with_no_room_among_the_tried() {
		let now = Instant::now();
		let mut book = AddressBook::new(20, now);
		let ip = Ipv4Addr::new(203, 0, 113, 5);
		let at = |port| SocketAddrV4::new(ip, port);
		for port in 1..=MAX_VOUCHED_PER_IP as u16 {
			book.vouched(at(port), now);
		}
		let t = book.unix(now);
		remember(&mut book.dead, MAX_DEAD, at(9), t);
		assert!(!book.learned(at(9), now));
		assert!(book.vouched(at(9), now));
		assert!(!book.get(&at(9)).unwrap().tried);
	}

	#[test]
	fn tried_counts_match_the_book_whatever_happens() {
		let start = Instant::now();
		let mut book = AddressBook::new(48, start);
		let mut x = 1u64;
		let mut next = |n: u64| {
			x ^= x << 13;
			x ^= x >> 7;
			x ^= x << 17;
			x % n
		};
		for step in 0..5000 {
			let now = start + Duration::from_secs(step * 600);
			let ip = Ipv4Addr::new(8, next(6) as u8, 1, next(6) as u8);
			let a = SocketAddrV4::new(ip, 1 + next(4) as u16);
			match next(8) {
				0 | 1 => drop(book.vouched(a, now)),
				2 => drop(book.learned(a, now)),
				3 => book.connected(a, now),
				4 => book.disconnected(&a),
				5 => book.forget(&a),
				6 => book.failed(&a, now),
				_ => drop(book.pick(&[next(99) as u32], now, |_| false)),
			}
			if step % 50 == 0 {
				book.check();
				book.check_networks();
			}
		}
		// And loaded from the file.
		assert!(book.len() > 10);
		let loaded = decoded(&encoded(&mut book), 48).unwrap();
		loaded.check();
		loaded.check_networks();
	}

	#[test]
	fn the_dead_are_ignored_for_a_day_unless_they_turn_up() {
		let start = Instant::now();
		let mut book = AddressBook::new(8, start);
		let day = DEAD_FOR;
		let die = |book: &mut AddressBook, n, now| {
			assert!(book.learned(addr(n, 1), now));
			for _ in 0..MAX_UNTRIED_FAILURES {
				book.failed(&addr(n, 1), now);
			}
			assert!(book.get(&addr(n, 1)).is_none());
		};
		die(&mut book, 1, start);
		assert!(!book.learned(addr(1, 1), start + day - secs(1)));
		assert!(book.learned(addr(1, 1), start + day));
		// A node back at such an address, telling us so, is believed.
		die(&mut book, 2, start);
		assert!(book.vouched(addr(2, 1), start));
		book.forget(&addr(2, 1));
		assert!(book.learned(addr(2, 1), start));
		// One we did connect to once, and forgot long after, isn't "dead".
		tried(&mut book, addr(3, 1), start);
		for _ in 0..MAX_FAILURES {
			book.failed(&addr(3, 1), start + FAILURE_WINDOW);
		}
		assert!(book.get(&addr(3, 1)).is_none());
		assert!(book.learned(addr(3, 1), start + FAILURE_WINDOW));
	}

	#[test]
	fn failures_while_offline_forget_nothing() {
		let now = Instant::now();
		let mut book = AddressBook::new(8, now);
		book.learned(addr(1, 1), now);
		book.connected(addr(2, 1), now);
		for _ in 0..50 {
			book.failed_offline(&addr(1, 1), now);
			book.failed_offline(&addr(2, 1), now);
		}
		// Both wait longer for the next try, and that's all.
		assert_eq!(book.get(&addr(1, 1)).unwrap().attempts, 2);
		assert!(book.get(&addr(2, 1)).unwrap().anchor);
		assert_eq!(book.pick(&[0, 1], now + secs(600), |_| false), None);
		assert!(book.pick(&[0, 1], now + secs(1200), |_| false).is_some());
	}

	#[test]
	fn dead_ports_do_not_hold_back_a_good_node_at_the_same_ip() {
		let now = Instant::now();
		let mut book = AddressBook::new(8, now);
		book.learned(addr(1, 1), now);
		book.failed(&addr(1, 1), now);
		// Another untried one there waits; one we know is good doesn't.
		book.learned(addr(1, 2), now);
		assert_eq!(book.pick(&[0, 1], now, |_| false), None);
		tried(&mut book, addr(1, 3), now);
		assert_eq!(book.pick(&[0, 1], now, |_| false), Some(addr(1, 3)));
	}

	#[test]
	fn nothing_is_missed_in_a_small_book() {
		let now = Instant::now();
		// One of 16 will do, wherever it is and whatever the picks.
		for good in 0..16 {
			let mut book = AddressBook::new(64, now);
			for n in 0..16 {
				book.learned(addr(n + 1, 1), now);
			}
			for r in [0, 7, u32::MAX] {
				let picked = book.pick(&[r; 16], now, |a| *a != addr(good + 1, 1));
				assert_eq!(picked, Some(addr(good + 1, 1)));
			}
		}
	}

	#[test]
	fn touching_changes_nothing_and_does_not_allocate() {
		let now = Instant::now();
		let mut book = AddressBook::new(64, now);
		assert_eq!(allocations_during(|| book.touch()), 0);
		assert!(book.is_empty() && !book.changed());
		assert!(book.dead.is_empty() && book.silent.is_empty());
		assert!(book.index.is_empty() && book.tried_per_ip.is_empty());
		assert!(book.tried_per_16.iter().all(|&n| n == 0));
		let mut file = BookFile::new("x".into(), 100, SEEN_STEP, now);
		assert_eq!(allocations_during(|| file.touch()), 0);
		assert!(file.buf.is_empty());
		// And it works as ever.
		book.vouched(addr(1, 1), now);
		assert_eq!(book.pick(&[0], now, |_| false), Some(addr(1, 1)));
	}

	#[test]
	fn remembering_starts_over_when_full() {
		let mut map = HashMap::with_capacity(8);
		let room = map.capacity();
		for n in 0..100u32 {
			remember(&mut map, 4, n, 7);
			assert!(map.contains_key(&n) && map.len() <= 4);
		}
		assert_eq!(map.capacity(), room);
	}

	#[test]
	fn changes_are_noticed_and_encoding_clears_them() {
		let now = Instant::now();
		let mut book = AddressBook::new(8, now);
		assert!(!book.changed());
		book.connected(addr(1, 3737), now);
		assert!(book.changed());
		encoded(&mut book);
		assert!(!book.changed());
		// No longer an anchor.
		book.disconnected(&addr(1, 3737));
		assert!(book.changed());
		encoded(&mut book);
		// Not an anchor, or not in the book: nothing to change.
		book.disconnected(&addr(1, 3737));
		book.disconnected(&addr(9, 3737));
		assert!(!book.changed());
		// Heard from just now, and less than SEEN_STEP later: no change.
		book.seen(&addr(1, 3737), now);
		book.seen(&addr(1, 3737), now + SEEN_STEP - Duration::from_secs(1));
		assert!(!book.changed());
		// SEEN_STEP later, it moves up.
		book.seen(&addr(1, 3737), now + SEEN_STEP);
		assert!(book.changed());
		let t = book.unix(now + SEEN_STEP);
		assert_eq!(book.get(&addr(1, 3737)).unwrap().last_seen, t);
		// An address that isn't in the book stays out.
		book.seen(&addr(9, 3737), now + SEEN_STEP);
		assert_eq!(book.len(), 1);
	}

	#[test]
	fn a_full_book_makes_room_but_never_for_less() {
		let now = Instant::now();
		let has = |book: &AddressBook, n: u8| book.get(&addr(n, 1)).is_some();
		// Tried for tried: the least recently seen goes.
		let mut book = AddressBook::new(2, now);
		tried(&mut book, addr(1, 1), now);
		tried(&mut book, addr(2, 1), now + secs(10));
		tried(&mut book, addr(3, 1), now + secs(20));
		assert_eq!(book.len(), 2);
		assert!(!has(&book, 1) && has(&book, 2) && has(&book, 3));
		// An untried address never pushes out a tried one.
		assert!(!book.learned(addr(4, 1), now));
		assert!(!has(&book, 4));
		// Untried ones go before tried ones, even for an untried one.
		let mut book = AddressBook::new(2, now);
		tried(&mut book, addr(1, 1), now);
		assert!(book.learned(addr(2, 1), now + secs(10)));
		assert!(book.learned(addr(3, 1), now + secs(20)));
		assert!(has(&book, 1) && !has(&book, 2) && has(&book, 3));
		// Terrible ones go first of all, even tried ones.
		let later = now + FORGET_AFTER;
		let mut book = AddressBook::new(2, now);
		tried(&mut book, addr(1, 1), now);
		assert!(book.learned(addr(2, 1), later));
		tried(&mut book, addr(3, 1), later);
		assert!(!has(&book, 1) && has(&book, 2) && has(&book, 3));
		// Anchors are never pushed out.
		let mut book = AddressBook::new(1, now);
		book.connected(addr(1, 1), now);
		tried(&mut book, addr(2, 1), now + secs(10));
		assert!(has(&book, 1) && !has(&book, 2));
	}

	fn secs(s: u64) -> Duration {
		Duration::from_secs(s)
	}

	#[test]
	fn removing_keeps_every_address_findable() {
		let now = Instant::now();
		let mut book = AddressBook::new(8, now);
		for n in 1..=5 {
			tried(&mut book, addr(n, 1), now);
		}
		// From the middle, the end and the start.
		for n in [3, 5, 1] {
			book.forget(&addr(n, 1));
			assert!(book.get(&addr(n, 1)).is_none());
		}
		assert_eq!(book.len(), 2);
		for n in [2, 4] {
			assert!(book.get(&addr(n, 1)).is_some(), "{n}");
		}
		assert_eq!(book.index.len(), book.slots.len());
		for (i, (a, _)) in book.slots.iter().enumerate() {
			assert_eq!(book.index[a] as usize, i);
		}
	}

	#[test]
	fn the_dialer_picks_the_best_address_due_for_a_try() {
		let now = Instant::now();
		let mut book = AddressBook::new(8, now);
		tried(&mut book, addr(1, 1), now);
		book.learned(addr(2, 1), now);
		tried(&mut book, addr(3, 1), now);
		book.failed(&addr(3, 1), now);
		let every = [0, 1, 2];
		let none = |_: &SocketAddrV4| false;
		// Tried, with no failures, comes first.
		assert_eq!(book.pick(&every, now, none), Some(addr(1, 1)));
		// Just tried: not again for a minute. The one that failed isn't due
		// for 10 minutes; the untried one is.
		book.attempted(&addr(1, 1), now);
		assert_eq!(book.pick(&every, now, none), Some(addr(2, 1)));
		// Skipped (connected already, say).
		assert_eq!(book.pick(&every, now, |a| *a == addr(2, 1)), None);
		// A minute on, the first is due again; 10 minutes on, so is the one
		// that failed, which beats the untried one.
		assert_eq!(
			book.pick(&every, now + MIN_REDIAL, |a| *a == addr(1, 1)),
			Some(addr(2, 1))
		);
		assert_eq!(
			book.pick(&every, now + REDIAL_AFTER_FAILURE, |a| *a == addr(1, 1)),
			Some(addr(3, 1))
		);
		// Only the positions picked are looked at.
		assert_eq!(book.slots[0].0, addr(1, 1));
		assert_eq!(book.pick(&[0, 3], now + MIN_REDIAL, none), Some(addr(1, 1)));
		assert_eq!(book.pick(&[], now, none), None);
		// Terrible ones are forgotten when picked.
		let later = now + FORGET_AFTER;
		assert_eq!(book.pick(&every, later, none), None);
		assert!(book.is_empty());
	}

	#[test]
	fn failures_back_off_and_bad_addresses_are_forgotten() {
		let now = Instant::now();
		let mut book = AddressBook::new(8, now);
		// Never connected: forgotten after 3 failures.
		book.learned(addr(1, 1), now);
		book.failed(&addr(1, 1), now);
		book.failed(&addr(1, 1), now);
		assert_eq!(book.get(&addr(1, 1)).unwrap().attempts, 2);
		book.failed(&addr(1, 1), now);
		assert!(book.get(&addr(1, 1)).is_none());
		// The wait after failures: 10 minutes, then 20, 40, ... up to a day.
		let entry = |attempts| Entry {
			attempts,
			last_attempt: 1_000_000,
			..Entry::default()
		};
		let due_after = |attempts| {
			let e = entry(attempts);
			(0..).find(|&s| e.redial_due(1_000_000 + s)).unwrap()
		};
		assert_eq!(due_after(0), 60);
		assert_eq!(due_after(1), 600);
		assert_eq!(due_after(2), 1_200);
		assert_eq!(due_after(3), 2_400);
		assert_eq!(due_after(9), 86_400);
		assert_eq!(due_after(255), 86_400);
		assert!(Entry::default().redial_due(0));
		// Tried in the last minute, with the outcome not known yet: never
		// terrible, however long since it was last seen (here, 115 days).
		let t = 10_000_000;
		let dialing = |ago: u64| Entry {
			last_attempt: t - ago,
			..Entry::default()
		};
		assert!(!dialing(59).is_terrible(t));
		assert!(dialing(60).is_terrible(t));
		// Connected before: kept through 9 failures, and 10 if its last
		// success was within the week.
		book.connected(addr(2, 1), now);
		for _ in 0..10 {
			book.failed(&addr(2, 1), now);
		}
		let kept = book.get(&addr(2, 1)).unwrap();
		assert_eq!(kept.attempts, 10);
		// A failure ends being an anchor.
		assert!(!kept.anchor);
		book.failed(&addr(2, 1), now + FAILURE_WINDOW);
		assert!(book.get(&addr(2, 1)).is_none());
	}

	#[test]
	fn only_tried_addresses_are_shared() {
		let now = Instant::now();
		let mut book = AddressBook::new(16, now);
		for n in 1..=3 {
			tried(&mut book, addr(n, 1), now);
		}
		book.learned(addr(9, 1), now);
		let mut out = Vec::new();
		// No more than asked for in the book: all the tried ones.
		book.sample(&[], now, 8, &mut out);
		out.sort();
		assert_eq!(out, [addr(1, 1), addr(2, 1), addr(3, 1)]);
		// More: those at the picked positions, each once, up to the most.
		book.sample(&[0, 0, 3, 1, 2], now, 2, &mut out);
		assert_eq!(out, [addr(1, 1), addr(2, 1)]);
		book.sample(&[2, 2], now, 2, &mut out);
		assert_eq!(out, [addr(3, 1)]);
		// Terrible ones aren't shared either.
		book.sample(&[], now + FORGET_AFTER, 8, &mut out);
		assert!(out.is_empty());
	}

	#[test]
	fn a_file_reads_back_as_it_was_written() {
		let now = Instant::now();
		let mut book = three(now);
		let file = encoded(&mut book);
		assert_eq!(file.len(), HEADER_SIZE + 3 * RECORD_SIZE);
		assert_eq!(&file[..8], b"TABPEERS");
		let mut loaded = AddressBook::new(8, now);
		loaded.base_unix += 60; // As in `decoded`.
		assert_eq!(loaded.decode(&file), Ok(3));
		for a in [addr(1, 3737), addr(2, 4000), addr(3, 3737)] {
			assert_eq!(loaded.get(&a), book.get(&a), "{a}");
		}
		// Loading isn't a change: the file already says it.
		assert!(!loaded.changed());
		// An empty book makes a file of just the header, which reads back.
		let empty = encoded(&mut AddressBook::new(8, now));
		assert_eq!(empty.len(), HEADER_SIZE);
		assert_eq!(decoded(&empty, 8).unwrap().len(), 0);
	}

	#[test]
	fn every_field_has_its_place() {
		let now = Instant::now();
		let mut book = AddressBook::new(1, now);
		let entry = Entry {
			tried: true,
			anchor: true,
			attempts: 9,
			last_seen: 0x0102_0304_0506_0708,
			last_success: 0x1112_1314_1516_1718,
			last_attempt: 0x2122_2324_2526_2728,
		};
		assert!(book.add(addr(7, 0x1234), entry, 0));
		let file = encoded(&mut book);
		let mut expected = Vec::new();
		expected.extend_from_slice(b"TABPEERS");
		expected.extend_from_slice(&[1, 0, 0, 0, 40, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]);
		expected.extend_from_slice(&file[24..40]);
		expected.extend_from_slice(&[203, 0, 113, 7, 0x34, 0x12, 3, 9]);
		expected.extend_from_slice(&[8, 7, 6, 5, 4, 3, 2, 1]);
		expected.extend_from_slice(&[0x18, 0x17, 0x16, 0x15, 0x14, 0x13, 0x12, 0x11]);
		expected.extend_from_slice(&[0x28, 0x27, 0x26, 0x25, 0x24, 0x23, 0x22, 0x21]);
		expected.extend_from_slice(&[0; 8]);
		assert_eq!(file, expected);
		// The checksum: BLAKE3 of everything else, first 16 bytes.
		let mut hasher = blake3::Hasher::new();
		hasher.update(&file[..24]).update(&file[40..]);
		assert_eq!(file[24..40], hasher.finalize()[..16]);
	}

	#[test]
	fn anything_wrong_with_a_file_is_caught() {
		use PeersFileProblem::*;
		let now = Instant::now();
		let good = encoded(&mut three(now));
		// A change at `at` (then sealed again, unless `reseal` is false).
		let changed = |at: usize, value: u8, reseal: bool| {
			let mut file = good.clone();
			file[at] = value;
			if reseal {
				seal(&mut file);
			}
			decoded(&file, 8).err()
		};
		assert_eq!(changed(0, b'X', true), Some(NotAPeersFile));
		assert_eq!(changed(8, 2, true), Some(UnsupportedVersion(2)));
		assert_eq!(changed(12, 32, true), Some(WrongRecordSize(32)));
		assert_eq!(changed(16, 4, true), Some(WrongLength));
		assert_eq!(changed(21, 1, true), Some(BadHeader));
		// Any byte outside the checksum, changed without resealing.
		for at in [0, 9, 13, 17, 20, 40, 47, 100, good.len() - 1] {
			let expected = match at {
				0 => NotAPeersFile,
				9 => UnsupportedVersion(1 + 256),
				13 => WrongRecordSize(40 + 256),
				17 => WrongLength,
				20 => BadHeader,
				_ => BadChecksum,
			};
			assert_eq!(changed(at, good[at] ^ 1, false), Some(expected), "{at}");
		}
		// Records: unknown flags, reserved bytes, no address or port.
		let record = |i: usize, at: usize| HEADER_SIZE + i * RECORD_SIZE + at;
		assert_eq!(changed(record(1, 6), 4, true), Some(BadRecord(1)));
		assert_eq!(changed(record(2, 39), 1, true), Some(BadRecord(2)));
		let mut file = good.clone();
		file[record(0, 0)..record(0, 4)].fill(0);
		seal(&mut file);
		assert_eq!(decoded(&file, 8).err(), Some(BadRecord(0)));
		let mut file = good.clone();
		file[record(1, 4)..record(1, 6)].fill(0);
		seal(&mut file);
		assert_eq!(decoded(&file, 8).err(), Some(BadRecord(1)));
		// The same address twice.
		let mut file = good.clone();
		file.copy_within(record(0, 0)..record(0, 6), record(2, 0));
		seal(&mut file);
		assert_eq!(decoded(&file, 8).err(), Some(BadRecord(2)));
		// Cut short, or too long.
		assert_eq!(decoded(&good[..30], 8).err(), Some(WrongLength));
		assert_eq!(decoded(&good[..good.len() - 1], 8).err(), Some(WrongLength));
		let mut longer = good.clone();
		longer.push(0);
		assert_eq!(decoded(&longer, 8).err(), Some(WrongLength));
		// More than the book holds.
		assert_eq!(decoded(&good, 2).err(), Some(TooManyAddresses(3)));
		assert_eq!(decoded(&[], 8).err(), Some(WrongLength));
		// Something else entirely, even if it's short.
		assert_eq!(decoded(b"hello\n", 8).err(), Some(NotAPeersFile));
		assert_eq!(decoded(b"TABP", 8).err(), Some(WrongLength));
	}

	#[test]
	fn writes_replace_the_file_whole() {
		let dir = temp_dir("book_file_writes");
		let path = dir.join("peers.dat");
		let now = Instant::now();
		let mut book = three(now);
		let mut file = BookFile::new(path.clone(), book.max_file_size(), SEEN_STEP, now);
		assert_eq!(read(&path).unwrap(), None);
		book.encode(file.buffer());
		file.write().unwrap();
		let written = read(&path).unwrap().unwrap();
		assert_eq!(decoded(&written, 8).unwrap().len(), 3);
		assert!(!tmp_path(&path).exists());
		// A smaller book replaces it whole.
		let mut one = AddressBook::new(8, now);
		tried(&mut one, addr(9, 9), now);
		one.encode(file.buffer());
		file.write().unwrap();
		let written = read(&path).unwrap().unwrap();
		assert_eq!(written.len(), HEADER_SIZE + RECORD_SIZE);
		assert_eq!(decoded(&written, 8).unwrap().len(), 1);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_failed_write_leaves_the_file_and_tries_again() {
		let dir = temp_dir("book_file_fails");
		let path = dir.join("peers.dat");
		let now = Instant::now();
		let mut book = three(now);
		let mut file = BookFile::new(path.clone(), book.max_file_size(), SEEN_STEP, now);
		book.encode(file.buffer());
		file.write().unwrap();
		let before = fs::read(&path).unwrap();
		// Something in the way of the temporary file: the write fails.
		fs::create_dir(tmp_path(&path)).unwrap();
		tried(&mut book, addr(9, 9), now);
		book.encode(file.buffer());
		let e = file.write().unwrap_err();
		assert_eq!(
			e.code(),
			&Code::PeersFile {
				path: tmp_path(&path).into(),
				problem: PeersFileProblem::IsDirectory,
			}
		);
		assert!(file.retry());
		assert_eq!(fs::read(&path).unwrap(), before);
		// Cleared up, the next write works and stops retrying.
		fs::remove_dir(tmp_path(&path)).unwrap();
		file.write().unwrap();
		assert!(!file.retry());
		assert_eq!(decoded(&fs::read(&path).unwrap(), 8).unwrap().len(), 4);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn reading_removes_a_leftover_and_reports_problems() {
		let dir = temp_dir("book_file_read");
		let path = dir.join("peers.dat");
		fs::write(tmp_path(&path), b"half a write").unwrap();
		assert_eq!(read(&path).unwrap(), None);
		assert!(!tmp_path(&path).exists());
		fs::create_dir(&path).unwrap();
		assert_eq!(
			read(&path).unwrap_err().code(),
			&Code::PeersFile {
				path: path.clone().into(),
				problem: PeersFileProblem::IsDirectory,
			}
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn loading_reads_the_file_or_says_what_is_wrong() {
		let dir = temp_dir("book_load");
		let path = dir.join("peers.dat");
		let now = Instant::now();
		let mut book = AddressBook::new(8, now);
		assert_eq!(load(&mut book, &path).unwrap(), 0);
		let mut file = encoded(&mut three(now));
		fs::write(&path, &file).unwrap();
		assert_eq!(load(&mut book, &path).unwrap(), 3);
		assert_eq!(book.len(), 3);
		file[50] ^= 1;
		fs::write(&path, &file).unwrap();
		assert_eq!(
			load(&mut AddressBook::new(8, now), &path)
				.unwrap_err()
				.code(),
			&Code::PeersFile {
				path: path.clone().into(),
				problem: PeersFileProblem::BadChecksum,
			}
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn io_error_codes() {
		let path = Path::new("peers.dat");
		let code = |kind| io_error(path, &io::Error::from(kind)).code().clone();
		let problem = |problem| Code::PeersFile {
			path: path.into(),
			problem,
		};
		assert_eq!(
			code(io::ErrorKind::PermissionDenied),
			problem(PeersFileProblem::PermissionDenied)
		);
		assert_eq!(
			code(io::ErrorKind::StorageFull),
			problem(PeersFileProblem::DiskFull)
		);
		assert!(matches!(
			code(io::ErrorKind::Other),
			Code::UnknownIOError { .. }
		));
	}

	#[test]
	fn the_interval_decides_when_to_look() {
		let now = Instant::now();
		let mut file = BookFile::new("peers.dat".into(), 0, Duration::from_secs(60), now);
		assert!(!file.due(now));
		assert!(!file.due(now + Duration::from_secs(59)));
		assert!(file.due(now + Duration::from_secs(60)));
		assert!(!file.due(now + Duration::from_secs(61)));
		assert!(file.due(now + Duration::from_secs(120)));
		assert_eq!(tmp_path(file.path()), PathBuf::from("peers.dat.tmp"));
	}

	#[test]
	fn encoding_and_writing_do_not_allocate() {
		let dir = temp_dir("book_no_alloc");
		let now = Instant::now();
		let mut book = AddressBook::new(64, now);
		for i in 0..64 {
			if i % 2 == 0 {
				book.connected(addr(i, 3737), now);
			} else {
				tried(&mut book, addr(i, 3737), now);
			}
		}
		let path = dir.join("peers.dat");
		let mut file = BookFile::new(path, book.max_file_size(), SEEN_STEP, now);
		let n = allocations_during(|| {
			for _ in 0..3 {
				book.encode(file.buffer());
				file.write().unwrap();
			}
		});
		assert_eq!(n, 0);
		let _ = fs::remove_dir_all(dir);
	}

	/// See `peers::tests::audit`.
	#[test]
	fn audit_a_file_from_a_wrong_clock_does_not_freeze_the_book() {
		let now = Instant::now();
		let peer = addr(1, 3737);
		// Saved while the clock was a year ahead.
		let mut book = AddressBook::new(8, now);
		let ahead = now + Duration::from_secs(365 * 24 * 60 * 60);
		tried(&mut book, peer, ahead);
		book.attempted(&peer, ahead);
		// Loaded once it's right again: can the peer be dialed within 2 days?
		let mut book = decoded(&encoded(&mut book), 8).unwrap();
		let later = Instant::now() + 2 * MAX_REDIAL;
		assert_eq!(book.pick(&[0], later, |_| false), Some(peer));
	}

	#[test]
	fn audit_one_ip_vouching_does_not_push_out_the_honest() {
		let now = Instant::now();
		// Full of nodes we know, then 100 ports of one IP address vouch.
		let honest = |n: u8| SocketAddrV4::new(Ipv4Addr::new(8, n, 1, 1), 3737);
		let mut book = AddressBook::new(16, now);
		for n in 0..16 {
			book.vouched(honest(n), now);
		}
		for port in 1..=100 {
			book.vouched(addr(66, port), now + Duration::from_secs(3600));
		}
		let left = (0..16).filter(|&n| book.get(&honest(n)).is_some()).count();
		assert!(left >= 8, "{left} of 16 left");
	}

	#[test]
	fn audit_a_clock_set_back_does_not_freeze_the_book() {
		let now = Instant::now();
		let peer = addr(1, 3737);
		let mut book = AddressBook::new(8, now);
		tried(&mut book, peer, now);
		book.attempted(&peer, now);
		let file = encoded(&mut book);
		// This run's clock is a year behind the last one's.
		let mut book = AddressBook::new(8, now);
		book.base_unix -= 365 * 24 * 60 * 60;
		book.decode(&file).unwrap();
		let later = now + 2 * MAX_REDIAL;
		assert_eq!(book.pick(&[0], later, |_| false), Some(peer));
	}

	/// Damaged peers files, most with a good checksum: refused, or loaded and
	/// then as good as any. Never a panic.
	#[test]
	#[ignore = "fuzz: slow, has its own CI job"]
	#[cfg(not(coverage))]
	fn fuzz_peers_files() {
		fuzz("peers files", |seed| {
			let mut r = FuzzRng::new(seed);
			let now = Instant::now();
			let any = |r: &mut FuzzRng| {
				let ip = Ipv4Addr::new(1 + r.below(250) as u8, 1, 1, 1);
				SocketAddrV4::new(ip, 1 + r.below(9) as u16)
			};
			let mut book = AddressBook::new(12, now);
			for _ in 0..r.below(12) {
				let addr = any(&mut r);
				if r.one_in(2) {
					book.learned(addr, now);
				} else {
					book.vouched(addr, now);
				}
			}
			let mut file = encoded(&mut book);
			for _ in 0..r.below(6) {
				if file.is_empty() {
					break;
				}
				let i = r.below(file.len());
				match r.below(6) {
					0 => file.truncate(i),
					1 => file.push(r.next() as u8),
					2 => file.iter_mut().skip(i).take(8).for_each(|b| *b = 0xFF),
					_ => file[i] = r.next() as u8,
				}
			}
			if file.len() >= HEADER_SIZE && !r.one_in(8) {
				seal(&mut file);
			}
			let mut book = AddressBook::new(12, now);
			if book.decode(&file).is_err() {
				return;
			}
			book.check();
			for _ in 0..40 {
				let t = now + Duration::from_secs(r.next() % 10_000_000);
				let addr = match book.slots.get(r.below(12)) {
					Some(slot) => slot.0,
					None => any(&mut r),
				};
				let picks = [r.next() as u32, r.next() as u32];
				let mut out = Vec::new();
				match r.below(9) {
					0 => drop(book.pick(&picks, t, |_| false)),
					1 => book.failed(&addr, t),
					2 => book.failed_offline(&addr, t),
					3 => book.connected(addr, t),
					4 => drop(book.vouched(addr, t)),
					5 => drop(book.learned(addr, t)),
					6 => book.seen(&addr, t),
					7 => book.attempted(&addr, t),
					_ => book.sample(&picks, t, 3, &mut out),
				}
				book.check();
			}
		});
	}
}
