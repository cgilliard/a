//! The timer thread. See `docs/protocol.md`, "Timer thread".
//!
//! Once a second it locks the peer table, collects what's due (introductions
//! to resend, `PING`s to send) along with the peers it dropped, unlocks,
//! then sends and logs. Sending only copies packets into the OS's socket
//! buffer, so it doesn't hold the thread up.
//!
//! Each `PING` carries a random nonce, which the `PONG` must repeat. The lock
//! is never held while generating random numbers, so the timer keeps a pool
//! of nonces, drawn before locking: each tick replaces the ones the last
//! tick used.
//!
//! It sends through its own copy of the listening socket, so packets come
//! from the node's real address and port, where replies must go. It logs to
//! the main log, which is sync, through its own clone of the logger.
//!
//! When we're short of peers, it dials the seeds, and once there are enough
//! others, lets them go (see `seeds`).
//!
//! It's also the dialer: when there's room for another outbound connection,
//! it picks an address from the address book and introduces itself, at most
//! one a tick (see `Peers::dial`). Now and then it picks the addresses the
//! reader answers `GET_PEERS` with, and it passes on queued addresses to two
//! random peers in `ANNOUNCE`s, a batch at a time.
//!
//! Every `--peers-write-interval` it also saves the address book, if it
//! changed: encoded into a buffer under the lock, then written to the peers
//! file after unlocking (see `address_book::BookFile`). That's a few system
//! calls and a sync to disk, once an interval at most, with no lock held. In
//! between, the address book costs the tick nothing, not even the lock.
//!
//! It runs as long as its server exists: it holds only a weak handle on the
//! peer table, and exits at the first tick after the server (the table's
//! owner) is gone. In a node, that's never, since shutdown is crash-only; in
//! unit tests, it's soon after each test's server is dropped.

use crate::address_book::BookFile;
use crate::config::CheckIn;
use crate::error::{Code, Error};
use crate::logger::{ERROR_INTERVAL, Logger, Throttle};
use crate::packet::{
	self, Header, MAX_ANNOUNCED, MAX_PACKET_SIZE, MAX_PEERS, NO_ECHO, NONCE_SIZE, Type,
};
use crate::panic_log::named_thread;
use crate::peers::{DEAD_AFTER, DIAL_TRIES, Due, Limits, Peers, addresses_for};
use crate::rand::Rng;
use crate::request_log::PacketLog;
use crate::seeds::MAX_SEED_ADDRESSES;
use crate::stats::Counters;
use crate::touch;
use crate::units::{Addresses, Span};
use std::io;
use std::net::{Ipv4Addr, SocketAddrV4, UdpSocket};
use std::sync::{Arc, Mutex, Weak};
use std::thread;
use std::time::{Duration, Instant};

pub const TICK: Duration = Duration::from_secs(1);

/// With fewer than `--enough-peers` outbound connections (besides seeds)
/// for this long, the seeds are dialed; and no more often than this.
pub const SEED_DELAY: Duration = Duration::from_secs(60);

/// With `--check-in auto`, each seed gets a check-in about this often,
/// whatever the network's size: a node checks in once every
/// `CHECK_IN_GAP` times its count of tried addresses (its guess at how
/// many nodes can be reached), divided by its count of seeds, picking a
/// seed at random. With `n` nodes checking in, `s` seeds share `n` check-ins
/// every `n / s` gaps: one each, every gap. So a seed that lost its address
/// book hears from a node within seconds, however big the network, and the
/// load on it stays the same as the network grows. (About: the tried
/// addresses are a guess, and count nodes gone a while too, which makes
/// check-ins a little rarer.)
pub const CHECK_IN_GAP: Duration = Duration::from_secs(10);

/// The shortest and longest a node waits between check-ins with
/// `--check-in auto`. A node only checks in once it has let the seeds go,
/// with `--enough-peers` (8) others, so in a network of 9 nodes or more:
/// from 12, with 2 seeds, `CHECK_IN_GAP` holds; below, a node waits a
/// minute, and a seed gets one every 11 to 13 seconds. The longest, so a
/// node in a big network still checks in now and then. A node's first
/// check-in comes within `MIN_CHECK_IN` of its start (or within
/// `--check-in`'s time, if that's shorter).
pub const MIN_CHECK_IN: Duration = Duration::from_secs(60);
pub const MAX_CHECK_IN: Duration = Duration::from_secs(30 * 24 * 60 * 60);

/// With `--check-in auto`: how long, on average, between a node's
/// check-ins, with `tried` addresses tried in its book, and `seeds` seed
/// addresses.
pub fn check_in_interval(tried: usize, seeds: usize) -> Duration {
	let tried = u32::try_from(tried).unwrap_or(u32::MAX);
	let seeds = u32::try_from(seeds.max(1)).unwrap_or(u32::MAX);
	(CHECK_IN_GAP.saturating_mul(tried) / seeds).clamp(MIN_CHECK_IN, MAX_CHECK_IN)
}

/// A random time from half of `every` to half as much again, from `r`, a
/// random number: on average, `every`.
fn spread(every: Duration, r: u64) -> Duration {
	every / 2 + every.mul_f64(r as f64 / 2f64.powi(64))
}

/// After finding nothing to dial, the dialer waits this long before looking
/// again (rather than taking the lock every tick to find nothing).
pub const DIAL_IDLE: Duration = Duration::from_secs(10);

/// How many random positions in the address book the dialer looks at, to
/// pick a good one of them.
const DIAL_PICKS: usize = 16;

/// The most dials started in one tick. Short of `--enough-peers`, the
/// dialer starts enough at once to get there (a fresh node, say), up to
/// this many; otherwise one a tick.
const MAX_DIAL_BURST: usize = 16;

/// How often the addresses we share are checked, to be picked afresh if
/// they're due (see `Peers::refresh_shared`): often, so a peer asking soon
/// after an address becomes tried (in a young node's book, say) gets it.
/// The list itself only changes hourly, or when an address has become
/// tried.
pub const SHARE_CHECK: Duration = Duration::from_secs(10);

/// Random positions for picking the addresses we share: twice as many as
/// fit in a `PEERS`, since some won't do.
const SHARE_PICKS: usize = 2 * MAX_PEERS;

/// Queued addresses are announced in a batch once `MAX_ANNOUNCED` are
/// waiting, or this long after the last batch if any are. (Bitcoin sends
/// its peers addresses every 30 seconds on average too.)
pub const ANNOUNCE_EVERY: Duration = Duration::from_secs(30);

/// Everything the timer thread uses.
pub struct Timer {
	/// A copy of the listening socket.
	socket: UdpSocket,
	/// Weak, so the timer doesn't keep the table alive: when the server that
	/// owns it is gone, the timer exits.
	peers: Weak<Mutex<Peers>>,
	/// A clone of the main log's logger.
	logger: Logger,
	/// With `--debug`, every packet sent and every dropped peer is logged, to
	/// the main log and stderr.
	debug: bool,
	/// With `--verbose-request-log`, every packet sent goes there.
	verbose: Option<PacketLog>,
	/// Failed sends are logged at most once per `ERROR_INTERVAL`.
	send_errors: Throttle,
	/// How long to sleep between ticks: `TICK`. A field so tests can make it
	/// shorter.
	interval: Duration,
	/// For the nonces.
	rng: Rng,
	/// Nonces for the `PING`s the next tick may send: room for as many as
	/// one tick can send (`Peers::max_pings`), allocated here.
	nonces: Vec<[u8; NONCE_SIZE]>,
	/// For the stat log: dropped peers, failed sends, held-back lines.
	stats: Arc<Counters>,
	/// Where the address book is saved, and how often.
	book: BookFile,
	/// Failed saves are logged at most once per `ERROR_INTERVAL`.
	book_errors: Throttle,
	/// The peer table's limits, so the dialer can tell from the stat counts,
	/// without locking, whether there's room to dial.
	limits: Limits,
	/// The dialer's next look (`None`: at once), the stat counts'
	/// `addresses_learned` at its last look (new ones mean looking at once),
	/// and, for each dial of a tick, its random positions in the book and
	/// its challenge.
	next_dial: Option<Instant>,
	learned_at_look: u64,
	dial_picks: [[u32; DIAL_PICKS]; MAX_DIAL_BURST],
	dial_ids: [[u8; 16]; MAX_DIAL_BURST],
	/// The next check of the addresses we share (`None`: at once), and its
	/// random positions.
	next_share: Option<Instant>,
	share_picks: [u32; SHARE_PICKS],
	/// How many seed addresses there are, and whether to dial them at the
	/// first tick (the address book was empty at startup).
	seed_count: usize,
	seed_at_once: bool,
	/// Since when we've been short of peers, if we are, and when the seeds
	/// were last dialed.
	short_since: Option<Instant>,
	/// Since when we've had enough peers, if we have: the seeds yet to be
	/// told our address wait for it until `SEED_DELAY` after.
	enough_since: Option<Instant>,
	/// `--check-in`, and when the next is due (`None`: not yet drawn).
	check_in: CheckIn,
	next_check_in: Option<Instant>,
	last_seed_round: Option<Instant>,
	/// Room for the seeds' challenges, drawn before locking.
	seed_ids: [[u8; 16]; MAX_SEED_ADDRESSES],
	/// The last batch of announcements, and room for the next: its
	/// addresses (each with where it came from), and the two peers it goes
	/// to (each with its challenge).
	last_announce: Option<Instant>,
	announce_batch: Vec<(SocketAddrV4, SocketAddrV4)>,
	announce_to: Vec<(SocketAddrV4, [u8; 16])>,
}

impl Timer {
	pub fn new(
		socket: UdpSocket,
		peers: &Arc<Mutex<Peers>>,
		logger: Logger,
		debug: bool,
		rng: Rng,
		stats: Arc<Counters>,
		book: BookFile,
	) -> Self {
		let (max_pings, limits, seed_count, book_empty) = {
			let peers = peers.lock().unwrap();
			(
				peers.max_pings(),
				peers.limits(),
				peers.seed_count(),
				peers.address_book().is_empty(),
			)
		};
		Self {
			socket,
			peers: Arc::downgrade(peers),
			logger,
			debug,
			verbose: None,
			send_errors: Throttle::new(ERROR_INTERVAL),
			interval: TICK,
			rng,
			nonces: Vec::with_capacity(max_pings),
			stats,
			book,
			book_errors: Throttle::new(ERROR_INTERVAL),
			limits,
			next_dial: None,
			learned_at_look: 0,
			dial_picks: [[0; DIAL_PICKS]; MAX_DIAL_BURST],
			dial_ids: [[0; 16]; MAX_DIAL_BURST],
			next_share: None,
			share_picks: [0; SHARE_PICKS],
			seed_count,
			seed_at_once: book_empty,
			short_since: None,
			enough_since: None,
			check_in: CheckIn::Auto,
			next_check_in: None,
			last_seed_round: None,
			seed_ids: [[0; 16]; MAX_SEED_ADDRESSES],
			last_announce: None,
			announce_batch: Vec::with_capacity(MAX_ANNOUNCED),
			announce_to: Vec::with_capacity(2),
		}
	}

	/// With `--check-in` `check_in` (`CheckIn::Auto` otherwise).
	pub fn with_check_in(mut self, check_in: CheckIn) -> Self {
		self.check_in = check_in;
		self
	}

	/// With each packet it sends logged to `verbose`, if there's one.
	pub fn with_verbose(mut self, verbose: Option<PacketLog>) -> Self {
		self.verbose = verbose;
		self
	}

	/// Starts the timer thread. It runs until the server that owns the peer
	/// table is gone (in a node, until the process is killed).
	pub fn spawn(self) -> thread::JoinHandle<()> {
		named_thread("timer", move || self.run())
	}

	fn run(mut self) {
		let Some(peers) = self.peers.upgrade() else {
			return;
		};
		// The only allocation: room for everything one tick can produce.
		let mut due = Vec::with_capacity(peers.lock().unwrap().max_due());
		drop(peers);
		let nobody = SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0);
		touch::vec(&mut due, Due::GaveUp { peer: nobody });
		while self.tick(&mut due, Instant::now()) {
			thread::sleep(self.interval);
		}
	}

	/// One tick: each of the timer's jobs, in turn. Returns false, doing
	/// nothing, if the server is gone.
	fn tick(&mut self, due: &mut Vec<Due>, now: Instant) -> bool {
		// One atomic operation: a strong handle, just for this tick.
		let Some(peers) = self.peers.upgrade() else {
			return false;
		};
		self.use_seeds(&peers, now);
		self.dial(&peers, now);
		self.maintain_connections(&peers, due, now);
		self.announce(&peers, now);
		self.share_addresses(&peers, now);
		self.save_address_book(&peers, now);
		true
	}

	/// Passes queued addresses on to two random connected peers, a batch at
	/// a time: once `MAX_ANNOUNCED` are waiting, or `ANNOUNCE_EVERY` after
	/// the last batch if any are. The queue's length is in the stat counts,
	/// so until a batch is due this takes no lock. Each peer gets one
	/// `ANNOUNCE` with the batch, less any address that came from it or is
	/// its own.
	fn announce(&mut self, peers: &Mutex<Peers>, now: Instant) {
		let queued = self.stats.queued_announcements();
		let waited = self
			.last_announce
			.is_none_or(|t| now.saturating_duration_since(t) >= ANNOUNCE_EVERY);
		if queued == 0 || (queued < MAX_ANNOUNCED && !waited) {
			return;
		}
		self.last_announce = Some(now);
		// Random numbers are drawn before locking.
		let picks = [
			u32::from_le_bytes(self.rng.bytes()),
			u32::from_le_bytes(self.rng.bytes()),
		];
		peers.lock().unwrap().take_announcements(
			picks,
			&mut self.announce_batch,
			&mut self.announce_to,
		);
		let mut packet = [0u8; MAX_PACKET_SIZE];
		let mut addrs = [SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0); MAX_ANNOUNCED];
		for i in 0..self.announce_to.len() {
			let (to, id) = self.announce_to[i];
			let n = addresses_for(to, &self.announce_batch, &mut addrs);
			if n == 0 {
				continue;
			}
			let len = packet::announce(id, &addrs[..n], &mut packet);
			self.send(&packet[..len], Type::Announce, to);
			if self.debug {
				self.logger
					.log_all(format_args!("announced {} to {to}", Addresses(n)));
			}
		}
	}

	/// The seeds: with fewer than `--enough-peers` outbound connections
	/// (besides seeds) for `SEED_DELAY`, or at once if the address book was
	/// empty at startup, every seed not already connected or being dialed is
	/// dialed; no more than once per `SEED_DELAY`. With enough, they're let
	/// go: each once it's been told our address, and all of them
	/// `SEED_DELAY` after there were enough, or after they were last dialed
	/// (see `Peers::drop_seeds`). With enough and no seed, now and then a
	/// check-in (`check_in`). The counts come from the stat counts, so this
	/// takes the lock only to dial or let go.
	fn use_seeds(&mut self, peers: &Mutex<Peers>, now: Instant) {
		if self.seed_count == 0 {
			return;
		}
		// Only ones that took us as a peer: a node with no room for us
		// answers our introduction too.
		let others = self.stats.accepted();
		let active = self.stats.seeds_active();
		if others >= self.limits.enough_peers {
			self.short_since = None;
			let enough = *self.enough_since.get_or_insert(now);
			if active > 0 {
				let since = self
					.last_seed_round
					.map_or(enough, |dialed| dialed.max(enough));
				let wait = now.saturating_duration_since(since) < SEED_DELAY;
				let dropped = peers.lock().unwrap().drop_seeds(wait);
				if self.debug && dropped > 0 {
					self.logger.log_all(format_args!(
						"let go of {dropped} seeds: {others} other outbound peers"
					));
				}
			} else {
				self.check_in(peers, now);
			}
			return;
		}
		self.enough_since = None;
		let since = *self.short_since.get_or_insert(now);
		let waited = |t: Instant| now.saturating_duration_since(t) >= SEED_DELAY;
		let due = self.seed_at_once || (waited(since) && self.last_seed_round.is_none_or(waited));
		if !due || active >= self.seed_count {
			return;
		}
		self.seed_at_once = false;
		self.last_seed_round = Some(now);
		// Random numbers are drawn before locking.
		for id in &mut self.seed_ids[..self.seed_count] {
			*id = self.rng.bytes();
		}
		let started = peers
			.lock()
			.unwrap()
			.dial_seeds(&self.seed_ids[..self.seed_count], now);
		if self.debug && started > 0 {
			self.logger.log_all(format_args!(
				"dialing {started} seeds: {others} other outbound peers"
			));
		}
	}

	/// The dialer: if there's room for more outbound connections, starts
	/// some to addresses from the address book (their introductions go out
	/// with the rest of this tick's). Short of `--enough-peers` other
	/// outbound connections (connected or under way; not the seeds), it
	/// starts enough at once to get there, up to `MAX_DIAL_BURST`, all under
	/// one lock; otherwise one a tick, up to `--max-outbound-peers`. Whether
	/// there's room, and how many, comes from the stat counts, with no lock.
	/// After finding nothing to dial, it waits `DIAL_IDLE` before looking
	/// again, unless addresses arrive meanwhile (from a `PEERS` or an
	/// `ANNOUNCE`: also in the stat counts), when it looks at the next tick.
	fn dial(&mut self, peers: &Mutex<Peers>, now: Instant) {
		let learned = self.stats.addresses_learned();
		if self.next_dial.is_some_and(|t| now < t) && learned == self.learned_at_look {
			return;
		}
		let c = self.stats.connections();
		let taken = c.outbound + c.introducing + c.dialing;
		if taken >= self.limits.max_outbound {
			return;
		}
		// The seeds, connected or being dialed, are counted in `outbound`
		// and `dialing`; the rest are the others.
		let others = taken.saturating_sub(self.stats.seeds_active());
		let n = self
			.limits
			.enough_peers
			.saturating_sub(others)
			.max(1)
			.min(self.limits.max_outbound - taken)
			.min(MAX_DIAL_BURST);
		// Read before looking, so addresses arriving while it looks bring
		// another look.
		self.learned_at_look = learned;
		// Random numbers are drawn before locking.
		for i in 0..n {
			random_u32s(&mut self.rng, &mut self.dial_picks[i]);
			self.dial_ids[i] = self.rng.bytes();
		}
		let mut dialed = [SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0); MAX_DIAL_BURST];
		let mut started = 0;
		{
			let mut peers = peers.lock().unwrap();
			// Each with picks of its own: one that finds nothing doesn't mean
			// the next won't.
			for (picks, &id) in self.dial_picks.iter().zip(&self.dial_ids).take(n) {
				if let Some(addr) = peers.dial(picks, id, now) {
					dialed[started] = addr;
					started += 1;
				}
			}
		}
		// All found: there may be more, so look again next tick. Otherwise
		// the book has nothing more to dial for now.
		self.next_dial = (started < n).then_some(now + DIAL_IDLE);
		if self.debug {
			for addr in &dialed[..started] {
				self.logger.log_all(format_args!("dialing {addr}"));
			}
		}
	}

	/// Every `SHARE_CHECK`: picks the addresses the reader answers
	/// `GET_PEERS` with afresh, if they're due (see `Peers::refresh_shared`).
	fn share_addresses(&mut self, peers: &Mutex<Peers>, now: Instant) {
		if self.next_share.is_some_and(|t| now < t) {
			return;
		}
		self.next_share = Some(now + SHARE_CHECK);
		random_u32s(&mut self.rng, &mut self.share_picks);
		peers.lock().unwrap().refresh_shared(&self.share_picks, now);
	}

	/// A check-in with a seed, when one is due (see `Peers::check_in`): the
	/// first within `MIN_CHECK_IN` of the start, or within `--check-in`'s
	/// time if that's shorter (so a test network sees one soon), each after
	/// it a random time
	/// around `--check-in`'s interval (`check_in_interval`, with `auto`).
	/// One that can't be made (no address we advertise, a seed that doesn't
	/// answer or has no room) isn't tried again before the next is due.
	/// Until one is due, this takes no lock.
	fn check_in(&mut self, peers: &Mutex<Peers>, now: Instant) {
		if self.check_in == CheckIn::Never {
			return;
		}
		let first = match self.check_in {
			CheckIn::Every(every) => every.min(MIN_CHECK_IN),
			_ => MIN_CHECK_IN,
		};
		let rng = &mut self.rng;
		let due = *(self.next_check_in)
			.get_or_insert_with(|| now + first.mul_f64(rng.u64() as f64 / 2f64.powi(64)));
		if now < due {
			return;
		}
		// Random numbers are drawn before locking.
		let (pick, id, r) = (self.rng.u64() as u32, self.rng.bytes(), self.rng.u64());
		let (to, tried) = peers.lock().unwrap().check_in(pick, id, now);
		let every = match self.check_in {
			CheckIn::Every(every) => every,
			_ => check_in_interval(tried, self.seed_count),
		};
		self.next_check_in = Some(now + spread(every, r));
		if let Some(to) = to {
			self.last_seed_round = Some(now);
			if self.debug {
				self.logger
					.log_all(format_args!("checking in with seed {to}"));
			}
		}
	}

	/// Introductions to resend, `PING`s to send (the pinger's on schedule,
	/// the ponger's probes), `GET_PEERS` and our address to send, and silent
	/// peers to drop: collected into `due` under the lock, then sent and
	/// logged after unlocking.
	fn maintain_connections(&mut self, peers: &Mutex<Peers>, due: &mut Vec<Due>, now: Instant) {
		// Replace the nonces the last tick used, before locking.
		while self.nonces.len() < self.nonces.capacity() {
			self.nonces.push(self.rng.bytes());
		}
		due.clear();
		peers.lock().unwrap().due(now, due, &mut self.nonces);
		for &item in due.iter() {
			match item {
				Due::Hello { to, id } => self.send(&packet::hello(id, NO_ECHO), Type::Hello, to),
				Due::Ping { to, id, nonce } => {
					self.send(&packet::ping(id, nonce), Type::Ping, to);
				}
				Due::GetPeers { to, id } => {
					self.send(&packet::get_peers(id), Type::GetPeers, to);
				}
				Due::Goodbye { to, id } => {
					let goodbye = Header::single(Type::Goodbye, id).to_bytes();
					self.send(&goodbye, Type::Goodbye, to);
				}
				Due::Advertise { to, id, addr } => {
					let mut packet = [0u8; MAX_PACKET_SIZE];
					let len = packet::announce(id, &[addr], &mut packet);
					self.send(&packet[..len], Type::Announce, to);
					if self.debug {
						self.logger
							.log_all(format_args!("advertised our address {addr} to {to}"));
					}
				}
				Due::GaveUp { peer } => {
					if self.debug {
						self.logger.log_all(format_args!(
							"gave up dialing {peer}: no answer to {DIAL_TRIES} introductions"
						));
					}
				}
				Due::NotTaken { peer } => {
					if self.debug {
						self.logger.log_all(format_args!(
							"gave up on {peer}: it didn't take us as a peer"
						));
					}
				}
				Due::Dropped { peer, fixed } => {
					self.stats.peer_drop();
					if self.debug {
						self.logger.log_all(format_args!(
							"dropped peer {peer}: nothing heard from it in {}{}",
							Span(DEAD_AFTER),
							if fixed { "; introducing again" } else { "" }
						));
					}
				}
			}
		}
	}

	/// Every `--peers-write-interval`: saves the address book, if it changed
	/// (or the last save failed). Encoded under the lock, then written after
	/// unlocking. Until it's due, this takes no lock.
	fn save_address_book(&mut self, peers: &Mutex<Peers>, now: Instant) {
		if !self.book.due(now) {
			return;
		}
		let force = self.book.retry();
		let encoded = peers
			.lock()
			.unwrap()
			.encode_addresses(force, self.book.buffer());
		if encoded && let Err(e) = self.book.write() {
			self.on_book_error(&e);
		}
	}

	/// A failed save of the address book: logged unless throttling holds it
	/// back (then counted as held back). The next interval tries again.
	fn on_book_error(&mut self, e: &Error) {
		let Some(held_back) = self.book_errors.check(Instant::now()) else {
			self.stats.held();
			return;
		};
		self.logger.log(format_args!(
			"couldn't save the address book: {e}{held_back}"
		));
	}

	fn send(&mut self, packet: &[u8], kind: Type, to: SocketAddrV4) {
		if let Some(log) = &self.verbose {
			log.sends(packet, to);
		}
		match self.socket.send_to(packet, to) {
			Ok(_) => {
				if self.debug {
					self.logger.log_all(format_args!("sent {kind} to {to}"));
				}
			}
			Err(e) => self.on_send_error(to, &e),
		}
	}

	/// A failed send: counted, and logged unless throttling holds it back
	/// (then counted as held back).
	fn on_send_error(&mut self, to: SocketAddrV4, e: &io::Error) {
		self.stats.send_error();
		// Checked first, so a held-back error doesn't even create an `Error`
		// (which can allocate).
		let Some(held_back) = self.send_errors.check(Instant::now()) else {
			self.stats.held();
			return;
		};
		let error = Error::new(Code::UnknownIOError {
			kind: e.kind(),
			errno: e.raw_os_error(),
		});
		self.logger
			.log(format_args!("send to {to} failed: {error}{held_back}"));
	}
}

/// Fills `out` with random numbers.
fn random_u32s(rng: &mut Rng, out: &mut [u32]) {
	for n in out {
		*n = u32::from_le_bytes(rng.bytes());
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::address_book::{self, AddressBook};
	use crate::config::NodeConfig;
	use crate::logger::LogConfig;
	use crate::packet::{
		GET_PEERS_SIZE, HELLO_SIZE, Header, MAX_PACKET_SIZE, PING_SIZE, hello_echo,
	};
	use crate::peers::{Cookie, Limits, PING_AFTER};
	use crate::test_support::{allocations_during, temp_dir};
	use std::fs;
	use std::net::{Ipv4Addr, SocketAddr};
	use std::path::Path;

	const LIMITS: Limits = Limits {
		max_peers: 8,
		max_outbound: 4,
		max_inbound_per_ip: 2,
		max_inbound_per_16: 8,
		enough_peers: 8,
	};

	/// Addresses for nobody to answer at are on fixed ports below 32768, where
	/// no system gives out ports, so a test's packets never reach another's
	/// socket.
	fn socket() -> (UdpSocket, SocketAddrV4) {
		let socket = UdpSocket::bind(SocketAddrV4::new(Ipv4Addr::LOCALHOST, 0)).unwrap();
		socket
			.set_read_timeout(Some(Duration::from_secs(5)))
			.unwrap();
		let SocketAddr::V4(addr) = socket.local_addr().unwrap() else {
			unreachable!()
		};
		(socket, addr)
	}

	/// A timer with `fixed_peers`, logging to `dir/main.log`, and the peer
	/// table it works on, standing in for the server that owns it.
	/// The packets `timer` has sent to `socket` that it hasn't read yet.
	/// Rather than waiting to see that nothing more comes, the timer's
	/// socket sends a marker after them: packets between two sockets come
	/// in the order they were sent.
	fn sent(timer: &Timer, socket: &UdpSocket) -> Vec<Vec<u8>> {
		const MARKER: &[u8] = b"no more";
		timer
			.socket
			.send_to(MARKER, socket.local_addr().unwrap())
			.unwrap();
		let mut packets = Vec::new();
		let mut buf = [0u8; MAX_PACKET_SIZE];
		loop {
			let (len, _) = socket.recv_from(&mut buf).unwrap();
			if &buf[..len] == MARKER {
				return packets;
			}
			packets.push(buf[..len].to_vec());
		}
	}

	fn timer(
		dir: &Path,
		fixed_peers: &[(SocketAddrV4, [u8; 16])],
		debug: bool,
		now: Instant,
	) -> (Timer, Arc<Mutex<Peers>>) {
		timer_with(dir, fixed_peers, &[], &[], LIMITS, debug, now)
	}

	/// `timer`, with seeds, addresses already in the book, and limits.
	fn timer_with(
		dir: &Path,
		fixed_peers: &[(SocketAddrV4, [u8; 16])],
		seeds: &[SocketAddrV4],
		book: &[SocketAddrV4],
		limits: Limits,
		debug: bool,
		now: Instant,
	) -> (Timer, Arc<Mutex<Peers>>) {
		let config = LogConfig {
			path: Some(dir.join("main.log")),
			..LogConfig::default()
		};
		let stats = Arc::default();
		let mut table = Peers::new(limits, fixed_peers.iter().copied(), now, &stats);
		for &addr in book {
			table.address_book_mut().learned(addr, now);
		}
		table.set_seeds(seeds);
		let peers = Arc::new(Mutex::new(table));
		let logger = Logger::without_stderr(config).unwrap();
		let rng = Rng::new().unwrap();
		let max_file_size = peers.lock().unwrap().address_book().max_file_size();
		let book_file = BookFile::new(
			dir.join("peers.dat"),
			max_file_size,
			NodeConfig::DEFAULT_PEERS_WRITE_INTERVAL,
			now,
		);
		(
			Timer::new(socket().0, &peers, logger, debug, rng, stats, book_file),
			peers,
		)
	}

	/// The main log's lines, without timestamps.
	fn logged(dir: &Path) -> Vec<String> {
		let log = fs::read_to_string(dir.join("main.log")).unwrap();
		log.lines().map(|l| l[26..].to_string()).collect()
	}

	#[test]
	fn a_tick_sends_what_is_due_from_its_socket() {
		let dir = temp_dir("timer_sends");
		let (fixed_peer, fixed_peer_addr) = socket();
		let now = Instant::now();
		let (mut timer, _peers) = timer(&dir, &[(fixed_peer_addr, [5; 16])], true, now);
		let SocketAddr::V4(timer_addr) = timer.socket.local_addr().unwrap() else {
			unreachable!()
		};
		let mut due = Vec::with_capacity(16);
		assert!(timer.tick(&mut due, now));
		let mut buf = [0u8; 100];
		let (len, from) = fixed_peer.recv_from(&mut buf).unwrap();
		assert_eq!(from, SocketAddr::V4(timer_addr));
		assert_eq!(len, HELLO_SIZE);
		let header = Header::parse(&buf[..len]).unwrap();
		assert_eq!((header.kind, header.id), (Type::Hello, [5; 16]));
		assert_eq!(hello_echo(&buf[..len]), Some(NO_ECHO));
		assert_eq!(logged(&dir), [format!("sent HELLO to {fixed_peer_addr}")]);
		let sent = buf[..len].to_vec();
		// Not due again for another second.
		timer.tick(&mut due, now);
		assert!(due.is_empty());
		// With a verbose request log, what it sends is there too.
		let path = dir.join("request.log");
		let config = LogConfig {
			path: Some(path.clone()),
			..LogConfig::default()
		};
		let log = PacketLog::start(Logger::new(config).unwrap(), 4, &Arc::default());
		let mut timer = timer.with_verbose(Some(log));
		timer.send(&sent, Type::Hello, fixed_peer_addr);
		drop(timer);
		let hex: String = sent.iter().map(|byte| format!("{byte:02x}")).collect();
		let line = format!("] {fixed_peer_addr} <- HELLO 3 data={hex}\n");
		let deadline = Instant::now() + Duration::from_secs(5);
		while !fs::read_to_string(&path)
			.unwrap_or_default()
			.ends_with(&line)
		{
			assert!(Instant::now() < deadline, "not logged: {line}");
			thread::sleep(Duration::from_millis(5));
		}
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn pings_carry_a_fresh_nonce() {
		let dir = temp_dir("timer_nonces");
		let (fixed_peer, fixed_peer_addr) = socket();
		let now = Instant::now();
		let (mut timer, peers) = timer(&dir, &[(fixed_peer_addr, [5; 16])], false, now);
		// The fixed peer answers our introduction; its challenge is bigger, so we
		// ping it.
		peers.lock().unwrap().on_hello(
			fixed_peer_addr,
			[6; 16],
			[5; 16],
			Cookie::Echoed(false),
			now,
		);
		peers.lock().unwrap().settle(&fixed_peer_addr, now);
		let mut due = Vec::with_capacity(16);
		let mut nonces = Vec::new();
		let mut buf = [0u8; MAX_PACKET_SIZE];
		fixed_peer
			.set_read_timeout(Some(Duration::from_millis(200)))
			.unwrap();
		for n in 1..=4 {
			timer.tick(&mut due, now + PING_AFTER * n);
			let (len, _) = fixed_peer.recv_from(&mut buf).unwrap();
			assert_eq!(len, PING_SIZE);
			let header = Header::parse(&buf[..len]).unwrap();
			assert_eq!((header.kind, header.id), (Type::Ping, [6; 16]));
			nonces.push(packet::nonce(&buf[..len]).unwrap());
			// It also asks the new connection for addresses: a GET_PEERS,
			// padded to the largest packet. The peer never answers, so it's
			// asked again, 3 times in all.
			if n <= 3 {
				let (len, _) = fixed_peer.recv_from(&mut buf).unwrap();
				assert_eq!(len, GET_PEERS_SIZE);
				let header = Header::parse(&buf[..len]).unwrap();
				assert_eq!((header.kind, header.id), (Type::GetPeers, [6; 16]));
			}
		}
		assert!(sent(&timer, &fixed_peer).is_empty());
		assert!(nonces[0] != nonces[1] && nonces[1] != nonces[2] && nonces[2] != nonces[3]);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn drops_are_logged_only_with_debug() {
		let dir = temp_dir("timer_logs");
		let (_fixed_peer_socket, fixed_peer) = socket();
		let now = Instant::now();
		let (mut timer, peers) = timer(&dir, &[(fixed_peer, [5; 16])], false, now);
		// The fixed peer answers our introduction: connected.
		let connect = |at| {
			let mut peers = peers.lock().unwrap();
			peers.on_hello(fixed_peer, [6; 16], [5; 16], Cookie::Echoed(false), at);
			assert!(peers.is_connected(&fixed_peer));
		};
		connect(now);
		let mut due = Vec::with_capacity(16);
		// Without --debug, the fixed peer is dropped, but nothing is logged.
		timer.tick(&mut due, now + DEAD_AFTER);
		assert!(due.contains(&Due::Dropped {
			peer: fixed_peer,
			fixed: true
		}));
		assert!(logged(&dir).is_empty());
		// With it, the drop is, along with the new introduction to the fixed peer.
		timer.debug = true;
		let later = now + DEAD_AFTER;
		connect(later);
		timer.tick(&mut due, later + DEAD_AFTER);
		// Both drops counted, for the stat log.
		assert_eq!(timer.stats.totals().peer_drops, 2);
		assert_eq!(
			logged(&dir),
			[
				format!(
					"dropped peer {fixed_peer}: nothing heard from it in {}; introducing again",
					Span(DEAD_AFTER)
				),
				format!("sent HELLO to {fixed_peer}"),
			]
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn send_errors_are_counted_and_logged_once_a_minute() {
		let dir = temp_dir("timer_send_errors");
		let (mut timer, _peers) = timer(&dir, &[], false, Instant::now());
		let to = SocketAddrV4::new(Ipv4Addr::new(203, 0, 113, 9), 3737);
		for _ in 0..3 {
			timer.on_send_error(to, &io::Error::other("boom"));
		}
		assert_eq!(logged(&dir).len(), 1);
		let totals = timer.stats.totals();
		assert_eq!((totals.send_errors, totals.held), (3, 2));
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_tick_does_not_allocate() {
		let dir = temp_dir("timer_no_alloc");
		let fixed_peers: Vec<_> = (1..=4u8)
			.map(|n| {
				let addr = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 20_000 + u16::from(n));
				(addr, [n; 16])
			})
			.collect();
		let now = Instant::now();
		for debug in [false, true] {
			let (mut timer, peers) = timer(&dir, &fixed_peers, debug, now);
			// Two fixed peers answer, so the timer PINGs them (their challenges are
			// bigger) with nonces from its pool; the others keep being
			// introduced to.
			for &(addr, id) in &fixed_peers[..2] {
				let mut peers = peers.lock().unwrap();
				peers.on_hello(addr, [0xEE; 16], id, Cookie::Echoed(false), now);
				assert!(peers.is_connected(&addr));
			}
			let mut due = Vec::with_capacity(peers.lock().unwrap().max_due());
			// Warm up once, in case the platform's mutex sets itself up lazily.
			timer.tick(&mut due, now);
			// An address to advertise: the connected two are told it next.
			let external = SocketAddrV4::new(Ipv4Addr::new(203, 0, 113, 77), 3737);
			peers.lock().unwrap().set_external(external);
			let n = allocations_during(|| {
				for s in 1..=100 {
					timer.tick(&mut due, now + Duration::from_secs(s * 61));
				}
			});
			assert_eq!(n, 0, "debug={debug}");
		}
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn dialing_and_sharing_do_not_allocate() {
		let dir = temp_dir("timer_dial_no_alloc");
		let now = Instant::now();
		let (mut timer, peers) = timer(&dir, &[], false, now);
		// Addresses nobody answers at, and some to share.
		for n in 0..40 {
			let addr = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 22_000 + n);
			let mut peers = peers.lock().unwrap();
			if n % 2 == 0 {
				peers.address_book_mut().learned(addr, now);
			} else {
				peers.address_book_mut().connected(addr, now);
			}
		}
		let mut due = Vec::with_capacity(peers.lock().unwrap().max_due());
		timer.tick(&mut due, now);
		// Dials, introductions, give-ups, redials, and the shared addresses
		// picked again.
		let n = allocations_during(|| {
			for s in 1..=200 {
				timer.tick(&mut due, now + Duration::from_secs(s * 7));
			}
		});
		assert_eq!(n, 0);
		// It did dial them all, and give up on each at least once.
		let peers = peers.lock().unwrap();
		for n in 0..40 {
			let addr = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 22_000 + n);
			let attempts = peers.address_book().get(&addr).map_or(0, |e| e.attempts);
			assert!(attempts >= 1, "{addr}");
		}
		assert!(!peers.shared().is_empty());
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn runs_while_the_server_exists_and_exits_once_it_is_gone() {
		let dir = temp_dir("timer_exits");
		let (fixed_peer, fixed_peer_addr) = socket();
		let (mut timer, peers) = timer(&dir, &[(fixed_peer_addr, [5; 16])], false, Instant::now());
		// So the test doesn't wait a whole second for the next tick.
		timer.interval = Duration::from_millis(5);
		let thread = timer.spawn();
		// Running: its first tick introduces us to the fixed peer.
		let mut buf = [0u8; 100];
		fixed_peer.recv_from(&mut buf).unwrap();
		assert!(!thread.is_finished());
		// The table's owner goes away; the thread exits at its next tick.
		drop(peers);
		let deadline = Instant::now() + Duration::from_secs(5);
		while !thread.is_finished() {
			assert!(Instant::now() < deadline, "timer thread didn't exit");
			thread::sleep(Duration::from_millis(1));
		}
		thread.join().unwrap();
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn saves_the_address_book_each_interval_if_it_changed() {
		let dir = temp_dir("timer_saves_book");
		let now = Instant::now();
		let fixed_peer = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 20_101);
		let (mut timer, peers) = timer(&dir, &[(fixed_peer, [1; 16])], false, now);
		let path = dir.join("peers.dat");
		let tmp = address_book::tmp_path(&path);
		let interval = NodeConfig::DEFAULT_PEERS_WRITE_INTERVAL;
		let connect = |addr: SocketAddrV4, id| {
			let mut peers = peers.lock().unwrap();
			peers.on_hello(addr, [0xEE; 16], id, Cookie::Echoed(false), now);
			peers.settle(&addr, now);
		};
		let saved = || {
			let mut book = AddressBook::new(8, now);
			address_book::load(&mut book, &path).unwrap();
			book
		};
		let mut due = Vec::with_capacity(16);
		connect(fixed_peer, [1; 16]);
		// Not until the interval is up.
		timer.tick(&mut due, now + interval - Duration::from_secs(1));
		assert!(!path.exists());
		timer.tick(&mut due, now + interval);
		assert!(saved().get(&fixed_peer).unwrap().anchor);
		// Nothing changed by the next interval: not saved again.
		fs::remove_file(&path).unwrap();
		timer.tick(&mut due, now + 2 * interval);
		assert!(!path.exists());
		// A save that fails (something in the temporary file's way) is
		// logged, and the file stays as it was.
		fs::create_dir(&tmp).unwrap();
		peers
			.lock()
			.unwrap()
			.address_book_mut()
			.connected(SocketAddrV4::new(Ipv4Addr::LOCALHOST, 20_102), now);
		timer.tick(&mut due, now + 3 * interval);
		assert!(!path.exists());
		let failed = format!(
			"couldn't save the address book: peers file '{}': it's a directory",
			tmp.display()
		);
		assert_eq!(logged(&dir), std::slice::from_ref(&failed));
		// Again at the next interval, though nothing changed; held back from
		// the log, so it doesn't fill up, and counted.
		timer.tick(&mut due, now + 4 * interval);
		assert_eq!(logged(&dir), [failed]);
		assert_eq!(timer.stats.totals().held, 1);
		// Once the way is clear, the next interval saves it.
		fs::remove_dir(&tmp).unwrap();
		timer.tick(&mut due, now + 5 * interval);
		assert_eq!(saved().len(), 2);
		let _ = fs::remove_dir_all(dir);
	}

	/// Poisons the peer table's lock, by panicking in a thread holding it:
	/// whoever takes it after that panics too, so taking it can't go
	/// unnoticed.
	fn poison(peers: &Arc<Mutex<Peers>>) {
		let poisoner = Arc::clone(peers);
		let _ = thread::spawn(move || {
			let _guard = poisoner.lock().unwrap();
			panic!("poisoning the peer table's lock");
		})
		.join();
		assert!(peers.is_poisoned());
	}

	/// Whether `f` panicked (on the poisoned lock).
	fn panics(f: impl FnOnce()) -> bool {
		std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).is_err()
	}

	#[test]
	fn the_dialer_introduces_us_to_an_address_from_the_book() {
		let dir = temp_dir("timer_dials");
		let (target, target_addr) = socket();
		let now = Instant::now();
		let (mut timer, peers) = timer(&dir, &[], true, now);
		peers
			.lock()
			.unwrap()
			.address_book_mut()
			.learned(target_addr, now);
		let mut due = Vec::with_capacity(16);
		let mut buf = [0u8; MAX_PACKET_SIZE];
		// An introduction at once, then again after 1 and 2 seconds.
		let mut challenges = Vec::new();
		for t in [0, 1, 3] {
			timer.tick(&mut due, now + Duration::from_secs(t));
			let (len, _) = target.recv_from(&mut buf).unwrap();
			assert_eq!(len, HELLO_SIZE);
			let header = Header::parse(&buf[..len]).unwrap();
			assert_eq!(header.kind, Type::Hello);
			assert_eq!(hello_echo(&buf[..len]), Some(NO_ECHO));
			challenges.push(header.id);
		}
		// One random challenge for the dial.
		assert!(challenges.iter().all(|&c| c == challenges[0]));
		// No answer: given up on.
		timer.tick(&mut due, now + Duration::from_secs(7));
		let log = logged(&dir);
		assert!(log.contains(&format!("dialing {target_addr}")), "{log:?}");
		assert!(
			log.contains(&format!(
				"gave up dialing {target_addr}: no answer to 3 introductions"
			)),
			"{log:?}"
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn the_dialer_looks_again_as_soon_as_addresses_arrive() {
		let dir = temp_dir("timer_dial_news");
		let now = Instant::now();
		let (_p1, p1_addr) = socket();
		let (t1, t1_addr) = socket();
		let (t2, t2_addr) = socket();
		let (mut timer, peers) = timer(&dir, &[(p1_addr, [1; 16])], false, now);
		let mut due = Vec::with_capacity(16);
		// An empty book: the dialer finds nothing, so would wait DIAL_IDLE.
		timer.tick(&mut due, now);
		// The fixed peer answers, is asked for addresses, and lists two.
		let t = now + Duration::from_secs(1);
		peers
			.lock()
			.unwrap()
			.on_hello(p1_addr, [0xEE; 16], [1; 16], Cookie::Echoed(false), now);
		timer.tick(&mut due, t);
		assert!(due.contains(&Due::GetPeers {
			to: p1_addr,
			id: [0xEE; 16]
		}));
		let seen = SocketAddrV4::new(Ipv4Addr::new(192, 0, 2, 99), 9);
		peers
			.lock()
			.unwrap()
			.on_peers(
				&p1_addr,
				[0xEE; 16],
				seen,
				[t1_addr, t2_addr].into_iter(),
				t,
			)
			.unwrap();
		// The next tick dials both (short of --enough-peers: at once).
		timer.tick(&mut due, now + Duration::from_secs(2));
		let mut buf = [0u8; MAX_PACKET_SIZE];
		for target in [&t1, &t2] {
			target
				.set_read_timeout(Some(Duration::from_millis(200)))
				.unwrap();
			let (len, _) = target.recv_from(&mut buf).unwrap();
			assert_eq!(Header::parse(&buf[..len]).unwrap().kind, Type::Hello);
		}
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn short_of_enough_peers_the_dialer_dials_enough_at_once() {
		let dir = temp_dir("timer_dial_burst");
		let now = Instant::now();
		let secs = Duration::from_secs;
		let local = |port| SocketAddrV4::new(Ipv4Addr::LOCALHOST, port);
		let limits = Limits {
			max_peers: 64,
			max_outbound: 16,
			enough_peers: 8,
			..LIMITS
		};
		let seeds = [local(24_001), local(24_002)];
		let (mut timer, peers) = timer_with(&dir, &[], &seeds, &[], limits, false, now);
		let mut due = Vec::with_capacity(peers.lock().unwrap().max_due());
		let dialing = |timer: &Timer| timer.stats.connections().dialing;
		// An empty book: the seeds are dialed at once, and nothing else.
		timer.tick(&mut due, now);
		assert_eq!(dialing(&timer), 2);
		// Addresses arrive (as from a seed's PEERS): 8 dialed at once, the
		// seeds not counted among them...
		{
			let mut peers = peers.lock().unwrap();
			for n in 0..20 {
				peers.address_book_mut().learned(local(25_000 + n), now);
			}
		}
		timer.stats.learned(20);
		timer.tick(&mut due, now + secs(1));
		assert_eq!(dialing(&timer), 2 + 8);
		// ...then one a tick, up to --max-outbound-peers.
		timer.tick(&mut due, now + secs(2));
		assert_eq!(dialing(&timer), 2 + 9);
		timer.tick(&mut due, now + secs(3));
		assert_eq!(dialing(&timer), 2 + 10);
		// Fixed peers still being introduced to count among the 8.
		let fixed_peers: Vec<_> = (1..=3u8)
			.map(|n| (local(26_000 + u16::from(n)), [n; 16]))
			.collect();
		let book: Vec<_> = (0..20).map(|n| local(27_000 + n)).collect();
		let (mut timer, peers) = timer_with(&dir, &fixed_peers, &[], &book, limits, false, now);
		let mut due = Vec::with_capacity(peers.lock().unwrap().max_due());
		timer.tick(&mut due, now);
		assert_eq!(timer.stats.connections().introducing, 3);
		assert_eq!(dialing(&timer), 5);
		// Fewer slots than that: as many as there's room for; and when the
		// dials are given up on (none answer), they're replaced at the next
		// tick, not after an idle wait.
		let small = Limits {
			max_outbound: 4,
			..limits
		};
		let (mut timer, peers) = timer_with(&dir, &[], &[], &book, small, false, now);
		let mut due = Vec::with_capacity(peers.lock().unwrap().max_due());
		for s in 0..=7 {
			timer.tick(&mut due, now + secs(s));
			assert_eq!(dialing(&timer), if s < 7 { 4 } else { 0 }, "tick {s}");
		}
		timer.tick(&mut due, now + secs(8));
		assert_eq!(dialing(&timer), 4);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_dial_that_finds_nothing_does_not_end_the_burst() {
		let dir = temp_dir("timer_dial_misses");
		let now = Instant::now();
		let limits = Limits {
			max_peers: 64,
			max_outbound: 16,
			enough_peers: 8,
			..LIMITS
		};
		// A tenth of the book can be dialed; the rest was just tried. So a
		// dial's 16 picks find something about 4 times in 5, and a burst
		// starts about 6.5 of its 8; if the first miss ended it, 3.5.
		let started = (0..20).map(|_| {
			let (mut timer, peers) = timer_with(&dir, &[], &[], &[], limits, false, now);
			for n in 0..200 {
				let addr = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 28_000 + n);
				let mut peers = peers.lock().unwrap();
				peers.address_book_mut().learned(addr, now);
				if n % 10 != 0 {
					peers.address_book_mut().attempted(&addr, now);
				}
			}
			timer.dial(&peers, now);
			timer.stats.connections().dialing
		});
		let started: usize = started.sum();
		assert!(started >= 100, "{started} in 20 bursts");
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn the_dialer_takes_no_lock_without_room_or_while_idle() {
		let dir = temp_dir("timer_dial_lock");
		let now = Instant::now();
		// Nothing to dial: having looked, it waits before looking again.
		let (mut idle, peers) = timer(&dir, &[], false, now);
		idle.dial(&peers, now);
		poison(&peers);
		idle.dial(&peers, now + DIAL_IDLE - Duration::from_secs(1));
		assert!(panics(|| idle.dial(&peers, now + DIAL_IDLE)));
		// Unless addresses arrive: then it looks at once, and only once.
		let (mut idle, peers) = timer(&dir, &[], false, now);
		idle.dial(&peers, now);
		poison(&peers);
		idle.stats.learned(1);
		assert!(panics(|| idle.dial(&peers, now + Duration::from_secs(1))));
		idle.dial(&peers, now + Duration::from_secs(2));
		// The fixed peers fill the outbound slots: it never looks.
		let fixed_peers: Vec<_> = (1..=4u8)
			.map(|n| {
				(
					SocketAddrV4::new(Ipv4Addr::LOCALHOST, 21_000 + u16::from(n)),
					[n; 16],
				)
			})
			.collect();
		let (mut full, peers) = timer(&dir, &fixed_peers, false, now);
		poison(&peers);
		full.dial(&peers, now);
		full.dial(&peers, now + DIAL_IDLE);
		full.stats.learned(1);
		full.dial(&peers, now + DIAL_IDLE);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn the_shared_addresses_are_picked_each_check_and_only_then() {
		let dir = temp_dir("timer_shares");
		let now = Instant::now();
		let (mut timer, peers) = timer(&dir, &[], false, now);
		let addr = SocketAddrV4::new(Ipv4Addr::new(203, 0, 113, 5), 3737);
		peers
			.lock()
			.unwrap()
			.address_book_mut()
			.connected(addr, now);
		timer.share_addresses(&peers, now);
		assert_eq!(peers.lock().unwrap().shared(), [addr]);
		poison(&peers);
		timer.share_addresses(&peers, now + SHARE_CHECK - Duration::from_secs(1));
		assert!(panics(|| timer.share_addresses(&peers, now + SHARE_CHECK)));
		let _ = fs::remove_dir_all(dir);
	}

	/// The addresses in the next `ANNOUNCE` `socket` gets, skipping other
	/// packets, or `None` if none comes soon.
	/// The first `ANNOUNCE` among what `timer` has sent to `socket`.
	fn next_announce(timer: &Timer, socket: &UdpSocket) -> Option<Vec<SocketAddrV4>> {
		sent(timer, socket).into_iter().find_map(|packet| {
			let header = Header::parse(&packet).unwrap();
			(header.kind == Type::Announce)
				.then(|| packet::announced_addresses(&packet).unwrap().collect())
		})
	}

	#[test]
	fn queued_addresses_are_announced_in_batches() {
		let dir = temp_dir("timer_announces");
		let now = Instant::now();
		let (p1, p1_addr) = socket();
		let (p2, p2_addr) = socket();
		let fixed_peers = [(p1_addr, [1; 16]), (p2_addr, [2; 16])];
		let (mut timer, peers) = timer(&dir, &fixed_peers, false, now);
		// Both fixed peers answer: nothing to announce (connecting
		// announces nothing).
		for (addr, id) in fixed_peers {
			let mut peers = peers.lock().unwrap();
			peers.on_hello(addr, [0xEE; 16], id, Cookie::Echoed(false), now);
			peers.settle(&addr, now);
		}
		let mut due = Vec::with_capacity(16);
		timer.tick(&mut due, now);
		assert_eq!(timer.stats.queued_announcements(), 0);
		// Three new addresses from p1: the first batch goes at once, to p2
		// only (they came from p1)...
		let local = |port| SocketAddrV4::new(Ipv4Addr::LOCALHOST, port);
		let three = [local(5001), local(5002), local(5003)];
		let our_id = peers.lock().unwrap().our_id(&p1_addr).unwrap();
		let t = now + Duration::from_secs(1);
		peers
			.lock()
			.unwrap()
			.on_announce(&p1_addr, our_id, three.into_iter(), t)
			.unwrap();
		timer.tick(&mut due, t);
		assert_eq!(next_announce(&timer, &p2), Some(three.to_vec()));
		assert_eq!(next_announce(&timer, &p1), None);
		// ...the next waits for 30 seconds after it.
		let two = [local(5004), local(5005)];
		peers
			.lock()
			.unwrap()
			.on_announce(&p1_addr, our_id, two.into_iter(), t)
			.unwrap();
		timer.tick(&mut due, t + Duration::from_secs(1));
		assert_eq!(next_announce(&timer, &p2), None);
		let n = allocations_during(|| {
			timer.tick(&mut due, t + ANNOUNCE_EVERY);
		});
		assert_eq!(n, 0);
		assert_eq!(next_announce(&timer, &p2), Some(two.to_vec()));
		// Ten waiting: at once.
		let ten: Vec<_> = (6001..=6010).map(local).collect();
		let later = now + ANNOUNCE_EVERY + Duration::from_secs(100);
		peers
			.lock()
			.unwrap()
			.on_announce(&p1_addr, our_id, ten.iter().copied(), later)
			.unwrap();
		timer.tick(&mut due, later + Duration::from_secs(1));
		assert_eq!(next_announce(&timer, &p2), Some(ten));
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_peer_is_never_sent_its_own_address_or_ones_it_sent() {
		let a = |n| SocketAddrV4::new(Ipv4Addr::new(203, 0, 113, n), 3737);
		// a(1) learned from a(2), a(2)'s own (it connected), a(3) from a(4).
		let batch = [(a(1), a(2)), (a(2), a(2)), (a(3), a(4))];
		let mut out = [a(0); MAX_ANNOUNCED];
		let n = addresses_for(a(2), &batch, &mut out);
		assert_eq!(out[..n], [a(3)]);
		let n = addresses_for(a(3), &batch, &mut out);
		assert_eq!(out[..n], [a(1), a(2)]);
		let n = addresses_for(a(9), &batch, &mut out);
		assert_eq!(out[..n], [a(1), a(2), a(3)]);
	}

	#[test]
	fn the_announce_job_takes_no_lock_until_a_batch_is_due() {
		let dir = temp_dir("timer_announce_lock");
		let now = Instant::now();
		let (mut timer, peers) = timer(&dir, &[], false, now);
		poison(&peers);
		// Nothing queued.
		timer.announce(&peers, now);
		// One queued: the first batch goes at once.
		timer.stats.set_queued_announcements(1);
		assert!(panics(|| timer.announce(&peers, now)));
		// Then a batch waits for 30 seconds, or 10 queued.
		timer.announce(&peers, now + ANNOUNCE_EVERY - Duration::from_secs(1));
		assert!(panics(|| timer.announce(&peers, now + ANNOUNCE_EVERY)));
		let soon = now + ANNOUNCE_EVERY + Duration::from_secs(1);
		timer.stats.set_queued_announcements(9);
		timer.announce(&peers, soon);
		timer.stats.set_queued_announcements(10);
		assert!(panics(|| timer.announce(&peers, soon)));
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn our_address_goes_to_each_peer_once_connected() {
		let dir = temp_dir("timer_advertises");
		let now = Instant::now();
		let (p1, p1_addr) = socket();
		let (p2, p2_addr) = socket();
		let fixed_peers = [(p1_addr, [1; 16]), (p2_addr, [2; 16])];
		let (mut timer, peers) = timer(&dir, &fixed_peers, true, now);
		let external = SocketAddrV4::new(Ipv4Addr::new(203, 0, 113, 77), 3737);
		peers.lock().unwrap().set_external(external);
		let mut due = Vec::with_capacity(16);
		// Nobody to tell yet: introductions only.
		timer.tick(&mut due, now);
		assert!(!due.iter().any(|d| matches!(d, Due::Advertise { .. })));
		// Both answer: each is told our address, carrying its challenge to
		// us, and not again the next tick.
		for (addr, id) in fixed_peers {
			peers
				.lock()
				.unwrap()
				.on_hello(addr, [0xEE; 16], id, Cookie::Echoed(false), now);
		}
		timer.tick(&mut due, now + Duration::from_secs(1));
		let mut buf = [0u8; MAX_PACKET_SIZE];
		for p in [&p1, &p2] {
			p.set_read_timeout(Some(Duration::from_millis(200)))
				.unwrap();
			let ours = loop {
				let (len, _) = p.recv_from(&mut buf).unwrap();
				let header = Header::parse(&buf[..len]).unwrap();
				if header.kind == Type::Announce {
					assert_eq!(header.id, [0xEE; 16]);
					break packet::announced_addresses(&buf[..len])
						.unwrap()
						.collect::<Vec<_>>();
				}
			};
			assert_eq!(ours, [external]);
		}
		timer.tick(&mut due, now + Duration::from_secs(2));
		assert!(!due.iter().any(|d| matches!(d, Due::Advertise { .. })));
		for to in [p1_addr, p2_addr] {
			let line = format!("advertised our address {external} to {to}");
			assert!(logged(&dir).contains(&line), "{line}");
		}
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn check_ins_keep_a_seed_at_one_every_ten_seconds() {
		let secs = Duration::from_secs;
		// n nodes, each every n gaps over s seeds: each seed, one a gap.
		for (nodes, seeds) in [(12, 2), (256, 2), (10_000, 2), (10_000, 16), (30, 3)] {
			let every = check_in_interval(nodes, seeds);
			let each_seed = every * u32::try_from(seeds).unwrap() / u32::try_from(nodes).unwrap();
			assert_eq!(each_seed, CHECK_IN_GAP, "{nodes} {seeds}");
		}
		// 256 nodes, 2 seeds: about every 21 minutes; 10,000, about 14 hours.
		assert_eq!(check_in_interval(256, 2), secs(1280));
		assert_eq!(check_in_interval(10_000, 2), secs(50_000));
		// The first networks that check in, of 9 to 11: each a minute.
		assert_eq!(check_in_interval(9, 2), MIN_CHECK_IN);
		assert_eq!(check_in_interval(11, 2), MIN_CHECK_IN);
		assert_eq!(check_in_interval(0, 2), MIN_CHECK_IN);
		assert_eq!(check_in_interval(10, 0), secs(100));
		assert_eq!(check_in_interval(1_000_000, 2), MAX_CHECK_IN);
		assert_eq!(check_in_interval(usize::MAX, 16), MAX_CHECK_IN);
		// On average, the interval: from half of it to half as much again.
		let every = Duration::from_secs(1000);
		assert_eq!(spread(every, 0), Duration::from_secs(500));
		assert_eq!(spread(every, 1 << 63), every);
		let most = spread(every, u64::MAX);
		assert!(most > Duration::from_millis(1_499_999) && most <= Duration::from_secs(1500));
	}

	/// A timer with a seed, and a fixed peer that's enough: connected at
	/// `now`; with our address `--external`, if `external`.
	fn checking_in(
		dir: &std::path::Path,
		check_in: CheckIn,
		external: bool,
		now: Instant,
	) -> (Timer, Arc<Mutex<Peers>>, UdpSocket, SocketAddrV4) {
		let (seed_socket, seed) = socket();
		let (_f, fixed) = socket();
		let limits = Limits {
			enough_peers: 1,
			..LIMITS
		};
		let (timer, peers) = timer_with(dir, &[(fixed, [1; 16])], &[seed], &[], limits, true, now);
		let timer = timer.with_check_in(check_in);
		{
			let mut peers = peers.lock().unwrap();
			if external {
				peers.set_external(SocketAddrV4::new(Ipv4Addr::LOCALHOST, 3737));
			}
			peers.on_hello(fixed, [0xDD; 16], [1; 16], Cookie::Echoed(false), now);
			peers.settle(&fixed, now);
		}
		(timer, peers, seed_socket, seed)
	}

	fn kinds(timer: &Timer, socket: &UdpSocket) -> Vec<Type> {
		let packets = sent(timer, socket);
		packets
			.iter()
			.map(|p| Header::parse(p).unwrap().kind)
			.collect()
	}

	#[test]
	fn a_check_in_tells_a_seed_our_address_and_lets_it_go() {
		let dir = temp_dir("timer_check_in");
		let now = Instant::now();
		let (mut timer, peers, seed_socket, seed) = checking_in(&dir, CheckIn::Auto, true, now);
		let mut due = Vec::with_capacity(16);
		// Enough peers: the first check-in is due within MIN_CHECK_IN.
		timer.tick(&mut due, now);
		assert!(timer.next_check_in.unwrap() <= now + MIN_CHECK_IN);
		// Here, long after there were enough peers, so the seed waits to be
		// told from when it's dialed.
		let first = now + Duration::from_secs(5 * 60);
		timer.next_check_in = Some(first);
		timer.tick(&mut due, first - Duration::from_millis(1));
		assert_eq!(timer.stats.seeds_active(), 0);
		timer.tick(&mut due, first);
		assert_eq!(timer.stats.seeds_active(), 1);
		assert!(kinds(&timer, &seed_socket).contains(&Type::Hello));
		let line = format!("checking in with seed {seed}");
		assert!(logged(&dir).contains(&line), "{line}");
		// The next a random time around the interval: as the book has
		// tried next to nothing, MIN_CHECK_IN.
		let next = timer.next_check_in.unwrap();
		assert!(next >= first + MIN_CHECK_IN / 2 && next <= first + MIN_CHECK_IN * 3 / 2);
		// The seed answers, and is told our address; then it's let go.
		let id = peers.lock().unwrap().our_id(&seed).unwrap();
		(peers.lock().unwrap()).on_hello(seed, [0xEE; 16], id, Cookie::Echoed(false), first);
		timer.tick(&mut due, first + Duration::from_secs(1));
		assert_eq!(timer.stats.seeds_active(), 1);
		assert!(kinds(&timer, &seed_socket).contains(&Type::Announce));
		timer.tick(&mut due, first + Duration::from_secs(2));
		assert_eq!(timer.stats.seeds_active(), 0);
		// Told in the same tick, with its challenge, so it frees our slot.
		let goodbye = sent(&timer, &seed_socket);
		let goodbye = goodbye.iter().map(|p| Header::parse(p).unwrap());
		let goodbye: Vec<_> = goodbye.map(|h| (h.kind, h.id)).collect();
		assert_eq!(goodbye, [(Type::Goodbye, [0xEE; 16])]);
		// Nothing more until the next is due.
		timer.tick(&mut due, next - Duration::from_millis(1));
		assert_eq!(timer.stats.seeds_active(), 0);
		timer.tick(&mut due, next);
		assert_eq!(timer.stats.seeds_active(), 1);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn check_ins_every_so_often_or_never() {
		let dir = temp_dir("timer_check_in_never");
		let now = Instant::now();
		let (mut timer, _peers, seed_socket, _) = checking_in(&dir, CheckIn::Never, true, now);
		let mut due = Vec::with_capacity(16);
		// (Within DEAD_AFTER, before the fixed peer is dropped as silent.)
		for minutes in [0, 5, 10, 15] {
			timer.tick(&mut due, now + Duration::from_secs(minutes * 60));
		}
		assert_eq!(timer.stats.seeds_active(), 0);
		assert!(!kinds(&timer, &seed_socket).contains(&Type::Hello));
		let every = Duration::from_secs(3 * 60 * 60);
		let (mut timer, _peers, _seed_socket, _) =
			checking_in(&dir, CheckIn::Every(every), true, now);
		timer.tick(&mut due, now);
		let first = timer.next_check_in.unwrap();
		assert!(first <= now + MIN_CHECK_IN);
		// One shorter than MIN_CHECK_IN: the first within it, too. (Each a
		// random time: of 20, all within half of MIN_CHECK_IN.)
		let soon = MIN_CHECK_IN / 2;
		for _ in 0..20 {
			let (mut timer, _peers, _seed_socket, _) =
				checking_in(&dir, CheckIn::Every(soon), true, now);
			timer.tick(&mut due, now);
			assert!(timer.next_check_in.unwrap() <= now + soon);
		}
		timer.tick(&mut due, first);
		assert_eq!(timer.stats.seeds_active(), 1);
		let next = timer.next_check_in.unwrap();
		assert!(next >= first + every / 2 && next <= first + every * 3 / 2);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn the_more_tried_addresses_the_rarer_the_check_ins() {
		let dir = temp_dir("timer_check_in_rarer");
		let now = Instant::now();
		let (mut timer, peers, _seed_socket, _) = checking_in(&dir, CheckIn::Auto, true, now);
		for n in 0..200u16 {
			let addr = SocketAddrV4::new(
				Ipv4Addr::new(203, 0, (n / 100) as u8, (n % 100) as u8),
				3737,
			);
			peers
				.lock()
				.unwrap()
				.address_book_mut()
				.connected(addr, now);
		}
		let tried = peers.lock().unwrap().address_book().tried_count();
		assert!(tried >= 100, "{tried}");
		timer.next_check_in = Some(now);
		timer.check_in(&peers, now);
		// 1 seed: on average 10 seconds times the tried addresses.
		let every = check_in_interval(tried, 1);
		assert_eq!(every, CHECK_IN_GAP * tried as u32);
		assert!(every > MIN_CHECK_IN * 10);
		let next = timer.next_check_in.unwrap();
		assert!(next >= now + every / 2 && next <= now + every * 3 / 2);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn the_check_in_takes_no_lock_until_one_is_due() {
		let dir = temp_dir("timer_check_in_lock");
		let now = Instant::now();
		let (mut timer, peers, _seed_socket, _) = checking_in(&dir, CheckIn::Auto, true, now);
		timer.check_in(&peers, now);
		let first = timer.next_check_in.unwrap();
		poison(&peers);
		if first > now {
			timer.check_in(&peers, first - Duration::from_millis(1));
		}
		assert!(panics(|| timer.check_in(&peers, first)));
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn seeds_wait_a_minute_from_each_time_there_are_enough() {
		// Enough, then short a while, then enough again: the minute the
		// seeds wait to be told our address starts over.
		let dir = temp_dir("timer_seeds_again");
		let now = Instant::now();
		let (mut timer, peers, _seed_socket, seed) = checking_in(&dir, CheckIn::Never, false, now);
		let mut due = Vec::with_capacity(16);
		timer.limits.enough_peers = 2;
		timer.tick(&mut due, now);
		let id = peers.lock().unwrap().our_id(&seed).unwrap();
		(peers.lock().unwrap()).on_hello(seed, [0xEE; 16], id, Cookie::Echoed(false), now);
		timer.limits.enough_peers = 1;
		timer.tick(&mut due, now + Duration::from_secs(1));
		assert_eq!(timer.stats.seeds_connected(), 1);
		timer.limits.enough_peers = 2;
		timer.tick(&mut due, now + Duration::from_secs(10));
		timer.limits.enough_peers = 1;
		let again = now + Duration::from_secs(120);
		timer.tick(&mut due, again);
		assert_eq!(timer.stats.seeds_connected(), 1);
		timer.tick(&mut due, again + SEED_DELAY);
		assert_eq!(timer.stats.seeds_active(), 0);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn seeds_are_dialed_at_once_when_the_book_is_empty() {
		let dir = temp_dir("timer_seeds_at_once");
		let now = Instant::now();
		let (s1, s1_addr) = socket();
		let (s2, s2_addr) = socket();
		let (mut timer, peers) = timer_with(&dir, &[], &[s1_addr, s2_addr], &[], LIMITS, true, now);
		let mut due = Vec::with_capacity(16);
		timer.tick(&mut due, now);
		let mut buf = [0u8; MAX_PACKET_SIZE];
		for s in [&s1, &s2] {
			let (len, _) = s.recv_from(&mut buf).unwrap();
			assert_eq!(Header::parse(&buf[..len]).unwrap().kind, Type::Hello);
		}
		assert_eq!(timer.stats.seeds_active(), 2);
		assert!(logged(&dir).contains(&"dialing 2 seeds: 0 other outbound peers".to_string()));
		drop(peers);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn with_addresses_in_the_book_seeds_wait_a_minute_short_of_peers() {
		let dir = temp_dir("timer_seeds_wait");
		let now = Instant::now();
		let seed = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 23_001);
		let known = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 23_002);
		let (mut timer, _peers) = timer_with(&dir, &[], &[seed], &[known], LIMITS, false, now);
		let mut due = Vec::with_capacity(16);
		timer.tick(&mut due, now);
		assert_eq!(timer.stats.seeds_active(), 0);
		timer.tick(&mut due, now + SEED_DELAY - Duration::from_secs(1));
		assert_eq!(timer.stats.seeds_active(), 0);
		timer.tick(&mut due, now + SEED_DELAY);
		assert_eq!(timer.stats.seeds_active(), 1);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn seeds_are_let_go_once_there_are_enough_other_peers() {
		let dir = temp_dir("timer_seeds_go");
		let now = Instant::now();
		let (_s, seed) = socket();
		let (_f, fixed) = socket();
		let limits = Limits {
			enough_peers: 1,
			..LIMITS
		};
		let (mut timer, peers) =
			timer_with(&dir, &[(fixed, [1; 16])], &[seed], &[], limits, true, now);
		let mut due = Vec::with_capacity(16);
		// The seed is dialed, and answers: still short of other peers.
		timer.tick(&mut due, now);
		let seed_id = peers.lock().unwrap().our_id(&seed).unwrap();
		peers
			.lock()
			.unwrap()
			.on_hello(seed, [0xEE; 16], seed_id, Cookie::Echoed(false), now);
		timer.tick(&mut due, now + Duration::from_secs(1));
		assert_eq!(timer.stats.seeds_connected(), 1);
		// The fixed peer answers: one other, which is enough.
		peers
			.lock()
			.unwrap()
			.on_hello(fixed, [0xDD; 16], [1; 16], Cookie::Echoed(false), now);
		// Once it has taken us as a peer, that is.
		timer.tick(&mut due, now + Duration::from_secs(2));
		assert_eq!(timer.stats.seeds_active(), 1);
		peers.lock().unwrap().settle(&fixed, now);
		// But we don't know our address yet, to tell the seed: it waits for
		// it, a minute at most.
		let enough = now + Duration::from_secs(3);
		timer.tick(&mut due, enough);
		timer.tick(&mut due, enough + SEED_DELAY - Duration::from_secs(1));
		assert_eq!(timer.stats.seeds_active(), 1);
		assert!(!logged(&dir).iter().any(|line| line.contains("let go of")));
		timer.tick(&mut due, enough + SEED_DELAY);
		assert_eq!(timer.stats.seeds_active(), 0);
		assert!(peers.lock().unwrap().state(&seed).is_none());
		assert!(logged(&dir).contains(&"let go of 1 seeds: 1 other outbound peers".to_string()));
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_seed_is_let_go_once_it_is_told_our_address() {
		let dir = temp_dir("timer_seeds_told");
		let now = Instant::now();
		let (seed_socket, seed) = socket();
		let (_f, fixed) = socket();
		let limits = Limits {
			enough_peers: 1,
			..LIMITS
		};
		let (mut timer, peers) =
			timer_with(&dir, &[(fixed, [1; 16])], &[seed], &[], limits, true, now);
		let external = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 3737);
		peers.lock().unwrap().set_external(external);
		let mut due = Vec::with_capacity(16);
		timer.tick(&mut due, now);
		let seed_id = peers.lock().unwrap().our_id(&seed).unwrap();
		let answered = |at| {
			let mut peers = peers.lock().unwrap();
			peers.on_hello(seed, [0xEE; 16], seed_id, Cookie::Echoed(false), at);
			peers.on_hello(fixed, [0xDD; 16], [1; 16], Cookie::Echoed(false), at);
			peers.settle(&fixed, at);
		};
		// Enough peers, and the seed told our address, in the same tick: it
		// stays until the next, when it's been told.
		answered(now);
		timer.tick(&mut due, now + Duration::from_secs(1));
		assert_eq!(timer.stats.seeds_active(), 1);
		let told = sent(&timer, &seed_socket)
			.iter()
			.any(|packet| Header::parse(packet).unwrap().kind == Type::Announce);
		assert!(told);
		timer.tick(&mut due, now + Duration::from_secs(2));
		assert_eq!(timer.stats.seeds_active(), 0);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn the_seed_job_takes_no_lock_until_there_is_something_to_do() {
		let dir = temp_dir("timer_seeds_lock");
		let now = Instant::now();
		let seed = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 23_011);
		let known = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 23_012);
		// No seeds.
		let (mut none, peers) = timer(&dir, &[], false, now);
		poison(&peers);
		none.use_seeds(&peers, now);
		// Short of peers, but not for a minute yet.
		let (mut short, peers) = timer_with(&dir, &[], &[seed], &[known], LIMITS, false, now);
		poison(&peers);
		short.use_seeds(&peers, now);
		short.use_seeds(&peers, now + SEED_DELAY - Duration::from_secs(1));
		assert!(panics(|| short.use_seeds(&peers, now + SEED_DELAY)));
		// Every seed already dialed.
		let (mut all, peers) = timer_with(&dir, &[], &[seed], &[], LIMITS, false, now);
		all.use_seeds(&peers, now);
		poison(&peers);
		all.use_seeds(&peers, now + SEED_DELAY * 2);
		// Enough peers, and no seeds to let go.
		let limits = Limits {
			enough_peers: 0,
			..LIMITS
		};
		let (mut enough, peers) = timer_with(&dir, &[], &[seed], &[], limits, false, now);
		poison(&peers);
		enough.use_seeds(&peers, now);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn the_address_book_takes_no_lock_until_it_is_due() {
		let dir = temp_dir("timer_book_lock");
		let now = Instant::now();
		let (mut timer, peers) = timer(&dir, &[], false, now);
		poison(&peers);
		// Every tick before the interval is up: no lock.
		let interval = NodeConfig::DEFAULT_PEERS_WRITE_INTERVAL;
		for s in 0..interval.as_secs() {
			timer.save_address_book(&peers, now + Duration::from_secs(s));
		}
		// Once it's due, it locks.
		assert!(panics(|| timer.save_address_book(&peers, now + interval)));
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_tick_after_the_server_is_gone_does_nothing() {
		let dir = temp_dir("timer_gone");
		let (fixed_peer, fixed_peer_addr) = socket();
		let now = Instant::now();
		let (mut timer, peers) = timer(&dir, &[(fixed_peer_addr, [5; 16])], true, now);
		drop(peers);
		let mut due = Vec::with_capacity(16);
		assert!(!timer.tick(&mut due, now));
		// Nothing sent, nothing logged.
		assert!(sent(&timer, &fixed_peer).is_empty());
		assert!(logged(&dir).is_empty());
		let _ = fs::remove_dir_all(dir);
	}

	/// See `peers::tests::audit`.
	#[test]
	fn audit_peers_that_only_answer_introductions_do_not_replace_the_seeds() {
		let dir = temp_dir("audit_phantoms");
		let now = Instant::now();
		let (_seed_socket, seed) = socket();
		let sockets: Vec<_> = (0..8).map(|_| socket()).collect();
		let book: Vec<_> = sockets.iter().map(|s| s.1).collect();
		let limits = Limits {
			max_peers: 64,
			max_outbound: 16,
			..LIMITS
		};
		let (mut timer, peers) = timer_with(&dir, &[], &[seed], &[], limits, false, now);
		let answer = |addr| {
			let mut peers = peers.lock().unwrap();
			let id = peers.our_id(&addr).unwrap();
			peers.on_hello(addr, [0xEE; 16], id, Cookie::Echoed(false), now)
		};
		let mut due = Vec::with_capacity(64);
		// An empty book: the seed is dialed, and answers.
		timer.tick(&mut due, now);
		answer(seed);
		for &addr in &book {
			peers.lock().unwrap().address_book_mut().learned(addr, now);
		}
		timer.stats.learned(book.len());
		// The 8 it listed answer our introductions, as a full node does, but
		// not the GET_PEERS that follow: they never took us as a peer.
		let mut at = now + Duration::from_secs(1);
		timer.tick(&mut due, at);
		for &addr in &book {
			answer(addr);
		}
		for _ in 0..10 {
			at += Duration::from_secs(1);
			timer.tick(&mut due, at);
		}
		assert_eq!(timer.stats.seeds_connected(), 1, "the seed was let go");
		let _ = fs::remove_dir_all(dir);
	}
}
