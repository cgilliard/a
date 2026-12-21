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
//! It runs as long as its server exists: it holds only a weak handle on the
//! peer table, and exits at the first tick after the server (the table's
//! owner) is gone. In a node, that's never, since shutdown is crash-only; in
//! unit tests, it's soon after each test's server is dropped.

use crate::error::{Code, Error};
use crate::logger::{ERROR_INTERVAL, Logger, Throttle};
use crate::packet::{self, NO_ECHO, NONCE_SIZE, Type};
use crate::peers::{DEAD_AFTER, Due, Peers};
use crate::rand::Rng;
use crate::stats::Counters;
use crate::units::Span;
use std::io;
use std::net::{SocketAddrV4, UdpSocket};
use std::sync::{Arc, Mutex, Weak};
use std::thread;
use std::time::{Duration, Instant};

pub const TICK: Duration = Duration::from_secs(1);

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
}

impl Timer {
	pub fn new(
		socket: UdpSocket,
		peers: &Arc<Mutex<Peers>>,
		logger: Logger,
		debug: bool,
		rng: Rng,
		stats: Arc<Counters>,
	) -> Self {
		let max_pings = peers.lock().unwrap().max_pings();
		Self {
			socket,
			peers: Arc::downgrade(peers),
			logger,
			debug,
			send_errors: Throttle::new(ERROR_INTERVAL),
			interval: TICK,
			rng,
			nonces: Vec::with_capacity(max_pings),
			stats,
		}
	}

	/// Starts the timer thread. It runs until the server that owns the peer
	/// table is gone (in a node, until the process is killed).
	pub fn spawn(self) -> thread::JoinHandle<()> {
		thread::spawn(move || self.run())
	}

	fn run(mut self) {
		let Some(peers) = self.peers.upgrade() else {
			return;
		};
		// The only allocation: room for everything one tick can produce.
		let mut due = Vec::with_capacity(peers.lock().unwrap().max_due());
		drop(peers);
		while self.tick(&mut due, Instant::now()) {
			thread::sleep(self.interval);
		}
	}

	/// One tick: lock, collect, unlock, then send and log. Returns false,
	/// doing nothing, if the server is gone.
	fn tick(&mut self, due: &mut Vec<Due>, now: Instant) -> bool {
		// One atomic operation: a strong handle, just for this tick.
		let Some(peers) = self.peers.upgrade() else {
			return false;
		};
		// Replace the nonces the last tick used, before locking.
		while self.nonces.len() < self.nonces.capacity() {
			self.nonces.push(self.rng.bytes());
		}
		due.clear();
		peers.lock().unwrap().due(now, due, &mut self.nonces);
		drop(peers);
		for &item in due.iter() {
			match item {
				Due::Hello { to, id } => self.send(&packet::hello(id, NO_ECHO), Type::Hello, to),
				Due::Ping { to, id, nonce } => {
					self.send(&packet::ping(id, nonce), Type::Ping, to);
				}
				Due::Dropped { peer, seed } => {
					self.stats.peer_drop();
					if self.debug {
						self.logger.log_all(format_args!(
							"dropped peer {peer}: nothing heard from it in {}{}",
							Span(DEAD_AFTER),
							if seed { "; introducing again" } else { "" }
						));
					}
				}
			}
		}
		true
	}

	fn send(&mut self, packet: &[u8], kind: Type, to: SocketAddrV4) {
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

#[cfg(test)]
mod tests {
	use super::*;
	use crate::logger::LogConfig;
	use crate::packet::{HELLO_SIZE, Header, PING_SIZE, hello_echo};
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
	};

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

	/// A timer with `seeds`, logging to `dir/main.log`, and the peer table it
	/// works on, standing in for the server that owns it.
	fn timer(
		dir: &Path,
		seeds: &[(SocketAddrV4, [u8; 16])],
		debug: bool,
		now: Instant,
	) -> (Timer, Arc<Mutex<Peers>>) {
		let config = LogConfig {
			path: Some(dir.join("main.log")),
			..LogConfig::default()
		};
		let stats = Arc::default();
		let peers = Arc::new(Mutex::new(Peers::new(
			LIMITS,
			seeds.iter().copied(),
			now,
			&stats,
		)));
		let logger = Logger::without_stderr(config).unwrap();
		let rng = Rng::new().unwrap();
		(
			Timer::new(socket().0, &peers, logger, debug, rng, stats),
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
		let (seed, seed_addr) = socket();
		let now = Instant::now();
		let (mut timer, _peers) = timer(&dir, &[(seed_addr, [5; 16])], true, now);
		let SocketAddr::V4(timer_addr) = timer.socket.local_addr().unwrap() else {
			unreachable!()
		};
		let mut due = Vec::with_capacity(16);
		assert!(timer.tick(&mut due, now));
		let mut buf = [0u8; 100];
		let (len, from) = seed.recv_from(&mut buf).unwrap();
		assert_eq!(from, SocketAddr::V4(timer_addr));
		assert_eq!(len, HELLO_SIZE);
		let header = Header::parse(&buf[..len]).unwrap();
		assert_eq!((header.kind, header.id), (Type::Hello, [5; 16]));
		assert_eq!(hello_echo(&buf[..len]), Some(NO_ECHO));
		assert_eq!(logged(&dir), [format!("sent HELLO to {seed_addr}")]);
		// Not due again for another second.
		timer.tick(&mut due, now);
		assert!(due.is_empty());
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn pings_carry_a_fresh_nonce() {
		let dir = temp_dir("timer_nonces");
		let (seed, seed_addr) = socket();
		let now = Instant::now();
		let (mut timer, peers) = timer(&dir, &[(seed_addr, [5; 16])], false, now);
		// The seed answers our introduction; its challenge is bigger, so we
		// ping it.
		peers
			.lock()
			.unwrap()
			.on_hello(seed_addr, [6; 16], [5; 16], Cookie::Echoed(false), now);
		let mut due = Vec::with_capacity(16);
		let mut nonces = Vec::new();
		for n in 1..=3 {
			timer.tick(&mut due, now + PING_AFTER * n);
			let mut buf = [0u8; 100];
			let (len, _) = seed.recv_from(&mut buf).unwrap();
			assert_eq!(len, PING_SIZE);
			let header = Header::parse(&buf[..len]).unwrap();
			assert_eq!((header.kind, header.id), (Type::Ping, [6; 16]));
			nonces.push(packet::nonce(&buf[..len]).unwrap());
		}
		assert!(nonces[0] != nonces[1] && nonces[1] != nonces[2]);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn drops_are_logged_only_with_debug() {
		let dir = temp_dir("timer_logs");
		let (_seed_socket, seed) = socket();
		let now = Instant::now();
		let (mut timer, peers) = timer(&dir, &[(seed, [5; 16])], false, now);
		// The seed answers our introduction: connected.
		let connect = |at| {
			let mut peers = peers.lock().unwrap();
			peers.on_hello(seed, [6; 16], [5; 16], Cookie::Echoed(false), at);
			assert!(peers.is_connected(&seed));
		};
		connect(now);
		let mut due = Vec::with_capacity(16);
		// Without --debug, the seed is dropped, but nothing is logged.
		timer.tick(&mut due, now + DEAD_AFTER);
		assert!(due.contains(&Due::Dropped {
			peer: seed,
			seed: true
		}));
		assert!(logged(&dir).is_empty());
		// With it, the drop is, along with the new introduction to the seed.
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
					"dropped peer {seed}: nothing heard from it in {}; introducing again",
					Span(DEAD_AFTER)
				),
				format!("sent HELLO to {seed}"),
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
		let seeds: Vec<_> = (1..=4u8)
			.map(|n| {
				let addr = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 40_000 + u16::from(n));
				(addr, [n; 16])
			})
			.collect();
		let now = Instant::now();
		for debug in [false, true] {
			let (mut timer, peers) = timer(&dir, &seeds, debug, now);
			// Two seeds answer, so the timer PINGs them (their challenges are
			// bigger) with nonces from its pool; the others keep being
			// introduced to.
			for &(addr, id) in &seeds[..2] {
				let mut peers = peers.lock().unwrap();
				peers.on_hello(addr, [0xEE; 16], id, Cookie::Echoed(false), now);
				assert!(peers.is_connected(&addr));
			}
			let mut due = Vec::with_capacity(peers.lock().unwrap().max_due());
			// Warm up once, in case the platform's mutex sets itself up lazily.
			timer.tick(&mut due, now);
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
	fn runs_while_the_server_exists_and_exits_once_it_is_gone() {
		let dir = temp_dir("timer_exits");
		let (seed, seed_addr) = socket();
		let (mut timer, peers) = timer(&dir, &[(seed_addr, [5; 16])], false, Instant::now());
		// So the test doesn't wait a whole second for the next tick.
		timer.interval = Duration::from_millis(5);
		let thread = timer.spawn();
		// Running: its first tick introduces us to the seed.
		let mut buf = [0u8; 100];
		seed.recv_from(&mut buf).unwrap();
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
	fn a_tick_after_the_server_is_gone_does_nothing() {
		let dir = temp_dir("timer_gone");
		let (seed, seed_addr) = socket();
		let now = Instant::now();
		let (mut timer, peers) = timer(&dir, &[(seed_addr, [5; 16])], true, now);
		drop(peers);
		let mut due = Vec::with_capacity(16);
		assert!(!timer.tick(&mut due, now));
		// Nothing sent, nothing logged.
		seed.set_nonblocking(true).unwrap();
		assert!(seed.recv_from(&mut [0u8; 100]).is_err());
		assert!(logged(&dir).is_empty());
		let _ = fs::remove_dir_all(dir);
	}
}
