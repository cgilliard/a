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
	/// Where the address book is saved, and how often.
	book: BookFile,
	/// Failed saves are logged at most once per `ERROR_INTERVAL`.
	book_errors: Throttle,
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
			book,
			book_errors: Throttle::new(ERROR_INTERVAL),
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

	/// One tick: each of the timer's jobs, in turn. Returns false, doing
	/// nothing, if the server is gone.
	fn tick(&mut self, due: &mut Vec<Due>, now: Instant) -> bool {
		// One atomic operation: a strong handle, just for this tick.
		let Some(peers) = self.peers.upgrade() else {
			return false;
		};
		self.maintain_connections(&peers, due, now);
		self.save_address_book(&peers, now);
		true
	}

	/// Introductions to resend, `PING`s to send (the pinger's on schedule,
	/// the ponger's probes) and silent peers to drop: collected into `due`
	/// under the lock, then sent and logged after unlocking.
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
	use crate::address_book::{self, AddressBook};
	use crate::config::NodeConfig;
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
		let max_file_size = peers.lock().unwrap().address_book().max_file_size();
		let book = BookFile::new(
			dir.join("peers.dat"),
			max_file_size,
			NodeConfig::DEFAULT_PEERS_WRITE_INTERVAL,
			now,
		);
		(
			Timer::new(socket().0, &peers, logger, debug, rng, stats, book),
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
	fn saves_the_address_book_each_interval_if_it_changed() {
		let dir = temp_dir("timer_saves_book");
		let now = Instant::now();
		let seed = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 40_101);
		let (mut timer, peers) = timer(&dir, &[(seed, [1; 16])], false, now);
		let path = dir.join("peers.dat");
		let tmp = address_book::tmp_path(&path);
		let interval = NodeConfig::DEFAULT_PEERS_WRITE_INTERVAL;
		let connect = |addr: SocketAddrV4, id| {
			let mut peers = peers.lock().unwrap();
			peers.on_hello(addr, [0xEE; 16], id, Cookie::Echoed(false), now);
		};
		let saved = || {
			let mut book = AddressBook::new(8, now);
			address_book::load(&mut book, &path).unwrap();
			book
		};
		let mut due = Vec::with_capacity(16);
		connect(seed, [1; 16]);
		// Not until the interval is up.
		timer.tick(&mut due, now + interval - Duration::from_secs(1));
		assert!(!path.exists());
		timer.tick(&mut due, now + interval);
		assert!(saved().get(&seed).unwrap().anchor);
		// Nothing changed by the next interval: not saved again.
		fs::remove_file(&path).unwrap();
		timer.tick(&mut due, now + 2 * interval);
		assert!(!path.exists());
		// A save that fails (something in the temporary file's way) is
		// logged, and the file stays as it was.
		fs::create_dir(&tmp).unwrap();
		peers.lock().unwrap().address_book_mut().connected(
			SocketAddrV4::new(Ipv4Addr::LOCALHOST, 40_102),
			false,
			now,
		);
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

	#[test]
	fn the_address_book_takes_no_lock_until_it_is_due() {
		let dir = temp_dir("timer_book_lock");
		let now = Instant::now();
		let (mut timer, peers) = timer(&dir, &[], false, now);
		// Poisoned by a thread that panicked holding it: whoever takes the
		// lock now panics too, so taking it can't go unnoticed.
		let poisoner = Arc::clone(&peers);
		let _ = thread::spawn(move || {
			let _guard = poisoner.lock().unwrap();
			panic!("poisoning the peer table's lock");
		})
		.join();
		assert!(peers.is_poisoned());
		// Every tick before the interval is up: no lock.
		let interval = NodeConfig::DEFAULT_PEERS_WRITE_INTERVAL;
		for s in 0..interval.as_secs() {
			timer.save_address_book(&peers, now + Duration::from_secs(s));
		}
		// Once it's due, it locks.
		let save = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
			timer.save_address_book(&peers, now + interval);
		}));
		assert!(save.is_err());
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
