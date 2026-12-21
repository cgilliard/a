//! The timer thread. See `docs/protocol.md`, "Timer thread".
//!
//! Once a second it locks the peer table, collects what's due (introductions
//! to resend, `PING`s to send) along with what it dropped or expired,
//! unlocks, then sends and logs. Sending only copies packets into the OS's
//! socket buffer, so it doesn't hold the thread up.
//!
//! It sends through its own copy of the listening socket, so packets come
//! from the node's real address and port, where replies must go. It logs to
//! the main log, which is sync, through its own clone of the logger.

use crate::error::{Code, Error};
use crate::logger::{ERROR_INTERVAL, Logger, Throttle};
use crate::packet::{self, Header, NO_ECHO, Type};
use crate::peers::{DEAD_AFTER, Due, HANDSHAKE_TIMEOUT, Peers};
use crate::units::Span;
use std::net::{SocketAddrV4, UdpSocket};
#[cfg(test)]
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

pub const TICK: Duration = Duration::from_secs(1);

/// Everything the timer thread uses.
pub struct Timer {
	/// A copy of the listening socket.
	socket: UdpSocket,
	peers: Arc<Mutex<Peers>>,
	/// A clone of the main log's logger.
	logger: Logger,
	/// With `--debug`, every packet sent, every dropped peer and every
	/// expired handshake is logged, to the main log and stderr.
	debug: bool,
	/// Failed sends are logged at most once per `ERROR_INTERVAL`.
	send_errors: Throttle,
}

impl Timer {
	pub fn new(socket: UdpSocket, peers: Arc<Mutex<Peers>>, logger: Logger, debug: bool) -> Self {
		Self {
			socket,
			peers,
			logger,
			debug,
			send_errors: Throttle::new(ERROR_INTERVAL),
		}
	}

	/// Starts the timer thread. It runs until the process exits (shutdown is
	/// crash-only).
	#[cfg(not(test))]
	pub fn spawn(self) {
		thread::spawn(move || self.run(|| false));
	}

	/// Unit tests only: like the normal `spawn`, but the thread exits at its
	/// next tick once `stop` is set.
	#[cfg(test)]
	pub fn spawn(self, stop: Arc<AtomicBool>) {
		thread::spawn(move || self.run(|| stop.load(Ordering::Acquire)));
	}

	fn run(mut self, stopped: impl Fn() -> bool) {
		// The only allocation: room for everything one tick can produce.
		let mut due = Vec::with_capacity(self.peers.lock().unwrap().max_due());
		while !stopped() {
			self.tick(&mut due, Instant::now());
			thread::sleep(TICK);
		}
	}

	/// One tick: lock, collect, unlock, then send and log.
	fn tick(&mut self, due: &mut Vec<Due>, now: Instant) {
		due.clear();
		self.peers.lock().unwrap().due(now, due);
		for &item in due.iter() {
			match item {
				Due::Hello { to, id } => self.send(&packet::hello(id, NO_ECHO), Type::Hello, to),
				Due::Ping { to, id } => {
					let ping = Header::single(Type::Ping, id).to_bytes();
					self.send(&ping, Type::Ping, to);
				}
				Due::Dropped { peer, seed } if self.debug => self.logger.log_all(format_args!(
					"dropped peer {peer}: nothing heard from it in {}{}",
					Span(DEAD_AFTER),
					if seed { "; introducing again" } else { "" }
				)),
				Due::Dropped { .. } => {}
				Due::Expired { peer } if self.debug => self.logger.log_all(format_args!(
					"forgot handshake with {peer}: no final HELLO within {}",
					Span(HANDSHAKE_TIMEOUT)
				)),
				Due::Expired { .. } => {}
			}
		}
	}

	fn send(&mut self, packet: &[u8], kind: Type, to: SocketAddrV4) {
		match self.socket.send_to(packet, to) {
			Ok(_) => {
				if self.debug {
					self.logger.log_all(format_args!("sent {kind} to {to}"));
				}
			}
			Err(e) => {
				// Checked first, so a held-back error doesn't even create an
				// `Error` (which can allocate).
				if let Some(held_back) = self.send_errors.check(Instant::now()) {
					let error = Error::new(Code::UnknownIOError {
						kind: e.kind(),
						errno: e.raw_os_error(),
					});
					self.logger
						.log(format_args!("send to {to} failed: {error}{held_back}"));
				}
			}
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::logger::LogConfig;
	use crate::packet::{HELLO_SIZE, hello_echo};
	use crate::test_support::{allocations_during, temp_dir};
	use std::fs;
	use std::net::{Ipv4Addr, SocketAddr};
	use std::path::Path;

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

	/// A timer with `seeds`, logging to `dir/main.log`.
	fn timer(dir: &Path, seeds: &[(SocketAddrV4, [u8; 16])], debug: bool, now: Instant) -> Timer {
		let config = LogConfig {
			path: Some(dir.join("main.log")),
			..LogConfig::default()
		};
		Timer::new(
			socket().0,
			Arc::new(Mutex::new(Peers::new(8, seeds.iter().copied(), now))),
			Logger::without_stderr(config).unwrap(),
			debug,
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
		let mut timer = timer(&dir, &[(seed_addr, [5; 16])], true, now);
		let SocketAddr::V4(timer_addr) = timer.socket.local_addr().unwrap() else {
			unreachable!()
		};
		let mut due = Vec::with_capacity(16);
		timer.tick(&mut due, now);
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
	fn drops_and_expiries_are_logged_only_with_debug() {
		let dir = temp_dir("timer_logs");
		let (_seed_socket, seed) = socket();
		let stranger = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 9);
		let now = Instant::now();
		let mut timer = timer(&dir, &[(seed, [5; 16])], false, now);
		// The seed answers our introduction, and a stranger introduces itself
		// but never finishes.
		let handshakes = |timer: &Timer, at| {
			let mut peers = timer.peers.lock().unwrap();
			peers.on_hello(seed, [6; 16], [5; 16], [0; 16], at);
			assert!(peers.is_connected(&seed));
			peers.on_hello(stranger, [7; 16], NO_ECHO, [8; 16], at);
		};
		handshakes(&timer, now);
		let mut due = Vec::with_capacity(16);
		// Without --debug, the expired handshake and the dropped seed happen,
		// but nothing is logged.
		timer.tick(&mut due, now + HANDSHAKE_TIMEOUT);
		assert_eq!(due, [Due::Expired { peer: stranger }]);
		timer.tick(&mut due, now + DEAD_AFTER);
		assert!(due.contains(&Due::Dropped {
			peer: seed,
			seed: true
		}));
		assert!(logged(&dir).is_empty());
		// With it, both are, along with the new introduction to the seed.
		timer.debug = true;
		let later = now + DEAD_AFTER;
		handshakes(&timer, later);
		timer.tick(&mut due, later + HANDSHAKE_TIMEOUT);
		timer.tick(&mut due, later + DEAD_AFTER);
		assert_eq!(
			logged(&dir),
			[
				format!("forgot handshake with {stranger}: no final HELLO within 5 sec"),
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
			let mut timer = timer(&dir, &seeds, debug, now);
			let mut due = Vec::with_capacity(timer.peers.lock().unwrap().max_due());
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
	fn stops_when_told_to_in_tests() {
		let dir = temp_dir("timer_stops");
		let timer = timer(&dir, &[], false, Instant::now());
		let peers = Arc::clone(&timer.peers);
		let stop = Arc::new(AtomicBool::new(true));
		// With `stop` already set, the thread exits without a tick, dropping
		// its handle on the table.
		timer.spawn(stop);
		let deadline = Instant::now() + Duration::from_secs(5);
		while Arc::strong_count(&peers) > 1 {
			assert!(Instant::now() < deadline, "timer thread didn't stop");
			thread::sleep(Duration::from_millis(1));
		}
		let _ = fs::remove_dir_all(dir);
	}
}
