//! The timer thread. See `docs/protocol.md`, "Timer thread".
//!
//! Once a second it locks the peer table, collects what's due (introductions
//! to resend, `PING`s for quiet peers), unlocks, and sends. It also expires
//! unfinished handshakes and drops dead peers, inside the same short lock.
//! Sending only copies packets into the OS's socket buffer, so it doesn't
//! hold the thread up.
//!
//! It sends through its own copy of the listening socket, so packets come
//! from the node's real address and port, where replies must go.
//!
//! No logging yet: how threads share the log is still to be decided, so
//! failed sends are ignored for now.

use crate::packet::{self, Header, NO_ECHO, Type};
use crate::peers::{Due, Peers};
use std::net::UdpSocket;
#[cfg(test)]
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

pub const TICK: Duration = Duration::from_secs(1);

/// Starts the timer thread. It runs until the process exits (shutdown is
/// crash-only).
#[cfg(not(test))]
pub fn spawn(socket: UdpSocket, peers: Arc<Mutex<Peers>>) {
	thread::spawn(move || run(socket, peers, || false));
}

/// Unit tests only: like the normal `spawn`, but the thread exits at its next
/// tick once `stop` is set.
#[cfg(test)]
pub fn spawn(socket: UdpSocket, peers: Arc<Mutex<Peers>>, stop: Arc<AtomicBool>) {
	thread::spawn(move || run(socket, peers, || stop.load(Ordering::Acquire)));
}

fn run(socket: UdpSocket, peers: Arc<Mutex<Peers>>, stopped: impl Fn() -> bool) {
	// The only allocation: room for every packet one tick can send.
	let mut due = Vec::with_capacity(peers.lock().unwrap().max_entries());
	while !stopped() {
		tick(&socket, &peers, &mut due, Instant::now());
		thread::sleep(TICK);
	}
}

/// One tick: lock, collect, unlock, then send.
fn tick(socket: &UdpSocket, peers: &Mutex<Peers>, due: &mut Vec<Due>, now: Instant) {
	due.clear();
	peers.lock().unwrap().due(now, due);
	for packet in due.iter() {
		// Errors are ignored until this thread can log; see the module docs.
		let _ = match *packet {
			Due::Hello { to, id } => socket.send_to(&packet::hello(id, NO_ECHO), to),
			Due::Ping { to, id } => socket.send_to(&Header::single(Type::Ping, id).to_bytes(), to),
		};
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::packet::{HELLO_SIZE, hello_echo};
	use crate::test_support::allocations_during;
	use std::net::{Ipv4Addr, SocketAddr, SocketAddrV4};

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

	#[test]
	fn a_tick_sends_what_is_due_from_the_given_socket() {
		let (timer_socket, timer_addr) = socket();
		let (seed, seed_addr) = socket();
		let now = Instant::now();
		let peers = Mutex::new(Peers::new(8, [(seed_addr, [5; 16])].into_iter(), now));
		let mut due = Vec::with_capacity(8);
		tick(&timer_socket, &peers, &mut due, now);
		let mut buf = [0u8; 100];
		let (len, from) = seed.recv_from(&mut buf).unwrap();
		assert_eq!(from, SocketAddr::V4(timer_addr));
		assert_eq!(len, HELLO_SIZE);
		let header = Header::parse(&buf[..len]).unwrap();
		assert_eq!((header.kind, header.id), (Type::Hello, [5; 16]));
		assert_eq!(hello_echo(&buf[..len]), Some(NO_ECHO));
		// Not due again for another second.
		tick(&timer_socket, &peers, &mut due, now);
		assert!(due.is_empty());
	}

	#[test]
	fn a_tick_does_not_allocate() {
		let (timer_socket, _) = socket();
		let seeds: Vec<_> = (1..=4u8)
			.map(|n| {
				(
					SocketAddrV4::new(Ipv4Addr::LOCALHOST, 40_000 + u16::from(n)),
					[n; 16],
				)
			})
			.collect();
		let now = Instant::now();
		let peers = Mutex::new(Peers::new(8, seeds.into_iter(), now));
		let mut due = Vec::with_capacity(peers.lock().unwrap().max_entries());
		// Warm up once, in case the platform's mutex sets itself up lazily.
		tick(&timer_socket, &peers, &mut due, now);
		let n = allocations_during(|| {
			for s in 1..=100 {
				tick(
					&timer_socket,
					&peers,
					&mut due,
					now + Duration::from_secs(s * 61),
				);
			}
		});
		assert_eq!(n, 0);
	}

	#[test]
	fn stops_when_told_to_in_tests() {
		let (timer_socket, _) = socket();
		let peers = Arc::new(Mutex::new(Peers::new(8, [].into_iter(), Instant::now())));
		let stop = Arc::new(AtomicBool::new(true));
		// With `stop` already set, the thread exits without a tick, dropping
		// its handle on the table.
		spawn(timer_socket, Arc::clone(&peers), stop);
		let deadline = Instant::now() + Duration::from_secs(5);
		while Arc::strong_count(&peers) > 1 {
			assert!(Instant::now() < deadline, "timer thread didn't stop");
			thread::sleep(Duration::from_millis(1));
		}
	}
}
