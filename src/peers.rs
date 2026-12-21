//! The peer table: who we're connected to or shaking hands with. See
//! `docs/protocol.md`, "Connecting (HELLO)".
//!
//! The reader and the timer thread share it behind one `Mutex`. Everything
//! here is bookkeeping that takes nanoseconds: no system calls, allocation,
//! logging or random numbers, so the lock is never held for long. Callers
//! send whatever a call returns after unlocking. The current time is passed
//! in, so tests can use a made-up clock.

use crate::packet::NO_ECHO;
use std::collections::HashMap;
use std::net::SocketAddrV4;
use std::time::{Duration, Instant};

/// How long an introduction we answered may wait for its final HELLO before
/// it's forgotten. Answers are never resent, so a forged introduction gets
/// exactly one packet back, the same size as itself.
pub const HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(5);

/// Introductions are resent after 1, 2, 4, ... seconds, up to this.
pub const MAX_RETRY_INTERVAL: Duration = Duration::from_secs(60);

/// A connected peer we haven't heard from for this long gets a `PING`, and
/// another each time this passes without an answer.
pub const PING_AFTER: Duration = Duration::from_secs(15);

/// A connected peer we haven't heard from for this long is dropped (a seed
/// is introduced to again). Three unanswered `PING`s.
pub const DEAD_AFTER: Duration = Duration::from_secs(60);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
	/// We sent an introduction and wait for an answer echoing our ID.
	Introducing,
	/// We answered their introduction and wait for their final HELLO echoing
	/// our ID.
	Answered,
	/// Each side has echoed the other's ID, so both addresses are real.
	Connected,
}

struct Peer {
	state: State,
	/// Given with `--peer`: introduced to until it answers, and again
	/// whenever it drops. Never forgotten.
	seed: bool,
	/// Our random challenge to this peer, chosen when the entry is created. A
	/// HELLO answering us must echo it, and a `PONG` must carry it (our
	/// `PING`s use it as their ID).
	id: [u8; 16],
	/// When `state` began.
	since: Instant,
	/// The last proof that the peer is there: completing the handshake, or a
	/// `PONG` carrying our ID.
	last_verified: Instant,
	/// The last introduction or `PING` sent in this state.
	last_sent: Option<Instant>,
	/// Introductions sent in this state, for the backoff.
	attempts: u32,
}

/// What the reader does after a HELLO.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HelloOutcome {
	/// A HELLO to send back: our ID and the echo.
	pub reply: Option<([u8; 16], [u8; 16])>,
	pub event: HelloEvent,
}

/// What a HELLO did, for debug logging.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HelloEvent {
	/// An introduction, answered.
	Answered,
	/// The handshake completed.
	Connected,
	/// A repeat of a final HELLO from a connected peer.
	AlreadyConnected,
	/// Ignored, for this reason.
	Dropped(&'static str),
}

/// A packet the timer thread sends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Due {
	/// An introduction: a HELLO with this ID and `NO_ECHO`.
	Hello {
		to: SocketAddrV4,
		id: [u8; 16],
	},
	Ping {
		to: SocketAddrV4,
		id: [u8; 16],
	},
}

pub struct Peers {
	map: HashMap<SocketAddrV4, Peer>,
	max_peers: usize,
	/// Entries in `State::Connected`; at most `max_peers`.
	connected: usize,
	/// Entries in the other states. Introductions from strangers are refused
	/// once this reaches `max_peers`, so a flood of them can never push out
	/// connected peers. Seeds count here but aren't limited by it.
	handshaking: usize,
	/// The most entries there can be: `max_peers` connected, plus
	/// `max_peers` handshaking or all the seeds, whichever is more.
	max_entries: usize,
}

impl Peers {
	/// A table allowing `max_peers` connected peers, with the `--peer`
	/// addresses (each with a random ID) waiting to be introduced to.
	///
	/// Allocates once, here. The map gets room for twice `max_entries`: std's
	/// `HashMap` reorganizes in place, without allocating, as long as it's at
	/// most half full, so adding and removing entries never allocates.
	pub fn new(
		max_peers: usize,
		seeds: impl ExactSizeIterator<Item = (SocketAddrV4, [u8; 16])>,
		now: Instant,
	) -> Self {
		let max_entries = max_peers + max_peers.max(seeds.len());
		let mut map = HashMap::with_capacity(2 * max_entries);
		for (addr, id) in seeds {
			map.insert(
				addr,
				Peer {
					state: State::Introducing,
					seed: true,
					id,
					since: now,
					last_verified: now,
					last_sent: None,
					attempts: 0,
				},
			);
		}
		Self {
			handshaking: map.len(),
			map,
			max_peers,
			connected: 0,
			max_entries,
		}
	}

	/// The most packets one `due` call can produce: one per entry.
	pub fn max_entries(&self) -> usize {
		self.max_entries
	}

	pub fn is_connected(&self, addr: &SocketAddrV4) -> bool {
		self.map
			.get(addr)
			.is_some_and(|p| p.state == State::Connected)
	}

	pub fn state(&self, addr: &SocketAddrV4) -> Option<State> {
		self.map.get(addr).map(|p| p.state)
	}

	/// Handles a HELLO from `from` carrying `id` and `echo`. `fresh_id` is a
	/// new random ID, used if this starts a new entry.
	///
	/// - An introduction (`echo` is `NO_ECHO`) is answered with a HELLO
	///   echoing `id`. It never changes an existing entry, so a forged one
	///   can't disconnect a peer or stall a handshake; from a stranger, it
	///   starts an `Answered` entry, if there's room.
	/// - A HELLO echoing our ID proves the sender's address. It completes the
	///   handshake, if there's room. If we were introducing, the HELLO is the
	///   answer to our introduction and also carries a challenge for us, so we
	///   send the final HELLO echoing it.
	/// - Anything else is dropped.
	pub fn on_hello(
		&mut self,
		from: SocketAddrV4,
		id: [u8; 16],
		echo: [u8; 16],
		fresh_id: [u8; 16],
		now: Instant,
	) -> HelloOutcome {
		if echo == NO_ECHO {
			if let Some(peer) = self.map.get(&from) {
				return outcome(Some((peer.id, id)), HelloEvent::Answered);
			}
			if self.handshaking >= self.max_peers {
				return dropped("too many handshakes");
			}
			self.map.insert(
				from,
				Peer {
					state: State::Answered,
					seed: false,
					id: fresh_id,
					since: now,
					last_verified: now,
					last_sent: None,
					attempts: 0,
				},
			);
			self.handshaking += 1;
			return outcome(Some((fresh_id, id)), HelloEvent::Answered);
		}
		let Some(peer) = self.map.get_mut(&from) else {
			return dropped("unexpected answer");
		};
		if echo != peer.id {
			return dropped("echo doesn't match");
		}
		match peer.state {
			State::Connected => {
				peer.last_verified = now;
				outcome(None, HelloEvent::AlreadyConnected)
			}
			State::Answered | State::Introducing if self.connected >= self.max_peers => {
				// No room. Forget a stranger; a seed keeps retrying.
				if peer.state == State::Answered {
					self.map.remove(&from);
					self.handshaking -= 1;
				}
				dropped("too many peers")
			}
			State::Answered | State::Introducing => {
				let introducing = peer.state == State::Introducing;
				move_to(
					peer,
					State::Connected,
					now,
					&mut self.connected,
					&mut self.handshaking,
				);
				let reply = introducing.then_some((peer.id, id));
				outcome(reply, HelloEvent::Connected)
			}
		}
	}

	/// Handles a `PONG`: if it's from a connected peer and carries our ID, the
	/// peer is still there. Returns whether it counted.
	pub fn on_pong(&mut self, from: &SocketAddrV4, id: [u8; 16], now: Instant) -> bool {
		match self.map.get_mut(from) {
			Some(peer) if peer.state == State::Connected && peer.id == id => {
				peer.last_verified = now;
				true
			}
			_ => false,
		}
	}

	/// The timer's work, once a second: adds to `out` the introductions and
	/// `PING`s that are due, forgets handshakes we answered that weren't
	/// completed in `HANDSHAKE_TIMEOUT`, and drops connected peers not heard
	/// from in `DEAD_AFTER` (introducing to seeds again). Adds at most
	/// `max_entries` packets, so `out` never grows if it has that capacity.
	pub fn due(&mut self, now: Instant, out: &mut Vec<Due>) {
		let connected = &mut self.connected;
		let handshaking = &mut self.handshaking;
		self.map.retain(|&to, peer| match peer.state {
			State::Introducing => {
				let wait = retry_interval(peer.attempts);
				if peer
					.last_sent
					.is_none_or(|t| now.saturating_duration_since(t) >= wait)
				{
					out.push(Due::Hello { to, id: peer.id });
					peer.last_sent = Some(now);
					peer.attempts = peer.attempts.saturating_add(1);
				}
				true
			}
			// Never a seed: seeds are always in the table, and introductions
			// don't change existing entries.
			State::Answered => {
				let expired = now.saturating_duration_since(peer.since) >= HANDSHAKE_TIMEOUT;
				if expired {
					*handshaking -= 1;
				}
				!expired
			}
			State::Connected => {
				let quiet = now.saturating_duration_since(peer.last_verified);
				if quiet >= DEAD_AFTER {
					if !peer.seed {
						*connected -= 1;
						return false;
					}
					move_to(peer, State::Introducing, now, connected, handshaking);
					out.push(Due::Hello { to, id: peer.id });
					peer.last_sent = Some(now);
					peer.attempts = 1;
				} else if quiet >= PING_AFTER
					&& peer
						.last_sent
						.is_none_or(|t| now.saturating_duration_since(t) >= PING_AFTER)
				{
					out.push(Due::Ping { to, id: peer.id });
					peer.last_sent = Some(now);
				}
				true
			}
		});
	}

	/// Unit tests only: (connected, handshaking).
	#[cfg(test)]
	fn counts(&self) -> (usize, usize) {
		(self.connected, self.handshaking)
	}
}

/// How long to wait after the `attempts`-th introduction before the next:
/// 1, 2, 4, ... seconds, up to `MAX_RETRY_INTERVAL`.
fn retry_interval(attempts: u32) -> Duration {
	let doubling = Duration::from_secs(1 << attempts.saturating_sub(1).min(6));
	doubling.min(MAX_RETRY_INTERVAL)
}

/// Moves `peer` to `state`, keeping the counts right.
fn move_to(
	peer: &mut Peer,
	state: State,
	now: Instant,
	connected: &mut usize,
	handshaking: &mut usize,
) {
	match peer.state {
		State::Connected => *connected -= 1,
		_ => *handshaking -= 1,
	}
	match state {
		State::Connected => *connected += 1,
		_ => *handshaking += 1,
	}
	peer.state = state;
	peer.since = now;
	peer.last_sent = None;
	peer.attempts = 0;
	if state == State::Connected {
		peer.last_verified = now;
	}
}

fn outcome(reply: Option<([u8; 16], [u8; 16])>, event: HelloEvent) -> HelloOutcome {
	HelloOutcome { reply, event }
}

fn dropped(reason: &'static str) -> HelloOutcome {
	outcome(None, HelloEvent::Dropped(reason))
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::allocations_during;
	use std::net::Ipv4Addr;

	const A: SocketAddrV4 = SocketAddrV4::new(Ipv4Addr::new(10, 0, 0, 1), 3737);
	const B: SocketAddrV4 = SocketAddrV4::new(Ipv4Addr::new(10, 0, 0, 2), 3737);
	const C: SocketAddrV4 = SocketAddrV4::new(Ipv4Addr::new(10, 0, 0, 3), 3737);

	fn secs(s: u64) -> Duration {
		Duration::from_secs(s)
	}

	fn table(max_peers: usize, seeds: &[(SocketAddrV4, [u8; 16])], now: Instant) -> Peers {
		Peers::new(max_peers, seeds.iter().copied(), now)
	}

	fn due(peers: &mut Peers, now: Instant) -> Vec<Due> {
		let mut out = Vec::new();
		peers.due(now, &mut out);
		out
	}

	fn answered(reply: ([u8; 16], [u8; 16])) -> HelloOutcome {
		outcome(Some(reply), HelloEvent::Answered)
	}

	/// Connects `a` (with `b` as a seed, ID `a_id`) and `b` (ID `b_id` for
	/// `a`) with the three HELLOs, checking each step.
	fn handshake(a: &mut Peers, b: &mut Peers, a_id: [u8; 16], b_id: [u8; 16], now: Instant) {
		// Other seeds may be introduced to as well, in any order.
		assert!(due(a, now).contains(&Due::Hello { to: B, id: a_id }));
		// 1. A → B: introduction. B answers with its own ID, echoing A's.
		assert_eq!(
			b.on_hello(A, a_id, NO_ECHO, b_id, now),
			answered((b_id, a_id))
		);
		assert_eq!(b.state(&A), Some(State::Answered));
		// 2. B → A: the answer proves B's address; A sends the final HELLO.
		assert_eq!(
			a.on_hello(B, b_id, a_id, [0xFF; 16], now),
			outcome(Some((a_id, b_id)), HelloEvent::Connected)
		);
		assert!(a.is_connected(&B));
		// 3. A → B: the final HELLO proves A's address. No reply.
		assert_eq!(
			b.on_hello(A, a_id, b_id, [0xFF; 16], now),
			outcome(None, HelloEvent::Connected)
		);
		assert!(b.is_connected(&A));
	}

	#[test]
	fn three_hellos_connect_both_sides() {
		let now = Instant::now();
		let mut a = table(8, &[(B, [1; 16])], now);
		let mut b = table(8, &[], now);
		assert_eq!(a.counts(), (0, 1));
		handshake(&mut a, &mut b, [1; 16], [2; 16], now);
		assert_eq!(a.counts(), (1, 0));
		assert_eq!(b.counts(), (1, 0));
		// A repeated final HELLO changes nothing.
		assert_eq!(
			b.on_hello(A, [1; 16], [2; 16], [0xFF; 16], now),
			outcome(None, HelloEvent::AlreadyConnected)
		);
	}

	#[test]
	fn both_sides_introducing_at_once_also_connects() {
		let now = Instant::now();
		let mut a = table(8, &[(B, [1; 16])], now);
		let mut b = table(8, &[(A, [2; 16])], now);
		// The introductions cross; each is answered, without changing state.
		assert_eq!(
			b.on_hello(A, [1; 16], NO_ECHO, [0xFF; 16], now),
			answered(([2; 16], [1; 16]))
		);
		assert_eq!(
			a.on_hello(B, [2; 16], NO_ECHO, [0xFF; 16], now),
			answered(([1; 16], [2; 16]))
		);
		assert_eq!(a.state(&B), Some(State::Introducing));
		// Each answer completes one side, which sends a final HELLO.
		let a_final = a.on_hello(B, [2; 16], [1; 16], [0xFF; 16], now);
		assert_eq!(
			a_final,
			outcome(Some(([1; 16], [2; 16])), HelloEvent::Connected)
		);
		let b_final = b.on_hello(A, [1; 16], [2; 16], [0xFF; 16], now);
		assert_eq!(
			b_final,
			outcome(Some(([2; 16], [1; 16])), HelloEvent::Connected)
		);
		// The final HELLOs arrive at peers that are already connected.
		assert_eq!(
			a.on_hello(B, [2; 16], [1; 16], [0xFF; 16], now).event,
			HelloEvent::AlreadyConnected
		);
		assert_eq!(
			b.on_hello(A, [1; 16], [2; 16], [0xFF; 16], now).event,
			HelloEvent::AlreadyConnected
		);
		assert_eq!((a.counts(), b.counts()), ((1, 0), (1, 0)));
	}

	#[test]
	fn forged_introductions_change_nothing() {
		let now = Instant::now();
		let mut a = table(8, &[(B, [1; 16]), (C, [3; 16])], now);
		let mut b = table(8, &[], now);
		handshake(&mut a, &mut b, [1; 16], [2; 16], now);
		// Someone claiming to be B, or C, introduces themselves to A. The
		// answers go to the real B and C, and nothing else changes.
		assert_eq!(
			a.on_hello(B, [9; 16], NO_ECHO, [0xFF; 16], now),
			answered(([1; 16], [9; 16]))
		);
		assert_eq!(
			a.on_hello(C, [9; 16], NO_ECHO, [0xFF; 16], now),
			answered(([3; 16], [9; 16]))
		);
		assert!(a.is_connected(&B));
		assert_eq!(a.state(&C), Some(State::Introducing));
		assert_eq!(a.counts(), (1, 1));
	}

	#[test]
	fn answers_that_dont_echo_our_id_are_dropped() {
		let now = Instant::now();
		let mut a = table(8, &[(B, [1; 16])], now);
		// From a stranger, or with the wrong echo.
		assert_eq!(
			a.on_hello(C, [5; 16], [1; 16], [0xFF; 16], now),
			dropped("unexpected answer")
		);
		assert_eq!(
			a.on_hello(B, [5; 16], [7; 16], [0xFF; 16], now),
			dropped("echo doesn't match")
		);
		assert_eq!(a.state(&B), Some(State::Introducing));
		assert_eq!(a.state(&C), None);
	}

	#[test]
	fn strangers_are_limited_to_max_peers_handshakes_and_connections() {
		let now = Instant::now();
		let mut b = table(2, &[], now);
		let stranger = |n: u8| SocketAddrV4::new(Ipv4Addr::new(10, 0, 1, n), 3737);
		assert_eq!(
			b.on_hello(stranger(1), [1; 16], NO_ECHO, [11; 16], now)
				.event,
			HelloEvent::Answered
		);
		assert_eq!(
			b.on_hello(stranger(2), [2; 16], NO_ECHO, [12; 16], now)
				.event,
			HelloEvent::Answered
		);
		assert_eq!(
			b.on_hello(stranger(3), [3; 16], NO_ECHO, [13; 16], now),
			dropped("too many handshakes")
		);
		// Two complete; that's max_peers connections.
		assert_eq!(
			b.on_hello(stranger(1), [1; 16], [11; 16], [0xFF; 16], now)
				.event,
			HelloEvent::Connected
		);
		assert_eq!(
			b.on_hello(stranger(2), [2; 16], [12; 16], [0xFF; 16], now)
				.event,
			HelloEvent::Connected
		);
		assert_eq!(b.counts(), (2, 0));
		// A third can start, but not complete: it's forgotten.
		assert_eq!(
			b.on_hello(stranger(3), [3; 16], NO_ECHO, [13; 16], now)
				.event,
			HelloEvent::Answered
		);
		assert_eq!(
			b.on_hello(stranger(3), [3; 16], [13; 16], [0xFF; 16], now),
			dropped("too many peers")
		);
		assert_eq!(b.state(&stranger(3)), None);
		assert_eq!(b.counts(), (2, 0));
	}

	#[test]
	fn a_seed_waits_for_room_instead_of_being_forgotten() {
		let now = Instant::now();
		let mut a = table(1, &[(B, [1; 16]), (C, [3; 16])], now);
		let mut b = table(8, &[], now);
		handshake(&mut a, &mut b, [1; 16], [2; 16], now);
		// C answers, but A is full: C stays a seed to retry.
		assert_eq!(
			a.on_hello(C, [4; 16], [3; 16], [0xFF; 16], now),
			dropped("too many peers")
		);
		assert_eq!(a.state(&C), Some(State::Introducing));
	}

	#[test]
	fn answered_handshakes_expire_and_are_never_resent() {
		let now = Instant::now();
		let mut b = table(8, &[], now);
		b.on_hello(A, [1; 16], NO_ECHO, [2; 16], now);
		assert_eq!(due(&mut b, now + secs(4)), []);
		assert_eq!(b.state(&A), Some(State::Answered));
		assert_eq!(due(&mut b, now + HANDSHAKE_TIMEOUT), []);
		assert_eq!(b.state(&A), None);
		assert_eq!(b.counts(), (0, 0));
	}

	#[test]
	fn introductions_back_off_to_once_a_minute() {
		let start = Instant::now();
		let mut a = table(8, &[(B, [1; 16])], start);
		let intro = [Due::Hello { to: B, id: [1; 16] }];
		// Sent at once, then 1, 2, 4, 8, 16, 32, 60, 60 seconds apart.
		let mut sent_at = Vec::new();
		for t in 0..=250 {
			if !due(&mut a, start + secs(t)).is_empty() {
				sent_at.push(t);
			}
		}
		assert_eq!(sent_at, [0, 1, 3, 7, 15, 31, 63, 123, 183, 243]);
		assert_eq!(due(&mut a, start + secs(303)), intro);
	}

	#[test]
	fn quiet_peers_are_pinged_then_dropped() {
		let now = Instant::now();
		let mut a = table(8, &[(B, [1; 16])], now);
		let mut b = table(8, &[], now);
		handshake(&mut a, &mut b, [1; 16], [2; 16], now);
		let ping_b = [Due::Ping { to: B, id: [1; 16] }];
		let ping_a = [Due::Ping { to: A, id: [2; 16] }];
		assert_eq!(due(&mut a, now + secs(14)), []);
		assert_eq!(due(&mut a, now + secs(15)), ping_b);
		assert_eq!(due(&mut a, now + secs(16)), []);
		// A PONG with our ID refreshes it; others don't.
		assert!(!a.on_pong(&B, [9; 16], now + secs(16)));
		assert!(!a.on_pong(&C, [1; 16], now + secs(16)));
		assert!(a.on_pong(&B, [1; 16], now + secs(16)));
		assert_eq!(due(&mut a, now + secs(30)), []);
		assert_eq!(due(&mut a, now + secs(31)), ping_b);
		assert_eq!(due(&mut a, now + secs(46)), ping_b);
		assert_eq!(due(&mut a, now + secs(61)), ping_b);
		// 60 s without an answer: B, a seed, is introduced to again.
		assert_eq!(
			due(&mut a, now + secs(76)),
			[Due::Hello { to: B, id: [1; 16] }]
		);
		assert_eq!(a.state(&B), Some(State::Introducing));
		assert_eq!(a.counts(), (0, 1));
		// A, a stranger to B, is just dropped.
		assert_eq!(due(&mut b, now + secs(15)), ping_a);
		assert_eq!(due(&mut b, now + secs(60)), []);
		assert_eq!(b.state(&A), None);
		assert_eq!(b.counts(), (0, 0));
	}

	#[test]
	fn pongs_only_count_from_connected_peers() {
		let now = Instant::now();
		let mut a = table(8, &[(B, [1; 16])], now);
		// B is still being introduced to.
		assert!(!a.on_pong(&B, [1; 16], now));
	}

	#[test]
	fn retry_intervals() {
		let got: Vec<u64> = (1..=9).map(|n| retry_interval(n).as_secs()).collect();
		assert_eq!(got, [1, 2, 4, 8, 16, 32, 60, 60, 60]);
		assert_eq!(retry_interval(u32::MAX), MAX_RETRY_INTERVAL);
	}

	#[test]
	fn does_not_allocate() {
		let now = Instant::now();
		let seeds: Vec<_> = (0..4u8)
			.map(|n| (SocketAddrV4::new(Ipv4Addr::new(10, 0, 2, n), 3737), [n; 16]))
			.collect();
		let mut peers = table(16, &seeds, now);
		let mut out = Vec::with_capacity(peers.max_entries());
		let stranger = |n: u32| SocketAddrV4::new(Ipv4Addr::from_bits(0x0B00_0000 + n), 3737);
		let n = allocations_during(|| {
			// Many rounds of strangers filling the table, half connecting,
			// then everything expiring: lots of inserts and removals.
			for round in 0..50u32 {
				let t = now + secs(u64::from(round) * 100);
				for i in 0..20 {
					let addr = stranger(round * 20 + i);
					let fresh = [i as u8 + 1; 16];
					peers.on_hello(addr, [7; 16], NO_ECHO, fresh, t);
					if i % 2 == 0 {
						peers.on_hello(addr, [7; 16], fresh, [0; 16], t);
					}
					peers.on_pong(&addr, fresh, t);
				}
				out.clear();
				peers.due(t + secs(15), &mut out);
				out.clear();
				peers.due(t + secs(61), &mut out);
			}
		});
		assert_eq!(n, 0);
		assert!(out.capacity() <= peers.max_entries());
	}
}
