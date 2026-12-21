//! The peer table: who we're connected to or shaking hands with. See
//! `docs/protocol.md`, "Connecting (HELLO)".
//!
//! The reader and the timer thread share it behind one `Mutex`. Everything
//! here is bookkeeping that takes nanoseconds: no system calls, allocation,
//! logging or random numbers, so the lock is never held for long. Callers
//! send whatever a call returns after unlocking. The current time is passed
//! in, so tests can use a made-up clock.
//!
//! Each side of a connection has a random challenge for the other: the ID of
//! its HELLOs. Once connected, both sides know both challenges, and nobody
//! else does (unless they're on the path). So every packet between two peers
//! proves who sent it by carrying the receiver's challenge: a HELLO echoes
//! it, a `PING` carries it, and a `PONG` repeats the `PING`'s.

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

/// Of each connected pair, the side whose challenge is smaller (the pinger)
/// sends a `PING` this often, on a fixed schedule from connecting, whatever
/// it hears in between. The other side (the ponger) only answers. That's one
/// packet each way per round: the `PING` tells the ponger the pinger is
/// still there, and the `PONG` tells the pinger the ponger is. Bitcoin Core
/// also pings every 2 minutes.
pub const PING_AFTER: Duration = Duration::from_secs(2 * 60);

/// The shortest time between two `PING`s we accept from a peer, and between
/// two HELLOs with a new challenge (the peer restarted). The pinger sends
/// one every `PING_AFTER`, so this leaves room for jitter. Anything sooner
/// is dropped unanswered, so a connected peer can't make us answer or log
/// packets as fast as it can send them.
pub const MIN_REPEAT: Duration = Duration::from_secs(60);

/// A connected peer we haven't heard from for this long is dropped (a seed
/// is introduced to again): about ten missed `PING`s or `PONG`s. Bitcoin
/// Core's timeout is also 20 minutes.
pub const DEAD_AFTER: Duration = Duration::from_secs(20 * 60);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
	/// We sent an introduction and wait for an answer echoing our challenge.
	Introducing,
	/// We answered their introduction and wait for their final HELLO echoing
	/// our challenge.
	Answered,
	/// Each side has echoed the other's challenge, so both addresses are real.
	Connected,
}

struct Peer {
	state: State,
	/// Given with `--peer`: introduced to until it answers, and again
	/// whenever it drops. Never forgotten.
	seed: bool,
	/// Our random challenge to this peer, chosen when the entry is created:
	/// the ID of our HELLOs. A HELLO answering ours must echo it, and the
	/// peer's `PING`s must carry it.
	our_id: [u8; 16],
	/// The peer's challenge to us: the ID of its HELLOs. Our `PING`s carry
	/// it, so the `PONG`s answering them do too. Before we're connected, it's
	/// the last introduction we answered (`NO_ECHO` if none), so we know
	/// whether we've already echoed it.
	their_id: [u8; 16],
	/// When we last heard from the peer: the introduction we answered, or,
	/// once connected, the last packet that proved it was the peer.
	last_heard: Instant,
	/// The last introduction sent while introducing, or once connected, the
	/// last `PING` (starting at the handshake).
	last_sent: Option<Instant>,
	/// Introductions sent in this state, for the backoff.
	attempts: u32,
	/// Connected, and we're the pinger: a `PING` we sent is waiting for its
	/// `PONG`. Only then is a `PONG` accepted, one per `PING`.
	ping_outstanding: bool,
	/// Connected, and we're the ponger: the last `PING` we accepted. The
	/// next must come at least `MIN_REPEAT` later.
	last_ping_in: Option<Instant>,
	/// Connected: the last HELLO we accepted with a new challenge. The next
	/// must come at least `MIN_REPEAT` later.
	last_hello_in: Option<Instant>,
}

impl Peer {
	/// Whether we're the side that pings. Both sides know both challenges, so
	/// they agree with no extra state: the side whose challenge is smaller.
	fn we_ping(&self) -> bool {
		self.our_id < self.their_id
	}
}

/// What the reader does after a HELLO.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HelloOutcome {
	/// A HELLO to send back: our challenge, and the echo.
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
	/// From a connected peer that restarted: echoing our challenge, with a
	/// new challenge of its own.
	Restarted,
	/// Ignored, for this reason.
	Dropped(&'static str),
}

/// Something the timer thread does after a `due` call: a packet to send, or
/// an event to log.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Due {
	/// An introduction: a HELLO with our challenge and `NO_ECHO`.
	Hello { to: SocketAddrV4, id: [u8; 16] },
	/// A `PING` carrying the peer's challenge.
	Ping { to: SocketAddrV4, id: [u8; 16] },
	/// A connected peer not heard from in `DEAD_AFTER` was dropped. A seed is
	/// introduced to again (a `Hello` follows).
	Dropped { peer: SocketAddrV4, seed: bool },
	/// An introduction we answered got no final HELLO within
	/// `HANDSHAKE_TIMEOUT`, so it was forgotten.
	Expired { peer: SocketAddrV4 },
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
	/// addresses (each with a random challenge) waiting to be introduced to.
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
		for (addr, our_id) in seeds {
			map.insert(
				addr,
				Peer {
					state: State::Introducing,
					seed: true,
					our_id,
					their_id: NO_ECHO,
					last_heard: now,
					last_sent: None,
					attempts: 0,
					ping_outstanding: false,
					last_ping_in: None,
					last_hello_in: None,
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

	/// The most items one `due` call can produce: two per entry (a dropped
	/// seed and its new introduction).
	pub fn max_due(&self) -> usize {
		2 * self.max_entries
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
	/// new random challenge, used if this starts a new entry.
	///
	/// - An introduction (`echo` is `NO_ECHO`) is answered with a HELLO
	///   echoing `id`. It never changes an existing entry's state, so a forged
	///   one can't disconnect a peer or stall a handshake; from a stranger, it
	///   starts an `Answered` entry, if there's room.
	/// - A HELLO echoing our challenge proves the sender's address, and its
	///   `id` is the sender's challenge. It completes the handshake, if
	///   there's room. If we were introducing ourselves, this HELLO is the
	///   answer, and we send the final HELLO echoing its `id`, unless we
	///   already have: when both sides introduce themselves at once, each
	///   answer to the other's introduction already echoes it.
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
			if let Some(peer) = self.map.get_mut(&from) {
				if peer.state == State::Introducing {
					peer.their_id = id;
				}
				return outcome(Some((peer.our_id, id)), HelloEvent::Answered);
			}
			if self.handshaking >= self.max_peers {
				return dropped("too many handshakes");
			}
			self.map.insert(
				from,
				Peer {
					state: State::Answered,
					seed: false,
					our_id: fresh_id,
					their_id: id,
					last_heard: now,
					last_sent: None,
					attempts: 0,
					ping_outstanding: false,
					last_ping_in: None,
					last_hello_in: None,
				},
			);
			self.handshaking += 1;
			return outcome(Some((fresh_id, id)), HelloEvent::Answered);
		}
		let Some(peer) = self.map.get_mut(&from) else {
			return dropped("unexpected answer");
		};
		if echo != peer.our_id {
			return dropped("echo doesn't match");
		}
		match peer.state {
			// The same challenge again is a repeat, which changes nothing; a new
			// one means the peer restarted. Either way, at most one per
			// MIN_REPEAT, so a peer can't make us log HELLOs without limit.
			State::Connected if id == peer.their_id => dropped("repeated HELLO"),
			State::Connected if too_soon(peer.last_hello_in, now) => dropped("too soon"),
			State::Connected => {
				peer.their_id = id;
				peer.last_heard = now;
				peer.last_hello_in = Some(now);
				outcome(None, HelloEvent::Restarted)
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
				let owe_final = peer.state == State::Introducing && peer.their_id != id;
				peer.their_id = id;
				move_to(
					peer,
					State::Connected,
					now,
					&mut self.connected,
					&mut self.handshaking,
				);
				let reply = owe_final.then_some((peer.our_id, id));
				outcome(reply, HelloEvent::Connected)
			}
		}
	}

	/// Handles a `PING`: it must come from a connected peer that is the
	/// pinger (its challenge is the smaller one), carry our challenge, and
	/// come at least `MIN_REPEAT` after the last one. It counts as hearing
	/// from the peer; the caller answers with a `PONG` carrying the same ID.
	/// Returns why not, if not.
	pub fn on_ping(
		&mut self,
		from: &SocketAddrV4,
		id: [u8; 16],
		now: Instant,
	) -> Result<(), &'static str> {
		let peer = self.connected_peer(from)?;
		if id != peer.our_id {
			return Err("wrong ID");
		}
		if peer.we_ping() {
			return Err("not the pinger");
		}
		if too_soon(peer.last_ping_in, now) {
			return Err("too soon");
		}
		peer.last_heard = now;
		peer.last_ping_in = Some(now);
		Ok(())
	}

	/// Handles a `PONG`: it must come from a connected peer, answer a `PING`
	/// of ours that's still waiting (one `PONG` per `PING`), and carry its
	/// ID, the peer's challenge. It counts as hearing from the peer. Returns
	/// why not, if not.
	pub fn on_pong(
		&mut self,
		from: &SocketAddrV4,
		id: [u8; 16],
		now: Instant,
	) -> Result<(), &'static str> {
		let peer = self.connected_peer(from)?;
		if id != peer.their_id {
			return Err("not an answer to our PING");
		}
		if !peer.ping_outstanding {
			return Err("no PING waiting for it");
		}
		peer.last_heard = now;
		peer.ping_outstanding = false;
		Ok(())
	}

	fn connected_peer(&mut self, addr: &SocketAddrV4) -> Result<&mut Peer, &'static str> {
		match self.map.get_mut(addr) {
			Some(peer) if peer.state == State::Connected => Ok(peer),
			_ => Err("not connected"),
		}
	}

	/// The timer's work, once a second: adds to `out` the introductions and
	/// `PING`s that are due, forgets handshakes we answered that weren't
	/// completed in `HANDSHAKE_TIMEOUT`, and drops connected peers not heard
	/// from in `DEAD_AFTER` (introducing to seeds again), adding those events
	/// too. Adds at most `max_due` items, so `out` never grows if it has that
	/// capacity.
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
					out.push(Due::Hello {
						to,
						id: peer.our_id,
					});
					peer.last_sent = Some(now);
					peer.attempts = peer.attempts.saturating_add(1);
				}
				true
			}
			// Never a seed: seeds are always in the table, and introductions
			// don't change existing entries' states.
			State::Answered => {
				let waited = now.saturating_duration_since(peer.last_heard);
				let expired = waited >= HANDSHAKE_TIMEOUT;
				if expired {
					*handshaking -= 1;
					out.push(Due::Expired { peer: to });
				}
				!expired
			}
			State::Connected => {
				let quiet = now.saturating_duration_since(peer.last_heard);
				if quiet >= DEAD_AFTER {
					out.push(Due::Dropped {
						peer: to,
						seed: peer.seed,
					});
					if !peer.seed {
						*connected -= 1;
						return false;
					}
					move_to(peer, State::Introducing, now, connected, handshaking);
					out.push(Due::Hello {
						to,
						id: peer.our_id,
					});
					peer.last_sent = Some(now);
					peer.attempts = 1;
				} else if peer.we_ping()
					&& peer
						.last_sent
						.is_none_or(|t| now.saturating_duration_since(t) >= PING_AFTER)
				{
					out.push(Due::Ping {
						to,
						id: peer.their_id,
					});
					peer.last_sent = Some(now);
					peer.ping_outstanding = true;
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

/// Whether `last` was less than `MIN_REPEAT` before `now`.
fn too_soon(last: Option<Instant>, now: Instant) -> bool {
	last.is_some_and(|t| now.saturating_duration_since(t) < MIN_REPEAT)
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
	peer.attempts = 0;
	peer.ping_outstanding = false;
	peer.last_ping_in = None;
	peer.last_hello_in = None;
	if state == State::Connected {
		peer.last_heard = now;
		// The PING schedule starts at the handshake.
		peer.last_sent = Some(now);
	} else {
		peer.last_sent = None;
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

	/// The challenges in the tests: A's to B, and B's to A.
	const A_ID: [u8; 16] = [1; 16];
	const B_ID: [u8; 16] = [2; 16];
	/// A fresh ID that shouldn't be used.
	const UNUSED: [u8; 16] = [0xFF; 16];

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

	/// Connects `a` (with B as a seed, challenge `A_ID`) and `b` (which
	/// picks `B_ID` for A) with the three HELLOs, checking each step.
	fn handshake(a: &mut Peers, b: &mut Peers, now: Instant) {
		// Other seeds may be introduced to as well, in any order.
		assert!(due(a, now).contains(&Due::Hello { to: B, id: A_ID }));
		// 1. A → B: introduction. B answers with its challenge, echoing A's.
		assert_eq!(
			b.on_hello(A, A_ID, NO_ECHO, B_ID, now),
			answered((B_ID, A_ID))
		);
		assert_eq!(b.state(&A), Some(State::Answered));
		// 2. B → A: the answer proves B's address; A sends the final HELLO.
		assert_eq!(
			a.on_hello(B, B_ID, A_ID, UNUSED, now),
			outcome(Some((A_ID, B_ID)), HelloEvent::Connected)
		);
		assert!(a.is_connected(&B));
		// 3. A → B: the final HELLO proves A's address. No reply.
		assert_eq!(
			b.on_hello(A, A_ID, B_ID, UNUSED, now),
			outcome(None, HelloEvent::Connected)
		);
		assert!(b.is_connected(&A));
	}

	#[test]
	fn three_hellos_connect_both_sides() {
		let now = Instant::now();
		let mut a = table(8, &[(B, A_ID)], now);
		let mut b = table(8, &[], now);
		assert_eq!(a.counts(), (0, 1));
		handshake(&mut a, &mut b, now);
		assert_eq!(a.counts(), (1, 0));
		assert_eq!(b.counts(), (1, 0));
		// A repeated final HELLO is dropped.
		assert_eq!(
			b.on_hello(A, A_ID, B_ID, UNUSED, now),
			dropped("repeated HELLO")
		);
	}

	#[test]
	fn crossing_introductions_connect_with_four_hellos() {
		let now = Instant::now();
		let mut a = table(8, &[(B, A_ID)], now);
		let mut b = table(8, &[(A, B_ID)], now);
		// The introductions cross; each is answered, without changing state.
		assert_eq!(
			b.on_hello(A, A_ID, NO_ECHO, UNUSED, now),
			answered((B_ID, A_ID))
		);
		assert_eq!(
			a.on_hello(B, B_ID, NO_ECHO, UNUSED, now),
			answered((A_ID, B_ID))
		);
		assert_eq!(a.state(&B), Some(State::Introducing));
		// Each answer completes one side. Each side has already echoed the
		// other's challenge in its own answer, so no final HELLOs.
		assert_eq!(
			a.on_hello(B, B_ID, A_ID, UNUSED, now),
			outcome(None, HelloEvent::Connected)
		);
		assert_eq!(
			b.on_hello(A, A_ID, B_ID, UNUSED, now),
			outcome(None, HelloEvent::Connected)
		);
		assert_eq!((a.counts(), b.counts()), ((1, 0), (1, 0)));
	}

	#[test]
	fn crossing_introductions_survive_a_lost_answer() {
		let now = Instant::now();
		let mut a = table(8, &[(B, A_ID)], now);
		let mut b = table(8, &[(A, B_ID)], now);
		b.on_hello(A, A_ID, NO_ECHO, UNUSED, now);
		a.on_hello(B, B_ID, NO_ECHO, UNUSED, now);
		// B's answer reaches A, but A's answer to B is lost.
		a.on_hello(B, B_ID, A_ID, UNUSED, now);
		assert!(a.is_connected(&B));
		assert_eq!(b.state(&A), Some(State::Introducing));
		// B introduces itself again; connected A answers, which completes B.
		let resent = due(&mut b, now + secs(1));
		assert_eq!(resent, [Due::Hello { to: A, id: B_ID }]);
		assert_eq!(
			a.on_hello(B, B_ID, NO_ECHO, UNUSED, now),
			answered((A_ID, B_ID))
		);
		assert_eq!(
			b.on_hello(A, A_ID, B_ID, UNUSED, now),
			outcome(None, HelloEvent::Connected)
		);
	}

	#[test]
	fn forged_introductions_change_nothing() {
		let now = Instant::now();
		let mut a = table(8, &[(B, A_ID), (C, [3; 16])], now);
		let mut b = table(8, &[], now);
		handshake(&mut a, &mut b, now);
		// Someone claiming to be B, or C, introduces themselves to A. The
		// answers go to the real B and C, and nothing else changes.
		assert_eq!(
			a.on_hello(B, [9; 16], NO_ECHO, UNUSED, now),
			answered((A_ID, [9; 16]))
		);
		assert_eq!(
			a.on_hello(C, [9; 16], NO_ECHO, UNUSED, now),
			answered(([3; 16], [9; 16]))
		);
		assert!(a.is_connected(&B));
		assert_eq!(a.state(&C), Some(State::Introducing));
		assert_eq!(a.counts(), (1, 1));
		// B's challenge is unchanged: our PINGs still carry it.
		assert!(due(&mut a, now + PING_AFTER).contains(&Due::Ping { to: B, id: B_ID }));
		// When the real C answers, A still owes it the final HELLO.
		assert_eq!(
			a.on_hello(C, [4; 16], [3; 16], UNUSED, now),
			outcome(Some(([3; 16], [4; 16])), HelloEvent::Connected)
		);
	}

	#[test]
	fn answers_that_dont_echo_our_challenge_are_dropped() {
		let now = Instant::now();
		let mut a = table(8, &[(B, A_ID)], now);
		// From a stranger, or with the wrong echo.
		assert_eq!(
			a.on_hello(C, [5; 16], A_ID, UNUSED, now),
			dropped("unexpected answer")
		);
		assert_eq!(
			a.on_hello(B, [5; 16], [7; 16], UNUSED, now),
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
		let event = |b: &mut Peers, n: u8, echo| {
			b.on_hello(stranger(n), [n; 16], echo, [n + 10; 16], now)
				.event
		};
		assert_eq!(event(&mut b, 1, NO_ECHO), HelloEvent::Answered);
		assert_eq!(event(&mut b, 2, NO_ECHO), HelloEvent::Answered);
		assert_eq!(
			event(&mut b, 3, NO_ECHO),
			HelloEvent::Dropped("too many handshakes")
		);
		// Two complete; that's max_peers connections.
		assert_eq!(event(&mut b, 1, [11; 16]), HelloEvent::Connected);
		assert_eq!(event(&mut b, 2, [12; 16]), HelloEvent::Connected);
		assert_eq!(b.counts(), (2, 0));
		// A third can start, but not complete: it's forgotten.
		assert_eq!(event(&mut b, 3, NO_ECHO), HelloEvent::Answered);
		assert_eq!(
			event(&mut b, 3, [13; 16]),
			HelloEvent::Dropped("too many peers")
		);
		assert_eq!(b.state(&stranger(3)), None);
		assert_eq!(b.counts(), (2, 0));
	}

	#[test]
	fn a_seed_waits_for_room_instead_of_being_forgotten() {
		let now = Instant::now();
		let mut a = table(1, &[(B, A_ID), (C, [3; 16])], now);
		let mut b = table(8, &[], now);
		handshake(&mut a, &mut b, now);
		// C answers, but A is full: C stays a seed to retry.
		assert_eq!(
			a.on_hello(C, [4; 16], [3; 16], UNUSED, now),
			dropped("too many peers")
		);
		assert_eq!(a.state(&C), Some(State::Introducing));
	}

	#[test]
	fn answered_handshakes_expire_and_are_never_resent() {
		let now = Instant::now();
		let mut b = table(8, &[], now);
		b.on_hello(A, A_ID, NO_ECHO, B_ID, now);
		assert_eq!(due(&mut b, now + secs(4)), []);
		assert_eq!(b.state(&A), Some(State::Answered));
		assert_eq!(
			due(&mut b, now + HANDSHAKE_TIMEOUT),
			[Due::Expired { peer: A }]
		);
		assert_eq!(b.state(&A), None);
		assert_eq!(b.counts(), (0, 0));
	}

	#[test]
	fn introductions_back_off_to_once_a_minute() {
		let start = Instant::now();
		let mut a = table(8, &[(B, A_ID)], start);
		// Sent at once, then 1, 2, 4, 8, 16, 32, 60, 60 seconds apart.
		let mut sent_at = Vec::new();
		for t in 0..=250 {
			if !due(&mut a, start + secs(t)).is_empty() {
				sent_at.push(t);
			}
		}
		assert_eq!(sent_at, [0, 1, 3, 7, 15, 31, 63, 123, 183, 243]);
		assert_eq!(
			due(&mut a, start + secs(303)),
			[Due::Hello { to: B, id: A_ID }]
		);
	}

	#[test]
	fn pings_carry_the_receivers_challenge() {
		let now = Instant::now();
		let mut a = table(8, &[(B, A_ID)], now);
		let mut b = table(8, &[], now);
		handshake(&mut a, &mut b, now);
		// A's PING to B carries B's challenge, and B accepts it; the PONG
		// repeats it, and A accepts that.
		assert_eq!(
			due(&mut a, now + PING_AFTER),
			[Due::Ping { to: B, id: B_ID }]
		);
		let t = now + PING_AFTER;
		assert_eq!(b.on_ping(&A, B_ID, t), Ok(()));
		assert_eq!(a.on_pong(&B, B_ID, t), Ok(()));
		// Anything else is rejected.
		assert_eq!(b.on_ping(&A, A_ID, t), Err("wrong ID"));
		assert_eq!(a.on_pong(&B, A_ID, t), Err("not an answer to our PING"));
		assert_eq!(a.on_ping(&C, A_ID, t), Err("not connected"));
		assert_eq!(a.on_pong(&C, B_ID, t), Err("not connected"));
	}

	#[test]
	fn only_the_pinger_may_ping_and_at_most_once_a_minute() {
		let now = Instant::now();
		let mut a = table(8, &[(B, A_ID)], now);
		let mut b = table(8, &[], now);
		handshake(&mut a, &mut b, now);
		// A is the pinger, so a PING from B is dropped, even with the right
		// challenge.
		assert_eq!(a.on_ping(&B, A_ID, now), Err("not the pinger"));
		// B takes A's PINGs at most once per MIN_REPEAT; the first is fine.
		assert_eq!(b.on_ping(&A, B_ID, now), Ok(()));
		assert_eq!(b.on_ping(&A, B_ID, now + secs(1)), Err("too soon"));
		let next = now + MIN_REPEAT;
		assert_eq!(b.on_ping(&A, B_ID, next - secs(1)), Err("too soon"));
		assert_eq!(b.on_ping(&A, B_ID, next), Ok(()));
		// A dropped PING doesn't count as hearing from A.
		assert_eq!(b.on_ping(&A, B_ID, next + secs(5)), Err("too soon"));
		assert_eq!(
			due(&mut b, next + DEAD_AFTER),
			[Due::Dropped {
				peer: A,
				seed: false
			}]
		);
	}

	#[test]
	fn a_pong_is_accepted_only_for_a_ping_waiting_for_it() {
		let now = Instant::now();
		let mut a = table(8, &[(B, A_ID)], now);
		let mut b = table(8, &[], now);
		handshake(&mut a, &mut b, now);
		// No PING sent yet.
		assert_eq!(a.on_pong(&B, B_ID, now), Err("no PING waiting for it"));
		due(&mut a, now + PING_AFTER);
		let t = now + PING_AFTER;
		assert_eq!(a.on_pong(&B, B_ID, t), Ok(()));
		// One PONG per PING.
		assert_eq!(a.on_pong(&B, B_ID, t), Err("no PING waiting for it"));
		due(&mut a, t + PING_AFTER);
		assert_eq!(a.on_pong(&B, B_ID, t + PING_AFTER), Ok(()));
	}

	#[test]
	fn the_smaller_challenge_pings_every_2_minutes_and_the_other_only_answers() {
		let now = Instant::now();
		let mut a = table(8, &[(B, A_ID)], now);
		let mut b = table(8, &[], now);
		handshake(&mut a, &mut b, now);
		// A's challenge is smaller, so A is the pinger. Every second for ten
		// minutes, with each PING answered: A pings exactly at 2, 4, 6, 8
		// and 10 minutes, and B never does.
		let mut pinged_at = Vec::new();
		for s in 1..=600 {
			let t = now + secs(s);
			let a_sent = due(&mut a, t);
			assert_eq!(due(&mut b, t), [], "B at {s} s");
			if !a_sent.is_empty() {
				assert_eq!(a_sent, [Due::Ping { to: B, id: B_ID }]);
				b.on_ping(&A, B_ID, t).unwrap();
				a.on_pong(&B, B_ID, t).unwrap();
				pinged_at.push(s);
			}
		}
		assert_eq!(pinged_at, [120, 240, 360, 480, 600]);
	}

	#[test]
	fn the_pinger_keeps_its_schedule_whatever_it_hears() {
		let now = Instant::now();
		let mut a = table(8, &[(B, A_ID)], now);
		let mut b = table(8, &[], now);
		handshake(&mut a, &mut b, now);
		let ping_b = [Due::Ping { to: B, id: B_ID }];
		assert_eq!(due(&mut a, now + PING_AFTER), ping_b);
		// A late PONG, and a restarted B's HELLO, don't move A's schedule:
		// hearing from B mustn't stop A pinging, or B would stop hearing from
		// A.
		a.on_pong(&B, B_ID, now + secs(150)).unwrap();
		let restarted = a.on_hello(B, [9; 16], A_ID, UNUSED, now + secs(200));
		assert_eq!(restarted.event, HelloEvent::Restarted);
		assert_eq!(due(&mut a, now + PING_AFTER * 2 - secs(1)), []);
		// On schedule, carrying B's new challenge.
		assert_eq!(
			due(&mut a, now + PING_AFTER * 2),
			[Due::Ping { to: B, id: [9; 16] }]
		);
	}

	#[test]
	fn an_unanswered_pinger_drops_the_peer_after_20_minutes() {
		let now = Instant::now();
		let mut a = table(8, &[(B, A_ID)], now);
		let mut b = table(8, &[], now);
		handshake(&mut a, &mut b, now);
		let ping_b = [Due::Ping { to: B, id: B_ID }];
		for n in 1..10 {
			assert_eq!(due(&mut a, now + PING_AFTER * n), ping_b, "PING {n}");
		}
		assert_eq!(a.state(&B), Some(State::Connected));
		// 20 minutes without a PONG: B, a seed, is introduced to again.
		assert_eq!(
			due(&mut a, now + DEAD_AFTER),
			[
				Due::Dropped {
					peer: B,
					seed: true
				},
				Due::Hello { to: B, id: A_ID }
			]
		);
		assert_eq!(a.state(&B), Some(State::Introducing));
		assert_eq!(a.counts(), (0, 1));
	}

	#[test]
	fn a_ponger_drops_a_silent_pinger_after_20_minutes() {
		let now = Instant::now();
		let mut a = table(8, &[(B, A_ID)], now);
		let mut b = table(8, &[], now);
		handshake(&mut a, &mut b, now);
		// No PINGs arrive from A. B, the ponger, sends nothing, and drops A,
		// a stranger to it, after 20 minutes.
		for n in 1..10 {
			assert_eq!(due(&mut b, now + PING_AFTER * n), [], "minute {}", 2 * n);
		}
		assert!(b.is_connected(&A));
		assert_eq!(
			due(&mut b, now + DEAD_AFTER),
			[Due::Dropped {
				peer: A,
				seed: false
			}]
		);
		assert_eq!(b.state(&A), None);
		assert_eq!(b.counts(), (0, 0));
	}

	#[test]
	fn a_restarted_peer_reconnects_with_its_new_challenge() {
		let now = Instant::now();
		let mut a = table(8, &[(B, A_ID)], now);
		let mut b = table(8, &[], now);
		handshake(&mut a, &mut b, now);
		// A restarts: same address, new table, new challenge.
		let new_a_id = [7; 16];
		let mut a = table(8, &[(B, new_a_id)], now);
		due(&mut a, now);
		// B is still connected, so it answers without changing state.
		assert_eq!(
			b.on_hello(A, new_a_id, NO_ECHO, UNUSED, now),
			answered((B_ID, new_a_id))
		);
		let final_hello = a.on_hello(B, B_ID, new_a_id, UNUSED, now);
		assert_eq!(final_hello.reply, Some((new_a_id, B_ID)));
		assert_eq!(
			b.on_hello(A, new_a_id, B_ID, UNUSED, now).event,
			HelloEvent::Restarted
		);
		// Another restart within MIN_REPEAT is dropped; after it, accepted.
		let again = [8; 16];
		assert_eq!(
			b.on_hello(A, again, B_ID, UNUSED, now + secs(59)),
			dropped("too soon")
		);
		let later = now + MIN_REPEAT;
		assert_eq!(
			b.on_hello(A, again, B_ID, UNUSED, later).event,
			HelloEvent::Restarted
		);
		let b_id_back = b.on_hello(A, new_a_id, B_ID, UNUSED, later + MIN_REPEAT);
		assert_eq!(b_id_back.event, HelloEvent::Restarted);
		// B's PINGs now carry A's new challenge. It's bigger than B's, so B
		// is now the side that pings first.
		assert_eq!(
			due(&mut b, now + PING_AFTER),
			[Due::Ping {
				to: A,
				id: new_a_id
			}]
		);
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
		let mut out = Vec::with_capacity(peers.max_due());
		let stranger = |n: u32| SocketAddrV4::new(Ipv4Addr::from_bits(0x0B00_0000 + n), 3737);
		let n = allocations_during(|| {
			// Many rounds of strangers filling the table, half connecting,
			// then everything expiring: lots of inserts and removals.
			for round in 0..50u32 {
				let t = now + (DEAD_AFTER + PING_AFTER) * round;
				for i in 0..20 {
					let addr = stranger(round * 20 + i);
					let fresh = [i as u8 + 1; 16];
					peers.on_hello(addr, [7; 16], NO_ECHO, fresh, t);
					if i % 2 == 0 {
						peers.on_hello(addr, [7; 16], fresh, [0; 16], t);
					}
					let _ = peers.on_ping(&addr, fresh, t);
					let _ = peers.on_pong(&addr, [7; 16], t);
				}
				out.clear();
				peers.due(t + PING_AFTER, &mut out);
				out.clear();
				peers.due(t + DEAD_AFTER, &mut out);
			}
		});
		assert_eq!(n, 0);
		assert!(out.capacity() <= peers.max_due());
	}
}
