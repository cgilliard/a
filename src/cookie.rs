//! Handshake cookies: our challenge to a stranger, computed instead of
//! stored, like TCP's SYN cookies. See `docs/protocol.md`, "Connecting
//! (HELLO)".
//!
//! Answering a stranger's introduction stores nothing. Our challenge to it
//! is a keyed hash of its address, its challenge and the current time
//! window. When its final HELLO echoes that back, we recompute it to check,
//! and only then add the peer. So forged introductions, however many, take
//! no room in the peer table: taking a slot costs a round trip from an
//! address that really receives our packets.

use crate::blake3::{self, KEY_LEN};
use crate::packet::NO_ECHO;
use std::net::SocketAddrV4;
use std::time::{Duration, Instant};

/// A cookie is good in the window it was made in and the next one, so a
/// stranger has 30 to 60 seconds to send its final HELLO: room for slow
/// links, like geostationary satellite or congested cellular, whose round
/// trips can take several seconds. (Bitcoin Core gives a peer 60 seconds to
/// complete its handshake.)
pub const WINDOW: Duration = Duration::from_secs(30);

/// Makes and checks cookies. The key is random per process and only the
/// reader uses it, so it needs no lock. About 130 ns per cookie.
pub struct Cookies {
	key: [u8; KEY_LEN],
	/// Windows are counted from here.
	epoch: Instant,
}

impl Cookies {
	/// `key` must be random and secret: anyone who knew it could forge a
	/// final HELLO from any address.
	pub fn new(key: [u8; KEY_LEN], epoch: Instant) -> Self {
		Self { key, epoch }
	}

	/// Our challenge to a stranger at `from` whose challenge is `their_id`.
	pub fn make(&self, from: SocketAddrV4, their_id: [u8; 16], now: Instant) -> [u8; 16] {
		self.make_in(from, their_id, self.window(now))
	}

	/// Whether `echo` is a cookie we made for this sender and challenge, in
	/// the current window or the one before.
	pub fn check(
		&self,
		from: SocketAddrV4,
		their_id: [u8; 16],
		echo: [u8; 16],
		now: Instant,
	) -> bool {
		let window = self.window(now);
		echo == self.make_in(from, their_id, window)
			|| (window > 0 && echo == self.make_in(from, their_id, window - 1))
	}

	fn window(&self, now: Instant) -> u64 {
		now.saturating_duration_since(self.epoch).as_secs() / WINDOW.as_secs()
	}

	fn make_in(&self, from: SocketAddrV4, their_id: [u8; 16], window: u64) -> [u8; 16] {
		let mut input = [0u8; 30];
		input[..4].copy_from_slice(&from.ip().octets());
		input[4..6].copy_from_slice(&from.port().to_be_bytes());
		input[6..22].copy_from_slice(&their_id);
		input[22..].copy_from_slice(&window.to_le_bytes());
		let hash = blake3::keyed_hash(&self.key, &input);
		let mut cookie = [0u8; 16];
		cookie.copy_from_slice(&hash[..16]);
		// All zeros means "no echo". Vanishingly unlikely, but never hand it
		// out.
		if cookie == NO_ECHO {
			cookie[15] = 1;
		}
		cookie
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::allocations_during;
	use std::net::Ipv4Addr;

	const A: SocketAddrV4 = SocketAddrV4::new(Ipv4Addr::new(10, 0, 0, 1), 3737);

	fn cookies(key: u8, epoch: Instant) -> Cookies {
		Cookies::new([key; KEY_LEN], epoch)
	}

	#[test]
	fn a_cookie_checks_out_for_its_sender_and_challenge() {
		let start = Instant::now();
		let c = cookies(1, start);
		let cookie = c.make(A, [7; 16], start);
		assert!(c.check(A, [7; 16], cookie, start));
		assert_ne!(cookie, NO_ECHO);
		// Another port, address or challenge: no.
		let other_port = SocketAddrV4::new(*A.ip(), 3738);
		let other_ip = SocketAddrV4::new(Ipv4Addr::new(10, 0, 0, 2), 3737);
		assert!(!c.check(other_port, [7; 16], cookie, start));
		assert!(!c.check(other_ip, [7; 16], cookie, start));
		assert!(!c.check(A, [8; 16], cookie, start));
		// Another key (another node, or this one restarted): no.
		assert!(!cookies(2, start).check(A, [7; 16], cookie, start));
		assert_ne!(cookies(2, start).make(A, [7; 16], start), cookie);
	}

	#[test]
	fn a_cookie_is_good_for_its_window_and_the_next() {
		let start = Instant::now();
		let c = cookies(1, start);
		let secs = |s: u64| start + Duration::from_secs(s);
		// Made 20 seconds into window 0.
		let cookie = c.make(A, [7; 16], secs(20));
		assert_eq!(cookie, c.make(A, [7; 16], secs(0)));
		assert!(c.check(A, [7; 16], cookie, secs(29)));
		// Window 1: still good, though a fresh cookie would differ.
		assert!(c.check(A, [7; 16], cookie, secs(59)));
		assert_ne!(c.make(A, [7; 16], secs(59)), cookie);
		// Window 2: too late.
		assert!(!c.check(A, [7; 16], cookie, secs(60)));
	}

	#[test]
	fn making_and_checking_do_not_allocate() {
		let start = Instant::now();
		let c = cookies(1, start);
		let n = allocations_during(|| {
			for i in 0..100u8 {
				let cookie = c.make(A, [i; 16], start);
				assert!(c.check(A, [i; 16], cookie, start));
			}
		});
		assert_eq!(n, 0);
	}
}
