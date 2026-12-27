//! Bans: who is refused for a while, for sending what isn't (see "Bans" in
//! `docs/protocol.md`).
//!
//! - A ban is of an IP address; of an address and its port, for one on our
//!   own machine or network ([`crate::ip::is_local`]), as a local test
//!   network has every node on one IP.
//! - Bans grow, and are always temporary: 10 minutes, then 1 hour, 6 hours,
//!   and 24 hours, the cap. Each offence while the record is kept (until a
//!   day after the ban ends) is the next step; then it's forgotten.
//! - A fixed table, made at the start: a ban when it's full takes the place
//!   of the record forgotten soonest.

use crate::ip::is_local;
use std::net::{Ipv4Addr, SocketAddrV4};
use std::time::{Duration, Instant};

const HOUR: Duration = Duration::from_secs(3600);
/// How long each ban in a row is: the last is the cap.
pub const STEPS: [Duration; 4] = [
	Duration::from_secs(600),
	HOUR,
	Duration::from_secs(6 * 3600),
	Duration::from_secs(24 * 3600),
];
/// How long a record is kept after its ban ends: an offence till then is
/// the next step.
pub const KEPT: Duration = Duration::from_secs(24 * 3600);
/// Records kept at once.
pub const BANS: usize = 1024;

/// Who's banned: an IP, with its port for a local one, or 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Who {
	ip: Ipv4Addr,
	port: u16,
}

impl Who {
	fn of(addr: &SocketAddrV4) -> Self {
		let ip = *addr.ip();
		let port = if is_local(ip) { addr.port() } else { 0 };
		Self { ip, port }
	}
}

#[derive(Clone, Copy, Debug)]
struct Record {
	who: Who,
	/// Till when it's banned.
	until: Instant,
	/// Its step in `STEPS`.
	step: u8,
}

impl Record {
	fn forgotten(&self) -> Instant {
		self.until + KEPT
	}
}

/// The table of bans; see the module's doc.
pub struct Bans {
	records: Vec<Record>,
}

impl Default for Bans {
	fn default() -> Self {
		Self::new()
	}
}

impl Bans {
	pub fn new() -> Self {
		Self {
			records: Vec::with_capacity(BANS),
		}
	}

	/// `addr` sent what isn't, at `now`: it's banned, the next step if it
	/// was lately. Returns for how long. Allocates nothing.
	pub fn ban(&mut self, addr: &SocketAddrV4, now: Instant) -> Duration {
		let who = Who::of(addr);
		let found = self.records.iter().position(|r| r.who == who);
		let step = match found.map(|r| self.records[r]) {
			Some(record) if now < record.forgotten() => {
				(usize::from(record.step) + 1).min(STEPS.len() - 1)
			}
			_ => 0,
		};
		let record = Record {
			who,
			until: now + STEPS[step],
			step: step as u8,
		};
		match found {
			Some(r) => self.records[r] = record,
			None if self.records.len() < BANS => self.records.push(record),
			None => {
				let soonest = (0..self.records.len())
					.min_by_key(|&r| self.records[r].forgotten())
					.expect("records");
				self.records[soonest] = record;
			}
		}
		STEPS[step]
	}

	/// Whether `addr` is banned at `now`.
	pub fn is_banned(&self, addr: &SocketAddrV4, now: Instant) -> bool {
		let who = Who::of(addr);
		self.records.iter().any(|r| r.who == who && now < r.until)
	}

	/// How many are banned at `now`.
	pub fn banned(&self, now: Instant) -> usize {
		self.records.iter().filter(|r| now < r.until).count()
	}

	/// Who's banned at `now`, and for how much longer: an IP, with the port
	/// for a local one (else 0, for all of its ports).
	pub fn each(&self, now: Instant) -> impl Iterator<Item = (Ipv4Addr, u16, Duration)> + '_ {
		let banned = self.records.iter().filter(move |r| now < r.until);
		banned.map(move |r| (r.who.ip, r.who.port, r.until - now))
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::allocations_during;

	fn at(ip: [u8; 4], port: u16) -> SocketAddrV4 {
		SocketAddrV4::new(Ipv4Addr::from(ip), port)
	}

	/// Each offence while the record is kept is the next step, to the cap;
	/// a day after the ban ends, it's forgotten.
	#[test]
	fn bans_grow_to_the_cap_and_are_forgotten() {
		let mut bans = Bans::new();
		let (peer, t) = (at([8, 8, 8, 8], 3737), Instant::now());
		assert!(!bans.is_banned(&peer, t));
		let mut now = t;
		for step in [600, 3_600, 6 * 3_600, 24 * 3_600, 24 * 3_600] {
			let lasts = Duration::from_secs(step);
			assert_eq!(bans.ban(&peer, now), lasts);
			assert!(bans.is_banned(&peer, now + lasts - Duration::from_secs(1)));
			assert!(!bans.is_banned(&peer, now + lasts));
			// Again just before it's forgotten.
			now += lasts + KEPT - Duration::from_secs(1);
		}
		// Forgotten: the first step again.
		now += Duration::from_secs(1) + 24 * HOUR + KEPT;
		assert_eq!(bans.ban(&peer, now), STEPS[0]);
		assert_eq!(bans.banned(now), 1);
	}

	/// Of the internet, the IP is banned, any port; on our network, one
	/// address, port and all.
	#[test]
	fn an_ip_is_banned_but_on_our_network_an_address() {
		let mut bans = Bans::new();
		let now = Instant::now();
		bans.ban(&at([8, 8, 8, 8], 1), now);
		assert!(bans.is_banned(&at([8, 8, 8, 8], 2), now));
		assert!(!bans.is_banned(&at([8, 8, 8, 9], 1), now));
		bans.ban(&at([127, 0, 0, 1], 62001), now);
		assert!(bans.is_banned(&at([127, 0, 0, 1], 62001), now));
		assert!(!bans.is_banned(&at([127, 0, 0, 1], 62002), now));
		bans.ban(&at([192, 168, 1, 5], 9), now);
		assert!(!bans.is_banned(&at([192, 168, 1, 5], 10), now));
		assert_eq!(bans.banned(now), 3);
	}

	/// Full, a ban takes the place of the record forgotten soonest; and
	/// none allocates.
	#[test]
	fn a_full_table_forgets_the_soonest() {
		let mut bans = Bans::new();
		let now = Instant::now();
		let peer = |k: usize| at([8, 8, (k >> 8) as u8, k as u8], 1);
		// The first banned twice: it's kept longest.
		bans.ban(&peer(0), now);
		let allocated = allocations_during(|| {
			bans.ban(&peer(0), now);
			for k in 1..=BANS {
				bans.ban(&peer(k), now + Duration::from_millis(k as u64));
			}
		});
		assert_eq!(allocated, 0);
		let later = now + Duration::from_millis(BANS as u64 + 1);
		assert!(bans.is_banned(&peer(0), later));
		// The second, forgotten soonest, gave its place to the last.
		assert!(!bans.is_banned(&peer(1), later));
		assert!(bans.is_banned(&peer(BANS), later));
		assert!(bans.is_banned(&peer(2), later));
		assert_eq!(bans.banned(later), BANS);
	}
}
