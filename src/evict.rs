//! Who's let go as a stranger has proven his address and there's no place left for him.
//! See `docs/protocol.md`, "Inbound eviction".
//!
//! Anybody can connect, from as many addresses as he has, and stay by answering a `PING`
//! every so often. So who's here isn't worth more than who comes, but for what's hard to
//! fake. Who's gone silent goes first. Of the others, those that are safe:
//!
//! - who came less than a minute ago: else each that comes would push out the last, before
//!   it has had anything of us, and as often as one likes;
//! - who last gave us a block that was new to us, or a payment: nobody can make those up,
//!   and who gives them is of use to us, whoever he is;
//! - if all the places are taken: who answers soonest (nobody can from far away); and who's
//!   been here longest of a few networks, which ones only we know;
//! - of those left, the half that's been here longest: so who'd fill the places has to
//!   hold them for long.
//!
//! Of the rest the newest goes, of the network that most of them are from: so who crowds in
//! mostly takes his own places.
//!
//! If an address, or a network, has as many places as one may have, it's one of its own
//! that goes.

use crate::ip::slash_16;
use std::cmp::Reverse;
use std::hash::BuildHasher;
use std::net::SocketAddrV4;
use std::time::{Duration, Instant};

/// Who came so lately isn't let go.
pub const LEAST_STAY: Duration = Duration::from_secs(60);

/// Who neither pinged us nor answered our `PING`s for so long has gone silent: three in a
/// row are lost ([`crate::peers::PING_AFTER`]).
pub const SILENT_AFTER: Duration = Duration::from_secs(90);

/// An inbound peer that may be let go.
#[derive(Clone, Copy, Debug)]
pub struct Rival {
	pub addr: SocketAddrV4,
	/// When it connected; and when it last pinged us, or answered our `PING`.
	pub since: Instant,
	pub beat: Instant,
	/// The least round trip measured.
	pub rtt: Option<Duration>,
	/// When it last gave us a block, or a payment, that was new to us.
	pub block: Option<Instant>,
	pub payment: Option<Instant>,
	safe: bool,
}

impl Rival {
	pub fn new(addr: SocketAddrV4, since: Instant) -> Self {
		Self {
			addr,
			since,
			beat: since,
			rtt: None,
			block: None,
			payment: None,
			safe: false,
		}
	}

	fn net(&self) -> [u8; 2] {
		slash_16(*self.addr.ip())
	}
}

/// One in this many places is for the best at each thing, up to so many: 8 of the 240 there
/// are if not told otherwise. (More would only take longer to find.)
const ONE_IN: usize = 30;
const MOST_EACH: usize = 8;

/// Who of `rivals` is let go; they're those of one address or network if that has all it
/// may have, and if not (`all`), everybody. They have `places` places together. `nets` is
/// by what we know networks apart, and nobody else. `None` if all are safe at `now`. It
/// changes their order, and allocates nothing.
pub fn let_go(
	rivals: &mut [Rival],
	(all, places): (bool, usize),
	nets: &impl BuildHasher,
	now: Instant,
) -> Option<SocketAddrV4> {
	let longest = rivals.iter().min_by_key(|rival| rival.beat)?;
	if now.saturating_duration_since(longest.beat) >= SILENT_AFTER {
		return Some(longest.addr);
	}
	for rival in &mut *rivals {
		rival.safe = now.saturating_duration_since(rival.since) < LEAST_STAY;
	}
	let each = places.div_ceil(ONE_IN).min(MOST_EACH);
	save(rivals, each, |rival| rival.block);
	save(rivals, each, |rival| rival.payment);
	if all {
		save(rivals, each, |rival| rival.rtt.map(Reverse));
		let mut last = None;
		for _ in 0..each {
			// (The next network's that isn't safe, by a hash only we can make.)
			let of = |rival: &Rival| {
				let net = nets.hash_one(rival.net());
				let next = last.is_none_or(|last| net < last);
				next.then_some((net, Reverse(rival.since)))
			};
			last = save(rivals, 1, of).map(|(net, _)| net);
			if last.is_none() {
				break;
			}
		}
	}
	// (Those that are safe first, then the oldest.)
	rivals.sort_unstable_by_key(|rival| (!rival.safe, rival.since));
	let safe = rivals.partition_point(|rival| rival.safe);
	let left = &mut rivals[safe..];
	let half = left.len() / 2;
	let rest = &mut left[half..];
	rest.sort_unstable_by_key(|rival| (rival.net(), rival.since));
	let of_a_net = rest.chunk_by(|a, b| a.net() == b.net());
	let most = of_a_net.max_by_key(|its| (its.len(), its[its.len() - 1].since))?;
	Some(most[most.len() - 1].addr)
}

/// The first `count` by `of`, the most first, of those that aren't safe yet are. What the
/// last was by.
fn save<K: Ord>(rivals: &mut [Rival], count: usize, of: impl Fn(&Rival) -> Option<K>) -> Option<K> {
	let mut last = None;
	for _ in 0..count {
		let left = rivals.iter_mut().filter(|rival| !rival.safe);
		let with = left.filter_map(|rival| Some((of(rival)?, rival)));
		let Some((by, rival)) = with.max_by(|(a, _), (b, _)| a.cmp(b)) else {
			break;
		};
		rival.safe = true;
		last = Some(by);
	}
	last
}

#[cfg(test)]
mod tests {
	use super::*;
	use std::hash::RandomState;
	use std::net::Ipv4Addr;

	/// What `of` may be let go by.
	type Worth = fn(&mut Rival, Instant);

	const HOUR: u64 = 3_600;

	fn secs(n: u64) -> Duration {
		Duration::from_secs(n)
	}

	/// The `n`th host of the network `net`, here for `age` seconds at `now`, and not silent.
	fn rival((net, n): (u8, u8), age: u64, now: Instant) -> Rival {
		let addr = SocketAddrV4::new(Ipv4Addr::new(20, net, 0, n), 3737);
		let mut rival = Rival::new(addr, now - secs(age));
		rival.beat = now;
		rival
	}

	/// Some time after the clock's start, which nothing here is before.
	fn start() -> Instant {
		Instant::now() + secs(100 * HOUR)
	}

	fn gone(rivals: &[Rival], all: (bool, usize), now: Instant) -> Option<SocketAddrV4> {
		let mut rivals = rivals.to_vec();
		let first = let_go(&mut rivals, all, &RandomState::new(), now);
		// (Whatever order they're told of in.)
		rivals.reverse();
		rivals.iter_mut().for_each(|rival| rival.safe = false);
		let again = let_go(&mut rivals, all, &RandomState::new(), now);
		assert_eq!(first.is_some(), again.is_some());
		first
	}

	/// One who'd be let go isn't if he gave us something last, nor if he answers sooner
	/// than all others, but the next one is.
	#[test]
	fn who_is_worth_his_place_is_safe() {
		let now = start();
		let worth: [(&str, bool, Worth); 4] = [
			("a block", false, |it, now| it.block = Some(now)),
			("a payment", false, |it, now| it.payment = Some(now)),
			("a block, all full", true, |it, now| it.block = Some(now)),
			("near", true, |it, _| {
				it.rtt = Some(Duration::from_millis(2))
			}),
		];
		for (what, all, worth) in worth {
			// All of one network, so the newest goes; and each gave something, but
			// earlier, and answers, but later.
			let mut rivals: Vec<_> = (0..20)
				.map(|n| rival((1, n), HOUR + u64::from(n), now))
				.collect();
			for (n, rival) in (0..).zip(&mut rivals) {
				if n > 0 {
					rival.rtt = Some(Duration::from_millis(100 - n));
					rival.block = (n == 19).then(|| now - secs(10));
					rival.payment = (n == 19).then(|| now - secs(10));
				}
			}
			let places = (all, 20);
			assert_eq!(gone(&rivals, places, now), Some(rivals[0].addr), "{what}");
			worth(&mut rivals[0], now);
			assert_eq!(gone(&rivals, places, now), Some(rivals[1].addr), "{what}");
		}
	}

	/// No more than one in thirty places are for those who gave blocks, or payments, or
	/// answer soonest: the others with as much aren't safe for it.
	#[test]
	fn few_are_safe_for_one_thing() {
		let now = start();
		let worth: [Worth; 3] = [
			|it, now| it.block = Some(now),
			|it, now| it.payment = Some(now),
			|it, _| it.rtt = Some(Duration::from_millis(2)),
		];
		for worth in worth {
			let mut rivals: Vec<_> = (0..240)
				.map(|n| rival((1, n), HOUR + u64::from(n), now))
				.collect();
			let count = |rivals: &[Rival]| {
				let mut left = rivals.to_vec();
				let mut went = 0;
				// The newest 16 have it: as they go, the older of them do too.
				while let Some(addr) = let_go(&mut left, (true, 240), &Plain, now) {
					let Some(at) = rivals[..16].iter().position(|rival| rival.addr == addr) else {
						break;
					};
					assert!(at < 16);
					left.retain(|rival| rival.addr != addr);
					went += 1;
				}
				went
			};
			rivals[..16].iter_mut().for_each(|it| worth(it, now));
			assert_eq!(count(&rivals), 8);
		}
	}

	/// Networks told apart by what anybody knows: the last first.
	struct Plain;

	impl BuildHasher for Plain {
		type Hasher = Last;
		fn build_hasher(&self) -> Last {
			Last(0)
		}
	}

	struct Last(u64);

	impl std::hash::Hasher for Last {
		fn finish(&self) -> u64 {
			self.0
		}
		fn write(&mut self, bytes: &[u8]) {
			bytes
				.iter()
				.for_each(|&b| self.0 = self.0 << 8 | u64::from(b));
		}
	}

	/// If all places are taken, whoever's been here longest of each of a few networks is
	/// safe, though he's newer than most: and which networks isn't known to others.
	#[test]
	fn the_oldest_of_a_few_networks_are_safe() {
		let now = start();
		// Of the networks 1 to 9 one host each, newer than the 51 of the network 0.
		let mut rivals: Vec<_> = (0..51)
			.map(|n| rival((0, n), 9 * HOUR + u64::from(n), now))
			.collect();
		rivals.extend((1..=9).map(|net| rival((net, 1), HOUR + u64::from(net), now)));
		// Till only those are left that are safe: two in sixty, by this hash of the
		// networks 9 and 8.
		let mut left = rivals.clone();
		while let Some(addr) = let_go(&mut left, (true, 60), &Plain, now) {
			left.retain(|rival| rival.addr != addr);
		}
		let mut left: Vec<_> = left.iter().map(|rival| rival.net()[1]).collect();
		left.sort_unstable();
		assert_eq!(left, [8, 9]);
		// By ones nobody knows: not always the same.
		let mut kept = [false; 10];
		for _ in 0..200 {
			let nets = RandomState::new();
			let mut rivals: Vec<_> = (1..=9)
				.map(|net| rival((net, 1), HOUR + u64::from(net), now))
				.collect();
			let addr = let_go(&mut rivals, (true, 30), &nets, now).unwrap();
			// The newest goes, unless its network is the one that's safe.
			kept[usize::from(addr.ip().octets()[1])] = true;
		}
		assert!(kept[1] && kept[2], "{kept:?}");
		assert!(!kept[3..].contains(&true), "{kept:?}");
	}

	/// The half that's been here longest is safe, of whatever network; of the others, the
	/// newest goes, of the network that most are from.
	#[test]
	fn the_newest_goes_of_the_network_most_are_from() {
		let now = start();
		let mut rivals = Vec::new();
		// The older half: all of the network 1, which so has most places of all.
		rivals.extend((0..10).map(|n| rival((1, n), 50 * HOUR + u64::from(n), now)));
		// The others: two of the network 1, three of 2, five of their own.
		rivals.extend((10..12).map(|n| rival((1, n), 2 * HOUR + u64::from(n), now)));
		rivals.extend((0..3).map(|n| rival((2, n), 3 * HOUR + u64::from(n), now)));
		rivals.extend((3..8).map(|n| rival((n, 0), HOUR + u64::from(n), now)));
		let of_2 = rival((2, 0), 0, now).addr;
		assert_eq!(gone(&rivals, (false, 20), now), Some(of_2));
		// If two networks have as many, the one of the newest.
		rivals.retain(|rival| rival.addr != of_2);
		let of_1 = rival((1, 10), 0, now).addr;
		assert_eq!(gone(&rivals, (false, 20), now), Some(of_1));
		// If each has one: the newest of all.
		let mut rivals: Vec<_> = (0..20)
			.map(|n| rival((n, 0), HOUR + u64::from(n), now))
			.collect();
		rivals.rotate_left(7);
		assert_eq!(
			gone(&rivals, (false, 20), now),
			Some(rival((0, 0), 0, now).addr)
		);
	}

	/// Who's gone silent goes before all others, whatever he gave, and however long he's
	/// been here; the longest silent first.
	#[test]
	fn who_is_silent_goes_first() {
		let now = start();
		let mut rivals: Vec<_> = (0..20)
			.map(|n| rival((1, n), HOUR + u64::from(n), now))
			.collect();
		let newest = Some(rivals[0].addr);
		rivals[19].block = Some(now);
		rivals[19].beat = now + Duration::from_millis(1) - SILENT_AFTER;
		assert_eq!(gone(&rivals, (true, 20), now), newest);
		rivals[19].beat = now - SILENT_AFTER;
		assert_eq!(gone(&rivals, (true, 20), now), Some(rivals[19].addr));
		rivals[7].beat = now - SILENT_AFTER - secs(1);
		assert_eq!(gone(&rivals, (true, 20), now), Some(rivals[7].addr));
	}

	/// Who came less than a minute ago stays; and so nobody goes if all did. And two that
	/// both gave something last are both safe.
	#[test]
	fn who_just_came_stays() {
		let now = start();
		let mut rivals = vec![rival((1, 0), 59, now), rival((1, 1), 59, now)];
		for all in [false, true] {
			assert_eq!(gone(&rivals, (all, 2), now), None);
		}
		rivals[1].since = now - LEAST_STAY;
		assert_eq!(gone(&rivals, (false, 2), now), Some(rivals[1].addr));
		rivals[0].since = now - LEAST_STAY - secs(1);
		rivals[1].block = Some(now);
		assert_eq!(gone(&rivals, (false, 2), now), Some(rivals[0].addr));
		rivals[0].payment = Some(now);
		assert_eq!(gone(&rivals, (false, 2), now), None);
		assert_eq!(gone(&[], (true, 0), now), None);
	}
}
