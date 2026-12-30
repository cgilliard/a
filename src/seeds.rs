//! Seed nodes: well-known nodes to bootstrap from. See `docs/protocol.md`,
//! "Seeds".
//!
//! A seed is used only when we're short of peers: on the first run, with an
//! empty address book, or when there have been fewer than `--enough-peers`
//! outbound connections (besides seeds) for a minute. Then every seed is
//! dialed at once, asked for addresses like any outbound connection, and
//! kept as a peer until there are enough others; then it's let go. In a
//! small network, the seeds stay as ordinary peers. Their addresses never go
//! in the address book, so the dialer doesn't make every node a permanent
//! peer of the seeds, and they aren't announced.
//!
//! While it has enough peers, a node also checks in with a seed now and
//! then (`--check-in`): it dials one, tells it its address, and lets it go.
//! So a seed that lost its address book learns the network again from the
//! nodes, not from what it kept.
//!
//! Seeds are given as `host:port`, the host a name or an IPv4 address. Names
//! are looked up once, at startup, before the node is ready: a lookup blocks
//! and allocates, which is fine then and not later. Every IPv4 address a name
//! has is used. Fixed peers (`--peer`) are given and looked up the same way
//! ([`resolve`]).

use std::fmt;
use std::io;
use std::net::{SocketAddr, SocketAddrV4, ToSocketAddrs};

/// The built-in seeds, used unless `--seed` is given.
pub const DEFAULT_SEEDS: [&str; 2] = ["tabernacle1.root.sx:3737", "tabernacle2.root.sx:3737"];

/// The most seed addresses used, from all the names together; the peer
/// table keeps room for this many entries.
pub const MAX_SEED_ADDRESSES: usize = 16;

/// The most addresses one `--peer` name gives: each is a fixed peer, with
/// an outbound slot of its own.
pub const MAX_PEER_ADDRESSES: usize = 16;

/// A seed, or a fixed peer, whose name gave no address to use.
#[derive(Debug)]
pub enum LookupProblem {
	/// The lookup failed (no such name, no network, ...).
	LookupFailed(io::Error),
	/// It has addresses, but no IPv4 one.
	NoIpv4,
}

impl fmt::Display for LookupProblem {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			// The OS's own words: whether the name doesn't exist, or there's
			// no network, say.
			Self::LookupFailed(e) => write!(f, "lookup failed: {e}"),
			Self::NoIpv4 => f.write_str("it has no IPv4 address"),
		}
	}
}

/// Looks up each of `names` with `lookup`: every IPv4 address, once, up to
/// `most` in all, taking one from each name in turn, so a name with many
/// can't leave out the others. Returns the addresses, and each name that
/// gave none, with why. (A name that's an address is that address.)
pub fn resolve<'a>(
	names: &[&'a str],
	most: usize,
	mut lookup: impl FnMut(&str) -> io::Result<Vec<SocketAddr>>,
) -> (Vec<SocketAddrV4>, Vec<(&'a str, LookupProblem)>) {
	let mut found: Vec<Vec<SocketAddrV4>> = Vec::new();
	let mut problems = Vec::new();
	for &name in names {
		match lookup(name) {
			Ok(all) => {
				let v4 = all.into_iter().filter_map(|addr| match addr {
					SocketAddr::V4(addr) => Some(addr),
					SocketAddr::V6(_) => None,
				});
				let v4: Vec<_> = v4.collect();
				if v4.is_empty() {
					problems.push((name, LookupProblem::NoIpv4));
				}
				found.push(v4);
			}
			Err(e) => problems.push((name, LookupProblem::LookupFailed(e))),
		}
	}
	let mut addrs = Vec::new();
	let longest = found.iter().map(Vec::len).max().unwrap_or(0);
	for i in 0..longest {
		for &addr in found.iter().filter_map(|of_name| of_name.get(i)) {
			if !addrs.contains(&addr) && addrs.len() < most {
				addrs.push(addr);
			}
		}
	}
	(addrs, problems)
}

/// The real lookup: the OS's resolver, for a name (DNS, `/etc/hosts`, ...) or
/// an address.
pub fn lookup(name: &str) -> io::Result<Vec<SocketAddr>> {
	Ok(name.to_socket_addrs()?.collect())
}

/// For unit tests: addresses only, never a name, so no test needs the
/// network.
#[cfg(test)]
pub fn lookup_addresses_only(name: &str) -> io::Result<Vec<SocketAddr>> {
	match name.parse() {
		Ok(addr) => Ok(vec![addr]),
		Err(_) => Err(io::Error::other("unit tests don't look names up")),
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use std::net::{Ipv4Addr, SocketAddrV6};

	fn v4(last: u8) -> SocketAddr {
		SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::new(203, 0, 113, last), 3737))
	}

	/// A made-up resolver, so the tests need no network.
	fn fake(name: &str) -> io::Result<Vec<SocketAddr>> {
		let v6 = SocketAddr::V6(SocketAddrV6::new(
			"2001:db8::1".parse().unwrap(),
			3737,
			0,
			0,
		));
		match name {
			"one:3737" => Ok(vec![v4(1)]),
			"two:3737" => Ok(vec![v4(2), v6, v4(3), v4(2)]),
			"same:3737" => Ok(vec![v4(1)]),
			"v6only:3737" => Ok(vec![v6]),
			"many:3737" => Ok((10..40).map(v4).collect()),
			_ => Err(io::Error::from(io::ErrorKind::NotFound)),
		}
	}

	fn addrs(lasts: &[u8]) -> Vec<SocketAddrV4> {
		lasts
			.iter()
			.map(|&n| SocketAddrV4::new(Ipv4Addr::new(203, 0, 113, n), 3737))
			.collect()
	}

	#[test]
	fn every_ipv4_address_of_every_name_once() {
		let (found, problems) = resolve(&["one:3737", "two:3737", "same:3737"], 16, fake);
		assert_eq!(found, addrs(&[1, 2, 3]));
		assert!(problems.is_empty());
	}

	#[test]
	fn names_that_give_nothing_say_why() {
		let (found, problems) = resolve(&["missing:3737", "v6only:3737", "one:3737"], 16, fake);
		assert_eq!(found, addrs(&[1]));
		assert!(matches!(
			problems[..],
			[
				("missing:3737", LookupProblem::LookupFailed(_)),
				("v6only:3737", LookupProblem::NoIpv4)
			]
		));
		let said = [&problems[0].1, &problems[1].1].map(ToString::to_string);
		assert!(said[0].starts_with("lookup failed: "));
		assert_eq!(said[1], "it has no IPv4 address");
	}

	#[test]
	fn at_most_as_many_addresses_as_asked() {
		for most in [MAX_SEED_ADDRESSES, 3] {
			let (found, _) = resolve(&["many:3737", "one:3737"], most, fake);
			assert_eq!(found.len(), most);
			assert_eq!(found[..2], addrs(&[10, 1]));
		}
	}

	#[test]
	fn the_real_lookup_takes_addresses_without_a_network() {
		let found = lookup("203.0.113.5:3737").unwrap();
		assert_eq!(found, [v4(5)]);
	}

	#[test]
	fn the_built_in_seeds() {
		assert_eq!(
			DEFAULT_SEEDS,
			["tabernacle1.root.sx:3737", "tabernacle2.root.sx:3737"]
		);
	}

	/// See `peers::tests::audit`.
	#[test]
	fn audit_one_name_with_many_addresses_leaves_room_for_the_others() {
		let (found, _) = resolve(&["many:3737", "one:3737"], MAX_SEED_ADDRESSES, fake);
		assert!(found.contains(&addrs(&[1])[0]), "{found:?}");
	}
}
