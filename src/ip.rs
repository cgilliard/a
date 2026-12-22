//! What an IPv4 address says about where it is, for limits per network.

use std::net::Ipv4Addr;

/// An address only reachable from this machine (loopback) or its own network
/// (private and link-local ranges). Such a peer can't come from the
/// internet, so the per-address limits don't apply, and local test
/// networks of many nodes just work.
pub fn is_local(ip: Ipv4Addr) -> bool {
	ip.is_loopback() || ip.is_private() || ip.is_link_local()
}

/// The /16 network `ip` is in: its first two bytes. Like Bitcoin's network
/// groups: addresses in many of them take many providers, not just many
/// machines.
pub fn slash_16(ip: Ipv4Addr) -> [u8; 2] {
	let [a, b, _, _] = ip.octets();
	[a, b]
}
