//! What an IPv4 address says about where it is, for limits per network.

use std::net::Ipv4Addr;

/// An address only reachable from this machine (loopback) or its own network
/// (private and link-local ranges, and 100.64.0.0/10, which carriers' NATs
/// and private overlays like Tailscale use). Such a peer can't come from the
/// internet, so the per-address limits don't apply, and local test
/// networks of many nodes just work.
pub fn is_local(ip: Ipv4Addr) -> bool {
	let [a, b, ..] = ip.octets();
	let shared = a == 100 && (64..128).contains(&b);
	ip.is_loopback() || ip.is_private() || ip.is_link_local() || shared
}

/// An address no machine can have, on the internet or a local network: "this
/// network" (0.0.0.0/8), protocol assignments (192.0.0.0/24), benchmarking
/// (198.18.0.0/15), multicast (224.0.0.0/4), and reserved, with broadcast
/// (240.0.0.0/4). (Not the ranges for documentation: they're as harmless as
/// any unused address, and our tests use them.)
pub fn is_unusable(ip: Ipv4Addr) -> bool {
	let [a, b, c, _] = ip.octets();
	a == 0 || (a, b, c) == (192, 0, 0) || (a == 198 && (b == 18 || b == 19)) || a >= 224
}

/// The /16 network `ip` is in: its first two bytes. Like Bitcoin's network
/// groups: addresses in many of them take many providers, not just many
/// machines.
pub fn slash_16(ip: Ipv4Addr) -> [u8; 2] {
	let [a, b, _, _] = ip.octets();
	[a, b]
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn ranges_end_where_they_should() {
		let ip = |s: &str| s.parse::<Ipv4Addr>().unwrap();
		for local in ["127.0.0.1", "10.9.9.9", "172.16.0.1", "192.168.1.1"] {
			assert!(is_local(ip(local)), "{local}");
		}
		for local in ["169.254.1.1", "100.64.0.0", "100.127.255.255"] {
			assert!(is_local(ip(local)), "{local}");
		}
		for bad in ["0.0.0.0", "0.255.255.255", "192.0.0.9", "198.18.0.0"] {
			assert!(is_unusable(ip(bad)), "{bad}");
		}
		for bad in ["198.19.255.255", "224.0.0.1", "255.255.255.255"] {
			assert!(is_unusable(ip(bad)), "{bad}");
		}
		for fine in ["1.0.0.0", "100.63.255.255", "100.128.0.0", "192.0.1.0"] {
			assert!(!is_local(ip(fine)) && !is_unusable(ip(fine)), "{fine}");
		}
		for fine in ["198.17.255.255", "198.20.0.0", "223.255.255.255"] {
			assert!(!is_local(ip(fine)) && !is_unusable(ip(fine)), "{fine}");
		}
	}
}
