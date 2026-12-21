use crate::error::{Code, Error};
use crate::logger::LogConfig;
use std::net::{Ipv4Addr, SocketAddrV4, SocketAddrV6};

pub struct NodeConfig {
	/// IPv4 only: the node never listens on or talks to IPv6.
	pub listener: SocketAddrV4,
	/// Peers to connect to at startup (`-p, --peer`, repeatable). The node
	/// keeps trying them until they answer, and reconnects if they drop.
	pub peers: Vec<SocketAddrV4>,
	/// Most peers to be connected to at once. Half-finished handshakes have a
	/// separate limit of the same size.
	pub max_peers: usize,
	pub debug: bool,
	/// The server's logger. Defaults to stdout, without locking, since only
	/// the reader thread logs for now.
	pub log: LogConfig,
	/// `--help` was given; the caller should print `USAGE` and exit.
	pub help: bool,
	/// `--version` was given; the caller should print `VERSION` and exit.
	pub version: bool,
}

impl Default for NodeConfig {
	fn default() -> Self {
		Self {
			listener: SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 3737),
			peers: Vec::new(),
			max_peers: Self::DEFAULT_MAX_PEERS,
			debug: false,
			log: LogConfig {
				sync: false,
				..LogConfig::default()
			},
			help: false,
			version: false,
		}
	}
}

impl NodeConfig {
	pub const USAGE: &str = "\
usage: tabminer [options]

options:
  -d, --debug                 enable debug output
  -l, --listener <ip:port>    IPv4 address and UDP port to listen on
  -p, --peer <ip:port>        IPv4 address of a peer to connect to (repeatable)
      --max-peers <n>         most peers to be connected to at once (default 256)
  -h, --help                  print this help and exit
  -V, --version               print the version and exit";

	/// Bitcoin Core's current default is 200 connections; see
	/// `docs/protocol.md`, "Connecting (HELLO)".
	pub const DEFAULT_MAX_PEERS: usize = 256;

	/// Name and version from Cargo.toml, e.g. "tabminer 0.1.0".
	pub const VERSION: &str = concat!(env!("CARGO_PKG_NAME"), " ", env!("CARGO_PKG_VERSION"));

	/// Parses command-line arguments (without the program name).
	///
	/// Accepts `-d`/`--debug`, `-l`/`--listener <ip:port>`,
	/// `-p`/`--peer <ip:port>` (repeatable), `--max-peers <n>`, `-h`/`--help`
	/// and `-V`/`--version`. Anything not given keeps its default; if another
	/// flag repeats, the last one wins. `--help` and `--version` stop parsing
	/// immediately and set their field.
	pub fn try_parse(args: &[String]) -> Result<Self, Error> {
		let mut config = Self::default();
		let mut args = args.iter();
		while let Some(arg) = args.next() {
			match arg.as_str() {
				"-h" | "--help" => {
					config.help = true;
					break;
				}
				"-V" | "--version" => {
					config.version = true;
					break;
				}
				"-d" | "--debug" => config.debug = true,
				"-l" | "--listener" => {
					config.listener = ipv4_value(
						args.next(),
						Code::MissingListenerValue,
						Code::InvalidListenerAddress,
						Code::ListenerIsIpv6,
					)?;
				}
				"-p" | "--peer" => {
					let peer = ipv4_value(
						args.next(),
						Code::MissingPeerValue,
						Code::InvalidPeerAddress,
						Code::PeerIsIpv6,
					)?;
					if !config.peers.contains(&peer) {
						config.peers.push(peer);
					}
				}
				"--max-peers" => {
					let value = args
						.next()
						.ok_or_else(|| Error::new(Code::MissingMaxPeersValue))?;
					config.max_peers = match value.parse::<u16>() {
						Ok(n) if n > 0 => usize::from(n),
						_ => return Err(Error::new(Code::InvalidMaxPeers)),
					};
				}
				_ => return Err(Error::new(Code::UnknownArgument(arg.clone()))),
			}
		}
		Ok(config)
	}
}

/// Parses an `ip:port` option value, which must be IPv4.
fn ipv4_value(
	value: Option<&String>,
	missing: Code,
	invalid: Code,
	ipv6: Code,
) -> Result<SocketAddrV4, Error> {
	let value = value.ok_or_else(|| Error::new(missing))?;
	value.parse().map_err(|_| {
		Error::new(if value.parse::<SocketAddrV6>().is_ok() {
			ipv6
		} else {
			invalid
		})
	})
}

#[cfg(test)]
mod tests {
	use super::*;

	fn parse(args: &[&str]) -> Result<NodeConfig, Error> {
		let args: Vec<String> = args.iter().map(|s| s.to_string()).collect();
		NodeConfig::try_parse(&args)
	}

	fn parse_err(args: &[&str]) -> Code {
		match parse(args) {
			Ok(_) => panic!("expected {args:?} to fail"),
			Err(e) => e.code().clone(),
		}
	}

	#[test]
	fn no_args_gives_defaults() {
		let c = parse(&[]).unwrap();
		assert_eq!(c.listener, NodeConfig::default().listener);
		assert!(!c.debug);
		assert!(!c.help);
		assert!(!c.version);
	}

	#[test]
	fn version_sets_flag_and_stops_parsing() {
		assert!(parse(&["--version"]).unwrap().version);
		assert!(parse(&["--version", "--bogus"]).unwrap().version);
	}

	#[test]
	fn first_of_help_or_version_wins() {
		let c = parse(&["--version", "--help"]).unwrap();
		assert!(c.version && !c.help);
		let c = parse(&["--help", "--version"]).unwrap();
		assert!(c.help && !c.version);
	}

	#[test]
	fn version_is_name_and_cargo_version() {
		assert_eq!(
			NodeConfig::VERSION,
			format!("tabminer {}", env!("CARGO_PKG_VERSION"))
		);
	}

	#[test]
	fn help_sets_flag() {
		assert!(parse(&["--help"]).unwrap().help);
		assert!(parse(&["--debug", "--help"]).unwrap().help);
	}

	#[test]
	fn help_stops_parsing() {
		// Anything after --help is ignored, even if it would be an error.
		assert!(parse(&["--help", "--bogus"]).unwrap().help);
		assert!(parse(&["--help", "--listener"]).unwrap().help);
	}

	#[test]
	fn parses_both_flags() {
		let c = parse(&["--listener", "127.0.0.1:9000", "--debug"]).unwrap();
		assert_eq!(c.listener, "127.0.0.1:9000".parse().unwrap());
		assert!(c.debug);
	}

	#[test]
	fn short_flags_match_long_flags() {
		let c = parse(&["-l", "127.0.0.1:9000", "-d"]).unwrap();
		assert_eq!(c.listener, "127.0.0.1:9000".parse().unwrap());
		assert!(c.debug);
		assert!(parse(&["-h"]).unwrap().help);
		assert!(parse(&["-V"]).unwrap().version);
		assert_eq!(parse_err(&["-l"]), Code::MissingListenerValue);
		assert_eq!(parse_err(&["-l", "nope"]), Code::InvalidListenerAddress);
	}

	#[test]
	fn short_flags_are_case_sensitive_and_not_combined() {
		assert_eq!(parse_err(&["-v"]), Code::UnknownArgument("-v".into()));
		assert_eq!(parse_err(&["-dh"]), Code::UnknownArgument("-dh".into()));
	}

	#[test]
	fn ipv6_listener_is_rejected() {
		for addr in ["[::1]:9000", "[::]:3737", "[::ffff:127.0.0.1]:9000"] {
			assert_eq!(
				parse_err(&["--listener", addr]),
				Code::ListenerIsIpv6,
				"{addr}"
			);
		}
	}

	#[test]
	fn last_listener_wins() {
		let c = parse(&["--listener", "127.0.0.1:1", "--listener", "127.0.0.1:2"]).unwrap();
		assert_eq!(c.listener.port(), 2);
	}

	#[test]
	fn listener_without_value() {
		assert_eq!(parse_err(&["--listener"]), Code::MissingListenerValue);
	}

	#[test]
	fn listener_with_bad_address() {
		assert_eq!(
			parse_err(&["--listener", "nope"]),
			Code::InvalidListenerAddress
		);
		assert_eq!(
			parse_err(&["--listener", "127.0.0.1"]),
			Code::InvalidListenerAddress
		);
		assert_eq!(
			parse_err(&["--listener", "--debug"]),
			Code::InvalidListenerAddress
		);
	}

	#[test]
	fn unknown_argument() {
		assert_eq!(
			parse_err(&["--bogus"]),
			Code::UnknownArgument("--bogus".into())
		);
		assert_eq!(
			parse_err(&["--debug", "yes"]),
			Code::UnknownArgument("yes".into())
		);
	}

	#[test]
	fn no_peers_and_256_max_by_default() {
		let c = parse(&[]).unwrap();
		assert!(c.peers.is_empty());
		assert_eq!(c.max_peers, 256);
	}

	#[test]
	fn peer_repeats_and_keeps_order() {
		let c = parse(&[
			"--peer",
			"203.0.113.5:3737",
			"-p",
			"198.51.100.7:4000",
			"--peer",
			"203.0.113.5:3737",
		])
		.unwrap();
		// The repeated address is listed once.
		assert_eq!(
			c.peers,
			[
				"203.0.113.5:3737".parse::<SocketAddrV4>().unwrap(),
				"198.51.100.7:4000".parse().unwrap(),
			]
		);
	}

	#[test]
	fn peer_errors() {
		assert_eq!(parse_err(&["--peer"]), Code::MissingPeerValue);
		assert_eq!(parse_err(&["-p", "nope"]), Code::InvalidPeerAddress);
		assert_eq!(parse_err(&["-p", "203.0.113.5"]), Code::InvalidPeerAddress);
		assert_eq!(parse_err(&["--peer", "[::1]:3737"]), Code::PeerIsIpv6);
	}

	#[test]
	fn max_peers() {
		assert_eq!(parse(&["--max-peers", "8"]).unwrap().max_peers, 8);
		assert_eq!(parse(&["--max-peers", "65535"]).unwrap().max_peers, 65535);
		assert_eq!(parse_err(&["--max-peers"]), Code::MissingMaxPeersValue);
		for bad in ["0", "65536", "-1", "lots", ""] {
			assert_eq!(
				parse_err(&["--max-peers", bad]),
				Code::InvalidMaxPeers,
				"{bad:?}"
			);
		}
	}
}
