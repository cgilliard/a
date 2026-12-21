use crate::error::{Code, Error};
use crate::logger::LogConfig;
use std::net::{Ipv4Addr, SocketAddrV4, SocketAddrV6};

pub struct NodeConfig {
	/// IPv4 only: the node never listens on or talks to IPv6.
	pub listener: SocketAddrV4,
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
  -h, --help                  print this help and exit
  -V, --version               print the version and exit";

	/// Name and version from Cargo.toml, e.g. "tabminer 0.1.0".
	pub const VERSION: &str = concat!(env!("CARGO_PKG_NAME"), " ", env!("CARGO_PKG_VERSION"));

	/// Parses command-line arguments (without the program name).
	///
	/// Accepts `-d`/`--debug`, `-l`/`--listener <ip:port>`, `-h`/`--help` and
	/// `-V`/`--version`. Anything not given keeps its default; if a flag
	/// repeats, the last one wins. `--help` and `--version` stop parsing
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
					let value = args
						.next()
						.ok_or_else(|| Error::new(Code::MissingListenerValue))?;
					config.listener = value.parse().map_err(|_| {
						Error::new(if value.parse::<SocketAddrV6>().is_ok() {
							Code::ListenerIsIpv6
						} else {
							Code::InvalidListenerAddress
						})
					})?;
				}
				_ => return Err(Error::new(Code::UnknownArgument(arg.clone()))),
			}
		}
		Ok(config)
	}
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
}
