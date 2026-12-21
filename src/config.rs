use crate::error::{Code, Error};
use crate::logger::{LogConfig, LogName};
use crate::peers::Limits;
use crate::units::{parse_duration, parse_size};
use std::fs;
use std::io;
use std::net::{Ipv4Addr, SocketAddrV4, SocketAddrV6};
use std::path::{Path, PathBuf};
use std::time::Duration;

/// One log's options.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogOptions {
	/// `--main-log` etc. `None` means `<logs dir>/<name>.log`. A relative
	/// path is relative to the current directory.
	pub path: Option<PathBuf>,
	/// Rotate after this long (`--main-log-max-age` etc.).
	pub max_age: Duration,
	/// Rotate before the file would pass this many bytes
	/// (`--main-log-max-size` etc.).
	pub max_size: u64,
}

impl Default for LogOptions {
	fn default() -> Self {
		Self {
			path: None,
			max_age: LogConfig::DEFAULT_MAX_AGE,
			max_size: LogConfig::DEFAULT_MAX_SIZE,
		}
	}
}

pub struct NodeConfig {
	/// IPv4 only: the node never listens on or talks to IPv6.
	pub listener: SocketAddrV4,
	/// Peers to connect to at startup (`-p, --peer`, repeatable). The node
	/// keeps trying them until they answer, and reconnects if they drop.
	pub peers: Vec<SocketAddrV4>,
	/// Most peers to be connected to at once, inbound and outbound.
	pub max_peers: usize,
	/// `--max-outbound-peers`: room kept for the connections we start (to
	/// seeds, for now). Inbound connections get the rest of `max_peers`.
	/// `None` means the default: 16, or `max_peers` if that's smaller.
	pub max_outbound_peers: Option<usize>,
	/// `--max-inbound-per-ip`: most inbound connections from one IP address.
	pub max_inbound_per_ip: usize,
	/// `--max-inbound-per-16`: most inbound connections from one /16
	/// network. Neither per-address limit applies to local addresses
	/// (loopback, private and link-local ranges).
	pub max_inbound_per_16: usize,
	pub debug: bool,
	/// `--data-dir`: where the node keeps its data, and its logs unless
	/// `--logs-dir` or a log's own path says otherwise. Created at startup if
	/// it doesn't exist. `None` means the platform's default (see
	/// `platform::default_data_dir`).
	pub data_dir: Option<PathBuf>,
	/// `--logs-dir`: where the logs go unless a log's own path is given. It
	/// must already exist.
	pub logs_dir: Option<PathBuf>,
	/// The main log: written by every thread, so it's sync (shared, with a
	/// lock). Debug messages, and events like peers timing out, go here.
	pub main_log: LogOptions,
	/// A line for each packet the reader acts on, written only by its own
	/// thread, so not sync.
	pub request_log: LogOptions,
	/// `--request-log-queue`: how many entries can wait for the request-log
	/// thread. When it's full, entries are dropped (and counted).
	pub request_log_queue: usize,
	/// Counts of what the node did, written only by its own thread, so not
	/// sync. See `stats`.
	pub stat_log: LogOptions,
	/// `--stat-log-interval`: how often the stat log gets a line.
	pub stat_log_interval: Duration,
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
			max_outbound_peers: None,
			max_inbound_per_ip: Self::DEFAULT_MAX_INBOUND_PER_IP,
			max_inbound_per_16: Self::DEFAULT_MAX_INBOUND_PER_16,
			debug: false,
			data_dir: None,
			logs_dir: None,
			main_log: LogOptions::default(),
			request_log: LogOptions::default(),
			request_log_queue: Self::DEFAULT_REQUEST_LOG_QUEUE,
			stat_log: LogOptions::default(),
			stat_log_interval: Self::DEFAULT_STAT_LOG_INTERVAL,
			help: false,
			version: false,
		}
	}
}

/// Which of a log's options a command-line flag sets.
#[derive(Clone, Copy)]
enum LogOption {
	Path,
	MaxAge,
	MaxSize,
}

/// Every log option's flag.
const LOG_FLAGS: [(&str, LogName, LogOption); 9] = [
	("--main-log", LogName::Main, LogOption::Path),
	("--main-log-max-age", LogName::Main, LogOption::MaxAge),
	("--main-log-max-size", LogName::Main, LogOption::MaxSize),
	("--request-log", LogName::Request, LogOption::Path),
	("--request-log-max-age", LogName::Request, LogOption::MaxAge),
	(
		"--request-log-max-size",
		LogName::Request,
		LogOption::MaxSize,
	),
	("--stat-log", LogName::Stat, LogOption::Path),
	("--stat-log-max-age", LogName::Stat, LogOption::MaxAge),
	("--stat-log-max-size", LogName::Stat, LogOption::MaxSize),
];

impl NodeConfig {
	pub const USAGE: &str = "\
usage: tabminer [options]

options:
  -d, --debug                     log every packet to the main log and stderr
  -l, --listener <ip:port>        IPv4 address and UDP port to listen on
                                  (default 0.0.0.0:3737)
  -p, --peer <ip:port>            IPv4 address of a peer to connect to (repeatable)
      --max-peers <n>             most peers to be connected to at once (default 256)
      --max-outbound-peers <n>    of those, room kept for the connections this node
                                  starts (default 16)
      --max-inbound-per-ip <n>    most inbound connections from one IP address
                                  (default 2)
      --max-inbound-per-16 <n>    most inbound connections from one /16 network
                                  (default 8). Neither limit applies to local
                                  addresses: 127.x, 10.x, 172.16-31.x, 192.168.x,
                                  169.254.x
      --data-dir <dir>            where the node keeps its data, and its logs unless
                                  set below; created if missing (default ~/.tabminer;
                                  macOS: ~/Library/Application Support/Tabminer;
                                  Windows: %LOCALAPPDATA%\\Tabminer)
      --logs-dir <dir>            directory for all three logs; must exist
                                  (default: the data directory)
      --main-log <file>           main log file (default <logs dir>/main.log)
      --main-log-max-age <time>   rotate the main log after this long, e.g. 30m, 1h,
                                  7d (default 1h)
      --main-log-max-size <size>  rotate the main log before it passes this size,
                                  e.g. 512K, 10M, 1G (default 1M)
      --request-log <file>        request log file (default <logs dir>/request.log)
      --request-log-max-age <time>
      --request-log-max-size <size>
      --request-log-queue <n>     request log entries that can wait to be written;
                                  more are dropped (default 8192)
      --stat-log <file>           stat log file (default <logs dir>/stat.log)
      --stat-log-max-age <time>
      --stat-log-max-size <size>
      --stat-log-interval <time>  how often the stat log gets a line, with a summary
                                  every 6 (default 10s)
  -h, --help                      print this help and exit
  -V, --version                   print the version and exit";

	/// Bitcoin Core's current default is 200 connections; see
	/// `docs/protocol.md`, "Connecting (HELLO)".
	pub const DEFAULT_MAX_PEERS: usize = 256;

	/// Bitcoin Core keeps 10 outbound connections (8 full-relay, 2
	/// block-relay-only).
	pub const DEFAULT_MAX_OUTBOUND_PEERS: usize = 16;

	pub const DEFAULT_MAX_INBOUND_PER_IP: usize = 2;

	/// So filling the 240 inbound slots takes addresses in at least 30
	/// networks.
	pub const DEFAULT_MAX_INBOUND_PER_16: usize = 8;

	/// Each queue slot is 32 bytes (a 24-byte entry plus the channel's
	/// counter), so this is 256 KiB.
	pub const DEFAULT_REQUEST_LOG_QUEUE: usize = 8192;

	/// The largest `--request-log-queue`.
	pub const MAX_REQUEST_LOG_QUEUE: usize = 1 << 20;

	/// A stat log line every 10 seconds, so a summary every minute.
	pub const DEFAULT_STAT_LOG_INTERVAL: Duration = Duration::from_secs(10);

	/// Name and version from Cargo.toml, e.g. "tabminer 0.1.0".
	pub const VERSION: &str = concat!(env!("CARGO_PKG_NAME"), " ", env!("CARGO_PKG_VERSION"));

	/// Parses command-line arguments (without the program name); see
	/// `USAGE`. Anything not given keeps its default; if a flag other than
	/// `--peer` repeats, the last one wins. `--help` and `--version` stop
	/// parsing immediately and set their field.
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
						"--listener",
						Code::InvalidListenerAddress,
						Code::ListenerIsIpv6,
					)?;
				}
				"-p" | "--peer" => {
					let peer = ipv4_value(
						args.next(),
						"--peer",
						Code::InvalidPeerAddress,
						Code::PeerIsIpv6,
					)?;
					if !config.peers.contains(&peer) {
						config.peers.push(peer);
					}
				}
				"--max-peers" => {
					config.max_peers = match value(args.next(), "--max-peers")?.parse::<u16>() {
						Ok(n) if n > 0 => usize::from(n),
						_ => return Err(Error::new(Code::InvalidMaxPeers)),
					};
				}
				"--max-outbound-peers" => {
					config.max_outbound_peers =
						match value(args.next(), "--max-outbound-peers")?.parse::<u16>() {
							Ok(n) => Some(usize::from(n)),
							_ => return Err(Error::new(Code::InvalidMaxOutboundPeers)),
						};
				}
				"--max-inbound-per-ip" => {
					config.max_inbound_per_ip =
						match value(args.next(), "--max-inbound-per-ip")?.parse::<u16>() {
							Ok(n) if n > 0 => usize::from(n),
							_ => return Err(Error::new(Code::InvalidMaxInboundPerIp)),
						};
				}
				"--max-inbound-per-16" => {
					config.max_inbound_per_16 =
						match value(args.next(), "--max-inbound-per-16")?.parse::<u16>() {
							Ok(n) if n > 0 => usize::from(n),
							_ => return Err(Error::new(Code::InvalidMaxInboundPer16)),
						};
				}
				"--request-log-queue" => {
					config.request_log_queue =
						match value(args.next(), "--request-log-queue")?.parse::<usize>() {
							Ok(n) if (1..=Self::MAX_REQUEST_LOG_QUEUE).contains(&n) => n,
							_ => return Err(Error::new(Code::InvalidRequestLogQueue)),
						};
				}
				"--stat-log-interval" => {
					let flag = "--stat-log-interval";
					config.stat_log_interval = parse_duration(value(args.next(), flag)?)
						.ok_or_else(|| Error::new(Code::InvalidDuration(flag)))?;
				}
				"--data-dir" => config.data_dir = Some(path_value(args.next(), "--data-dir")?),
				"--logs-dir" => config.logs_dir = Some(path_value(args.next(), "--logs-dir")?),
				other => {
					let Some(&(flag, name, option)) = LOG_FLAGS.iter().find(|f| f.0 == other)
					else {
						return Err(Error::new(Code::UnknownArgument(arg.clone())));
					};
					let log = config.log_mut(name);
					match option {
						LogOption::Path => log.path = Some(path_value(args.next(), flag)?),
						LogOption::MaxAge => {
							log.max_age = parse_duration(value(args.next(), flag)?)
								.ok_or_else(|| Error::new(Code::InvalidDuration(flag)))?;
						}
						LogOption::MaxSize => {
							log.max_size = parse_size(value(args.next(), flag)?)
								.ok_or_else(|| Error::new(Code::InvalidSize(flag)))?;
						}
					}
				}
			}
		}
		if config
			.max_outbound_peers
			.is_some_and(|n| n > config.max_peers)
		{
			return Err(Error::new(Code::MaxOutboundOverMaxPeers));
		}
		Ok(config)
	}

	/// The connection limits for the peer table, with the outbound default
	/// applied.
	pub fn peer_limits(&self) -> Limits {
		Limits {
			max_peers: self.max_peers,
			max_outbound: self
				.max_outbound_peers
				.unwrap_or(Self::DEFAULT_MAX_OUTBOUND_PEERS.min(self.max_peers)),
			max_inbound_per_ip: self.max_inbound_per_ip,
			max_inbound_per_16: self.max_inbound_per_16,
		}
	}

	pub fn log(&self, name: LogName) -> &LogOptions {
		match name {
			LogName::Main => &self.main_log,
			LogName::Request => &self.request_log,
			LogName::Stat => &self.stat_log,
		}
	}

	fn log_mut(&mut self, name: LogName) -> &mut LogOptions {
		match name {
			LogName::Main => &mut self.main_log,
			LogName::Request => &mut self.request_log,
			LogName::Stat => &mut self.stat_log,
		}
	}

	/// Where everything goes. A log's file is its own path if given, else
	/// `<logs dir>/<name>.log`. The logs directory is `--logs-dir` if given,
	/// else the data directory, which is `--data-dir` if given, else
	/// `default_data_dir` (`platform::default_data_dir()` in a real node).
	/// Fails with `DataDirUnknown` if neither gives a data directory. Doesn't
	/// touch the filesystem; see `prepare`.
	pub fn paths(&self, default_data_dir: Option<PathBuf>) -> Result<Paths, Error> {
		let data_dir = match &self.data_dir {
			Some(dir) => dir.clone(),
			None => default_data_dir.ok_or_else(|| Error::new(Code::DataDirUnknown))?,
		};
		let logs_dir = self.logs_dir.clone().unwrap_or_else(|| data_dir.clone());
		let log = |name: LogName| {
			let path = self.log(name).path.clone();
			path.unwrap_or_else(|| logs_dir.join(name.file_name()))
		};
		Ok(Paths {
			main_log: log(LogName::Main),
			request_log: log(LogName::Request),
			stat_log: log(LogName::Stat),
			data_dir,
			logs_dir,
		})
	}

	/// Gets the filesystem ready for `paths`: creates the data directory if
	/// it doesn't exist; checks that `--logs-dir`, if given, exists; and
	/// checks each log's path isn't a directory and its directory exists.
	/// Opening the log files is left to the loggers, so this creates no
	/// files.
	pub fn prepare(&self, paths: &Paths) -> Result<(), Error> {
		create_data_dir(&paths.data_dir)?;
		if self.logs_dir.is_some() {
			if !paths.logs_dir.exists() {
				return Err(Error::new(Code::LogsDirNotFound));
			}
			if !paths.logs_dir.is_dir() {
				return Err(Error::new(Code::LogsDirNotADirectory));
			}
		}
		for name in [LogName::Main, LogName::Request, LogName::Stat] {
			let path = paths.log(name);
			if path.is_dir() {
				return Err(Error::new(Code::LogFileIsDirectory(name)));
			}
			// "main.log" has an empty parent: the current directory.
			let parent = path.parent().filter(|p| !p.as_os_str().is_empty());
			if !parent.unwrap_or(Path::new(".")).is_dir() {
				return Err(Error::new(Code::LogDirNotFound(name)));
			}
		}
		Ok(())
	}

	/// The main log's logger configuration. It's sync, so any thread can
	/// write to it.
	pub fn main_log_config(&self, paths: &Paths) -> LogConfig {
		self.log_config(LogName::Main, paths, true)
	}

	/// The request log's logger configuration. Only the request-log thread
	/// writes to it, so it isn't sync.
	pub fn request_log_config(&self, paths: &Paths) -> LogConfig {
		self.log_config(LogName::Request, paths, false)
	}

	/// The stat log's logger configuration. Only the stat thread writes to
	/// it, so it isn't sync.
	pub fn stat_log_config(&self, paths: &Paths) -> LogConfig {
		self.log_config(LogName::Stat, paths, false)
	}

	fn log_config(&self, name: LogName, paths: &Paths, sync: bool) -> LogConfig {
		let options = self.log(name);
		LogConfig {
			name,
			sync,
			path: Some(paths.log(name).to_path_buf()),
			max_age: options.max_age,
			max_size: options.max_size,
		}
	}
}

/// Where everything goes, once the defaults are applied; see
/// `NodeConfig::paths`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Paths {
	pub data_dir: PathBuf,
	/// `--logs-dir`, or the data directory.
	pub logs_dir: PathBuf,
	pub main_log: PathBuf,
	pub request_log: PathBuf,
	pub stat_log: PathBuf,
}

impl Paths {
	pub fn log(&self, name: LogName) -> &Path {
		match name {
			LogName::Main => &self.main_log,
			LogName::Request => &self.request_log,
			LogName::Stat => &self.stat_log,
		}
	}
}

/// Creates the data directory (and any missing parents) unless it exists.
fn create_data_dir(dir: &Path) -> Result<(), Error> {
	// Something that isn't a directory, at the path or in the way of it.
	// Checked up front because OSes report this with different errors.
	if dir
		.ancestors()
		.find(|a| a.exists())
		.is_some_and(|a| !a.is_dir())
	{
		return Err(Error::new(Code::DataDirNotADirectory));
	}
	fs::create_dir_all(dir).map_err(|e| data_dir_error(&e))
}

fn data_dir_error(e: &io::Error) -> Error {
	Error::new(match e.kind() {
		io::ErrorKind::PermissionDenied => Code::DataDirPermissionDenied,
		kind => Code::UnknownIOError {
			kind,
			errno: e.raw_os_error(),
		},
	})
}

/// An option's value, or `MissingValue` if the arguments ran out.
fn value<'a>(value: Option<&'a String>, option: &'static str) -> Result<&'a str, Error> {
	value
		.map(String::as_str)
		.ok_or_else(|| Error::new(Code::MissingValue(option)))
}

/// A path option's value. An empty path counts as missing.
fn path_value(arg: Option<&String>, option: &'static str) -> Result<PathBuf, Error> {
	match value(arg, option)? {
		"" => Err(Error::new(Code::MissingValue(option))),
		path => Ok(PathBuf::from(path)),
	}
}

/// Parses an `ip:port` option value, which must be IPv4.
fn ipv4_value(
	arg: Option<&String>,
	option: &'static str,
	invalid: Code,
	ipv6: Code,
) -> Result<SocketAddrV4, Error> {
	let value = value(arg, option)?;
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
		assert_eq!(parse_err(&["-l"]), Code::MissingValue("--listener"));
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
		assert_eq!(parse_err(&["--listener"]), Code::MissingValue("--listener"));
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
		assert_eq!(parse_err(&["--peer"]), Code::MissingValue("--peer"));
		assert_eq!(parse_err(&["-p", "nope"]), Code::InvalidPeerAddress);
		assert_eq!(parse_err(&["-p", "203.0.113.5"]), Code::InvalidPeerAddress);
		assert_eq!(parse_err(&["--peer", "[::1]:3737"]), Code::PeerIsIpv6);
	}

	#[test]
	fn max_peers() {
		assert_eq!(parse(&["--max-peers", "8"]).unwrap().max_peers, 8);
		assert_eq!(parse(&["--max-peers", "65535"]).unwrap().max_peers, 65535);
		assert_eq!(
			parse_err(&["--max-peers"]),
			Code::MissingValue("--max-peers")
		);
		for bad in ["0", "65536", "-1", "lots", ""] {
			assert_eq!(
				parse_err(&["--max-peers", bad]),
				Code::InvalidMaxPeers,
				"{bad:?}"
			);
		}
	}

	fn s(secs: u64) -> Duration {
		Duration::from_secs(secs)
	}

	#[test]
	fn logs_default_to_1_hour_and_1_mib() {
		let c = parse(&[]).unwrap();
		for log in [&c.main_log, &c.request_log, &c.stat_log] {
			assert_eq!(*log, LogOptions::default());
			assert_eq!(
				(log.path.clone(), log.max_age, log.max_size),
				(None, s(3600), 1 << 20)
			);
		}
		assert_eq!((c.data_dir, c.logs_dir), (None, None));
	}

	#[test]
	fn every_log_flag_sets_its_option() {
		for (flag, name, option) in LOG_FLAGS {
			let value = match option {
				LogOption::Path => "some/where.log",
				LogOption::MaxAge => "90m",
				LogOption::MaxSize => "3M",
			};
			let c = parse(&[flag, value]).unwrap();
			let mut expected = LogOptions::default();
			match option {
				LogOption::Path => expected.path = Some("some/where.log".into()),
				LogOption::MaxAge => expected.max_age = s(90 * 60),
				LogOption::MaxSize => expected.max_size = 3 << 20,
			}
			assert_eq!(*c.log(name), expected, "{flag}");
			// The other logs keep their defaults.
			for other in [LogName::Main, LogName::Request, LogName::Stat] {
				if other != name {
					assert_eq!(*c.log(other), LogOptions::default(), "{flag}");
				}
			}
		}
	}

	#[test]
	fn bad_sizes_and_durations_name_their_flag() {
		assert_eq!(
			parse_err(&["--stat-log-max-size", "10MB"]),
			Code::InvalidSize("--stat-log-max-size")
		);
		assert_eq!(
			parse_err(&["--request-log-max-age", "1hr"]),
			Code::InvalidDuration("--request-log-max-age")
		);
		assert_eq!(
			parse_err(&["--main-log-max-size", "0"]),
			Code::InvalidSize("--main-log-max-size")
		);
	}

	#[test]
	fn every_option_needs_a_value() {
		let options = [
			"--listener",
			"--peer",
			"--max-peers",
			"--max-outbound-peers",
			"--max-inbound-per-ip",
			"--max-inbound-per-16",
			"--request-log-queue",
			"--data-dir",
			"--logs-dir",
		];
		let log_flags = LOG_FLAGS.iter().map(|f| f.0);
		for option in options.into_iter().chain(log_flags) {
			assert_eq!(parse_err(&[option]), Code::MissingValue(option));
		}
		// An empty path counts as missing.
		for option in ["--data-dir", "--logs-dir", "--main-log"] {
			assert_eq!(parse_err(&[option, ""]), Code::MissingValue(option));
		}
	}

	#[test]
	fn directories() {
		let c = parse(&["--data-dir", "/var/lib/tm", "--logs-dir", "logs"]).unwrap();
		assert_eq!(c.data_dir, Some("/var/lib/tm".into()));
		assert_eq!(c.logs_dir, Some("logs".into()));
	}

	fn paths(args: &[&str], default: Option<&str>) -> Result<Paths, Error> {
		parse(args).unwrap().paths(default.map(PathBuf::from))
	}

	#[test]
	fn log_paths_follow_the_order_of_precedence() {
		let p = |s: &str| PathBuf::from(s);
		// Nothing given: everything in the default data directory.
		let got = paths(&[], Some("/home/u/.tabminer")).unwrap();
		assert_eq!(got.data_dir, p("/home/u/.tabminer"));
		assert_eq!(got.logs_dir, p("/home/u/.tabminer"));
		assert_eq!(got.main_log, p("/home/u/.tabminer/main.log"));
		assert_eq!(got.request_log, p("/home/u/.tabminer/request.log"));
		assert_eq!(got.stat_log, p("/home/u/.tabminer/stat.log"));
		// --data-dir beats the default.
		let got = paths(&["--data-dir", "/data"], Some("/home/u/.tabminer")).unwrap();
		assert_eq!(
			(got.data_dir, got.main_log),
			(p("/data"), p("/data/main.log"))
		);
		// --logs-dir beats --data-dir, for the logs only.
		let got = paths(&["--data-dir", "/data", "--logs-dir", "/logs"], None).unwrap();
		assert_eq!(got.data_dir, p("/data"));
		assert_eq!(got.logs_dir, p("/logs"));
		assert_eq!(got.stat_log, p("/logs/stat.log"));
		// A log's own path beats both, and only for that log. Relative paths
		// stay relative (to the current directory).
		let args = [
			"--logs-dir",
			"/logs",
			"--main-log",
			"my.log",
			"--request-log",
			"/r/req.log",
		];
		let got = paths(&args, Some("/home/u/.tabminer")).unwrap();
		assert_eq!(got.main_log, p("my.log"));
		assert_eq!(got.request_log, p("/r/req.log"));
		assert_eq!(got.stat_log, p("/logs/stat.log"));
		let got = paths(&["--data-dir", "rel"], None).unwrap();
		assert_eq!(got.main_log, p("rel/main.log"));
	}

	#[test]
	fn no_data_directory_at_all_is_an_error() {
		let code = |r: Result<Paths, Error>| r.unwrap_err().code().clone();
		assert_eq!(code(paths(&[], None)), Code::DataDirUnknown);
		// Even with every log's path given: the data directory is for data.
		let all_logs = ["--main-log", "a", "--request-log", "b", "--stat-log", "c"];
		assert_eq!(code(paths(&all_logs, None)), Code::DataDirUnknown);
	}

	#[test]
	fn connection_limits() {
		let limits = |args: &[&str]| parse(args).unwrap().peer_limits();
		let l = limits(&[]);
		assert_eq!(
			(l.max_peers, l.max_outbound, l.max_inbound_per_ip),
			(256, 16, 2)
		);
		assert_eq!(l.max_inbound_per_16, 8);
		assert_eq!(limits(&["--max-inbound-per-16", "3"]).max_inbound_per_16, 3);
		// The outbound default never exceeds --max-peers.
		assert_eq!(limits(&["--max-peers", "8"]).max_outbound, 8);
		let l = limits(&["--max-outbound-peers", "4", "--max-inbound-per-ip", "9"]);
		assert_eq!((l.max_outbound, l.max_inbound_per_ip), (4, 9));
		assert_eq!(limits(&["--max-outbound-peers", "0"]).max_outbound, 0);
		assert_eq!(
			parse_err(&["--max-peers", "8", "--max-outbound-peers", "9"]),
			Code::MaxOutboundOverMaxPeers
		);
		for bad in ["-1", "65536", "x"] {
			assert_eq!(
				parse_err(&["--max-outbound-peers", bad]),
				Code::InvalidMaxOutboundPeers
			);
		}
		for bad in ["0", "65536", "x"] {
			assert_eq!(
				parse_err(&["--max-inbound-per-ip", bad]),
				Code::InvalidMaxInboundPerIp
			);
			assert_eq!(
				parse_err(&["--max-inbound-per-16", bad]),
				Code::InvalidMaxInboundPer16
			);
		}
	}

	#[test]
	fn stat_log_interval() {
		let interval = |args: &[&str]| parse(args).unwrap().stat_log_interval;
		assert_eq!(interval(&[]), Duration::from_secs(10));
		assert_eq!(
			interval(&["--stat-log-interval", "30s"]),
			Duration::from_secs(30)
		);
		assert_eq!(
			interval(&["--stat-log-interval", "1m"]),
			Duration::from_secs(60)
		);
		for bad in ["0", "0s", "-1", "soon", "10ms"] {
			assert_eq!(
				parse_err(&["--stat-log-interval", bad]),
				Code::InvalidDuration("--stat-log-interval"),
				"{bad:?}"
			);
		}
		assert_eq!(
			parse_err(&["--stat-log-interval"]),
			Code::MissingValue("--stat-log-interval")
		);
	}

	#[test]
	fn request_log_queue() {
		assert_eq!(parse(&[]).unwrap().request_log_queue, 8192);
		assert_eq!(
			parse(&["--request-log-queue", "1"])
				.unwrap()
				.request_log_queue,
			1
		);
		let max = parse(&["--request-log-queue", "1048576"]).unwrap();
		assert_eq!(max.request_log_queue, 1 << 20);
		for bad in ["0", "1048577", "-1", "lots", "8K"] {
			assert_eq!(
				parse_err(&["--request-log-queue", bad]),
				Code::InvalidRequestLogQueue,
				"{bad:?}"
			);
		}
	}

	#[test]
	fn request_log_is_not_sync_and_uses_its_options() {
		let c = parse(&["--request-log-max-age", "1d", "--request-log", "r.log"]).unwrap();
		let paths = c.paths(Some("/d".into())).unwrap();
		let log = c.request_log_config(&paths);
		assert_eq!(log.name, LogName::Request);
		assert!(!log.sync);
		assert_eq!(log.path, Some(PathBuf::from("r.log")));
		assert_eq!((log.max_age, log.max_size), (s(86400), 1 << 20));
	}

	#[test]
	fn main_log_is_sync_and_uses_its_options() {
		let c = parse(&["--main-log-max-age", "2h", "--main-log-max-size", "5M"]).unwrap();
		let paths = c.paths(Some("/d".into())).unwrap();
		let log = c.main_log_config(&paths);
		assert_eq!(log.name, LogName::Main);
		assert!(log.sync);
		assert_eq!(log.path, Some(PathBuf::from("/d/main.log")));
		assert_eq!((log.max_age, log.max_size), (s(7200), 5 << 20));
	}

	mod prepare {
		use super::*;
		use crate::test_support::temp_dir;

		fn prepare(dir: &Path, args: &[&str]) -> Result<(), Error> {
			let config = parse(args).unwrap();
			let paths = config.paths(Some(dir.join("default-data")))?;
			config.prepare(&paths)
		}

		fn err(dir: &Path, args: &[&str]) -> Code {
			prepare(dir, args).unwrap_err().code().clone()
		}

		#[test]
		fn creates_the_data_directory_but_no_files() {
			let dir = temp_dir("prepare_creates");
			prepare(&dir, &[]).unwrap();
			let data = dir.join("default-data");
			assert!(data.is_dir());
			assert_eq!(fs::read_dir(&data).unwrap().count(), 0);
			// Including missing parents, and an existing directory is fine.
			let nested = dir.join("a").join("b");
			let nested = nested.to_str().unwrap();
			prepare(&dir, &["--data-dir", nested]).unwrap();
			prepare(&dir, &["--data-dir", nested]).unwrap();
			assert!(Path::new(nested).is_dir());
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn a_data_directory_path_taken_by_a_file_is_an_error() {
			let dir = temp_dir("prepare_data_file");
			let file = dir.join("file");
			fs::write(&file, "x").unwrap();
			let file = file.to_str().unwrap();
			assert_eq!(err(&dir, &["--data-dir", file]), Code::DataDirNotADirectory);
			// A file in the way of a parent, too.
			let below = format!("{file}/data");
			assert_eq!(
				err(&dir, &["--data-dir", &below]),
				Code::DataDirNotADirectory
			);
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn logs_dir_must_exist_and_be_a_directory() {
			let dir = temp_dir("prepare_logs_dir");
			let missing = dir.join("missing");
			let missing = missing.to_str().unwrap();
			assert_eq!(err(&dir, &["--logs-dir", missing]), Code::LogsDirNotFound);
			assert!(!Path::new(missing).exists(), "--logs-dir isn't created");
			let file = dir.join("file");
			fs::write(&file, "x").unwrap();
			let file = file.to_str().unwrap();
			assert_eq!(err(&dir, &["--logs-dir", file]), Code::LogsDirNotADirectory);
			let logs = dir.to_str().unwrap();
			prepare(&dir, &["--logs-dir", logs]).unwrap();
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn a_log_path_that_is_a_directory_is_an_error() {
			let dir = temp_dir("prepare_log_is_dir");
			let d = dir.to_str().unwrap();
			assert_eq!(
				err(&dir, &["--main-log", d]),
				Code::LogFileIsDirectory(LogName::Main)
			);
			assert_eq!(
				err(&dir, &["--stat-log", d]),
				Code::LogFileIsDirectory(LogName::Stat)
			);
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn a_log_in_a_missing_directory_is_an_error() {
			let dir = temp_dir("prepare_log_dir");
			let log = dir.join("missing").join("request.log");
			let log = log.to_str().unwrap();
			assert_eq!(
				err(&dir, &["--request-log", log]),
				Code::LogDirNotFound(LogName::Request)
			);
			// A bare file name is in the current directory, which exists.
			prepare(&dir, &["--main-log", "tabminer-test.log"]).unwrap();
			assert!(!Path::new("tabminer-test.log").exists(), "no file created");
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn data_dir_error_codes() {
			let code = |kind| data_dir_error(&io::Error::from(kind)).code().clone();
			assert_eq!(
				code(io::ErrorKind::PermissionDenied),
				Code::DataDirPermissionDenied
			);
			assert!(matches!(
				code(io::ErrorKind::Other),
				Code::UnknownIOError { .. }
			));
		}
	}
}
