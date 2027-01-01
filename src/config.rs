use crate::aux_follow;
use crate::error::{Code, Error};
use crate::logger::{LogConfig, LogName};
use crate::peers::Limits;
use crate::platform;
use crate::seeds::DEFAULT_SEEDS;
use crate::units::{parse_duration, parse_size};
use std::fmt;
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io;
use std::net::{Ipv4Addr, SocketAddrV4, SocketAddrV6};
use std::num::NonZeroUsize;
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

/// `--check-in`: how often a node that has enough peers tells a seed its
/// address, so a seed that lost its address book learns the network again.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckIn {
	/// As often as keeps each seed at about one check-in every
	/// `timer::CHECK_IN_GAP`, whatever the network's size: from how many
	/// addresses the node's book has tried (see `timer::check_in_interval`).
	Auto,
	/// Every this long, on average.
	Every(Duration),
	/// Never.
	Never,
}

impl fmt::Display for CheckIn {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			Self::Auto => f.write_str("auto"),
			Self::Every(every) => fmt::Display::fmt(&crate::units::Span(*every), f),
			Self::Never => f.write_str("none"),
		}
	}
}

pub struct NodeConfig {
	/// IPv4 only: the node never listens on or talks to IPv6.
	pub listener: SocketAddrV4,
	/// `--external`: our address as others can reach it, advertised from the
	/// start, instead of the one our peers report (like Bitcoin's
	/// `-externalip`).
	pub external: Option<SocketAddrV4>,
	/// Peers to connect to at startup (`-p, --peer`, repeatable), each
	/// `host:port`, the host a name or an IPv4 address: a name is looked up
	/// at startup, and each of its IPv4 addresses is a peer. The node keeps
	/// trying them until they answer, and reconnects if they drop.
	pub peers: Vec<String>,
	/// Most peers to be connected to at once, inbound and outbound.
	pub max_peers: usize,
	/// `--max-outbound-peers`: room kept for the connections we start (to
	/// fixed peers, for now). Inbound connections get the rest of `max_peers`.
	/// `None` means the default: 16, or `max_peers` if that's smaller.
	pub max_outbound_peers: Option<usize>,
	/// `--max-inbound-per-ip`: most inbound connections from one IP address.
	pub max_inbound_per_ip: usize,
	/// `--max-inbound-per-16`: most inbound connections from one /16
	/// network. Neither per-address limit applies to local addresses
	/// (loopback, private and link-local ranges).
	pub max_inbound_per_16: usize,
	/// `--seed`: nodes to bootstrap from, as `host:port` (see `seeds`).
	/// `None` means the built-in ones (`seeds::DEFAULT_SEEDS`); `--seed none`
	/// makes it empty.
	pub seeds: Option<Vec<String>>,
	/// `--enough-peers`: how many outbound connections, besides seeds, are
	/// enough: below it the seeds are used, and at it they're let go.
	pub enough_peers: usize,
	/// `--check-in`: how often a node that has enough peers tells a seed
	/// its address.
	pub check_in: CheckIn,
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
	/// `--disable-request-log`: no request log at all, and no thread for it.
	/// Its other options then do nothing.
	pub disable_request_log: bool,
	/// `--verbose-request-log`: a line for every packet that comes or goes,
	/// with its bytes. For debugging: see `request_log`.
	pub verbose_request_log: bool,
	/// `--request-log-queue`: how many entries can wait for the request-log
	/// thread. When it's full, entries are dropped (and counted).
	pub request_log_queue: usize,
	/// Counts of what the node did, written only by its own thread, so not
	/// sync. See `stats`.
	pub stat_log: LogOptions,
	/// `--stat-log-interval`: how often the stat log gets a line.
	pub stat_log_interval: Duration,
	/// `--peers-write-interval`: how often the address book is written to
	/// the peers file, if it changed.
	pub peers_write_interval: Duration,
	/// `--no-mine`: the node doesn't mine. Else it mines blocks paying its
	/// wallet's first address: see `mining`.
	pub no_mine: bool,
	/// `--no-wallet`: the node has no wallet.
	pub no_wallet: bool,
	/// `--restore`: the wallet is made again from its 12 words, asked for at
	/// the terminal, where there's none.
	pub restore: bool,
	/// `--password-file`: the wallet's password is this file's first line.
	pub password_file: Option<PathBuf>,
	/// `--max-addresses`: how many addresses the wallet has.
	pub max_addresses: u32,
	/// `--fetch-rooms`: blocks fetched at once, each a room of 2 MB, with
	/// as many held as they come before the one they go on from. (Three more are
	/// made, whatever this says.)
	pub fetch_rooms: usize,
	/// `--fetch-peers`: the most peers a block is asked of at once. `None`
	/// means the default: 8, or `max_peers` if that's smaller.
	pub fetch_peers: Option<usize>,
	/// `--serve-peers`: how many hosts one block, file, or block's leaves is sent to
	/// at once: the others that ask for it wait their turn, as those that have it by
	/// then send it on.
	pub serve_peers: usize,
	/// `--serve-rate`: the most bytes a second sent of blocks and headers,
	/// in all; `None` for no limit.
	pub serve_rate: Option<u64>,
	/// `--pool-size`: the bytes of transactions kept waiting for a block.
	pub pool_size: usize,
	/// `--max-tx`, `--min-fee` and `--dust`: what's relayed and kept.
	pub relay: crate::pool::Rules,
	/// `--mine-leaves`: the most leaves of a block's proof our miner takes
	/// on, as it chooses what a block has.
	pub mine_leaves: usize,
	/// `--follow` (repeatable): aux follow rules for the run, over any kept
	/// one they overlap.
	pub follow: Vec<aux_follow::Rule>,
	/// `--no-default-follow`: what nodes follow by default isn't, in this run.
	pub no_default_follow: bool,
	/// `--help` was given; the caller should print `USAGE` and exit.
	pub help: bool,
	/// `--version` was given; the caller should print `VERSION` and exit.
	pub version: bool,
	/// The config files read (`@<file>`), in order. For the startup log.
	pub config_files: Vec<PathBuf>,
	/// What it's told of the dev network (dev builds only: see `dev`).
	#[cfg(any(test, feature = "dev"))]
	pub dev: crate::dev::Dev,
}

impl Default for NodeConfig {
	fn default() -> Self {
		Self {
			listener: SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 3737),
			external: None,
			peers: Vec::new(),
			max_peers: Self::DEFAULT_MAX_PEERS,
			max_outbound_peers: None,
			max_inbound_per_ip: Self::DEFAULT_MAX_INBOUND_PER_IP,
			max_inbound_per_16: Self::DEFAULT_MAX_INBOUND_PER_16,
			seeds: None,
			enough_peers: Self::DEFAULT_ENOUGH_PEERS,
			check_in: CheckIn::Auto,
			debug: false,
			data_dir: None,
			logs_dir: None,
			main_log: LogOptions::default(),
			request_log: LogOptions::default(),
			disable_request_log: false,
			verbose_request_log: false,
			request_log_queue: Self::DEFAULT_REQUEST_LOG_QUEUE,
			stat_log: LogOptions::default(),
			stat_log_interval: Self::DEFAULT_STAT_LOG_INTERVAL,
			peers_write_interval: Self::DEFAULT_PEERS_WRITE_INTERVAL,
			no_mine: false,
			no_wallet: false,
			restore: false,
			password_file: None,
			max_addresses: crate::wallet::DEFAULT_ADDRESSES,
			fetch_rooms: Self::DEFAULT_FETCH_ROOMS,
			fetch_peers: None,
			serve_peers: Self::DEFAULT_SERVE_PEERS,
			serve_rate: None,
			pool_size: crate::pool::DEFAULT_SIZE,
			relay: crate::pool::Rules::DEFAULT,
			mine_leaves: Self::DEFAULT_MINE_LEAVES,
			follow: Vec::new(),
			no_default_follow: false,
			help: false,
			version: false,
			config_files: Vec::new(),
			#[cfg(any(test, feature = "dev"))]
			dev: crate::dev::Dev::default(),
		}
	}
}

/// An option, whichever of its names was used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Opt {
	Help,
	Version,
	Debug,
	Listener,
	External,
	Peer,
	Seed,
	EnoughPeers,
	CheckIn,
	MaxPeers,
	MaxOutboundPeers,
	MaxInboundPerIp,
	MaxInboundPer16,
	DataDir,
	LogsDir,
	Log(LogName, LogOption),
	RequestLogQueue,
	DisableRequestLog,
	VerboseRequestLog,
	StatLogInterval,
	PeersWriteInterval,
	NoMine,
	FetchRooms,
	FetchPeers,
	ServePeers,
	ServeRate,
	PoolSize,
	MaxTx,
	MinFee,
	Dust,
	MineLeaves,
	Follow,
	NoWallet,
	NoDefaultFollow,
	Restore,
	PasswordFile,
	MaxAddresses,
	/// Dev builds only: see `dev`.
	#[cfg(any(test, feature = "dev"))]
	Dev(crate::dev::Opt),
}

impl Opt {
	/// Whether a value follows it. Only the switches have none.
	fn takes_value(self) -> bool {
		#[cfg(any(test, feature = "dev"))]
		if let Opt::Dev(opt) = self {
			return opt.takes_value();
		}
		!matches!(
			self,
			Opt::Help
				| Opt::Version
				| Opt::Debug
				| Opt::DisableRequestLog
				| Opt::VerboseRequestLog
				| Opt::NoMine
				| Opt::NoWallet
				| Opt::NoDefaultFollow
				| Opt::Restore
		)
	}
}

/// Which of a log's options a flag sets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LogOption {
	Path,
	MaxAge,
	MaxSize,
}

/// Every option: its long name (which errors use), its short name if it has
/// one, and what it sets. The same on the command line and in config files.
const OPTIONS: [(&str, Option<&str>, Opt); 45] = [
	("--help", Some("-h"), Opt::Help),
	("--version", Some("-V"), Opt::Version),
	("--debug", Some("-d"), Opt::Debug),
	("--listener", Some("-l"), Opt::Listener),
	("--external", None, Opt::External),
	("--peer", Some("-p"), Opt::Peer),
	("--seed", None, Opt::Seed),
	("--enough-peers", None, Opt::EnoughPeers),
	("--check-in", None, Opt::CheckIn),
	("--max-peers", None, Opt::MaxPeers),
	("--max-outbound-peers", None, Opt::MaxOutboundPeers),
	("--max-inbound-per-ip", None, Opt::MaxInboundPerIp),
	("--max-inbound-per-16", None, Opt::MaxInboundPer16),
	("--data-dir", None, Opt::DataDir),
	("--logs-dir", None, Opt::LogsDir),
	("--main-log", None, log(LogName::Main, LogOption::Path)),
	(
		"--main-log-max-age",
		None,
		log(LogName::Main, LogOption::MaxAge),
	),
	(
		"--main-log-max-size",
		None,
		log(LogName::Main, LogOption::MaxSize),
	),
	(
		"--request-log",
		None,
		log(LogName::Request, LogOption::Path),
	),
	(
		"--request-log-max-age",
		None,
		log(LogName::Request, LogOption::MaxAge),
	),
	(
		"--request-log-max-size",
		None,
		log(LogName::Request, LogOption::MaxSize),
	),
	("--request-log-queue", None, Opt::RequestLogQueue),
	("--disable-request-log", None, Opt::DisableRequestLog),
	("--verbose-request-log", None, Opt::VerboseRequestLog),
	("--stat-log", None, log(LogName::Stat, LogOption::Path)),
	(
		"--stat-log-max-age",
		None,
		log(LogName::Stat, LogOption::MaxAge),
	),
	(
		"--stat-log-max-size",
		None,
		log(LogName::Stat, LogOption::MaxSize),
	),
	("--stat-log-interval", None, Opt::StatLogInterval),
	("--peers-write-interval", None, Opt::PeersWriteInterval),
	("--no-mine", None, Opt::NoMine),
	("--fetch-rooms", None, Opt::FetchRooms),
	("--fetch-peers", None, Opt::FetchPeers),
	("--serve-peers", None, Opt::ServePeers),
	("--serve-rate", None, Opt::ServeRate),
	("--pool-size", None, Opt::PoolSize),
	("--max-tx", None, Opt::MaxTx),
	("--min-fee", None, Opt::MinFee),
	("--dust", None, Opt::Dust),
	("--mine-leaves", None, Opt::MineLeaves),
	("--follow", None, Opt::Follow),
	("--no-default-follow", None, Opt::NoDefaultFollow),
	("--no-wallet", None, Opt::NoWallet),
	("--restore", None, Opt::Restore),
	("--password-file", None, Opt::PasswordFile),
	("--max-addresses", None, Opt::MaxAddresses),
];

const fn log(name: LogName, option: LogOption) -> Opt {
	Opt::Log(name, option)
}

/// The option `arg` names, with its long name.
fn find_option(arg: &str) -> Option<(&'static str, Opt)> {
	let found = OPTIONS
		.iter()
		.find(|&&(long, short, _)| arg == long || short == Some(arg))
		.map(|&(long, _, opt)| (long, opt));
	#[cfg(any(test, feature = "dev"))]
	let found = found.or_else(|| {
		let dev = crate::dev::OPTIONS.iter().find(|(long, _)| arg == *long);
		dev.map(|&(long, opt)| (long, Opt::Dev(opt)))
	});
	found
}

/// Where in a config file an error was found: the file, and the line
/// (counting from 1) unless the error is about the whole file. Kept small
/// (24 bytes), since a `ParseError` is returned by value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Location {
	pub path: Box<Path>,
	pub line: Option<NonZeroUsize>,
}

/// An error in the configuration, and where it was found: `None` for the
/// command line.
#[derive(Debug)]
pub struct ParseError {
	pub error: Error,
	pub at: Option<Location>,
}

// Under clippy's limit for an error returned by value (`result_large_err`),
// on every platform: a `PathBuf` is bigger on Windows, hence `Box<Path>`.
const _: () = assert!(size_of::<ParseError>() < 128);

impl From<Error> for ParseError {
	fn from(error: Error) -> Self {
		Self { error, at: None }
	}
}

/// The error, after its location like a compiler's: `node.conf:3: ...`, or
/// `node.conf: ...` for the whole file.
impl fmt::Display for ParseError {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match &self.at {
			None => {}
			Some(Location { path, line: None }) => write!(f, "{}: ", path.display())?,
			Some(Location {
				path,
				line: Some(line),
			}) => write!(f, "{}:{line}: ", path.display())?,
		}
		write!(f, "{}", self.error)
	}
}

impl NodeConfig {
	pub const USAGE: &str = "\
usage: tabminer [options] [@<file>...]

Options can also come from config files, one per line as on the command line
(e.g. --peer 203.0.113.5:3737); lines starting with # are comments. Each
@<file> is read in order. An option can be set only once across the files,
except --peer and --seed, whose values add up. Options on the command line
override the files' (--peer and --seed add to them).

options:
  -d, --debug                     log every packet to the main log and stderr
  -l, --listener <ip:port>        IPv4 address and UDP port to listen on
                                  (default 0.0.0.0:3737)
      --external <ip:port>        this node's address as others can reach it, to
                                  advertise (default: the one peers report, if no
                                  NAT rewrote its port)
  -p, --peer <host:port>          a peer to stay connected to: a name or an IPv4
                                  address, looked up at startup (repeatable)
      --seed <host:port>          a node to bootstrap from: a name or an IPv4
                                  address, looked up at startup (repeatable;
                                  replaces the built-in seeds; `none` for no seeds)
      --enough-peers <n>          outbound connections, besides seeds, that are
                                  enough: seeds are used below it, and let go at it
                                  (default 8)
      --check-in <time>           how often, on average, to tell a seed this node's
                                  address while it has enough peers, so a seed
                                  that lost its address book learns the network
                                  again; `auto` (the default) keeps each seed at
                                  about one every 10s, whatever the network's
                                  size; `none` for never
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
      --disable-request-log       write no request log
      --verbose-request-log       for debugging: log every packet that comes or
                                  goes, with its bytes; the request log is then
                                  rotated at 1G, if not told
      --stat-log <file>           stat log file (default <logs dir>/stat.log)
      --stat-log-max-age <time>
      --stat-log-max-size <size>
      --stat-log-interval <time>  how often the stat log gets a line, with a summary
                                  every 6 (default 10s)
      --peers-write-interval <time>
                                  how often the address book is saved to
                                  <data dir>/state/peers.dat, if it changed
                                  (default 1m)
      --no-mine                   don't mine. Without it the node mines blocks
                                  paying its wallet's address 0, after the tip of
                                  the chain kept in <data dir>/state/ (needs some
                                  gigabytes)
      --fetch-rooms <n>           blocks fetched at once, 4 MB each (1 to 64,
                                  default 4)
      --fetch-peers <n>           most peers a block is asked of at once, at most
                                  --max-peers (default 8, or --max-peers if less)
      --serve-peers <n>           most peers one block or file is sent to at once,
                                  the others then being next (1 to 64, default 8)
      --serve-rate <size>         most bytes a second sent of blocks and headers,
                                  e.g. 512K or 10M (default: no limit)
      --pool-size <size>          bytes of transactions kept for a block, 1M to 64G
                                  (default 128M)
      --max-tx <size>             largest transaction relayed and kept (6344 to 128K,
                                  default 128K)
      --min-fee <units>           least fee relayed, in units a byte, where a coin
                                  is 10000000000 units (default 25)
      --dust <units>              least value of an output relayed (default 160000)
      --mine-leaves <n>           most leaves of a block's proof mined, each some
                                  seconds to prove (1 to 16, default 3)
      --no-default-follow         don't follow what nodes do by default: the files
                                  blocks name at 4:0 to 4:14, each kept 100 blocks,
                                  and their stamps, 4:15, kept 1008; 1M a block of
                                  each. --follow adds some back
      --follow <rule>             fetch, keep and serve what each block has under a
                                  position: DEPTH:INDEX[:files][:max=SIZE]
                                  [:keep=BLOCKS], e.g. 4:0:files:keep=100 or
                                  3:3:files:max=2M:keep=1008 (max default 1M a
                                  block; keep 0 = for good, needed with files). One
                                  of the defaults' by itself, 4:0, is that default.
                                  It takes the place of the defaults it overlaps.
                                  Repeatable: up to 4, besides the defaults'
      --no-wallet                 run with no wallet: no keys, no prompt commands
                                  of the wallet's
      --restore                   make the wallet again from its 12 words, asked
                                  for at the terminal, where there's none
      --password-file <file>      the wallet's password: this file's first line
      --max-addresses <n>         addresses the wallet has (1 to 10000, default 20)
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

	/// Half the default outbound slots.
	pub const DEFAULT_ENOUGH_PEERS: usize = 8;

	/// Each queue slot is 32 bytes (a 24-byte entry plus the channel's
	/// counter), so this is 256 KiB.
	pub const DEFAULT_REQUEST_LOG_QUEUE: usize = 8192;

	/// The largest `--request-log-queue`.
	pub const MAX_REQUEST_LOG_QUEUE: usize = 1 << 20;

	/// `--request-log-max-size` with `--verbose-request-log`, if it isn't
	/// given: at a busy node's rate the usual 1 MiB is a second or two.
	pub const VERBOSE_LOG_MAX_SIZE: u64 = 1 << 30;

	/// A stat log line every 10 seconds, so a summary every minute.
	pub const DEFAULT_STAT_LOG_INTERVAL: Duration = Duration::from_secs(10);

	/// The address book is written at most once a minute (Bitcoin writes
	/// its peers.dat every 15 minutes), and only if it changed.
	pub const DEFAULT_PEERS_WRITE_INTERVAL: Duration = Duration::from_secs(60);

	/// Each room is 2 MB, and as many again and one more are held: 18 MB.
	pub const DEFAULT_FETCH_ROOMS: usize = 4;

	/// The largest `--max-tx`: 128 KiB, which `GET_TX` and `TX_FRAGMENT`
	/// carry ([`crate::packet::TX_MOST`]).
	pub const MAX_MAX_TX: usize = 128 << 10;
	const _MAX_TX_CARRIED: () = assert!(Self::MAX_MAX_TX <= crate::packet::TX_MOST);

	/// `--mine-leaves`: the root's leaf; one of more transactions, ahead; and the
	/// one that does what those list. Each is some seconds of proving.
	pub const DEFAULT_MINE_LEAVES: usize = 3;
	pub const MAX_MINE_LEAVES: usize = 16;

	/// The largest `--fetch-rooms`: 256 MB.
	pub const MAX_FETCH_ROOMS: usize = 64;

	pub const DEFAULT_FETCH_PEERS: usize = 8;

	/// A few have a new block or file soon, and send it on, where all would else have it
	/// late and together.
	pub const DEFAULT_SERVE_PEERS: usize = 8;

	/// The largest `--serve-peers`: there's room for as many blocks at once, of 2 MB each,
	/// and for some small things more.
	pub const MAX_SERVE_PEERS: usize = 64;

	/// Name and version from Cargo.toml, e.g. "tabminer 0.1.0".
	pub const VERSION: &str = concat!(env!("CARGO_PKG_NAME"), " ", env!("CARGO_PKG_VERSION"));

	/// Parses command-line arguments (without the program name); see
	/// `USAGE`. Anything not given keeps its default.
	///
	/// The config files (`@<file>`) are read in order, then the command
	/// line's options are applied over theirs, wherever the files were
	/// named. An option other than `--peer` set twice in the files is an
	/// error; on the command line, the last one wins. `--peer` adds up
	/// everywhere. Relative paths, in files too, are from the current
	/// directory. `--help` and `--version` stop parsing immediately, with
	/// no file read, and set their field.
	pub fn try_parse(args: &[String]) -> Result<Self, ParseError> {
		let mut files = Vec::new();
		let mut options = Vec::new();
		let mut args = args.iter();
		while let Some(arg) = args.next() {
			if let Some(path) = arg.strip_prefix('@') {
				if path.is_empty() {
					return Err(Error::new(Code::ConfigFileNameMissing).into());
				}
				files.push(PathBuf::from(path));
				continue;
			}
			let (flag, opt) =
				find_option(arg).ok_or_else(|| Error::new(Code::UnknownArgument(arg.clone())))?;
			let value = if opt.takes_value() {
				value(args.next(), flag)?
			} else {
				""
			};
			if matches!(opt, Opt::Help | Opt::Version) {
				let mut config = Self::default();
				config.set(flag, opt, value)?;
				return Ok(config);
			}
			options.push((flag, opt, value));
		}
		let mut config = Self::default();
		let mut set_by_files = Vec::new();
		for path in &files {
			config.read_file(path, &mut set_by_files)?;
		}
		for &(flag, opt, value) in &options {
			config.set(flag, opt, value)?;
		}
		config.config_files = files;
		if config.verbose_request_log {
			if config.disable_request_log {
				return Err(Error::new(Code::VerboseWithoutRequestLog).into());
			}
			let size = Opt::Log(LogName::Request, LogOption::MaxSize);
			let given = options.iter().any(|&(_, opt, _)| opt == size)
				|| set_by_files.iter().any(|&(opt, ..)| opt == size);
			if !given {
				config.request_log.max_size = Self::VERBOSE_LOG_MAX_SIZE;
			}
		}
		if config
			.max_outbound_peers
			.is_some_and(|n| n > config.max_peers)
		{
			return Err(Error::new(Code::MaxOutboundOverMaxPeers).into());
		}
		if config.fetch_peers.is_some_and(|n| n > config.max_peers) {
			return Err(Error::new(Code::FetchPeersOverMaxPeers).into());
		}
		if config.no_wallet {
			if config.restore {
				return Err(Error::new(Code::RestoreWithoutWallet).into());
			}
			if !config.no_mine {
				return Err(Error::new(Code::MineWithoutWallet).into());
			}
		}
		#[cfg(any(test, feature = "dev"))]
		config.dev.check(!config.no_mine)?;
		Ok(config)
	}

	/// Applies a config file's options: one per line, as on the command line
	/// (`--peer 203.0.113.5:3737`), the value being the rest of the line,
	/// without one pair of quotes around it if it has them. Blank lines and
	/// lines starting with `#` are skipped. `set_by_files` holds where each
	/// option other than `--peer` was set, to catch one set twice.
	fn read_file(
		&mut self,
		path: &Path,
		set_by_files: &mut Vec<(Opt, Box<Path>, usize)>,
	) -> Result<(), ParseError> {
		let at = |line| {
			Some(Location {
				path: path.into(),
				line,
			})
		};
		// Checked up front because OSes report reading a directory with
		// different errors.
		if path.is_dir() {
			return Err(ParseError {
				error: Error::new(Code::ConfigFileIsDirectory),
				at: at(None),
			});
		}
		let text = fs::read_to_string(path).map_err(|e| ParseError {
			error: config_file_error(&e),
			at: at(None),
		})?;
		// Some Windows editors start UTF-8 text with a byte order mark.
		let text = text.strip_prefix('\u{feff}').unwrap_or(&text);
		for (i, line) in text.lines().enumerate() {
			let n = NonZeroUsize::MIN.saturating_add(i);
			let fail = |code| ParseError {
				error: Error::new(code),
				at: at(Some(n)),
			};
			let line = line.trim();
			if line.is_empty() || line.starts_with('#') {
				continue;
			}
			let (word, rest) = match line.split_once(char::is_whitespace) {
				Some((word, rest)) => (word, rest.trim_start()),
				None => (line, ""),
			};
			if word.starts_with('@') {
				return Err(fail(Code::NestedConfigFile));
			}
			let Some((flag, opt)) = find_option(word) else {
				return Err(fail(Code::UnknownArgument(word.to_string())));
			};
			if matches!(opt, Opt::Help | Opt::Version) {
				return Err(fail(Code::NotInConfigFile(flag)));
			}
			if opt.takes_value() && rest.is_empty() {
				return Err(fail(Code::MissingValue(flag)));
			}
			if !opt.takes_value() && !rest.is_empty() {
				return Err(fail(Code::UnexpectedValue(flag)));
			}
			if !matches!(opt, Opt::Peer | Opt::Seed | Opt::Follow) {
				if let Some((_, first, line)) = set_by_files.iter().find(|s| s.0 == opt) {
					return Err(fail(Code::DuplicateOption {
						option: flag,
						path: first.clone(),
						line: *line,
					}));
				}
				set_by_files.push((opt, path.into(), n.get()));
			}
			self.set(flag, opt, unquote(rest))
				.map_err(|error| ParseError {
					error,
					at: at(Some(n)),
				})?;
		}
		Ok(())
	}

	/// Sets one option from its value (`""` for a switch). `flag` is its long
	/// name, for errors.
	fn set(&mut self, flag: &'static str, opt: Opt, value: &str) -> Result<(), Error> {
		match opt {
			Opt::Help => self.help = true,
			Opt::Version => self.version = true,
			Opt::Debug => self.debug = true,
			Opt::DisableRequestLog => self.disable_request_log = true,
			Opt::VerboseRequestLog => self.verbose_request_log = true,
			Opt::Listener => {
				self.listener =
					ipv4_value(value, Code::InvalidListenerAddress, Code::ListenerIsIpv6)?;
			}
			Opt::External => {
				self.external = Some(ipv4_value(
					value,
					Code::InvalidExternalAddress,
					Code::ExternalIsIpv6,
				)?);
			}
			Opt::Seed => {
				// The first `--seed` replaces the built-in ones.
				let seeds = self.seeds.get_or_insert_with(Vec::new);
				if value != "none" {
					let seed = seed_value(value)?;
					if !seeds.iter().any(|s| s == seed) {
						seeds.push(seed.to_string());
					}
				}
			}
			Opt::EnoughPeers => self.enough_peers = count(value, 0, Code::InvalidEnoughPeers)?,
			Opt::CheckIn => {
				self.check_in = match value {
					"auto" => CheckIn::Auto,
					"none" => CheckIn::Never,
					value => CheckIn::Every(duration_value(value, flag)?),
				};
			}
			Opt::Peer => {
				let peer = peer_value(value)?;
				if !self.peers.iter().any(|p| p == peer) {
					self.peers.push(peer.to_string());
				}
			}
			Opt::MaxPeers => self.max_peers = count(value, 1, Code::InvalidMaxPeers)?,
			Opt::MaxOutboundPeers => {
				self.max_outbound_peers = Some(count(value, 0, Code::InvalidMaxOutboundPeers)?);
			}
			Opt::MaxInboundPerIp => {
				self.max_inbound_per_ip = count(value, 1, Code::InvalidMaxInboundPerIp)?;
			}
			Opt::MaxInboundPer16 => {
				self.max_inbound_per_16 = count(value, 1, Code::InvalidMaxInboundPer16)?;
			}
			Opt::DataDir => self.data_dir = Some(path_value(value, flag)?),
			Opt::LogsDir => self.logs_dir = Some(path_value(value, flag)?),
			Opt::Log(name, option) => {
				let log = self.log_mut(name);
				match option {
					LogOption::Path => log.path = Some(path_value(value, flag)?),
					LogOption::MaxAge => log.max_age = duration_value(value, flag)?,
					LogOption::MaxSize => {
						log.max_size =
							parse_size(value).ok_or_else(|| Error::new(Code::InvalidSize(flag)))?;
					}
				}
			}
			Opt::RequestLogQueue => {
				self.request_log_queue = match value.parse::<usize>() {
					Ok(n) if (1..=Self::MAX_REQUEST_LOG_QUEUE).contains(&n) => n,
					_ => return Err(Error::new(Code::InvalidRequestLogQueue)),
				};
			}
			Opt::StatLogInterval => self.stat_log_interval = duration_value(value, flag)?,
			Opt::PeersWriteInterval => {
				self.peers_write_interval = duration_value(value, flag)?;
			}
			Opt::NoMine => self.no_mine = true,
			Opt::NoWallet => self.no_wallet = true,
			Opt::NoDefaultFollow => self.no_default_follow = true,
			Opt::Restore => self.restore = true,
			Opt::PasswordFile => self.password_file = Some(PathBuf::from(value)),
			Opt::MaxAddresses => {
				self.max_addresses = match value.parse::<u32>() {
					Ok(n) if (1..=crate::wallet::MAX_ADDRESSES).contains(&n) => n,
					_ => return Err(Error::new(Code::InvalidMaxAddresses)),
				};
			}
			Opt::FetchRooms => {
				self.fetch_rooms = match value.parse::<usize>() {
					Ok(n) if (1..=Self::MAX_FETCH_ROOMS).contains(&n) => n,
					_ => return Err(Error::new(Code::InvalidFetchRooms)),
				};
			}
			Opt::FetchPeers => self.fetch_peers = Some(count(value, 1, Code::InvalidFetchPeers)?),
			Opt::ServePeers => {
				self.serve_peers = match value.parse::<usize>() {
					Ok(n) if (1..=Self::MAX_SERVE_PEERS).contains(&n) => n,
					_ => return Err(Error::new(Code::InvalidServePeers)),
				};
			}
			Opt::ServeRate => {
				let rate = parse_size(value).filter(|&rate| rate > 0);
				self.serve_rate = Some(rate.ok_or_else(|| Error::new(Code::InvalidSize(flag)))?);
			}
			Opt::PoolSize => {
				let size = parse_size(value).filter(|size| (1 << 20..=64 << 30).contains(size));
				self.pool_size = size.ok_or_else(|| Error::new(Code::InvalidPoolSize))? as usize;
			}
			Opt::Follow => {
				let invalid = || Error::new(Code::InvalidFollow);
				let rule = aux_follow::Rule::given(value.split(':')).map_err(|_| invalid())?;
				self.follow.push(rule);
				if !aux_follow::can_be_had(&self.follow) {
					return Err(invalid());
				}
			}
			Opt::MaxTx => {
				let smallest = crate::pool::PAYMENT as u64;
				let most = Self::MAX_MAX_TX as u64;
				let size = parse_size(value).filter(|size| (smallest..=most).contains(size));
				self.relay.max_tx = size.ok_or_else(|| Error::new(Code::InvalidMaxTx))? as usize;
			}
			Opt::MinFee => self.relay.min_fee = units(value, flag)?,
			Opt::Dust => self.relay.dust = units(value, flag)?,
			Opt::MineLeaves => {
				self.mine_leaves = match value.parse::<usize>() {
					Ok(n) if (1..=Self::MAX_MINE_LEAVES).contains(&n) => n,
					_ => return Err(Error::new(Code::InvalidMineLeaves)),
				};
			}
			#[cfg(any(test, feature = "dev"))]
			Opt::Dev(opt) => self.dev.set(flag, opt, value)?,
		}
		Ok(())
	}

	/// `--fetch-peers`, with its default applied.
	pub fn fetch_peers(&self) -> usize {
		(self.fetch_peers).unwrap_or(Self::DEFAULT_FETCH_PEERS.min(self.max_peers))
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
			enough_peers: self.enough_peers,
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
		let state_dir = data_dir.join(STATE_DIR);
		Ok(Paths {
			main_log: log(LogName::Main),
			request_log: log(LogName::Request),
			stat_log: log(LogName::Stat),
			peers_file: state_dir.join(PEERS_FILE),
			state_dir,
			data_dir,
			logs_dir,
		})
	}

	/// Gets the filesystem ready for `paths`: creates the data directory if
	/// it doesn't exist and takes its lock (see `DataDirLock`), then creates
	/// the state directory in it; checks that `--logs-dir`, if given,
	/// exists; and checks each log's path isn't a directory and its
	/// directory exists. Opening the log files is left to the loggers, so
	/// the only file this creates is the lock file.
	pub fn prepare(&self, paths: &Paths) -> Result<DataDirLock, Error> {
		create_data_dir(&paths.data_dir)?;
		let lock = DataDirLock::take(&paths.data_dir)?;
		create_state_dir(&paths.state_dir)?;
		if self.logs_dir.is_some() {
			if !paths.logs_dir.exists() {
				return Err(Error::new(Code::LogsDirNotFound));
			}
			if !paths.logs_dir.is_dir() {
				return Err(Error::new(Code::LogsDirNotADirectory));
			}
		}
		for &name in self.logs() {
			let path = paths.log(name);
			if path.is_dir() {
				return Err(Error::new(Code::LogFileIsDirectory(name)));
			}
			// "main.log" has an empty parent: the current directory.
			let parent = path.parent().filter(|p| !p.as_os_str().is_empty());
			if !parent.unwrap_or(Path::new(".")).is_dir() {
				return Err(Error::new(Code::LogDirNotFound(name)));
			}
			// Rotating renames whatever is at the path, which must not be
			// `/dev/null`, or a link like `/dev/stdout`.
			if platform::is_special(path) {
				return Err(Error::new(Code::LogFileNotRegular(name)));
			}
		}
		check_log_files(paths, self.logs())?;
		Ok(lock)
	}

	/// The logs this node writes.
	fn logs(&self) -> &'static [LogName] {
		if self.disable_request_log {
			&[LogName::Main, LogName::Stat]
		} else {
			&[LogName::Main, LogName::Request, LogName::Stat]
		}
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
	/// `<data dir>/state`: one file per kind of state (so far, the peers
	/// file), apart from the wallet, so each can be backed up or replaced
	/// on its own.
	pub state_dir: PathBuf,
	/// `<data dir>/state/peers.dat`: the address book.
	pub peers_file: PathBuf,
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

/// The state directory's name in the data directory.
pub const STATE_DIR: &str = "state";
/// The peers file's name in the state directory.
pub const PEERS_FILE: &str = "peers.dat";
/// The lock file's name in the data directory.
pub const LOCK_FILE: &str = ".lock";

/// The data directory's lock, held for as long as this exists: a second
/// node given the same data directory fails to start (`DataDirInUse`)
/// instead of overwriting this one's state. It's an OS lock on
/// `<data dir>/.lock` (std's `File::try_lock`), so it goes away with the
/// process, however that ends; the empty file stays.
#[must_use = "the data directory is locked only while this exists"]
pub struct DataDirLock {
	_file: File,
}

impl DataDirLock {
	fn take(data_dir: &Path) -> Result<Self, Error> {
		let file = OpenOptions::new()
			.create(true)
			.truncate(false)
			.write(true)
			.open(data_dir.join(LOCK_FILE))
			.map_err(|e| data_dir_error(&e))?;
		match file.try_lock() {
			Ok(()) => Ok(Self { _file: file }),
			Err(TryLockError::WouldBlock) => Err(Error::new(Code::DataDirInUse)),
			Err(TryLockError::Error(e)) => Err(data_dir_error(&e)),
		}
	}
}

/// Creates the state directory in the (existing) data directory, unless it
/// exists.
fn create_state_dir(dir: &Path) -> Result<(), Error> {
	if dir.exists() && !dir.is_dir() {
		return Err(Error::new(Code::StateDirNotADirectory));
	}
	match fs::create_dir(dir) {
		Ok(()) => Ok(()),
		Err(e) if e.kind() == io::ErrorKind::AlreadyExists => Ok(()),
		Err(e) => Err(data_dir_error(&e)),
	}
}

/// Each log must have a file to itself: neither another log's, nor one of
/// the node's own. All their directories exist.
fn check_log_files(paths: &Paths, logs: &[LogName]) -> Result<(), Error> {
	let state_dir = real_path(&paths.state_dir);
	let lock_file = real_path(&paths.data_dir.join(LOCK_FILE));
	let files: Vec<_> = logs
		.iter()
		.map(|&name| real_path(paths.log(name)))
		.collect();
	for (i, file) in files.iter().enumerate() {
		if file.starts_with(&state_dir) || *file == lock_file {
			return Err(Error::new(Code::LogFileReserved(logs[i])));
		}
		if let Some(first) = files[..i].iter().position(|f| f == file) {
			return Err(Error::new(Code::LogFileShared(logs[first], logs[i])));
		}
	}
	Ok(())
}

/// `path` with links and `..` resolved, so two ways to write one file's path
/// compare equal. The file itself may not exist yet, but its directory does.
fn real_path(path: &Path) -> PathBuf {
	if let Ok(real) = path.canonicalize() {
		return real;
	}
	let parent = path.parent().filter(|p| !p.as_os_str().is_empty());
	let parent = parent.unwrap_or(Path::new("."));
	match (parent.canonicalize(), path.file_name()) {
		(Ok(parent), Some(name)) => parent.join(name),
		_ => path.to_path_buf(),
	}
}

/// Creates the data directory (and any missing parents) unless it exists. A
/// new one is for its owner only.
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
	if dir.is_dir() {
		return Ok(());
	}
	match platform::create_private_dir(dir) {
		// Another node just made it: the lock settles which goes on.
		Err(e) if e.kind() == io::ErrorKind::AlreadyExists => Ok(()),
		result => result.map_err(|e| data_dir_error(&e)),
	}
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
fn path_value(value: &str, option: &'static str) -> Result<PathBuf, Error> {
	match value {
		"" => Err(Error::new(Code::MissingValue(option))),
		path => Ok(PathBuf::from(path)),
	}
}

/// Parses an `ip:port` option value, which must be IPv4.
fn ipv4_value(value: &str, invalid: Code, ipv6: Code) -> Result<SocketAddrV4, Error> {
	value.parse().map_err(|_| {
		Error::new(if value.parse::<SocketAddrV6>().is_ok() {
			ipv6
		} else {
			invalid
		})
	})
}

/// A `--seed` value: `host:port`, the host a name or an IPv4 address, the
/// port not 0. Not looked up here: that's done once, at startup.
/// A `--peer` value: `host:port`, as a seed's is; an IPv6 address says so.
fn peer_value(value: &str) -> Result<&str, Error> {
	if value.parse::<SocketAddrV6>().is_ok() {
		return Err(Error::new(Code::PeerIsIpv6));
	}
	seed_value(value).map_err(|_| Error::new(Code::InvalidPeerAddress))
}

fn seed_value(value: &str) -> Result<&str, Error> {
	match value.rsplit_once(':') {
		Some((host, port)) if !host.is_empty() && port.parse::<u16>().is_ok_and(|p| p != 0) => {
			Ok(value)
		}
		_ => Err(Error::new(Code::InvalidSeed)),
	}
}

/// The seeds to use: `--seed`'s, or the built-in ones.
impl NodeConfig {
	pub fn seed_names(&self) -> Vec<&str> {
		match &self.seeds {
			Some(seeds) => seeds.iter().map(String::as_str).collect(),
			None => DEFAULT_SEEDS.to_vec(),
		}
	}
}

/// A number from `min` to 65,535, or `invalid`.
/// A whole number of units of a coin.
fn units(value: &str, flag: &'static str) -> Result<u64, Error> {
	value
		.parse::<u64>()
		.map_err(|_| Error::new(Code::InvalidUnits(flag)))
}

fn count(value: &str, min: u16, invalid: Code) -> Result<usize, Error> {
	match value.parse::<u16>() {
		Ok(n) if n >= min => Ok(usize::from(n)),
		_ => Err(Error::new(invalid)),
	}
}

/// The longest `--...-interval` or `--...-max-age`. Far more than makes sense;
/// but one near the largest number there is would overflow the clock when
/// added to it.
const MAX_DURATION: Duration = Duration::from_secs(365 * 24 * 60 * 60);

pub(crate) fn duration_value(value: &str, option: &'static str) -> Result<Duration, Error> {
	let duration = parse_duration(value).filter(|&d| d <= MAX_DURATION);
	duration.ok_or_else(|| Error::new(Code::InvalidDuration(option)))
}

/// A config file's value without one pair of matching quotes around it, as
/// a shell would take them off: `--data-dir "C:\Tab Miner"`. Nothing else is
/// special: no escapes, and `#` is only a comment at the start of a line.
fn unquote(value: &str) -> &str {
	for quote in ['"', '\''] {
		if let Some(inner) = value
			.strip_prefix(quote)
			.and_then(|v| v.strip_suffix(quote))
		{
			return inner;
		}
	}
	value
}

fn config_file_error(e: &io::Error) -> Error {
	Error::new(match e.kind() {
		io::ErrorKind::NotFound => Code::ConfigFileNotFound,
		io::ErrorKind::PermissionDenied => Code::ConfigFilePermissionDenied,
		// What `read_to_string` reports for text that isn't UTF-8.
		io::ErrorKind::InvalidData => Code::ConfigFileNotUtf8,
		kind => Code::UnknownIOError {
			kind,
			errno: e.raw_os_error(),
		},
	})
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::{FuzzRng, fuzz, temp_dir};

	fn parse(args: &[&str]) -> Result<NodeConfig, Error> {
		parse_at(args).map_err(|e| e.error)
	}

	/// `parse`, keeping where the error was found.
	fn parse_at(args: &[&str]) -> Result<NodeConfig, ParseError> {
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
		assert_eq!(c.peers, ["203.0.113.5:3737", "198.51.100.7:4000"]);
	}

	#[test]
	fn peer_errors() {
		assert_eq!(parse_err(&["--peer"]), Code::MissingValue("--peer"));
		for bad in [
			"nope",
			"203.0.113.5",
			":3737",
			"node.example:0",
			"node.example:x",
		] {
			assert_eq!(parse_err(&["-p", bad]), Code::InvalidPeerAddress, "{bad}");
		}
		assert_eq!(parse_err(&["--peer", "[::1]:3737"]), Code::PeerIsIpv6);
		// A name, looked up at startup.
		let c = parse(&["--peer", "node.example:3737"]).unwrap();
		assert_eq!(c.peers, ["node.example:3737"]);
	}

	#[test]
	fn external() {
		assert_eq!(parse(&[]).unwrap().external, None);
		assert_eq!(
			parse(&["--external", "203.0.113.5:3737"]).unwrap().external,
			Some("203.0.113.5:3737".parse().unwrap())
		);
		assert_eq!(parse_err(&["--external"]), Code::MissingValue("--external"));
		assert_eq!(
			parse_err(&["--external", "203.0.113.5"]),
			Code::InvalidExternalAddress
		);
		assert_eq!(
			parse_err(&["--external", "[::1]:3737"]),
			Code::ExternalIsIpv6
		);
	}

	#[test]
	fn mining() {
		// By default, to the wallet; not with --no-mine, in a file too.
		assert!(!parse(&[]).unwrap().no_mine);
		assert!(parse(&["--no-mine"]).unwrap().no_mine);
		let dir = temp_dir("config-mine");
		let file = dir.join("mine.conf");
		fs::write(&file, "--no-mine\n").unwrap();
		assert!(parse(&[&format!("@{}", file.display())]).unwrap().no_mine);
		fs::write(&file, "--no-mine x\n").unwrap();
		let at = format!("@{}", file.display());
		assert_eq!(parse_err(&[&at]), Code::UnexpectedValue("--no-mine"));
		fs::remove_dir_all(&dir).unwrap();
		assert_eq!(
			parse_err(&["--mine"]),
			Code::UnknownArgument("--mine".into())
		);
	}

	#[test]
	fn the_wallet() {
		let c = parse(&[]).unwrap();
		assert_eq!(
			(c.no_wallet, c.restore, c.password_file, c.max_addresses),
			(false, false, None, 20)
		);
		let c = parse(&[
			"--restore",
			"--password-file",
			"/etc/pass",
			"--max-addresses",
			"100",
		])
		.unwrap();
		assert!(c.restore && !c.no_wallet);
		assert_eq!(
			(c.password_file, c.max_addresses),
			(Some(PathBuf::from("/etc/pass")), 100)
		);
		assert!(parse(&["--no-wallet", "--no-mine"]).unwrap().no_wallet);
		for n in ["1", "10000"] {
			assert_eq!(
				parse(&["--max-addresses", n])
					.unwrap()
					.max_addresses
					.to_string(),
				n
			);
		}
		for bad in ["0", "10001", "-1", "x", ""] {
			assert_eq!(
				parse_err(&["--max-addresses", bad]),
				Code::InvalidMaxAddresses
			);
		}
		assert_eq!(
			parse_err(&["--password-file"]),
			Code::MissingValue("--password-file")
		);
		// What can't be without a wallet.
		assert_eq!(
			parse_err(&["--restore", "--no-wallet"]),
			Code::RestoreWithoutWallet
		);
		assert_eq!(parse_err(&["--no-wallet"]), Code::MineWithoutWallet);
		let relay = parse(&["--no-wallet", "--no-mine"]).unwrap();
		assert!(relay.no_wallet && relay.no_mine);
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
		let log_flags = OPTIONS.iter().filter_map(|&(flag, _, opt)| match opt {
			Opt::Log(name, option) => Some((flag, name, option)),
			_ => None,
		});
		for (flag, name, option) in log_flags {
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
	fn the_pool_and_what_is_relayed() {
		let c = parse(&[]).unwrap();
		assert_eq!(
			(c.pool_size, c.relay),
			(128 << 20, crate::pool::Rules::DEFAULT)
		);
		let c = parse(&[
			"--pool-size",
			"1G",
			"--max-tx",
			"10K",
			"--min-fee",
			"0",
			"--dust",
			"1",
		])
		.unwrap();
		let relay = crate::pool::Rules {
			max_tx: 10 << 10,
			min_fee: 0,
			dust: 1,
		};
		assert_eq!((c.pool_size, c.relay), (1 << 30, relay));
		assert_eq!(parse(&["--pool-size", "1M"]).unwrap().pool_size, 1 << 20);
		assert_eq!(parse(&["--pool-size", "64G"]).unwrap().pool_size, 64 << 30);
		assert_eq!(parse(&["--max-tx", "6344"]).unwrap().relay.max_tx, 6_344);
		assert_eq!(parse(&["--max-tx", "128K"]).unwrap().relay.max_tx, 131_072);
		assert_eq!(parse(&[]).unwrap().mine_leaves, 3);
		assert_eq!(parse(&["--mine-leaves", "16"]).unwrap().mine_leaves, 16);
		for bad in ["0", "17", "x"] {
			assert_eq!(parse_err(&["--mine-leaves", bad]), Code::InvalidMineLeaves);
		}
		for bad in ["0", "1023K", "65G", "x"] {
			assert_eq!(parse_err(&["--pool-size", bad]), Code::InvalidPoolSize);
		}
		for bad in ["6343", "131073", "129K", "x"] {
			assert_eq!(parse_err(&["--max-tx", bad]), Code::InvalidMaxTx);
		}
		for flag in ["--min-fee", "--dust"] {
			for bad in ["-1", "1.5", "x", "18446744073709551616"] {
				assert_eq!(parse_err(&[flag, bad]), Code::InvalidUnits(flag));
			}
		}
	}

	#[test]
	fn fetching_and_serving() {
		let c = parse(&[]).unwrap();
		assert_eq!((c.fetch_rooms, c.fetch_peers(), c.serve_rate), (4, 8, None));
		let c = parse(&[
			"--fetch-rooms",
			"64",
			"--fetch-peers",
			"1",
			"--serve-rate",
			"10M",
		])
		.unwrap();
		assert_eq!(
			(c.fetch_rooms, c.fetch_peers(), c.serve_rate),
			(64, 1, Some(10 << 20))
		);
		assert_eq!(
			parse(&["--serve-rate", "512"]).unwrap().serve_rate,
			Some(512)
		);
		for bad in ["0", "65", "-1", "x"] {
			assert_eq!(parse_err(&["--fetch-rooms", bad]), Code::InvalidFetchRooms);
		}
		for bad in ["0", "65536", "x"] {
			assert_eq!(parse_err(&["--fetch-peers", bad]), Code::InvalidFetchPeers);
		}
		assert_eq!(c.serve_peers, 8);
		for n in [1, 64] {
			let given = parse(&["--serve-peers", &n.to_string()]);
			assert_eq!(given.unwrap().serve_peers, n);
		}
		for bad in ["0", "65", "-1", "x"] {
			assert_eq!(parse_err(&["--serve-peers", bad]), Code::InvalidServePeers);
		}
		for bad in ["0", "x", "-5"] {
			assert_eq!(
				parse_err(&["--serve-rate", bad]),
				Code::InvalidSize("--serve-rate")
			);
		}
		// No more of a crew than there can be peers: the default never is.
		assert_eq!(
			parse(&["--max-peers", "8", "--fetch-peers", "8"])
				.unwrap()
				.fetch_peers(),
			8
		);
		assert_eq!(parse(&["--max-peers", "4"]).unwrap().fetch_peers(), 4);
		assert_eq!(
			parse_err(&["--max-peers", "4", "--fetch-peers", "5"]),
			Code::FetchPeersOverMaxPeers
		);
	}

	#[test]
	fn follow_rules_repeat_and_must_not_overlap() {
		let c = parse(&[
			"--follow",
			"4:15",
			"--follow",
			"4:0:files:max=2MiB:keep=1008",
		])
		.unwrap();
		assert_eq!(c.follow.len(), 2);
		assert_eq!(c.follow[0], aux_follow::DEFAULTS[15]);
		assert_eq!(
			(c.follow[1].files, c.follow[1].max, c.follow[1].keep),
			(true, 2 << 20, 1008)
		);
		let c = parse(&[]).unwrap();
		assert!(c.follow.is_empty() && !c.no_default_follow);
		for bad in [
			&["--follow", "4:0:files"][..],
			&["--follow", "4:16"],
			&["--follow", "4:0", "--follow", "8:1"],
			&["--follow", "3:3", "--follow", "4:7"],
		] {
			assert_eq!(parse_err(bad), Code::InvalidFollow, "{bad:?}");
		}
		let some = |depth: u8, many: u32| -> Vec<String> {
			(1..=many)
				.flat_map(|k| ["--follow".to_string(), format!("{depth}:{k}")])
				.collect()
		};
		let parsed = |words: &[String]| {
			let words: Vec<&str> = words.iter().map(String::as_str).collect();
			parse(&words).map(|c| c.follow.len())
		};
		// Four, and one more; and any of the defaults' besides.
		assert_eq!(parsed(&some(7, 4)).unwrap(), 4);
		assert!(parsed(&some(7, 5)).is_err());
		assert_eq!(parsed(&[some(7, 4), some(4, 15)].concat()).unwrap(), 19);
	}

	/// The defaults off, and some of them back: on the command line or in a file.
	#[test]
	fn what_nodes_follow_by_default_can_be_left_out() {
		let words = [
			"--no-default-follow",
			"--follow",
			"4:0",
			"--follow",
			"3:3:files:keep=5",
		];
		let c = parse(&words).unwrap();
		assert!(c.no_default_follow);
		assert_eq!(c.follow[0], aux_follow::DEFAULTS[0]);
		assert_eq!((c.follow[1].at.depth, c.follow[1].keep), (3, 5));
		let dir = crate::test_support::temp_dir("config-no-default-follow");
		let file = dir.join("node.conf");
		let lines = "--no-default-follow\n--follow 4:0\n--follow 3:3:files:keep=5\n";
		fs::write(&file, lines).unwrap();
		let of_file = parse(&[&format!("@{}", file.display())]).unwrap();
		assert_eq!(
			(of_file.follow, of_file.no_default_follow),
			(c.follow, true)
		);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn every_option_needs_a_value() {
		let options = [
			"--listener",
			"--follow",
			"--peer",
			"--max-peers",
			"--max-outbound-peers",
			"--max-inbound-per-ip",
			"--max-inbound-per-16",
			"--request-log-queue",
			"--data-dir",
			"--logs-dir",
			"--stat-log-interval",
			"--peers-write-interval",
			"--seed",
			"--enough-peers",
			"--check-in",
			"--external",
			"--fetch-rooms",
			"--fetch-peers",
			"--serve-peers",
			"--serve-rate",
			"--pool-size",
			"--max-tx",
			"--min-fee",
			"--dust",
			"--mine-leaves",
			"--password-file",
			"--max-addresses",
		];
		let log_flags: Vec<&str> = OPTIONS
			.iter()
			.filter(|o| matches!(o.2, Opt::Log(..)))
			.map(|o| o.0)
			.collect();
		assert_eq!(log_flags.len(), 9);
		// Every option that takes a value is here.
		let takes_value = OPTIONS.iter().filter(|o| o.2.takes_value()).count();
		assert_eq!(takes_value, options.len() + log_flags.len());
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
		assert_eq!(got.state_dir, p("/home/u/.tabminer/state"));
		assert_eq!(got.peers_file, p("/home/u/.tabminer/state/peers.dat"));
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
		// The state stays in the data directory.
		assert_eq!(got.peers_file, p("/data/state/peers.dat"));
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
	fn seeds_are_built_in_unless_given() {
		let names = |args: &[&str]| -> Vec<String> {
			let c = parse(args).unwrap();
			c.seed_names().into_iter().map(String::from).collect()
		};
		assert_eq!(names(&[]), DEFAULT_SEEDS);
		// Given: they replace the built-in ones, each once.
		assert_eq!(
			names(&[
				"--seed",
				"a.example:1",
				"--seed",
				"203.0.113.5:3737",
				"--seed",
				"a.example:1"
			]),
			["a.example:1", "203.0.113.5:3737"]
		);
		// None at all.
		assert!(names(&["--seed", "none"]).is_empty());
		assert_eq!(
			names(&["--seed", "none", "--seed", "a.example:1"]),
			["a.example:1"]
		);
		for bad in [
			"a.example",
			":3737",
			"a.example:0",
			"a.example:port",
			"a.example:70000",
		] {
			assert_eq!(parse_err(&["--seed", bad]), Code::InvalidSeed, "{bad}");
		}
	}

	#[test]
	fn check_in() {
		let check_in = |args: &[&str]| parse(args).unwrap().check_in;
		assert_eq!(check_in(&[]), CheckIn::Auto);
		assert_eq!(
			check_in(&["--check-in", "none", "--check-in", "auto"]),
			CheckIn::Auto
		);
		assert_eq!(
			check_in(&["--check-in", "1h"]),
			CheckIn::Every(Duration::from_secs(60 * 60))
		);
		assert_eq!(check_in(&["--check-in", "none"]), CheckIn::Never);
		let shown = [
			CheckIn::Auto,
			CheckIn::Never,
			CheckIn::Every(Duration::from_secs(60)),
		];
		let shown = shown.map(|check_in| check_in.to_string());
		assert_eq!(shown, ["auto", "none", "1 min"]);
		for bad in ["0s", "often", "10ms"] {
			assert_eq!(
				parse_err(&["--check-in", bad]),
				Code::InvalidDuration("--check-in"),
				"{bad:?}"
			);
		}
	}

	#[test]
	fn enough_peers() {
		let enough = |args: &[&str]| parse(args).unwrap().peer_limits().enough_peers;
		assert_eq!(enough(&[]), 8);
		assert_eq!(enough(&["--enough-peers", "3"]), 3);
		assert_eq!(enough(&["--enough-peers", "0"]), 0);
		for bad in ["-1", "lots", "65536"] {
			assert_eq!(
				parse_err(&["--enough-peers", bad]),
				Code::InvalidEnoughPeers,
				"{bad}"
			);
		}
	}

	#[test]
	fn peers_write_interval() {
		let interval = |args: &[&str]| parse(args).unwrap().peers_write_interval;
		assert_eq!(interval(&[]), Duration::from_secs(60));
		assert_eq!(
			interval(&["--peers-write-interval", "15m"]),
			Duration::from_secs(15 * 60)
		);
		for bad in ["0s", "soon", "10ms"] {
			assert_eq!(
				parse_err(&["--peers-write-interval", bad]),
				Code::InvalidDuration("--peers-write-interval"),
				"{bad:?}"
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
		let longest = interval(&["--stat-log-interval", "365d"]);
		assert_eq!(longest, MAX_DURATION);
		let huge = "18446744073709551615";
		for bad in ["0", "0s", "-1", "soon", "10ms", "366d", huge] {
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
	fn the_request_log_can_be_disabled() {
		assert!(!parse(&[]).unwrap().disable_request_log);
		let args = ["--disable-request-log", "--request-log", "x.log"];
		assert!(parse(&args).unwrap().disable_request_log);
		// It's a switch.
		assert_eq!(
			parse_err(&["--disable-request-log", "yes"]),
			Code::UnknownArgument("yes".into())
		);
	}

	#[test]
	fn the_request_log_can_be_verbose() {
		let size = |args: &[&str]| {
			let c = parse(args).unwrap();
			(c.verbose_request_log, c.request_log.max_size)
		};
		assert_eq!(size(&[]), (false, 1 << 20));
		// It's rotated less often, unless it's told how often: here, or in a
		// file.
		assert_eq!(size(&["--verbose-request-log"]), (true, 1 << 30));
		let given = ["--request-log-max-size", "1M", "--verbose-request-log"];
		assert_eq!(size(&given), (true, 1 << 20));
		let dir = temp_dir("config_verbose");
		let file = dir.join("a.conf");
		fs::write(&file, "--request-log-max-size 2M\n").unwrap();
		let at = format!("@{}", file.display());
		assert_eq!(size(&[&at, "--verbose-request-log"]), (true, 2 << 20));
		// (Another log's isn't its.)
		let other = ["--verbose-request-log", "--main-log-max-size", "2M"];
		assert_eq!(size(&other), (true, 1 << 30));
		// A switch, and of a log there is.
		assert_eq!(
			parse_err(&["--verbose-request-log", "yes"]),
			Code::UnknownArgument("yes".into())
		);
		assert_eq!(
			parse_err(&["--disable-request-log", "--verbose-request-log"]),
			Code::VerboseWithoutRequestLog
		);
		let _ = fs::remove_dir_all(dir);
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
		use crate::platform::{make_link, open_to_others};
		use crate::test_support::temp_dir;

		fn prepare(dir: &Path, args: &[&str]) -> Result<(), Error> {
			let config = parse(args).unwrap();
			let paths = config.paths(Some(dir.join("default-data")))?;
			// The lock is let go at once.
			config.prepare(&paths).map(drop)
		}

		fn err(dir: &Path, args: &[&str]) -> Code {
			prepare(dir, args).unwrap_err().code().clone()
		}

		#[test]
		fn creates_the_data_and_state_directories_and_only_the_lock_file() {
			let dir = temp_dir("prepare_creates");
			prepare(&dir, &[]).unwrap();
			let data = dir.join("default-data");
			assert!(data.is_dir());
			let mut names: Vec<_> = fs::read_dir(&data)
				.unwrap()
				.map(|e| e.unwrap().file_name())
				.collect();
			names.sort();
			assert_eq!(names, [LOCK_FILE, STATE_DIR]);
			assert!(data.join(STATE_DIR).is_dir());
			assert_eq!(fs::read_dir(data.join(STATE_DIR)).unwrap().count(), 0);
			// Including missing parents, and an existing directory is fine.
			let nested = dir.join("a").join("b");
			let nested = nested.to_str().unwrap();
			prepare(&dir, &["--data-dir", nested]).unwrap();
			prepare(&dir, &["--data-dir", nested]).unwrap();
			assert!(Path::new(nested).is_dir());
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn the_data_directory_is_locked_while_in_use() {
			let dir = temp_dir("prepare_lock");
			let config = parse(&[]).unwrap();
			let paths = config.paths(Some(dir.join("data"))).unwrap();
			let lock = config.prepare(&paths).unwrap();
			// A second node, while the first runs.
			assert_eq!(
				config.prepare(&paths).err().unwrap().code(),
				&Code::DataDirInUse
			);
			// Once the first is gone (in a node, the process ending), it's
			// free, though the lock file stays.
			drop(lock);
			assert!(dir.join("data").join(LOCK_FILE).exists());
			let _lock = config.prepare(&paths).unwrap();
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn a_state_directory_path_taken_by_a_file_is_an_error() {
			let dir = temp_dir("prepare_state_file");
			fs::create_dir(dir.join("data")).unwrap();
			fs::write(dir.join("data").join(STATE_DIR), "x").unwrap();
			let data = dir.join("data");
			assert_eq!(
				err(&dir, &["--data-dir", data.to_str().unwrap()]),
				Code::StateDirNotADirectory
			);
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

		/// Rotating renames the log: as root, `/dev/null` for everyone.
		#[test]
		fn a_log_that_is_not_a_regular_file_is_an_error() {
			let dir = temp_dir("prepare_log_device");
			for (option, log) in [
				("--main-log", LogName::Main),
				("--request-log", LogName::Request),
				("--stat-log", LogName::Stat),
			] {
				let null = crate::platform::NULL_DEVICE;
				assert_eq!(err(&dir, &[option, null]), Code::LogFileNotRegular(log));
			}
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn a_disabled_request_logs_path_does_not_matter() {
			let dir = temp_dir("prepare_log_disabled");
			let main = dir.join("main.log");
			let main = main.to_str().unwrap();
			for path in [main, dir.to_str().unwrap(), "no-such-dir/request.log"] {
				let args = ["--main-log", main, "--request-log", path];
				prepare(&dir, &args).unwrap_err();
				prepare(&dir, &[&args[..], &["--disable-request-log"]].concat()).unwrap();
			}
			let _ = fs::remove_dir_all(dir);
		}

		/// Rotating would rename the link, not the file: as root, perhaps
		/// `/dev/stdout`.
		#[test]
		fn a_log_that_is_a_link_is_an_error() {
			let dir = temp_dir("prepare_log_link");
			let (file, link) = (dir.join("file.log"), dir.join("link.log"));
			if make_link(&file, &link) {
				let args = ["--stat-log", link.to_str().unwrap()];
				let not_regular = Code::LogFileNotRegular(LogName::Stat);
				assert_eq!(err(&dir, &args), not_regular, "to nothing yet");
				fs::write(&file, "").unwrap();
				assert_eq!(err(&dir, &args), not_regular, "to a regular file");
			}
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn two_logs_with_one_file_are_an_error() {
			let dir = temp_dir("prepare_log_shared");
			fs::create_dir(dir.join("sub")).unwrap();
			let path = |name: &str| dir.join(name).to_str().unwrap().to_string();
			let (one, same) = (path("one.log"), path("sub/../one.log"));
			let shared = Code::LogFileShared(LogName::Main, LogName::Stat);
			let args = ["--main-log", &one, "--stat-log", &same];
			assert_eq!(err(&dir, &args), shared, "before there's a file");
			fs::write(&one, "").unwrap();
			assert_eq!(err(&dir, &args), shared, "and after");
			// Another log's default.
			assert_eq!(
				err(
					&dir,
					&["--logs-dir", &path(""), "--stat-log", &path("request.log")]
				),
				Code::LogFileShared(LogName::Request, LogName::Stat)
			);
			// The same name in another directory is fine.
			let other = path("sub/one.log");
			prepare(&dir, &["--main-log", &one, "--stat-log", &other]).unwrap();
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn a_log_over_the_nodes_own_files_is_an_error() {
			let dir = temp_dir("prepare_log_reserved");
			let data = dir.join("own");
			let data_dir = data.to_str().unwrap();
			for own in ["state/peers.dat", "state/peers.dat.tmp", "state/x", ".lock"] {
				let log = data.join(own);
				assert_eq!(
					err(
						&dir,
						&["--data-dir", data_dir, "--main-log", log.to_str().unwrap()]
					),
					Code::LogFileReserved(LogName::Main),
					"{own}"
				);
			}
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn a_new_data_directory_is_for_its_owner_only() {
			let dir = temp_dir("prepare_private");
			let data = dir.join("parent").join("data");
			prepare(&dir, &["--data-dir", data.to_str().unwrap()]).unwrap();
			assert!(!open_to_others(&data));
			// One that was there already is left as it was.
			let ours = dir.join("ours");
			fs::create_dir(&ours).unwrap();
			let before = open_to_others(&ours);
			prepare(&dir, &["--data-dir", ours.to_str().unwrap()]).unwrap();
			assert_eq!(open_to_others(&ours), before);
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

	#[test]
	fn every_option_is_in_the_usage() {
		for (long, short, _) in OPTIONS {
			assert!(NodeConfig::USAGE.contains(long), "{long}");
			if let Some(short) = short {
				let both = format!("{short}, {long}");
				assert!(NodeConfig::USAGE.contains(&both), "{both}");
			}
		}
	}

	#[test]
	fn a_value_starting_with_at_is_not_a_config_file() {
		let c = parse(&["--main-log", "@odd.log"]).unwrap();
		assert_eq!(c.main_log.path, Some("@odd.log".into()));
		assert!(c.config_files.is_empty());
	}

	#[test]
	fn help_and_version_read_no_config_file() {
		// The file doesn't exist; reading it would be an error.
		assert!(parse(&["@missing.conf", "--help"]).unwrap().help);
		assert!(parse(&["@missing.conf", "-V"]).unwrap().version);
	}

	mod config_files {
		use super::*;
		use crate::test_support::temp_dir;

		/// Writes a config file in `dir`, and returns the argument that
		/// reads it.
		fn write(dir: &Path, name: &str, text: &str) -> String {
			let path = dir.join(name);
			fs::write(&path, text).unwrap();
			format!("@{}", path.display())
		}

		/// The error `args` give, and where it was found.
		fn failure(args: &[&str]) -> (Code, Option<Location>) {
			let e = parse_at(args).err().expect("expected an error");
			(e.error.code().clone(), e.at)
		}

		/// A line in a config file in `dir`; line 0 means the whole file.
		fn at(dir: &Path, name: &str, line: usize) -> Option<Location> {
			Some(Location {
				path: dir.join(name).into(),
				line: NonZeroUsize::new(line),
			})
		}

		fn addr(s: &str) -> SocketAddrV4 {
			s.parse().unwrap()
		}

		#[test]
		fn a_config_file_sets_options_as_on_the_command_line() {
			let dir = temp_dir("config_file_options");
			let file = write(
				&dir,
				"node.conf",
				"\u{feff}# A node.\r\n--listener 127.0.0.1:9000\r\n\r\n  -p 203.0.113.5:3737  \r\n--debug\n\t--data-dir \"tab miner/data\"\n--main-log-max-size \t 3M\n# --max-peers 8\n",
			);
			let c = parse(&[&file]).unwrap();
			assert_eq!(c.listener, addr("127.0.0.1:9000"));
			assert_eq!(c.peers, ["203.0.113.5:3737"]);
			assert!(c.debug);
			// The quotes come off, and a relative path stays as written:
			// relative to the current directory, as on the command line.
			assert_eq!(c.data_dir, Some("tab miner/data".into()));
			assert_eq!(c.main_log.max_size, 3 << 20);
			// Commented out.
			assert_eq!(c.max_peers, NodeConfig::DEFAULT_MAX_PEERS);
			assert_eq!(c.config_files, [dir.join("node.conf")]);
			// Single quotes too, but only a matching pair.
			let file = write(
				&dir,
				"quotes.conf",
				"--main-log 'a b.log'\n--stat-log \"odd'.log\n",
			);
			let c = parse(&[&file]).unwrap();
			assert_eq!(c.main_log.path, Some("a b.log".into()));
			assert_eq!(c.stat_log.path, Some("\"odd'.log".into()));
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn the_command_line_overrides_config_files() {
			let dir = temp_dir("config_file_override");
			let file = write(
				&dir,
				"node.conf",
				"--listener 127.0.0.1:8080\n--max-peers 8\n",
			);
			let file = file.as_str();
			// Wherever the file is named.
			for args in [
				[file, "--listener", "127.0.0.1:8081"],
				["--listener", "127.0.0.1:8081", file],
			] {
				let c = parse(&args).unwrap();
				assert_eq!(c.listener, addr("127.0.0.1:8081"));
				assert_eq!(c.max_peers, 8);
			}
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn seeds_add_up_across_config_files_too() {
			let dir = temp_dir("config_file_seeds");
			let a = write(&dir, "a.conf", "--seed a.example:1\n");
			let b = write(&dir, "b.conf", "--seed b.example:2\n--seed a.example:1\n");
			let c = parse(&[&a, &b, "--seed", "c.example:3"]).unwrap();
			assert_eq!(
				c.seed_names(),
				["a.example:1", "b.example:2", "c.example:3"]
			);
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn the_dev_network_is_told_as_any_option() {
			let dir = temp_dir("config_file_dev");
			let a = write(&dir, "a.conf", "--network dev\n--debug-sync-every 2\n");
			let c = parse_err(&[
				&a,
				"--debug-fill-outputs",
				"100",
				"--blocks",
				"6",
				"--no-mine",
			]);
			assert_eq!(c, Code::BlocksWithoutMine);
			let c = parse(&[&a, "--debug-fill-outputs", "100", "--blocks", "6"]);
			let dev = c.unwrap().dev;
			let fields = (dev.network, dev.fill, dev.sync_every, dev.blocks);
			assert_eq!(fields, (true, Some(100), Some(2), Some(6)));
			// One's a switch.
			let c = parse(&[&a, "--no-proofs", "--no-mine"]).unwrap();
			assert!(c.dev.no_proofs);
			let c = parse_err(&[&a, "--no-proofs", "yes"]);
			assert_eq!(c, Code::UnknownArgument("yes".into()));
			// Not but on it.
			assert_eq!(
				parse_err(&["--no-proofs"]),
				Code::NotDevNetwork("--no-proofs")
			);
			let off = parse_err(&["--debug-genesis-outputs", "1"]);
			assert_eq!(off, Code::NotDevNetwork("--debug-genesis-outputs"));
			assert_eq!(parse_err(&["--network", "test"]), Code::InvalidNetwork);
			assert_eq!(parse(&[]).unwrap().dev, crate::dev::Dev::default());
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn config_files_are_read_in_order_and_peers_add_up() {
			let dir = temp_dir("config_file_order");
			let a = write(&dir, "a.conf", "--peer 203.0.113.1:3737\n--max-peers 8\n");
			let b = write(
				&dir,
				"b.conf",
				"-p 203.0.113.2:3737\n--peer 203.0.113.1:3737\n--debug\n",
			);
			let c = parse(&[&b, "--peer", "203.0.113.3:3737", &a]).unwrap();
			// b's, then a's, then the command line's, each address once.
			assert_eq!(
				c.peers,
				["203.0.113.2:3737", "203.0.113.1:3737", "203.0.113.3:3737"]
			);
			assert_eq!((c.max_peers, c.debug), (8, true));
			assert_eq!(c.config_files, [dir.join("b.conf"), dir.join("a.conf")]);
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn an_option_set_twice_in_config_files_is_an_error() {
			let dir = temp_dir("config_file_twice");
			let a = write(&dir, "a.conf", "-l 127.0.0.1:1\n--debug\n");
			let b = write(&dir, "b.conf", "# b\n--listener 127.0.0.1:2\n");
			let twice = |option, name: &str, line| Code::DuplicateOption {
				option,
				path: dir.join(name).into(),
				line,
			};
			// In two files, under either name: the error is at the second,
			// and says where the first is.
			assert_eq!(
				failure(&[&a, &b]),
				(twice("--listener", "a.conf", 1), at(&dir, "b.conf", 2))
			);
			// In one file.
			let one = write(
				&dir,
				"one.conf",
				"--debug\n--listener 127.0.0.1:1\n--debug\n",
			);
			assert_eq!(
				failure(&[&one]),
				(twice("--debug", "one.conf", 1), at(&dir, "one.conf", 3))
			);
			// The same file twice.
			assert_eq!(
				failure(&[&a, &a]),
				(twice("--listener", "a.conf", 1), at(&dir, "a.conf", 1))
			);
			// The command line still overrides it.
			assert_eq!(
				parse(&[&a, "-l", "127.0.0.1:3"]).unwrap().listener.port(),
				3
			);
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn errors_in_a_config_file_give_its_line() {
			let dir = temp_dir("config_file_lines");
			let cases = [
				("--bogus 1", Code::UnknownArgument("--bogus".into())),
				("--listener", Code::MissingValue("--listener")),
				("--debug yes", Code::UnexpectedValue("--debug")),
				("--help", Code::NotInConfigFile("--help")),
				("-V", Code::NotInConfigFile("--version")),
				("@more.conf", Code::NestedConfigFile),
				("--listener nope", Code::InvalidListenerAddress),
				// One option per line: the rest is the value.
				(
					"--listener 127.0.0.1:1 --debug",
					Code::InvalidListenerAddress,
				),
				("--max-peers 0", Code::InvalidMaxPeers),
				("--data-dir \"\"", Code::MissingValue("--data-dir")),
			];
			for (line, code) in cases {
				let text = format!("# fine\n--max-inbound-per-ip 3\n{line}\n");
				let file = write(&dir, "bad.conf", &text);
				assert_eq!(failure(&[&file]), (code, at(&dir, "bad.conf", 3)), "{line}");
			}
			// Shown like a compiler's errors.
			let file = write(&dir, "bad.conf", "\n--listener nope\n");
			assert_eq!(
				parse_at(&[&file]).err().unwrap().to_string(),
				format!(
					"{}:2: --listener expects an address like 0.0.0.0:3737",
					dir.join("bad.conf").display()
				)
			);
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn a_config_file_that_cant_be_read_is_an_error() {
			let dir = temp_dir("config_file_unreadable");
			let arg = |name: &str| format!("@{}", dir.join(name).display());
			assert_eq!(
				failure(&[&arg("missing.conf")]),
				(Code::ConfigFileNotFound, at(&dir, "missing.conf", 0))
			);
			assert_eq!(
				parse_at(&[&arg("missing.conf")]).err().unwrap().to_string(),
				format!(
					"{}: config file not found",
					dir.join("missing.conf").display()
				)
			);
			fs::create_dir(dir.join("sub")).unwrap();
			assert_eq!(
				failure(&[&arg("sub")]),
				(Code::ConfigFileIsDirectory, at(&dir, "sub", 0))
			);
			fs::write(dir.join("latin1.conf"), b"--data-dir caf\xe9\n").unwrap();
			assert_eq!(
				failure(&[&arg("latin1.conf")]),
				(Code::ConfigFileNotUtf8, at(&dir, "latin1.conf", 0))
			);
			// `@` alone names no file.
			assert_eq!(failure(&["@"]), (Code::ConfigFileNameMissing, None));
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn config_file_error_codes() {
			let code = |kind| config_file_error(&io::Error::from(kind)).code().clone();
			assert_eq!(code(io::ErrorKind::NotFound), Code::ConfigFileNotFound);
			assert_eq!(
				code(io::ErrorKind::PermissionDenied),
				Code::ConfigFilePermissionDenied
			);
			assert_eq!(code(io::ErrorKind::InvalidData), Code::ConfigFileNotUtf8);
			assert!(matches!(
				code(io::ErrorKind::Other),
				Code::UnknownIOError { .. }
			));
		}

		#[test]
		fn limits_are_checked_once_everything_is_read() {
			let dir = temp_dir("config_file_limits");
			let file = write(
				&dir,
				"node.conf",
				"--max-peers 8\n--max-outbound-peers 20\n",
			);
			assert_eq!(failure(&[&file]), (Code::MaxOutboundOverMaxPeers, None));
			let c = parse(&[&file, "--max-peers", "32"]).unwrap();
			assert_eq!((c.max_peers, c.max_outbound_peers), (32, Some(20)));
			let _ = fs::remove_dir_all(dir);
		}
	}

	/// Options and config files made of plausible scraps: accepted or an
	/// error. Never a panic.
	#[test]
	#[ignore = "fuzz: slow, has its own CI job"]
	#[cfg(not(coverage))]
	fn fuzz_options() {
		const SCRAPS: [&str; 36] = [
			"0",
			"1",
			"-1",
			"18446744073709551615",
			"18446744073709551616",
			"18446744073709551615s",
			"307445734561825860m",
			"213503982334601d",
			"17179869183G",
			"99999999999G",
			"none",
			"",
			" ",
			"é",
			"\0",
			"'",
			"\"",
			"\"x\"",
			"''",
			"=",
			"@",
			"@@",
			"1.2.3.4:5",
			"1.2.3.4:0",
			"[::1]:3",
			"0.0.0.0:3737",
			"a:1",
			":1",
			"1é",
			"M",
			"/x y",
			"65535",
			"65536",
			"\u{feff}",
			"#",
			"日本語:9",
		];
		let dir = crate::test_support::temp_dir("fuzz_options");
		let file = dir.join("node.conf");
		let option = |r: &mut FuzzRng| OPTIONS[r.below(OPTIONS.len())].0;
		let value = |r: &mut FuzzRng| {
			let part = |r: &mut FuzzRng| match r.one_in(4) {
				true => option(r),
				false => SCRAPS[r.below(SCRAPS.len())],
			};
			let first = part(r).to_string();
			if r.one_in(3) { first + part(r) } else { first }
		};
		fuzz("options", |seed| {
			let mut r = FuzzRng::new(seed);
			let mut args = Vec::new();
			for _ in 0..r.below(4) {
				args.push(option(&mut r).to_string());
				if !r.one_in(6) {
					args.push(value(&mut r));
				}
			}
			if r.one_in(16) {
				let mut text = Vec::new();
				for _ in 0..r.below(5) {
					let end = ["\n", "\r\n", "\r", ""][r.below(4)];
					let line = format!("{} {}{end}", option(&mut r), value(&mut r));
					text.extend(line.bytes());
					if r.one_in(9) {
						text.push(r.next() as u8);
					}
				}
				std::fs::write(&file, text).unwrap();
				args.push(format!("@{}", file.display()));
			}
			match NodeConfig::try_parse(&args) {
				Ok(config) => {
					let _ = config.peer_limits().max_inbound();
					let _ = config.seed_names();
				}
				Err(e) => drop(e.to_string()),
			}
		});
		let _ = std::fs::remove_dir_all(dir);
	}
}
