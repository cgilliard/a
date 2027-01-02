use crate::address;
use crate::address_book::{self, BookFile};
use crate::aux_node::Aux;
use crate::config::{DataDirLock, NodeConfig, Paths};
use crate::console::{self, Terminal};
use crate::cookie::Cookies;
#[cfg(any(test, feature = "dev"))]
use crate::dev::Filler;
use crate::error::{Code, Error};
use crate::keeper::{Signing, Sizes};
use crate::logger::{ERROR_INTERVAL, Logger, Throttle, UtcTime};
use crate::mining::{Exchange, Mining};
use crate::network::MAIN;
use crate::networking::{NetworkThread, Parts, Queue};
use crate::packet::{self, GET_PEERS_SIZE, Header, MAX_PACKET_SIZE, MAX_PEERS, NO_ECHO, Type};
#[cfg(not(test))]
use crate::panic_log;
use crate::peers::{Cookie, HelloEvent, OurAddress, Peers, PingReply};
use crate::platform;
use crate::rand::Rng;
use crate::request::Request;
use crate::request_log::{Fate, PacketLog, RequestLog};
use crate::seeds::{self, LookupProblem, MAX_PEER_ADDRESSES, MAX_SEED_ADDRESSES};
use crate::serving::{self, DISK_READERS};
use crate::stats::{Counters, StatLog};
use crate::store;
use crate::sync_file;
use crate::timer::Timer;
use crate::transaction::Address;
use crate::units::{Addresses, Count, Size, Span};
use crate::wallet::{self, Ask, Wallet};
use std::fmt;
use std::io;
use std::net::{Ipv4Addr, SocketAddr, SocketAddrV4, UdpSocket};
use std::path::{Path, PathBuf};
#[cfg(test)]
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Instant, SystemTime};

/// Unit tests only: what the reader has done, so tests can tell when packets
/// have arrived. Nothing in a normal build would read them, so they don't
/// exist there. (The stat log's counters are in `stats`.)
#[cfg(test)]
#[derive(Default)]
struct TestCounters {
	/// Packets received, not counting oversized ones.
	packets: AtomicU64,
	/// Bytes in the packets counted by `packets`.
	bytes: AtomicU64,
	/// Packets dropped for being over `MAX_PACKET_SIZE`.
	oversized: AtomicU64,
	/// Packets (counted in `packets`) dropped for a bad header.
	invalid: AtomicU64,
}

#[cfg(test)]
impl TestCounters {
	fn packets(&self) -> u64 {
		self.packets.load(Ordering::Relaxed)
	}

	fn bytes(&self) -> u64 {
		self.bytes.load(Ordering::Relaxed)
	}

	fn oversized(&self) -> u64 {
		self.oversized.load(Ordering::Relaxed)
	}

	fn invalid(&self) -> u64 {
		self.invalid.load(Ordering::Relaxed)
	}
}

/// The reader's receive buffer: bigger than any IPv4 UDP packet (at most
/// 65,507 bytes of payload), so every packet arrives whole, with its sender,
/// on every platform, and the size check drops the ones over
/// `MAX_PACKET_SIZE`. A smaller buffer behaves differently per platform: Unix
/// silently cuts the packet short, while Windows fails the receive
/// (WSAEMSGSIZE) and std drops the sender's address. It's on the reader's
/// stack, once.
const RECV_BUFFER_SIZE: usize = 65_536;

/// How many bytes of packets the OS is asked to keep till the reader comes to them
/// (`platform::keep_unread`): what comes in 8 ms at 1 Gbit/s. Linux keeps 212,992
/// if not asked, which is 92 full packets, and a new node syncing from a fast peer
/// then lost some in nearly every run; asked for half of this, in none. If its limit is
/// lower it keeps what it may, and nothing is said: that does for most nodes, and
/// docs/busy-nodes.md says how to raise it for the others.
const UNREAD: usize = 1 << 20;

/// The separator line around the startup configuration.
const SEPARATOR: &str = "----------------------------------------------------------------------------------------------------";

/// The startup log's setting names are padded to this many columns.
const SETTING_WIDTH: usize = 25;

/// A UDP peer-to-peer server. `bind` sets it up; `run` starts the timer
/// thread and reads packets on the calling thread.
pub struct Server {
	socket: UdpSocket,
	local_addr: SocketAddrV4,
	/// The main log, which is sync: the timer thread writes to it too.
	logger: Logger,
	debug: bool,
	/// Shared with the timer thread. Locked briefly, never across a system
	/// call; see `peers`.
	peers: Arc<Mutex<Peers>>,
	/// Our challenges to strangers, computed rather than stored (see
	/// `cookie`). Only the reader uses the key, so no lock.
	cookies: Cookies,
	/// Everything the timer thread needs, until `run` starts it.
	timer: Option<Timer>,
	/// Counts for the stat log, shared with the timer and stat threads.
	stats: Arc<Counters>,
	/// Everything the stat thread needs, until `run` starts it.
	stat_log: Option<StatLog>,
	/// Everything the network thread needs, and the miner if the node mines,
	/// until `run` starts them.
	network_thread: Option<NetworkThread>,
	/// The prompt's way to the threads that answer it, until `run` starts the prompt:
	/// none in unit tests, whose stdin may be a terminal.
	prompt: Option<Queue>,
	/// A new wallet's 12 words, shown on the terminal once it's ready.
	phrase: Option<String>,
	/// The queue to the network thread: the packets of blocks and headers go
	/// there.
	chain: Queue,
	/// The queue to the request-log thread, which `bind` starts.
	/// `None` with `--disable-request-log`, or if the log is verbose.
	requests: Option<RequestLog>,
	/// With `--verbose-request-log`: every packet goes there, in place of
	/// the entries of `requests`.
	verbose: Option<PacketLog>,
	/// Failed sends and receives are logged at most once per
	/// `ERROR_INTERVAL` each, so they can't flood the main log.
	send_errors: Throttle,
	recv_errors: Throttle,
	/// When `bind` started, for the "Started in" time.
	started: Instant,
	/// Held for as long as the server exists, so no other node uses its
	/// data directory.
	_data_dir_lock: DataDirLock,
	#[cfg(test)]
	counters: Arc<TestCounters>,
}

/// The node's wallet, as `config` says: none with `--no-wallet`; else the one
/// in the data directory, made again from its words with `--restore`, or made
/// anew. Its password is the first line of `--password-file`, or typed at
/// `terminal`; where there's neither, a new wallet has none. A new wallet's
/// words are to be shown at the terminal once the node is ready, where they
/// aren't kept: never in a log, nor where stdout isn't a terminal.
fn open_wallet(
	config: &NodeConfig,
	paths: &Paths,
	mut terminal: Option<&mut dyn Terminal>,
) -> Result<(Option<Wallet>, Option<String>), Error> {
	if config.no_wallet {
		return Ok((None, None));
	}
	let rng = &mut Rng::new()?;
	let path = paths.data_dir.join(wallet::FILE);
	let no_terminal = || Error::new(Code::WalletNoTerminal);
	let password = |ask: Ask, terminal: &mut Option<&mut dyn Terminal>| {
		if let Some(file) = &config.password_file {
			let text = std::fs::read_to_string(file).map_err(|e| match e.kind() {
				io::ErrorKind::NotFound => Error::new(Code::PasswordFileNotFound),
				_ => unknown_io_error(&e),
			})?;
			return Ok(text.lines().next().unwrap_or("").to_string());
		}
		match (ask, terminal) {
			(Ask::Unlock, Some(terminal)) => terminal
				.secret("The wallet's password: ")
				.ok_or_else(no_terminal),
			(Ask::New, Some(terminal)) => console::new_password(*terminal).ok_or_else(no_terminal),
			(Ask::New, None) => Ok(String::new()),
			(Ask::Unlock, None) => Err(no_terminal()),
		}
	};
	let count = config.max_addresses;
	if config.restore {
		let Some(at) = &mut terminal else {
			return Err(no_terminal());
		};
		if platform::exists(&path) {
			return Err(Error::new(Code::WalletExists));
		}
		let entropy = console::ask_phrase(*at).ok_or_else(no_terminal)?;
		let given = password(Ask::New, &mut terminal)?;
		let wallet = wallet::restore::<Signing>(&path, &MAIN, count, &entropy, &given, rng)?;
		return Ok((Some(wallet), None));
	}
	let mut password = |ask| password(ask, &mut terminal);
	let (wallet, phrase) = wallet::open::<Signing>(&path, &MAIN, count, &mut password, rng)?;
	// Shown only where it isn't kept: never in a file stdout is sent to.
	use std::io::IsTerminal;
	let shown = phrase.filter(|_| !cfg!(test) && io::stdout().is_terminal());
	Ok((Some(wallet), shown))
}

impl Server {
	/// Sets up the server, in this order: works out where the data and logs
	/// go, prepares those directories and locks the data directory (see
	/// `NodeConfig::paths` and `prepare`); opens the main log; seeds the
	/// random number generator; binds a UDP socket to `config.listener`; and
	/// sets up the peer table with `config.peers` to introduce itself to and
	/// the address book from the peers file. Then it logs the startup
	/// configuration. The address is IPv4, so the socket is IPv4-only and can
	/// never receive IPv6 traffic.
	///
	/// Fails with the directory errors (`DataDirUnknown`,
	/// `DataDirNotADirectory`, `DataDirPermissionDenied`, `DataDirInUse`,
	/// `StateDirNotADirectory`, `LogsDirNotFound`, `LogsDirNotADirectory`,
	/// `LogDirNotFound`, `LogFileIsDirectory`, `LogFileNotRegular`,
	/// `LogFileShared`, `LogFileReserved`), the main log's
	/// (`LogFilePermissionDenied`), the random number generator's
	/// (`EntropySourceNotFound`, `EntropySourcePermissionDenied`,
	/// `EntropySourceFailed`), the peers file's (`PeersFile`, for one that
	/// can't be read or is invalid), or with `ListenerAddressInUse`,
	/// `ListenerAddressNotAvailable`, `ListenerPermissionDenied`, or
	/// `UnknownIOError`.
	pub fn bind(config: &NodeConfig) -> Result<Self, Error> {
		let started = Instant::now();
		let started_at = SystemTime::now();
		// Unit tests must say where their files go: never the real home
		// directory.
		#[cfg(not(test))]
		let default_data_dir = platform::default_data_dir();
		#[cfg(test)]
		let default_data_dir = None;
		let paths = config.paths(default_data_dir)?;
		let data_dir_lock = config.prepare(&paths)?;
		#[cfg(not(test))]
		let logger = Logger::new(config.main_log_config(&paths))?;
		// Unit tests don't fill the terminal with what goes to stderr.
		#[cfg(test)]
		let logger = Logger::without_stderr(config.main_log_config(&paths))?;
		#[cfg(not(test))]
		panic_log::install(paths.main_log.clone());
		// Only written with `log` (file only), so tests need no quiet version.
		let stats = Arc::new(Counters::default());
		let (mut requests, mut verbose) = (None, None);
		if !config.disable_request_log {
			let logger = Logger::new(config.request_log_config(&paths))?;
			let queue = config.request_log_queue;
			match config.verbose_request_log {
				true => verbose = Some(PacketLog::start(logger, queue, &stats)),
				false => requests = Some(RequestLog::start(logger, queue)),
			}
		}
		let mut rng = Rng::new()?;
		let socket = UdpSocket::bind(config.listener).map_err(|e| bind_error(&e))?;
		let _ = platform::keep_unread(&socket, UNREAD);
		let local_addr = match socket.local_addr().map_err(|e| unknown_io_error(&e))? {
			SocketAddr::V4(addr) => addr,
			// An IPv4 socket only has IPv4 addresses.
			SocketAddr::V6(_) => unreachable!("IPv4 socket has an IPv6 address"),
		};
		// Names are looked up now, before the node is ready: a lookup blocks
		// and allocates. Unit tests never look names up: no network.
		#[cfg(not(test))]
		let lookup = seeds::lookup;
		#[cfg(test)]
		let lookup = seeds::lookup_addresses_only;
		let peer_names: Vec<&str> = config.peers.iter().map(String::as_str).collect();
		let most = MAX_PEER_ADDRESSES * peer_names.len();
		let (peer_addrs, peer_problems) = seeds::resolve(&peer_names, most, lookup);
		let fixed_peers = peer_addrs.iter().map(|&addr| (addr, rng.bytes()));
		let mut table = Peers::new(config.peer_limits(), fixed_peers, Instant::now(), &stats);
		// Not in unit tests: many start a server, and in a debug build this
		// takes a while. `address_book` has a test of it.
		#[cfg(not(test))]
		table.address_book_mut().touch();
		let addresses_loaded = address_book::load(table.address_book_mut(), &paths.peers_file)?;
		// Our port, for judging the address peers report; and our own
		// address, if the listener names one, is never dialed.
		table.set_listener(local_addr);
		if let Some(external) = config.external {
			table.set_external(external);
		}
		table.queue_anchors();
		let seed_names = config.seed_names();
		let (seed_addrs, seed_problems) = seeds::resolve(&seed_names, MAX_SEED_ADDRESSES, lookup);
		table.set_seeds(&seed_addrs);
		#[cfg_attr(test, allow(unused_mut))] // As above.
		let mut book_file = BookFile::new(
			paths.peers_file.clone(),
			table.address_book().max_file_size(),
			config.peers_write_interval,
			Instant::now(),
		);
		#[cfg(not(test))]
		book_file.touch();
		let peers = Arc::new(Mutex::new(table));
		let cookies = Cookies::new(rng.bytes(), Instant::now());
		let fetch_key = rng.bytes();
		let timer = Timer::new(
			socket.try_clone().map_err(|e| unknown_io_error(&e))?,
			&peers,
			logger.try_clone()?,
			config.debug,
			rng,
			Arc::clone(&stats),
			book_file,
		)
		.with_verbose(verbose.as_ref().map(PacketLog::another));
		let stat_log = StatLog::new(
			Logger::new(config.stat_log_config(&paths))?,
			&stats,
			config.stat_log_interval,
		);
		// The chain is opened now: one that can't be is a node that can't
		// start.
		#[cfg(any(test, feature = "dev"))]
		let mut logger = logger;
		#[cfg(any(test, feature = "dev"))]
		let genesis = config.dev.begin(&mut logger);
		#[cfg(not(any(test, feature = "dev")))]
		let genesis = crate::genesis::genesis();
		let rules = genesis.rules();
		let chain_store = store::open(&paths.state_dir, &genesis.first(), &rules)?;
		#[cfg(any(test, feature = "dev"))]
		let chain_store = config.dev.ready(chain_store, &genesis, &mut logger)?;
		let sync = sync_file::open(&paths.state_dir)?;
		// (Never in unit tests: their stdin may be a terminal.)
		let mut stdio = console::Stdio::new();
		let typed = !cfg!(test) && platform::typed();
		let terminal = typed.then_some(&mut stdio as &mut dyn Terminal);
		let (wallet, phrase) = open_wallet(config, &paths, terminal)?;
		// What's mined pays the wallet's first address (`--no-wallet` needs
		// `--no-mine`).
		let mine_to = (wallet.as_ref())
			.filter(|_| !config.no_mine)
			.map(|wallet| wallet.addresses()[0]);
		// Unit tests start many servers: each with as little room as there
		// can be.
		let (rooms, pool, at_once, disk_readers) = match cfg!(test) {
			true => (1, 1 << 20, 1, 1),
			false => (
				config.fetch_rooms,
				config.pool_size,
				config.serve_peers,
				DISK_READERS,
			),
		};
		let sizes = Sizes {
			peers: config.max_peers + peer_addrs.len(),
			rooms,
			crew: config.fetch_peers(),
			pool,
			relay: config.relay,
		};
		let mining = match mine_to {
			Some(to) => {
				#[cfg(any(test, feature = "dev"))]
				let how = config.dev.mines();
				#[cfg(not(any(test, feature = "dev")))]
				let how = crate::mining::How::default();
				let mining = Mining::new(to, (genesis, how), logger.try_clone()?, Rng::new()?);
				Some((mining, config.mine_leaves))
			}
			None => None,
		};
		#[cfg(any(test, feature = "dev"))]
		let (mining, filler) = match mining {
			Some((mining, leaves)) if config.dev.full_blocks => {
				let (filler, filled) = Filler::new(&config.dev, &genesis);
				(Some((mining.filled(filled), leaves)), Some(filler))
			}
			mining => (mining, None),
		};
		let (network_thread, chain) = NetworkThread::new(Parts {
			store: chain_store,
			sync,
			rules,
			sizes,
			serving: serving::Sizes {
				at_once,
				rate: config.serve_rate,
				disk_readers,
			},
			key: fetch_key,
			socket: socket.try_clone().map_err(|e| unknown_io_error(&e))?,
			peers: Arc::downgrade(&peers),
			logger: logger.try_clone()?,
			verbose: verbose.as_ref().map(PacketLog::another),
			#[cfg(any(test, feature = "dev"))]
			no_proofs: config.dev.no_proofs,
			#[cfg(any(test, feature = "dev"))]
			filler,
			exchange: mining.is_some().then(|| Arc::new(Exchange::new())),
			mining,
			wallet,
			aux: Some(Aux::open(
				&paths.data_dir,
				sizes.peers,
				(&config.follow, !config.no_default_follow),
			)?),
			give_out: config.max_addresses,
		});
		let mut server = Self {
			socket,
			local_addr,
			logger,
			debug: config.debug,
			peers,
			cookies,
			timer: Some(timer),
			stats,
			stat_log: Some(stat_log),
			network_thread: Some(network_thread),
			prompt: (!cfg!(test)).then(|| chain.clone()),
			phrase,
			chain,
			requests,
			verbose,
			send_errors: Throttle::new(ERROR_INTERVAL),
			recv_errors: Throttle::new(ERROR_INTERVAL),
			started,
			_data_dir_lock: data_dir_lock,
			#[cfg(test)]
			counters: Arc::default(),
		};
		let startup = Startup {
			started_at,
			mine_to,
			addresses_loaded,
			peer_names: &peer_names,
			peer_addrs: &peer_addrs,
			peer_problems: &peer_problems,
			seed_names: &seed_names,
			seed_addrs: &seed_addrs,
			seed_problems: &seed_problems,
		};
		server.log_startup(config, &paths, &startup);
		Ok(server)
	}

	/// Logs the configuration, to the main log and stderr: a line saying when
	/// startup began, then every setting, then any warnings.
	fn log_startup(&mut self, config: &NodeConfig, paths: &Paths, startup: &Startup) {
		let Startup {
			started_at,
			addresses_loaded,
			..
		} = *startup;
		let local_addr = self.local_addr;
		let log = &mut self.logger;
		log.log_all(format_args!(
			"Server starting up at {} UTC.",
			UtcTime(started_at)
		));
		log.log_all_no_header(SEPARATOR);
		let mut setting = |name: &str, value: &dyn fmt::Display| {
			let pad = SETTING_WIDTH.saturating_sub(name.len() + 1);
			log.log_all(format_args!("{name}:{:pad$}{value}", ""));
		};
		setting("config_files", &QuotedList(&config.config_files));
		setting("data_dir", &Quoted(&paths.data_dir));
		setting("logs_dir", &Quoted(&paths.logs_dir));
		setting("main_log", &Quoted(&paths.main_log));
		setting("main_log_max_age", &Span(config.main_log.max_age));
		setting("main_log_max_size", &Size(config.main_log.max_size));
		setting("stat_log", &Quoted(&paths.stat_log));
		setting("stat_log_max_age", &Span(config.stat_log.max_age));
		setting("stat_log_max_size", &Size(config.stat_log.max_size));
		setting("stat_log_interval", &Span(config.stat_log_interval));
		if config.disable_request_log {
			setting("request_log", &"disabled");
		} else {
			setting("request_log", &Quoted(&paths.request_log));
			setting("request_log_max_age", &Span(config.request_log.max_age));
			setting("request_log_max_size", &Size(config.request_log.max_size));
			setting("request_log_queue", &Count(config.request_log_queue as u64));
			setting("verbose_request_log", &config.verbose_request_log);
		}
		setting("peers_file", &Quoted(&paths.peers_file));
		setting("peers_write_interval", &Span(config.peers_write_interval));
		setting("addresses_loaded", &Count(addresses_loaded as u64));
		setting("listener", &local_addr);
		match config.external {
			Some(external) => setting("external", &external),
			None => setting("external", &"none"),
		}
		setting("peers", &Names(startup.peer_names));
		setting("peer_addresses", &List(startup.peer_addrs));
		setting("seeds", &Names(startup.seed_names));
		setting("seed_addresses", &List(startup.seed_addrs));
		setting("enough_peers", &Count(config.enough_peers as u64));
		let limits = config.peer_limits();
		setting("max_peers", &Count(limits.max_peers as u64));
		setting("max_outbound_peers", &Count(limits.max_outbound as u64));
		setting(
			"max_inbound_per_ip",
			&Count(limits.max_inbound_per_ip as u64),
		);
		setting(
			"max_inbound_per_16",
			&Count(limits.max_inbound_per_16 as u64),
		);
		match startup.mine_to {
			Some(to) => {
				let to = address::encode(&to);
				setting("mine", &format_args!("{to} (the wallet's address 0)"));
			}
			None => setting("mine", &"no"),
		}
		match config.no_wallet {
			true => setting("wallet", &"no"),
			false => setting("wallet", &paths.data_dir.join(wallet::FILE).display()),
		}
		setting("max_addresses", &Count(u64::from(config.max_addresses)));
		setting("default_follow", &!config.no_default_follow);
		setting("debug", &config.debug);
		if config.debug {
			log.log_all_warning("--debug set. Must not be set in prod environment.");
		}
		if config.verbose_request_log {
			log.log_all_warning(
				"--verbose-request-log set: anyone's packets fill the disk. \
				 Must not be set in prod environment.",
			);
		}
		#[cfg(any(test, feature = "dev"))]
		if config.dev.no_proofs {
			log.log_all_warning("--no-proofs set: blocks are taken whether or not they're proven.");
		}
		for (name, problem) in startup.peer_problems {
			log.log_all_warning(format_args!("peer {name} not used: {problem}"));
		}
		for (name, problem) in startup.seed_problems {
			log.log_all_warning(format_args!("seed {name} not used: {problem}"));
		}
		let beyond = beyond_loopback(local_addr, startup.peer_addrs, startup.seed_addrs);
		if beyond > 0 {
			log.log_all_warning(format_args!(
				"the listener is on {}, from which only this machine can be reached: \
				 {beyond} peer or seed address{} beyond it can't be. Give --listener \
				 0.0.0.0:{}, or --seed none for a network on this machine only.",
				local_addr.ip(),
				if beyond == 1 { "" } else { "es" },
				local_addr.port()
			));
		}
		log.log_all_no_header(SEPARATOR);
	}

	/// The address the socket is bound to, with the actual port if
	/// `config.listener` asked for port 0.
	pub fn local_addr(&self) -> SocketAddrV4 {
		self.local_addr
	}

	/// Unit tests only: the reader's counters, readable from another thread.
	#[cfg(test)]
	fn counters(&self) -> Arc<TestCounters> {
		Arc::clone(&self.counters)
	}

	/// Unit tests only: the peer table, readable from another thread.
	#[cfg(test)]
	fn peers(&self) -> Arc<Mutex<Peers>> {
		Arc::clone(&self.peers)
	}

	/// Starts the timer thread, then runs the reader loop on this thread. The
	/// loop blocks in `recv_from` until a packet arrives, so an idle node uses
	/// no CPU, and it runs until the process is killed: shutdown is
	/// crash-only (see `docs/protocol.md`). In unit tests, a `TestStop` packet
	/// ends it; the timer thread then exits once the server is dropped.
	///
	/// Per packet, outside debug logging: one `recvfrom` system call, a size
	/// check and a header check, a lookup in the peer table under its lock,
	/// and at most one `sendto` for a reply. No allocation.
	pub fn run(&mut self) {
		// Logged before the timer starts, so it always directly follows the
		// startup configuration in the main log. The last line for stderr:
		// from here on, without --debug, everything uses `log` (the main log
		// only). No test checks that (tests throw stderr away); see "What
		// goes where" in docs/protocol.md.
		self.logger.log_all(format_args!(
			"Server is ready! [Started in {}ms]",
			self.started.elapsed().as_millis()
		));
		if let Some(words) = self.phrase.take() {
			print!("{}", console::shown_phrase(&words));
		}
		// Both run as long as this server exists; see `timer` and `stats`.
		if let Some(timer) = self.timer.take() {
			timer.spawn();
		}
		if let Some(stat_log) = self.stat_log.take() {
			stat_log.spawn();
		}
		if let Some(chain) = self.network_thread.take() {
			chain.spawn();
		}
		if let Some(queue) = self.prompt.take() {
			crate::panic_log::named_thread("prompt", move || {
				let mut terminal = console::Stdio::new();
				let mut ask = |request| queue.ask(request);
				// Quitting is exiting: there's nothing to wait for, as
				// nothing is lost (see "Shutdown" in docs/protocol.md).
				if console::prompt::<Signing>(&mut terminal, &MAIN, &mut ask) {
					std::process::exit(0);
				}
			});
		}
		let mut buf = [0u8; RECV_BUFFER_SIZE];
		loop {
			match self.socket.recv_from(&mut buf) {
				Ok((len, SocketAddr::V4(from))) => {
					// The start of the request log's latency.
					let start = Instant::now();
					let packet = &buf[..len];
					#[cfg(test)]
					if is_test_stop(packet) {
						self.logger.log("stopped");
						return;
					}
					self.on_packet(packet, from, start);
				}
				// An IPv4 socket never receives from IPv6 addresses.
				Ok((_, SocketAddr::V6(_))) => {}
				Err(e) => self.on_recv_error(&e),
			}
		}
	}

	/// Handles a packet that arrived at `start`. An oversized packet, or one
	/// with a bad header, is dropped. Otherwise it becomes a `Request`; if the
	/// reader acts on it, the request log gets an entry, and if not, it's
	/// dropped. In debug mode, every drop is logged with its reason.
	fn on_packet(&mut self, packet: &[u8], from: SocketAddrV4, start: Instant) {
		self.stats.packet();
		if packet.len() > MAX_PACKET_SIZE {
			self.on_oversized(from);
			if let Some(log) = &mut self.verbose {
				log.came((packet, None), from, Fate::Dropped, start);
			}
			return;
		}
		#[cfg(test)]
		{
			self.counters.packets.fetch_add(1, Ordering::Relaxed);
			self.counters
				.bytes
				.fetch_add(packet.len() as u64, Ordering::Relaxed);
		}
		let mut request = match Request::parse(packet, from, start) {
			Ok(request) => request,
			Err(e) => {
				#[cfg(test)]
				self.counters.invalid.fetch_add(1, Ordering::Relaxed);
				if self.debug {
					self.logger
						.log_all(format_args!("dropped invalid packet from {from}: {e}"));
				}
				if let Some(log) = &mut self.verbose {
					log.came((packet, None), from, Fate::Dropped, start);
				}
				return;
			}
		};
		// Not the parts of blocks, batches, units and pieces: a block is up to 1,463.
		let part = matches!(
			request.header.kind,
			Type::BlockFragment | Type::Headers | Type::State | Type::Leaves | Type::File
		);
		if self.debug && !part {
			self.logger.log_all(format_args!(
				"received {} ({} bytes) from {from}",
				request.header.kind,
				packet.len()
			));
		}
		// Strangers may only say HELLO (a PING or TIP from one gets a RESET);
		// everything else needs a connection.
		let handled = match request.header.kind {
			Type::Hello => self.on_hello(&mut request),
			Type::Ping => self.on_ping(&mut request),
			Type::Pong => self.on_pong(&request),
			Type::Reset => self.on_reset(&request),
			Type::Goodbye => self.on_goodbye(&request),
			Type::GetPeers => self.on_get_peers(&mut request),
			Type::Peers => self.on_peers(&request),
			Type::Announce => self.on_announce(&request),
			Type::Tip
			| Type::GetBlock
			| Type::GetHeaders
			| Type::GetState
			| Type::BlockFragment
			| Type::Headers
			| Type::State
			| Type::NoBlock
			| Type::Have
			| Type::GetTx
			| Type::GetLeaves
			| Type::Leaves
			| Type::Follows
			| Type::GetFollowers
			| Type::Followers
			| Type::HaveLeaves
			| Type::GetFile
			| Type::File
			| Type::TxFragment => self.on_chain_packet(&mut request),
			// Ends the reader loop before it gets here.
			#[cfg(test)]
			Type::TestStop => Err("a test's stop"),
		};
		let fate = match handled {
			Ok(Handled::Logged) => {
				let entry = request.log_entry();
				self.stats.request(entry.latency);
				if let Some(log) = &mut self.requests
					&& !log.push(entry)
				{
					self.stats.log_dropped();
				}
				Fate::Acted(request.response)
			}
			Ok(Handled::Unlogged) => Fate::Acted(request.response),
			Ok(Handled::Queued) => Fate::Queued,
			Err(reason) => {
				self.dropped(&request, reason);
				Fate::Dropped
			}
		};
		// All there is of the verbose log, without it.
		if let Some(log) = &mut self.verbose {
			let kind = Some(request.header.kind);
			log.came((packet, kind), from, fate, start);
		}
	}

	// The handlers return how the reader acted on the packet, or the reason
	// it's dropped. Each peer table lock is released at the end of its
	// statement, before any send.

	/// A HELLO: see `Peers::on_hello`. Every HELLO is the same size, so an
	/// answer is never bigger than what it answers.
	fn on_hello(&mut self, request: &mut Request) -> Result<Handled, &'static str> {
		let echo = packet::hello_echo(request.packet).ok_or("wrong size")?;
		let (from, id, start) = (request.from, request.header.id, request.start);
		// The cookie work, in case the sender is a stranger. Done before
		// taking the lock, so the lock stays short: the cookie to answer an
		// introduction with, or whether an echo is one of our cookies.
		let cookie = if echo == NO_ECHO {
			Cookie::Answer(self.cookies.make(from, id, start))
		} else {
			Cookie::Echoed(self.cookies.check(from, id, echo, start))
		};
		let outcome = self
			.peers
			.lock()
			.unwrap()
			.on_hello(from, id, echo, cookie, start);
		match outcome.event {
			HelloEvent::Dropped(reason) => return Err(reason),
			// It thinks it's connected: tell it otherwise, repeating the
			// challenge we gave it. Its address is proven, and a RESET is
			// smaller than a HELLO.
			HelloEvent::Refused(reason) => {
				let reset = Header::single(Type::Reset, echo).to_bytes();
				self.reply(request, &reset, Type::Reset);
				return Err(reason);
			}
			HelloEvent::Connected if self.debug => match outcome.let_go {
				None => self.logger.log_all(format_args!("connected to {from}")),
				Some(gone) => (self.logger).log_all(format_args!(
					"connected to {from}, and let {gone} go for it"
				)),
			},
			_ => {}
		}
		if let Some((our_id, echo)) = outcome.reply {
			self.reply(request, &packet::hello(our_id, echo), Type::Hello);
		}
		// An introduction is answered, but anyone can forge one, so it
		// doesn't go in the request log. A HELLO echoing our challenge proves
		// its sender's address, so it does, except for restarts more often
		// than once a minute.
		Ok(match outcome.event {
			HelloEvent::Answered | HelloEvent::Restarted { log: false } => Handled::Unlogged,
			_ => Handled::Logged,
		})
	}

	/// A PING (see `Peers::on_ping`). It must be exactly `PING_SIZE` bytes,
	/// its header and its nonce, so an answer is never bigger than it.
	///
	/// - From the pinger of a connected pair, carrying our challenge, at most
	///   once per `MIN_PING_GAP`: a PONG repeating its ID and nonce, the same
	///   size.
	/// - From an address we have no entry for, or from a connected peer but
	///   not carrying our challenge (its view of the connection is out of
	///   date): a header-only RESET repeating its ID, so the sender knows the
	///   connection is gone at our end. Anyone can forge such a PING, so this
	///   one doesn't go in the request log.
	fn on_ping(&mut self, request: &mut Request) -> Result<Handled, &'static str> {
		let nonce = packet::nonce(request.packet).ok_or("wrong size")?;
		let (from, id, start) = (request.from, request.header.id, request.start);
		let reply = self.peers.lock().unwrap().on_ping(&from, id, start)?;
		match reply {
			PingReply::Pong => {
				self.reply(request, &packet::pong(id, nonce), Type::Pong);
				Ok(Handled::Logged)
			}
			PingReply::Reset => {
				let reset = Header::single(Type::Reset, id).to_bytes();
				self.reply(request, &reset, Type::Reset);
				Ok(Handled::Unlogged)
			}
		}
	}

	/// A PONG answering a PING of ours that's still waiting for one,
	/// repeating its nonce. Its round trip is recorded in the peer table, and
	/// logged in debug mode.
	fn on_pong(&mut self, request: &Request) -> Result<Handled, &'static str> {
		let nonce = packet::nonce(request.packet).ok_or("wrong size")?;
		let (from, id, start) = (request.from, request.header.id, request.start);
		let round_trip = self
			.peers
			.lock()
			.unwrap()
			.on_pong(&from, id, nonce, start)?;
		if self.debug {
			self.logger.log_all(format_args!(
				"round trip to {from}: {}us",
				round_trip.as_micros()
			));
		}
		Ok(Handled::Logged)
	}

	/// A RESET answering a PING of ours: the peer doesn't know us, so the
	/// connection is dropped (see `Peers::on_reset`). A fixed peer is introduced
	/// to again at the timer's next tick.
	fn on_reset(&mut self, request: &Request) -> Result<Handled, &'static str> {
		let (from, id, start) = (request.from, request.header.id, request.start);
		let fixed = self.peers.lock().unwrap().on_reset(&from, id, start)?;
		self.stats.peer_drop();
		if self.debug {
			self.logger.log_all(format_args!(
				"dropped peer {from}: it doesn't know us{}",
				if fixed { "; introducing again" } else { "" }
			));
		}
		Ok(Handled::Logged)
	}

	/// A `GOODBYE`: a connected peer dropped us on purpose, so the connection
	/// is dropped (see `Peers::on_goodbye`). Never answered.
	fn on_goodbye(&mut self, request: &Request) -> Result<Handled, &'static str> {
		let (from, id, start) = (request.from, request.header.id, request.start);
		let fixed = self.peers.lock().unwrap().on_goodbye(&from, id, start)?;
		self.stats.peer_drop();
		if self.debug {
			self.logger.log_all(format_args!(
				"dropped peer {from}: it said goodbye{}",
				if fixed { "; introducing again" } else { "" }
			));
		}
		Ok(Handled::Logged)
	}

	/// A `GET_PEERS`: padded to the largest packet, from a connected peer,
	/// answered (up to `GET_PEERS_TRIES` times per connection, in case an
	/// answer is lost) with a `PEERS` of the addresses we share, repeating
	/// its ID. The answer is never bigger than the request.
	fn on_get_peers(&mut self, request: &mut Request) -> Result<Handled, &'static str> {
		if request.packet.len() != GET_PEERS_SIZE {
			return Err("wrong size");
		}
		let (from, id, start) = (request.from, request.header.id, request.start);
		let mut addrs = [SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0); MAX_PEERS];
		let n = self
			.peers
			.lock()
			.unwrap()
			.on_get_peers(&from, id, &mut addrs, start)?;
		let mut answer = [0u8; MAX_PACKET_SIZE];
		// With the address we see the asker at, so it learns its own.
		let len = packet::peers(id, from, &addrs[..n], &mut answer);
		self.reply(request, &answer[..len], Type::Peers);
		if self.debug {
			self.logger
				.log_all(format_args!("sent {} to {from}", Addresses(n)));
		}
		Ok(Handled::Logged)
	}

	/// A `PEERS`: the answer to our `GET_PEERS` to an outbound peer. The
	/// addresses we don't know go in the address book.
	fn on_peers(&mut self, request: &Request) -> Result<Handled, &'static str> {
		let (seen, addrs) = packet::peers_payload(request.packet).ok_or("wrong size")?;
		let (from, id, start) = (request.from, request.header.id, request.start);
		let taken = self
			.peers
			.lock()
			.unwrap()
			.on_peers(&from, id, seen, addrs, start)?;
		if self.debug {
			self.logger.log_all(format_args!(
				"learned {} from {from}",
				Addresses(taken.added)
			));
		}
		// Rare: once, and whenever our address changes. The main log only. Most nodes at
		// home aren't advertised, so that's said only with `--debug`.
		let told = |ours: &OurAddress| ours.advertised || self.debug;
		if let Some(ours) = taken.our_address.filter(told) {
			self.logger.log(OurAddressLine {
				ours,
				listen_port: self.local_addr.port(),
			});
		}
		Ok(Handled::Logged)
	}

	/// An `ANNOUNCE`: addresses a connected peer passes on unasked, within
	/// its allowance. New ones go in the address book, and are passed on in
	/// turn by the timer.
	fn on_announce(&mut self, request: &Request) -> Result<Handled, &'static str> {
		let addrs = packet::announced_addresses(request.packet).ok_or("wrong size")?;
		let (from, id, start) = (request.from, request.header.id, request.start);
		let announced = self
			.peers
			.lock()
			.unwrap()
			.on_announce(&from, id, addrs, start)?;
		self.stats.announced(announced.taken, announced.new);
		if self.debug {
			let total = announced.taken + announced.dropped;
			self.logger.log_all(format_args!(
				"{from} announced {}: {} new, {} over its allowance",
				Addresses(total),
				announced.new,
				announced.dropped
			));
		}
		Ok(Handled::Logged)
	}

	/// For another thread, from a connected peer: to its queue, unless the peer sends more
	/// than it may (see `Peers::on_message`).
	///
	/// A `TIP` from an address we have no entry for (we restarted, say) is
	/// answered as a stranger's `PING` is: with a header-only `RESET`
	/// repeating its ID, so the sender knows at once that the connection is
	/// gone at our end, and reconnects. Not from a fixed peer we're
	/// introducing ourselves to, since our introduction will reconnect us.
	/// A `RESET` is a header, no bigger than any packet, so reflection
	/// without amplification; and anyone can forge a `TIP`, so it isn't
	/// request-logged.
	fn on_chain_packet(&mut self, request: &mut Request) -> Result<Handled, &'static str> {
		let challenge = packet::challenge_in(&request.header, request.packet);
		let (passed, state) = {
			let mut peers = self.peers.lock().unwrap();
			let passed = peers.on_message(&request.from, challenge, request.start);
			(passed, peers.state(&request.from))
		};
		if state.is_none() && request.header.kind == Type::Tip {
			let reset = Header::single(Type::Reset, request.header.id).to_bytes();
			self.reply(request, &reset, Type::Reset);
			return Ok(Handled::Unlogged);
		}
		passed?;
		self.chain.packet(request.packet, request.from)?;
		Ok(Handled::Queued)
	}

	/// Sends `packet` back to the request's sender, and records it as the
	/// request's response.
	fn reply(&mut self, request: &mut Request, packet: &[u8], kind: Type) {
		request.response = Some(kind);
		if let Some(log) = &mut self.verbose {
			log.replies(packet, request.from);
		}
		self.send(packet, kind, request.from);
	}

	fn send(&mut self, packet: &[u8], kind: Type, to: SocketAddrV4) {
		match self.socket.send_to(packet, to) {
			Ok(_) => {
				if self.debug {
					self.logger.log_all(format_args!("sent {kind} to {to}"));
				}
			}
			Err(e) => self.on_send_error(to, &e),
		}
	}

	/// A failed send: counted, and logged unless throttling holds it back
	/// (then counted as held back).
	fn on_send_error(&mut self, to: SocketAddrV4, e: &io::Error) {
		self.stats.send_error();
		// Checked first, so a held-back error doesn't even create an `Error`
		// (which can allocate).
		let Some(held_back) = self.send_errors.check(Instant::now()) else {
			self.stats.held();
			return;
		};
		let error = unknown_io_error(e);
		self.logger
			.log(format_args!("send to {to} failed: {error}{held_back}"));
	}

	fn dropped(&mut self, request: &Request, reason: &str) {
		if self.debug {
			let (kind, from) = (request.header.kind, request.from);
			self.logger
				.log_all(format_args!("dropped {kind} from {from}: {reason}"));
		}
	}

	fn on_oversized(&mut self, from: SocketAddrV4) {
		#[cfg(test)]
		self.counters.oversized.fetch_add(1, Ordering::Relaxed);
		if self.debug {
			self.logger
				.log_all(format_args!("dropped oversized packet from {from}"));
		}
	}

	fn on_recv_error(&mut self, e: &io::Error) {
		match e.kind() {
			// A signal interrupted the call; just read again.
			io::ErrorKind::Interrupted => {}
			_ if platform::is_icmp_error_report(e) => {}
			_ => match self.recv_errors.check(Instant::now()) {
				Some(held_back) => {
					let error = unknown_io_error(e);
					self.logger
						.log(format_args!("receive failed: {error}{held_back}"));
				}
				None => self.stats.held(),
			},
		}
	}
}

/// How a handler acted on a request.
enum Handled {
	/// From a sender whose address is proven (it carried or echoed our
	/// challenge): it goes in the request log.
	Logged,
	/// Answered, but from a sender whose address isn't proven (an
	/// introduction). Anyone can forge those, so they stay out of the
	/// request log.
	Unlogged,
	/// Handed to the network thread, which acts on it: not in the request log
	/// either, unless it's verbose.
	Queued,
}

/// How many of `peers` and `seeds` a socket bound to `listener` can't send
/// to: none, unless it's bound to a loopback address, from which the system
/// sends only to loopback addresses (Linux refuses the rest with "Invalid
/// argument").
fn beyond_loopback(
	listener: SocketAddrV4,
	peers: &[SocketAddrV4],
	seeds: &[SocketAddrV4],
) -> usize {
	match listener.ip().is_loopback() {
		true => (peers.iter().chain(seeds))
			.filter(|a| !a.ip().is_loopback())
			.count(),
		false => 0,
	}
}

/// Unit tests only: a packet that ends the reader loop. Normal builds don't
/// have this check at all, and don't even recognize its type.
#[cfg(test)]
fn is_test_stop(packet: &[u8]) -> bool {
	matches!(Header::parse(packet), Ok(h) if h.kind == Type::TestStop)
}

/// A path in single quotes, for the startup log.
struct Quoted<'a>(&'a Path);

impl fmt::Display for Quoted<'_> {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		write!(f, "'{}'", self.0.display())
	}
}

/// The log line when our address becomes known or changes:
/// `our address: 203.0.113.5:3737, advertised`, or, only with `--debug`, if a NAT
/// rewrote the port (here, we listen on 3737),
/// `port mismatch: [203.0.113.5:33812, 3737]. Not Advertising.`
struct OurAddressLine {
	ours: OurAddress,
	listen_port: u16,
}

impl fmt::Display for OurAddressLine {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		let OurAddress { addr, advertised } = self.ours;
		if advertised {
			write!(f, "our address: {addr}, advertised")
		} else {
			write!(
				f,
				"port mismatch: [{addr}, {}]. Not Advertising.",
				self.listen_port
			)
		}
	}
}

/// What `bind` found at startup, for the startup log.
struct Startup<'a> {
	started_at: SystemTime,
	/// Where what's mined goes, if the node mines.
	mine_to: Option<Address>,
	addresses_loaded: usize,
	peer_names: &'a [&'a str],
	peer_addrs: &'a [SocketAddrV4],
	peer_problems: &'a [(&'a str, LookupProblem)],
	seed_names: &'a [&'a str],
	seed_addrs: &'a [SocketAddrV4],
	seed_problems: &'a [(&'a str, LookupProblem)],
}

/// Names separated by commas, or `none`.
struct Names<'a>(&'a [&'a str]);

impl fmt::Display for Names<'_> {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		if self.0.is_empty() {
			return f.write_str("none");
		}
		for (i, name) in self.0.iter().enumerate() {
			if i > 0 {
				f.write_str(", ")?;
			}
			f.write_str(name)?;
		}
		Ok(())
	}
}

/// Paths, quoted and separated by commas, or `none`.
struct QuotedList<'a>(&'a [PathBuf]);

impl fmt::Display for QuotedList<'_> {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		if self.0.is_empty() {
			return f.write_str("none");
		}
		for (i, path) in self.0.iter().enumerate() {
			if i > 0 {
				f.write_str(", ")?;
			}
			write!(f, "{}", Quoted(path))?;
		}
		Ok(())
	}
}

/// Addresses separated by commas, or `none`.
struct List<'a>(&'a [SocketAddrV4]);

impl fmt::Display for List<'_> {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		if self.0.is_empty() {
			return f.write_str("none");
		}
		for (i, addr) in self.0.iter().enumerate() {
			if i > 0 {
				f.write_str(", ")?;
			}
			write!(f, "{addr}")?;
		}
		Ok(())
	}
}

fn bind_error(e: &io::Error) -> Error {
	Error::new(match e.kind() {
		io::ErrorKind::AddrInUse => Code::ListenerAddressInUse,
		io::ErrorKind::AddrNotAvailable => Code::ListenerAddressNotAvailable,
		io::ErrorKind::PermissionDenied => Code::ListenerPermissionDenied,
		kind => Code::UnknownIOError {
			kind,
			errno: e.raw_os_error(),
		},
	})
}

pub(crate) fn unknown_io_error(e: &io::Error) -> Error {
	Error::new(Code::UnknownIOError {
		kind: e.kind(),
		errno: e.raw_os_error(),
	})
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::address_book::{AddressBook, MAX_ADDRESSES};
	use crate::error::PeersFileProblem;
	use crate::logger::LogName;
	use crate::packet::{HEADER_SIZE, HELLO_SIZE, NONCE_SIZE, PING_SIZE};
	use crate::peers::{Due, OurAddress, PING_AFTER, RoundTrip, State};
	use crate::stats::Connections;
	use crate::test_support::{FuzzRng, HUNG, allocations_during, fuzz, wait_until};
	use std::fs;
	use std::path::{Path, PathBuf};
	use std::thread;
	use std::time::{Duration, Instant};

	const LOCALHOST_ANY_PORT: SocketAddrV4 = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 0);

	fn temp_dir(name: &str) -> PathBuf {
		crate::test_support::temp_dir(&format!("server-{name}"))
	}

	/// A config for 127.0.0.1 (any free port), with `dir` as the data
	/// directory, so the logs go there too.
	fn test_config(dir: &Path, debug: bool) -> NodeConfig {
		NodeConfig {
			// No seeds: they'd be dialed.
			seeds: Some(Vec::new()),
			listener: LOCALHOST_ANY_PORT,
			debug,
			data_dir: Some(dir.to_path_buf()),
			// What they log is all of what's tested, and mining takes
			// gigabytes: the wallet's tests have one, and mining's.
			no_wallet: true,
			no_mine: true,
			..NodeConfig::default()
		}
	}

	/// What the server logged after its startup configuration, without
	/// timestamps, and leaving out the "Server is ready!" line.
	fn logged(dir: &Path) -> Vec<String> {
		let log = fs::read_to_string(dir.join("main.log")).unwrap();
		let lines: Vec<&str> = log.lines().collect();
		let end = lines.iter().rposition(|l| *l == SEPARATOR).unwrap();
		lines[end + 1..]
			.iter()
			.map(|l| l[26..].to_string())
			.filter(|l| !l.starts_with("Server is ready!"))
			.collect()
	}

	fn bind(dir: &Path, debug: bool) -> Server {
		Server::bind(&test_config(dir, debug)).unwrap()
	}

	#[test]
	fn a_wallet_is_made_again_from_its_words_and_unlocked_at_the_terminal() {
		use crate::console::tests::Script;
		let dir = temp_dir("server-restore");
		let config = |restore, max_addresses| NodeConfig {
			no_wallet: false,
			max_addresses,
			restore,
			..test_config(&dir, false)
		};
		let paths = config(false, 2).paths(None).unwrap();
		let open = |restore, addresses, typed: &[&'static str]| {
			let mut script = Script::new(typed);
			let config = config(restore, addresses);
			let opened = open_wallet(&config, &paths, Some(&mut script));
			let opened = opened.map(|(wallet, _)| wallet.unwrap().addresses().to_vec());
			assert!(script.typed.is_empty(), "{:?}", script.typed);
			(opened.map_err(|e| e.code().clone()), script.said)
		};
		// A new wallet, its password typed twice; then its words.
		let (made, _) = open(false, 2, &["pass", "pass"]);
		let made = made.unwrap();
		let path = dir.join(wallet::FILE);
		let record = Wallet::read(&path, &MAIN).unwrap().unwrap();
		let words = crate::phrase::phrase(&wallet::unseal(record.record(), "pass").unwrap());
		let words: &'static str = Box::leak(words.into_boxed_str());
		// For more addresses than it has, it's unlocked.
		assert_eq!(open(false, 2, &[]).0, Ok(made.clone()));
		assert_eq!(open(false, 3, &["wrong"]).0, Err(Code::WalletPassword));
		assert_eq!(open(false, 3, &[]).0, Err(Code::WalletNoTerminal));
		let more = open(false, 3, &["pass"]).0.unwrap();
		assert_eq!((more.len(), &more[..2]), (3, &made[..]));
		// Not over one that's there; and nothing's made at the end of what's
		// typed.
		assert_eq!(open(true, 2, &[]).0, Err(Code::WalletExists));
		fs::remove_file(&path).unwrap();
		assert_eq!(open(true, 2, &[]).0, Err(Code::WalletNoTerminal));
		assert_eq!(open(true, 2, &[words]).0, Err(Code::WalletNoTerminal));
		assert!(!path.exists());
		// Its words, typed wrong and then right, with another password.
		let (again, said) = open(true, 2, &["one two", words, "new", "new"]);
		assert_eq!(again, Ok(made));
		assert_eq!(said, ["a phrase is 12 words, not 2: type them again."]);
		let record = Wallet::read(&path, &MAIN).unwrap().unwrap();
		assert!(wallet::unseal(record.record(), "new").is_ok());
		// With none to type at, one that's locked can't be.
		let opened = open_wallet(&config(false, 3), &paths, None);
		assert_eq!(*opened.err().unwrap().code(), Code::WalletNoTerminal);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_wallet_is_made_at_startup_and_what_is_mined_pays_it() {
		// Made where there's none, with no password where there's no
		// terminal; its words never logged; and opened as it was, after.
		let dir = temp_dir("server-wallet");
		let base = || NodeConfig {
			no_wallet: false,
			no_mine: false,
			max_addresses: 3,
			..test_config(&dir, false)
		};
		let config = base();
		let server = Server::bind(&config).unwrap();
		assert!(server.network_thread.as_ref().unwrap().mines());
		drop(server);
		let path = dir.join(wallet::FILE);
		let made = Wallet::read(&path, &MAIN).unwrap().unwrap();
		assert_eq!(made.addresses().len(), 3);
		assert!(!wallet::locked(made.record()));
		let log = fs::read_to_string(dir.join("main.log")).unwrap();
		assert!(!log.contains("wallet was made"), "{log}");
		let words = crate::phrase::phrase(&wallet::unseal(made.record(), "").unwrap());
		assert!(!log.contains(&words));
		let to = address::encode(&made.addresses()[0]);
		let mine = format!("mine:{:20}{to} (the wallet's address 0)", "");
		assert!(log.lines().any(|l| l.ends_with(&mine)), "{log}");
		let server = Server::bind(&config).unwrap();
		drop(server);
		assert_eq!(
			Wallet::read(&path, &MAIN).unwrap().unwrap().addresses(),
			made.addresses()
		);
		// With a password from a file: one that isn't the wallet's, for more
		// addresses than it has, stops the node.
		let file = dir.join("password");
		fs::write(&file, "not it\nand more").unwrap();
		fs::remove_file(&path).unwrap();
		let locked = NodeConfig {
			password_file: Some(file.clone()),
			..base()
		};
		drop(Server::bind(&locked).unwrap());
		let read = Wallet::read(&path, &MAIN).unwrap().unwrap();
		assert_eq!(wallet::unseal(read.record(), "not it").unwrap().len(), 16);
		fs::write(&file, "wrong").unwrap();
		let more = NodeConfig {
			max_addresses: 4,
			password_file: Some(file.clone()),
			..base()
		};
		assert_eq!(bind_err(&more), Code::WalletPassword);
		let missing = NodeConfig {
			max_addresses: 4,
			password_file: Some(dir.join("none")),
			..base()
		};
		assert_eq!(bind_err(&missing), Code::PasswordFileNotFound);
		// --restore needs a terminal to type the words at.
		let restore = NodeConfig {
			restore: true,
			..base()
		};
		assert_eq!(bind_err(&restore), Code::WalletNoTerminal);
		fs::remove_dir_all(&dir).unwrap();
	}

	fn bind_err(config: &NodeConfig) -> Code {
		match Server::bind(config) {
			Ok(_) => panic!("binding should fail"),
			Err(e) => e.code().clone(),
		}
	}

	fn listening_on(dir: &Path, listener: SocketAddrV4) -> NodeConfig {
		NodeConfig {
			listener,
			..test_config(dir, false)
		}
	}

	/// A server running on its own thread.
	struct Running {
		addr: SocketAddrV4,
		counters: Arc<TestCounters>,
		stats: Arc<Counters>,
		peers: Arc<Mutex<Peers>>,
		thread: thread::JoinHandle<()>,
	}

	fn spawn(mut server: Server) -> Running {
		Running {
			addr: server.local_addr(),
			counters: server.counters(),
			stats: Arc::clone(&server.stats),
			peers: server.peers(),
			thread: thread::spawn(move || server.run()),
		}
	}

	impl Running {
		fn is_connected(&self, peer: SocketAddrV4) -> bool {
			self.peers.lock().unwrap().is_connected(&peer)
		}
	}

	impl Running {
		/// Sends `TestStop` until the server thread has exited. UDP can drop
		/// packets (e.g. under load), so one send isn't enough.
		fn stop(self) {
			let client = client();
			let packet = stop_packet();
			wait_until("the server to stop", || {
				client.send_to(&packet, self.addr).unwrap();
				self.thread.is_finished()
			});
			self.thread.join().unwrap();
		}
	}

	fn stop_packet() -> [u8; 22] {
		Header {
			kind: Type::TestStop,
			id: [0; 16],
			seq: 0,
			count: 1,
		}
		.to_bytes()
	}

	fn client() -> UdpSocket {
		let socket = UdpSocket::bind(LOCALHOST_ANY_PORT).unwrap();
		socket.set_read_timeout(Some(HUNG)).unwrap();
		socket
	}

	fn address_of(socket: &UdpSocket) -> SocketAddrV4 {
		match socket.local_addr().unwrap() {
			SocketAddr::V4(a) => a,
			SocketAddr::V6(_) => unreachable!(),
		}
	}

	/// The nonce in the test clients' PINGs.
	const NONCE: [u8; NONCE_SIZE] = [0x4E; NONCE_SIZE];

	/// A PING carrying `id`, the receiver's challenge.
	fn ping(id: [u8; 16]) -> [u8; PING_SIZE] {
		packet::ping(id, NONCE)
	}

	fn packet(kind: Type, id: [u8; 16]) -> [u8; 22] {
		Header {
			kind,
			id,
			seq: 0,
			count: 1,
		}
		.to_bytes()
	}

	/// The next packet `client` receives, parsed, with who sent it.
	fn next_reply(client: &UdpSocket) -> (Header, usize, SocketAddr) {
		let (packet, from) = next_packet(client);
		(Header::parse(&packet).unwrap(), packet.len(), from)
	}

	/// The next packet `client` receives, as bytes, with who sent it.
	fn next_packet(client: &UdpSocket) -> (Vec<u8>, SocketAddr) {
		let mut buf = [0u8; MAX_PACKET_SIZE + 1];
		let (len, from) = client.recv_from(&mut buf).expect("no reply");
		(buf[..len].to_vec(), from)
	}

	/// The next packet that answers `client`, connected: past what the network
	/// thread sends a peer by itself once it's connected, whenever it gets to it.
	/// What the reader answers comes in the order it was asked.
	fn next_answer(client: &UdpSocket) -> (Vec<u8>, SocketAddr) {
		const UNASKED: [Type; 3] = [Type::Tip, Type::Follows, Type::GetFollowers];
		loop {
			let (packet, from) = next_packet(client);
			if !UNASKED.contains(&Header::parse(&packet).unwrap().kind) {
				return (packet, from);
			}
		}
	}

	/// The next packet of the type `kind` that `client` receives: past what
	/// else a connected peer gets, of which there's a little at the most.
	fn next_of(client: &UdpSocket, kind: Type) -> (Vec<u8>, SocketAddr) {
		(0..8)
			.map(|_| next_packet(client))
			.find(|(packet, _)| Header::parse(packet).unwrap().kind == kind)
			.expect("only others")
	}

	/// Introduces `client` to `server` and returns the server's answer: the
	/// server's ID for us.
	fn introduce(client: &UdpSocket, server: SocketAddrV4, id: [u8; 16]) -> [u8; 16] {
		client.send_to(&packet::hello(id, NO_ECHO), server).unwrap();
		let (answer, from) = next_packet(client);
		assert_eq!(from, SocketAddr::V4(server));
		assert_eq!(
			packet::hello_echo(&answer),
			Some(id),
			"answer must echo our ID"
		);
		Header::parse(&answer).unwrap().id
	}

	/// The smallest challenge that isn't all zeros (which means no echo). A
	/// test client using it is always the pinger: the server's random
	/// challenge is bigger, except with probability 2^-128.
	const LOW_ID: [u8; 16] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];

	/// Connects `client` to the running server with the three HELLOs, as a
	/// peer would. `client` is the pinger (see `LOW_ID`). Returns the
	/// server's challenge, which `client`'s `PING`s must carry.
	fn connect(client: &UdpSocket, server: &Running) -> [u8; 16] {
		let id = LOW_ID;
		let server_id = introduce(client, server.addr, id);
		client
			.send_to(&packet::hello(id, server_id), server.addr)
			.unwrap();
		let me = address_of(client);
		wait_until("connected", || server.is_connected(me));
		server_id
	}

	#[test]
	fn blocks_and_headers_are_asked_of_the_chain_thread() {
		// A connected peer's ask for a block the node hasn't is answered
		// NO_BLOCK, by the network thread, through its own copy of the
		// socket; a stranger's isn't answered. So is an ask for the state at
		// a point it doesn't serve (NO_STATE).
		let dir = temp_dir("chain-thread");
		let server = spawn(bind(&dir, false));
		let (peer, stranger) = (client(), client());
		let server_id = connect(&peer, &server);
		let mut ask = packet::GetBlock {
			asked: packet::Asked::Block,
			challenge: server_id,
			block: [5; 32],
			height: 1,
			rate: 1_000_000,
			burst: 4,
			runs: [packet::Run::default(); packet::MAX_RUNS],
			len: 1,
		};
		ask.runs[0] = packet::Run { first: 0, count: 1 };
		let mut out = [0; MAX_PACKET_SIZE];
		let len = packet::get_block([3; 16], &ask, &mut out);
		stranger.send_to(&out[..len], server.addr).unwrap();
		peer.send_to(&out[..len], server.addr).unwrap();
		let (answer, from) = next_of(&peer, Type::NoBlock);
		assert_eq!(from, SocketAddr::V4(server.addr));
		assert_eq!(answer, packet::no_block([3; 16]));
		let state = packet::GetBlock {
			asked: packet::Asked::State(crate::state_unit::Unit::TOP),
			height: 0,
			..ask
		};
		let len = packet::get_block([4; 16], &state, &mut out);
		peer.send_to(&out[..len], server.addr).unwrap();
		let (answer, _) = next_of(&peer, Type::NoBlock);
		assert_eq!(answer, packet::no_block([4; 16]));
		stranger.set_nonblocking(true).unwrap();
		let mut buf = [0; MAX_PACKET_SIZE];
		let unanswered = stranger.recv_from(&mut buf).unwrap_err();
		assert_eq!(unanswered.kind(), io::ErrorKind::WouldBlock);
		server.stop();
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn binds_to_an_ipv4_port() {
		let dir = temp_dir("binds");
		let server = bind(&dir, false);
		assert_eq!(*server.local_addr().ip(), Ipv4Addr::LOCALHOST);
		assert_ne!(server.local_addr().port(), 0);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn receives_and_counts_packets() {
		let dir = temp_dir("receives");
		let server = spawn(bind(&dir, false));
		let client = client();
		for packet in [&b"hello"[..], &[7u8; MAX_PACKET_SIZE][..], b"x"] {
			client.send_to(packet, server.addr).unwrap();
		}
		let counters = Arc::clone(&server.counters);
		wait_until("3 packets", || counters.packets() == 3);
		assert_eq!(counters.bytes(), 5 + MAX_PACKET_SIZE as u64 + 1);
		assert_eq!(counters.oversized(), 0);
		server.stop();
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn drops_packets_over_the_max_size() {
		let dir = temp_dir("oversized");
		let server = spawn(bind(&dir, false));
		let client = client();
		client
			.send_to(&[0u8; MAX_PACKET_SIZE + 1], server.addr)
			.unwrap();
		client.send_to(&[0u8; 9000], server.addr).unwrap();
		client.send_to(b"ok", server.addr).unwrap();
		let counters = Arc::clone(&server.counters);
		wait_until("2 oversized drops", || counters.oversized() == 2);
		wait_until("1 packet", || counters.packets() == 1);
		assert_eq!(counters.bytes(), 2);
		server.stop();
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn test_stop_ends_the_reader_at_once() {
		let dir = temp_dir("stops");
		// Its reads have no timeout to wait out: a packet ends the wait, or
		// nothing does.
		let server = bind(&dir, false);
		assert_eq!(server.socket.read_timeout().unwrap(), None);
		spawn(server).stop();
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn only_a_valid_test_stop_ends_the_reader() {
		let dir = temp_dir("not_stop");
		let server = spawn(bind(&dir, false));
		let ping = Header {
			kind: Type::Ping,
			id: [0; 16],
			seq: 0,
			count: 1,
		}
		.to_bytes();
		let mut wrong_version = stop_packet();
		wrong_version[0] = 2;
		let mut zero_count = stop_packet();
		zero_count[21] = 0;
		let too_short = &stop_packet()[..21];
		let client = client();
		for packet in [&ping[..], &wrong_version, &zero_count, too_short] {
			client.send_to(packet, server.addr).unwrap();
		}
		let counters = Arc::clone(&server.counters);
		wait_until("4 packets", || counters.packets() == 4);
		assert!(!server.thread.is_finished());
		server.stop();
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn logs_start_stop_and_packets_in_debug_mode() {
		let dir = temp_dir("debug_log");
		let server = spawn(bind(&dir, true));
		let addr = server.addr;
		let client = client();
		let from = address_of(&client);
		client.send_to(b"hello", addr).unwrap();
		client.send_to(&ping([1; 16]), addr).unwrap();
		client.send_to(&packet(Type::Hello, [2; 16]), addr).unwrap();
		assert_eq!(next_reply(&client).0.kind, Type::Reset);
		let server_id = connect(&client, &server);
		client.send_to(&ping(server_id), addr).unwrap();
		next_answer(&client);
		// Just over the limit, and far over it (9,000 bytes still fits macOS's
		// default maximum UDP send size of 9,216).
		client.send_to(&[0u8; MAX_PACKET_SIZE + 1], addr).unwrap();
		client.send_to(&[0u8; 9000], addr).unwrap();
		let counters = Arc::clone(&server.counters);
		wait_until("8 packets", || {
			counters.packets() + counters.oversized() == 8
		});
		server.stop();
		assert_eq!(
			logged(&dir),
			[
				format!("dropped invalid packet from {from}: too short for a header"),
				format!("received PING (30 bytes) from {from}"),
				format!("sent RESET to {from}"),
				format!("received HELLO (22 bytes) from {from}"),
				format!("dropped HELLO from {from}: wrong size"),
				format!("received HELLO (38 bytes) from {from}"),
				format!("sent HELLO to {from}"),
				format!("received HELLO (38 bytes) from {from}"),
				format!("connected to {from}"),
				format!("received PING (30 bytes) from {from}"),
				format!("sent PONG to {from}"),
				format!("dropped oversized packet from {from}"),
				format!("dropped oversized packet from {from}"),
				"stopped".to_string(),
			]
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn request_log_has_a_line_for_each_packet_acted_on() {
		let dir = temp_dir("request_log");
		let server = spawn(bind(&dir, false));
		let addr = server.addr;
		let client = client();
		let from = address_of(&client);
		// Not in the request log: a bad header, a PING from a stranger
		// (answered with a RESET, but anyone can forge one), a HELLO of the
		// wrong size, and an oversized packet.
		client.send_to(b"hello", addr).unwrap();
		client.send_to(&ping([1; 16]), addr).unwrap();
		client.send_to(&packet(Type::Hello, [2; 16]), addr).unwrap();
		client.send_to(&[0u8; MAX_PACKET_SIZE + 1], addr).unwrap();
		assert_eq!(next_reply(&client).0.kind, Type::Reset);
		// The introduction is answered, but not logged: anyone can forge one.
		// Logged: the final HELLO and a PING, which prove their sender.
		let server_id = connect(&client, &server);
		// Not logged: a HELLO echoing the wrong ID (dropped), and a PING with
		// the wrong ID (answered with a RESET, but anyone could forge it).
		client
			.send_to(&packet::hello([5; 16], [6; 16]), addr)
			.unwrap();
		client.send_to(&ping([7; 16]), addr).unwrap();
		client.send_to(&ping(server_id), addr).unwrap();
		for kind in [Type::Reset, Type::Pong] {
			let (answer, _) = next_answer(&client);
			assert_eq!(Header::parse(&answer).unwrap().kind, kind);
		}
		let path = dir.join("request.log");
		let lines = || {
			let log = fs::read_to_string(&path).unwrap_or_default();
			log.lines().map(str::to_string).collect::<Vec<_>>()
		};
		wait_until("2 request log lines", || lines().len() == 2);
		server.stop();
		// Each line: timestamp, the request, then its latency.
		let requests: Vec<String> = lines()
			.iter()
			.map(|line| {
				let (request, latency) = line[26..].rsplit_once(' ').unwrap();
				let micros = latency.strip_suffix("us").unwrap();
				assert!(micros.parse::<u64>().is_ok(), "{line}");
				request.to_string()
			})
			.collect();
		assert_eq!(
			requests,
			[
				format!("{from} HELLO 3 -> none"),
				format!("{from} PING 1 -> PONG"),
			]
		);
		assert_eq!(lines().len(), 2);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn quiet_without_debug() {
		let dir = temp_dir("quiet_log");
		let server = spawn(bind(&dir, false));
		let addr = server.addr;
		client().send_to(b"hello", addr).unwrap();
		let counters = Arc::clone(&server.counters);
		wait_until("1 packet", || counters.packets() == 1);
		server.stop();
		assert_eq!(logged(&dir), ["stopped"]);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn bind_errors_are_specific() {
		let dir = temp_dir("bind_errors");
		// Taken by another socket.
		let taken = client();
		let taken_addr = match taken.local_addr().unwrap() {
			SocketAddr::V4(a) => a,
			SocketAddr::V6(_) => unreachable!(),
		};
		assert_eq!(
			bind_err(&listening_on(&dir, taken_addr)),
			Code::ListenerAddressInUse
		);
		// 192.0.2.1 is reserved for documentation, so no machine has it.
		assert_eq!(
			bind_err(&listening_on(
				&dir,
				SocketAddrV4::new(Ipv4Addr::new(192, 0, 2, 1), 0)
			)),
			Code::ListenerAddressNotAvailable
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn directory_errors_come_from_bind() {
		let dir = temp_dir("dir_errors");
		let mut config = test_config(&dir, false);
		config.main_log.path = Some(dir.join("no-such-dir").join("main.log"));
		assert_eq!(bind_err(&config), Code::LogDirNotFound(LogName::Main));
		let mut config = test_config(&dir, false);
		config.logs_dir = Some(dir.join("no-such-dir"));
		assert_eq!(bind_err(&config), Code::LogsDirNotFound);
		// Unit tests never fall back to the real home directory.
		let mut config = test_config(&dir, false);
		config.data_dir = None;
		assert_eq!(bind_err(&config), Code::DataDirUnknown);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_dev_network_begins_with_its_first_outputs_written_once() {
		let dir = temp_dir("startup_dev");
		let mut config = test_config(&dir, false);
		config.dev = crate::dev::Dev {
			network: true,
			fill: Some(300),
			sync_every: Some(2),
			..crate::dev::Dev::default()
		};
		for _ in 0..2 {
			spawn(Server::bind(&config).unwrap()).stop();
		}
		let log = fs::read_to_string(dir.join("main.log")).unwrap();
		let count = |line: &str| log.lines().filter(|l| l.contains(line)).count();
		let state_hash = crate::state::of_outputs(&crate::dev::root(300));
		let said = format!(
			"Dev network: 300 first outputs, the next position 1496, the state {}",
			crate::mining::Hex(&state_hash)
		);
		assert_eq!(count(&said), 2, "{log}");
		assert_eq!(
			count("Dev network: wrote its 300 first outputs"),
			1,
			"{log}"
		);
		let opened = crate::state::open(&dir.join("state").join("state.dat")).unwrap();
		assert_eq!((opened.hash(), opened.next_position()), (state_hash, 1496));
		drop(opened);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_loopback_listener_reaches_only_this_machine() {
		let at = |ip: [u8; 4], port| SocketAddrV4::new(ip.into(), port);
		let (local, any) = (at([127, 0, 0, 1], 62001), at([0, 0, 0, 0], 62001));
		let seeds = [at([203, 0, 113, 9], 3737), at([127, 0, 0, 2], 3737)];
		let peers = [at([10, 0, 0, 1], 3737), at([127, 0, 0, 1], 62002)];
		assert_eq!(beyond_loopback(local, &peers, &seeds), 2);
		assert_eq!(beyond_loopback(local, &peers[1..], &seeds[1..]), 0);
		assert_eq!(beyond_loopback(any, &peers, &seeds), 0);
		assert_eq!(beyond_loopback(at([10, 0, 0, 5], 1), &peers, &seeds), 0);
	}

	#[test]
	fn startup_logs_the_configuration() {
		let dir = temp_dir("startup_log");
		let mut config = test_config(&dir, true);
		// Addresses, and a name (which unit tests don't look up).
		config.peers = vec![
			"203.0.113.5:3737".into(),
			"node.example:3737".into(),
			"198.51.100.7:4000".into(),
		];
		config.main_log.max_size = 10 << 20;
		config.stat_log.max_age = Duration::from_secs(30 * 60);
		config.stat_log_interval = Duration::from_secs(30);
		config.config_files = vec!["node.conf".into(), "more peers.conf".into()];
		// An address, and a name (which unit tests don't look up).
		config.seeds = Some(vec!["203.0.113.9:3737".into(), "seed.example:3737".into()]);
		config.external = Some("203.0.113.77:3737".parse().unwrap());
		let server = Server::bind(&config).unwrap();
		// --external is our address from the start.
		let ours = server.peers.lock().unwrap().our_address().unwrap();
		assert_eq!((Some(ours.addr), ours.advertised), (config.external, true));
		let server = spawn(server);
		let addr = server.addr;
		server.stop();
		let log = fs::read_to_string(dir.join("main.log")).unwrap();
		// Lines with a header lose it; the separators and warning have none.
		let lines: Vec<&str> = log
			.lines()
			.map(|l| if l.starts_with('[') { &l[26..] } else { l })
			.collect();
		let path = |name: &str| format!("'{}'", dir.join(name).display());
		let setting = |name: &str, value: String| format!("{:<25}{value}", format!("{name}:"));
		let started = lines[0];
		assert!(started.starts_with("Server starting up at "), "{started}");
		assert!(started.ends_with(" UTC."), "{started}");
		// The banner ends at the second separator. Everything up to there
		// is written by `bind`, before any other thread starts.
		let end = lines.iter().rposition(|l| *l == SEPARATOR).unwrap();
		let middle: Vec<String> = lines[1..=end].iter().map(|l| l.to_string()).collect();
		assert_eq!(
			middle,
			[
				SEPARATOR.to_string(),
				setting("config_files", "'node.conf', 'more peers.conf'".into()),
				setting("data_dir", format!("'{}'", dir.display())),
				setting("logs_dir", format!("'{}'", dir.display())),
				setting("main_log", path("main.log")),
				setting("main_log_max_age", "1 hr".into()),
				setting("main_log_max_size", "10 MiB".into()),
				setting("stat_log", path("stat.log")),
				setting("stat_log_max_age", "30 min".into()),
				setting("stat_log_max_size", "1 MiB".into()),
				setting("stat_log_interval", "30 sec".into()),
				setting("request_log", path("request.log")),
				setting("request_log_max_age", "1 hr".into()),
				setting("request_log_max_size", "1 MiB".into()),
				setting("request_log_queue", "8,192".into()),
				setting("verbose_request_log", "false".into()),
				setting(
					"peers_file",
					format!("'{}'", dir.join("state").join("peers.dat").display()),
				),
				setting("peers_write_interval", "1 min".into()),
				setting("addresses_loaded", "0".into()),
				setting("listener", addr.to_string()),
				setting("external", "203.0.113.77:3737".into()),
				setting(
					"peers",
					"203.0.113.5:3737, node.example:3737, 198.51.100.7:4000".into(),
				),
				setting(
					"peer_addresses",
					"203.0.113.5:3737, 198.51.100.7:4000".into(),
				),
				setting("seeds", "203.0.113.9:3737, seed.example:3737".into()),
				setting("seed_addresses", "203.0.113.9:3737".into()),
				setting("enough_peers", "8".into()),
				setting("max_peers", "256".into()),
				setting("max_outbound_peers", "16".into()),
				setting("max_inbound_per_ip", "2".into()),
				setting("max_inbound_per_16", "8".into()),
				setting("mine", "no".into()),
				setting("wallet", "no".into()),
				setting("max_addresses", "20".into()),
				setting("default_follow", "true".into()),
				setting("debug", "true".into()),
				"WARNING: --debug set. Must not be set in prod environment.".into(),
				"WARNING: peer node.example:3737 not used: lookup failed: unit tests don't look names up".into(),
				"WARNING: seed seed.example:3737 not used: lookup failed: unit tests don't look names up".into(),
				format!(
					"WARNING: the listener is on 127.0.0.1, from which only this machine can be \
					 reached: 3 peer or seed addresses beyond it can't be. Give --listener \
					 0.0.0.0:{}, or --seed none for a network on this machine only.",
					addr.port()
				),
				SEPARATOR.to_string(),
			]
		);
		// After it come the ready line and, at the end, "stopped". The timer
		// thread logs too (here, failed sends to the made-up peers), so
		// other lines may come in between.
		let after = &lines[end + 1..];
		let ready = after[0];
		assert!(
			ready.starts_with("Server is ready! [Started in "),
			"{ready}"
		);
		assert!(ready.ends_with("ms]"), "{ready}");
		assert_eq!(after.iter().filter(|l| **l == "stopped").count(), 1);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn the_address_book_is_loaded_at_startup() {
		let dir = temp_dir("server_book");
		let now = Instant::now();
		// A peers file from an earlier run, with two addresses.
		let mut book = AddressBook::new(MAX_ADDRESSES, now);
		book.connected("203.0.113.5:3737".parse().unwrap(), now);
		book.connected("198.51.100.7:4000".parse().unwrap(), now);
		let mut file = Vec::new();
		book.encode(&mut file);
		address_book::seal(&mut file);
		let path = dir.join("state").join("peers.dat");
		fs::create_dir_all(dir.join("state")).unwrap();
		fs::write(&path, &file).unwrap();
		let server = bind(&dir, false);
		assert_eq!(server.peers.lock().unwrap().address_book().len(), 2);
		let log = fs::read_to_string(dir.join("main.log")).unwrap();
		assert!(log.contains("] addresses_loaded:        2\n"), "{log}");
		// No --external: our address is whatever peers report, later.
		assert!(log.contains("] external:                none\n"), "{log}");
		assert_eq!(server.peers.lock().unwrap().our_address(), None);
		drop(server);
		// Damaged: the node doesn't start, and says why.
		file[50] ^= 1;
		fs::write(&path, &file).unwrap();
		assert_eq!(
			bind_err(&test_config(&dir, false)),
			Code::PeersFile {
				path: path.into(),
				problem: PeersFileProblem::BadChecksum,
			}
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn the_log_says_what_our_address_is_and_whether_its_advertised() {
		let line = |addr: &str, advertised| {
			let ours = OurAddress {
				addr: addr.parse().unwrap(),
				advertised,
			};
			OurAddressLine {
				ours,
				listen_port: 3738,
			}
			.to_string()
		};
		assert_eq!(
			line("203.0.113.5:3738", true),
			"our address: 203.0.113.5:3738, advertised"
		);
		assert_eq!(
			line("203.0.113.5:9181", false),
			"port mismatch: [203.0.113.5:9181, 3738]. Not Advertising."
		);
	}

	#[test]
	fn get_peers_gets_up_to_3_peers_answers_per_connection() {
		let dir = temp_dir("server_get_peers");
		let peer = client();
		let peer_addr = address_of(&peer);
		let now = Instant::now();
		let mut server = server_with_fixed_peer(&dir, &peer, now);
		// The server's final HELLO, completing the handshake.
		assert_eq!(next_reply(&peer).0.kind, Type::Hello);
		let server_id = server.peers.lock().unwrap().our_id(&peer_addr).unwrap();
		// The addresses it shares: the peer's, so far.
		server.peers.lock().unwrap().refresh_shared(&[], now);
		// Not padded to full size: dropped.
		server.on_packet(&packet::get_peers(server_id)[..100], peer_addr, now);
		server.on_packet(&packet::get_peers(server_id), peer_addr, now);
		let (answer, _) = next_packet(&peer);
		let header = Header::parse(&answer).unwrap();
		assert_eq!((header.kind, header.id), (Type::Peers, server_id));
		// It says where it sees the asker, and lists what it shares.
		let (seen, addrs) = packet::peers_payload(&answer).unwrap();
		assert_eq!(seen, peer_addr);
		assert_eq!(addrs.collect::<Vec<_>>(), [peer_addr]);
		// Up to 3 times per connection (asked again if an answer is lost).
		for _ in 0..3 {
			server.on_packet(&packet::get_peers(server_id), peer_addr, now);
		}
		let log = logged(&dir);
		let sent = format!("sent 1 address to {peer_addr}");
		assert_eq!(log.iter().filter(|l| **l == sent).count(), 3, "{log:?}");
		for line in [
			format!("dropped GET_PEERS from {peer_addr}: wrong size"),
			format!("dropped GET_PEERS from {peer_addr}: already answered 3 times"),
		] {
			assert!(log.contains(&line), "{line}: {log:?}");
		}
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_peers_answer_fills_the_address_book() {
		let dir = temp_dir("server_peers");
		let peer = client();
		let peer_addr = address_of(&peer);
		let now = Instant::now();
		let mut server = server_with_fixed_peer(&dir, &peer, now);
		// The timer's next pass asks the fixed peer for addresses.
		let mut due = Vec::new();
		server
			.peers
			.lock()
			.unwrap()
			.due(now, &mut due, &mut vec![NONCE]);
		assert!(due.contains(&Due::GetPeers {
			to: peer_addr,
			id: HIGH_ID
		}));
		let local = |port| SocketAddrV4::new(Ipv4Addr::LOCALHOST, port);
		let mut answer = [0u8; MAX_PACKET_SIZE];
		let len = packet::peers(HIGH_ID, ELSEWHERE, &[local(5000), local(5001)], &mut answer);
		// Cut short: dropped.
		server.on_packet(&answer[..len - 1], peer_addr, now);
		server.on_packet(&answer[..len], peer_addr, now);
		let peers = server.peers.lock().unwrap();
		assert_eq!(peers.address_book().len(), 3);
		assert!(!peers.address_book().get(&local(5000)).unwrap().tried);
		drop(peers);
		let log = logged(&dir);
		for line in [
			format!("dropped PEERS from {peer_addr}: wrong size"),
			format!("learned 2 addresses from {peer_addr}"),
		] {
			assert!(log.contains(&line), "{line}: {log:?}");
		}
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn our_address_is_logged_once_two_peers_agree_on_it() {
		// As advertised, always. As one that a NAT gave another port, if asked for.
		for (off, debug, told) in [
			(0, false, true),
			(0, true, true),
			(1, false, false),
			(1, true, true),
		] {
			our_address_is_logged(off, debug, told);
		}
	}

	/// Two peers see a server's packets come from its own port, or another if `off`
	/// isn't 0: whether it says so in its log is to be as `told`.
	fn our_address_is_logged(off: u16, debug: bool, told: bool) {
		let dir = temp_dir("server_our_address");
		let (p1, p2) = (client(), client());
		let fixed = [address_of(&p1), address_of(&p2)];
		let now = Instant::now();
		let config = NodeConfig {
			peers: fixed.iter().map(ToString::to_string).collect(),
			..test_config(&dir, debug)
		};
		let mut server = Server::bind(&config).unwrap();
		// Both answer the server's introductions, and are asked for addresses.
		let mut due = Vec::new();
		server
			.peers
			.lock()
			.unwrap()
			.due(now, &mut due, &mut Vec::new());
		for d in &due {
			let Due::Hello { to, id } = *d else {
				panic!("expected introductions: {due:?}");
			};
			server.on_packet(&packet::hello(HIGH_ID, id), to, now);
		}
		due.clear();
		server
			.peers
			.lock()
			.unwrap()
			.due(now, &mut due, &mut Vec::new());
		assert_eq!(due.len(), 2, "{due:?}");
		// Both see the server at the same address.
		let port = server.local_addr.port();
		let ours = SocketAddrV4::new(Ipv4Addr::new(203, 0, 113, 5), port ^ off);
		let mut answer = [0u8; MAX_PACKET_SIZE];
		let len = packet::peers(HIGH_ID, ours, &[], &mut answer);
		server.on_packet(&answer[..len], fixed[0], now);
		let line = match off {
			0 => format!("our address: {ours}, advertised"),
			_ => format!("port mismatch: [{ours}, {port}]. Not Advertising."),
		};
		assert!(!logged(&dir).contains(&line));
		server.on_packet(&answer[..len], fixed[1], now);
		let log = logged(&dir);
		assert_eq!(log.contains(&line), told, "{off} {debug}: {log:?}");
		let of_it = |line: &String| line.contains("our address: ") || line.contains("mismatch");
		let said = log.iter().any(of_it);
		assert_eq!(said, told, "{off} {debug}: {log:?}");
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn taking_in_a_peers_answer_does_not_allocate() {
		let dir = temp_dir("peers_no_alloc");
		let peer = client();
		let peer_addr = address_of(&peer);
		let now = Instant::now();
		let mut server = server_with_fixed_peer(&dir, &peer, now);
		server.debug = false;
		let mut due = Vec::new();
		server
			.peers
			.lock()
			.unwrap()
			.due(now, &mut due, &mut vec![NONCE]);
		// A full PEERS, of new addresses.
		let addrs: Vec<_> = (0..MAX_PEERS as u16)
			.map(|n| SocketAddrV4::new(Ipv4Addr::LOCALHOST, 10_000 + n))
			.collect();
		let mut answer = [0u8; MAX_PACKET_SIZE];
		let len = packet::peers(HIGH_ID, ELSEWHERE, &addrs, &mut answer);
		let n = allocations_during(|| server.on_packet(&answer[..len], peer_addr, now));
		assert_eq!(n, 0);
		assert_eq!(
			server.peers.lock().unwrap().address_book().len(),
			1 + MAX_PEERS
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn the_seeds_looked_up_at_startup_go_to_the_peer_table() {
		let dir = temp_dir("server_seeds");
		let config = NodeConfig {
			seeds: Some(vec![
				"203.0.113.9:3737".into(),
				"198.51.100.4:3737".into(),
				"seed.example:3737".into(),
			]),
			..test_config(&dir, false)
		};
		let server = Server::bind(&config).unwrap();
		assert_eq!(server.peers.lock().unwrap().seed_count(), 2);
		drop(server);
		// None: no seeds.
		let server = bind(&dir, false);
		assert_eq!(server.peers.lock().unwrap().seed_count(), 0);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_server_never_dials_its_own_address() {
		let dir = temp_dir("server_own_address");
		let server = bind(&dir, false);
		let own = server.local_addr;
		let mut peers = server.peers.lock().unwrap();
		// Back in the book, as a peer might send it.
		peers.address_book_mut().learned(own, Instant::now());
		assert_eq!(peers.dial(&[0], [9; 16], Instant::now()), None);
		drop(peers);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn an_announce_adds_new_addresses_within_the_allowance() {
		let dir = temp_dir("server_announce");
		let peer = client();
		let peer_addr = address_of(&peer);
		let now = Instant::now();
		let mut server = server_with_fixed_peer(&dir, &peer, now);
		let server_id = server.peers.lock().unwrap().our_id(&peer_addr).unwrap();
		let local = |port| SocketAddrV4::new(Ipv4Addr::LOCALHOST, port);
		let mut packet = [0u8; MAX_PACKET_SIZE];
		let len = packet::announce(server_id, &[local(5001), local(5002)], &mut packet);
		server.on_packet(&packet[..len], peer_addr, now);
		// Ten more: eight fit the allowance, one of which it already knows.
		let ten: Vec<_> = (5002..5012).map(local).collect();
		let len = packet::announce(server_id, &ten, &mut packet);
		server.on_packet(&packet[..len], peer_addr, now);
		let totals = server.stats.totals();
		assert_eq!((totals.addr_in, totals.addr_new), (10, 9));
		assert_eq!(server.peers.lock().unwrap().address_book().len(), 10);
		// More than an ANNOUNCE holds: dropped.
		let len = packet::peers(
			server_id,
			ELSEWHERE,
			&(5020..5031).map(local).collect::<Vec<_>>(),
			&mut packet,
		);
		packet[1] = Type::Announce as u8;
		server.on_packet(&packet[..len], peer_addr, now);
		let log = logged(&dir);
		for line in [
			format!("{peer_addr} announced 2 addresses: 2 new, 0 over its allowance"),
			format!("{peer_addr} announced 10 addresses: 7 new, 2 over its allowance"),
			format!("dropped ANNOUNCE from {peer_addr}: wrong size"),
		] {
			assert!(log.contains(&line), "{line}: {log:?}");
		}
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn startup_queues_the_anchors_to_dial_first() {
		let dir = temp_dir("server_anchors");
		let now = Instant::now();
		let anchor: SocketAddrV4 = "203.0.113.5:3737".parse().unwrap();
		let other: SocketAddrV4 = "198.51.100.7:4000".parse().unwrap();
		let mut book = AddressBook::new(MAX_ADDRESSES, now);
		// Both connected to; only the anchor still connected when the file
		// was written.
		book.connected(other, now);
		book.disconnected(&other);
		book.connected(anchor, now);
		let mut file = Vec::new();
		book.encode(&mut file);
		address_book::seal(&mut file);
		fs::create_dir_all(dir.join("state")).unwrap();
		fs::write(dir.join("state").join("peers.dat"), &file).unwrap();
		let server = bind(&dir, false);
		let mut peers = server.peers.lock().unwrap();
		// The anchor first, though the other is first in the book.
		assert_eq!(peers.dial(&[0, 1], [9; 16], now), Some(anchor));
		assert_eq!(peers.dial(&[0, 1], [9; 16], now), Some(other));
		drop(peers);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_second_server_on_the_same_data_directory_does_not_start() {
		let dir = temp_dir("server_lock");
		let first = bind(&dir, false);
		assert_eq!(bind_err(&test_config(&dir, false)), Code::DataDirInUse);
		drop(first);
		bind(&dir, false);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn no_peers_and_no_warning_without_debug() {
		let dir = temp_dir("startup_quiet");
		Server::bind(&test_config(&dir, false)).unwrap();
		let log = fs::read_to_string(dir.join("main.log")).unwrap();
		assert!(log.contains("] config_files:            none\n"), "{log}");
		assert!(log.contains("] peers:                   none\n"), "{log}");
		assert!(log.contains("] debug:                   false\n"), "{log}");
		assert!(!log.contains("WARNING"), "{log}");
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn packet_handling_does_not_allocate_without_debug() {
		let dir = temp_dir("no_alloc");
		let mut server = bind(&dir, false);
		// Real sockets, so the replies have somewhere to go.
		let (peer, stranger) = (client(), client());
		let (peer_addr, stranger_addr) = (address_of(&peer), address_of(&stranger));
		// Connect `peer` by hand. This also warms up anything set up lazily,
		// like the platform's mutex.
		server.on_packet(&packet::hello(LOW_ID, NO_ECHO), peer_addr, Instant::now());
		let server_id = next_reply(&peer).0.id;
		let final_hello = packet::hello(LOW_ID, server_id);
		server.on_packet(&final_hello, peer_addr, Instant::now());
		assert!(server.peers.lock().unwrap().is_connected(&peer_addr));
		let good_ping = ping(server_id);
		let intro = packet::hello([3; 16], NO_ECHO);
		// Something to share: the peer's address.
		server
			.peers
			.lock()
			.unwrap()
			.refresh_shared(&[], Instant::now());
		let get_peers = packet::get_peers(server_id);
		let mut unasked = [0u8; MAX_PACKET_SIZE];
		let len = packet::peers(LOW_ID, ELSEWHERE, &[peer_addr; MAX_PEERS], &mut unasked);
		let unasked = &unasked[..len];
		let mut announce = [0u8; MAX_PACKET_SIZE];
		let new: Vec<_> = (0..10)
			.map(|n| SocketAddrV4::new(Ipv4Addr::LOCALHOST, 9000 + n))
			.collect();
		let len = packet::announce(server_id, &new, &mut announce);
		let announce = &announce[..len];
		let n = allocations_during(|| {
			for _ in 0..100 {
				server.on_packet(&good_ping, peer_addr, Instant::now()); // answered with a PONG
				server.on_packet(&ping([8; 16]), peer_addr, Instant::now()); // wrong ID: a RESET
				server.on_packet(&final_hello, peer_addr, Instant::now()); // already connected
				server.on_packet(&intro, peer_addr, Instant::now()); // answered
				server.on_packet(&packet::pong([9; 16], NONCE), peer_addr, Instant::now()); // unexpected
				server.on_packet(&get_peers, peer_addr, Instant::now()); // a PEERS, then once answered
				server.on_packet(unasked, peer_addr, Instant::now()); // we never asked
				server.on_packet(announce, peer_addr, Instant::now()); // new, then known or over the allowance
				server.on_packet(
					&packet(Type::BlockFragment, [4; 16]),
					peer_addr,
					Instant::now(),
				); // to the network thread, which there isn't
				server.on_packet(&packet(Type::Reset, [7; 16]), peer_addr, Instant::now()); // not its challenge
				server.on_packet(&packet(Type::Goodbye, [7; 16]), peer_addr, Instant::now()); // not our challenge
				server.on_packet(
					&packet(Type::Goodbye, [7; 16]),
					stranger_addr,
					Instant::now(),
				); // not connected
				server.on_packet(&packet(Type::Tip, [7; 16]), stranger_addr, Instant::now()); // a RESET
				server.on_packet(&intro, stranger_addr, Instant::now()); // a new handshake, then answered
				server.on_packet(&good_ping, stranger_addr, Instant::now()); // a stranger: answered with a RESET
				server.on_packet(b"hello", peer_addr, Instant::now()); // invalid header
				server.on_packet(&[0u8; MAX_PACKET_SIZE + 1], peer_addr, Instant::now()); // oversized
				server.on_recv_error(&io::Error::from(io::ErrorKind::Interrupted));
			}
		});
		assert_eq!(n, 0);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn answers_ping_with_a_pong_carrying_the_same_id() {
		let dir = temp_dir("ping");
		let server = spawn(bind(&dir, false));
		let client = client();
		let id = connect(&client, &server);
		// A PING of any other size than 30 bytes is dropped, so a PONG is
		// never bigger than its PING.
		let mut longer = ping(id).to_vec();
		longer.extend_from_slice(&[0xAB; 100]);
		client.send_to(&longer, server.addr).unwrap();
		client
			.send_to(&packet(Type::Ping, id), server.addr)
			.unwrap();
		// The PONG repeats the PING's ID and nonce. The reader handles packets
		// in order, so had either of those been answered, that would come
		// first.
		client.send_to(&ping(id), server.addr).unwrap();
		let (pong, from) = next_answer(&client);
		assert_eq!(pong, packet::pong(id, NONCE));
		assert_eq!(from, SocketAddr::V4(server.addr));
		server.stop();
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn only_pings_get_a_reply() {
		let dir = temp_dir("no_reply");
		let server = spawn(bind(&dir, false));
		let client = client();
		let server_id = connect(&client, &server);
		let mut bad_count = ping(server_id);
		bad_count[21] = 2; // a PING must have count 1
		for packet in [
			&b"hello"[..],
			&bad_count,
			&packet(Type::Ping, server_id), // no nonce
			&packet::pong([4; 16], NONCE),
			&packet(Type::Reset, [7; 16]), // not repeating the client's challenge
			&packet(Type::Hello, [5; 16]),
			&packet(Type::GetPeers, [6; 16]),
		] {
			client.send_to(packet, server.addr).unwrap();
		}
		// The reader handles packets in order, so if any of the above had been
		// answered, that reply would arrive before this PING's PONG.
		client.send_to(&ping(server_id), server.addr).unwrap();
		let reply = Header::parse(&next_answer(&client).0).unwrap();
		assert_eq!((reply.kind, reply.id), (Type::Pong, server_id));
		// A PING without the server's challenge means our view of the
		// connection is out of date: a RESET, repeating the PING's ID.
		client.send_to(&ping([3; 16]), server.addr).unwrap();
		let (answer, _) = next_answer(&client);
		let reply = Header::parse(&answer).unwrap();
		assert_eq!(
			(reply.kind, reply.id, answer.len()),
			(Type::Reset, [3; 16], 22)
		);
		let counters = Arc::clone(&server.counters);
		assert_eq!(counters.invalid(), 2);
		server.stop();
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn strangers_may_only_say_hello_and_their_pings_and_tips_get_a_reset() {
		let dir = temp_dir("strangers");
		let server = spawn(bind(&dir, false));
		let stranger = client();
		for kind in [
			Type::Pong,
			Type::GetPeers,
			Type::Peers,
			Type::Reset,
			Type::Announce,
			Type::GetBlock,
			Type::GetHeaders,
			Type::GetState,
			Type::BlockFragment,
			Type::Headers,
			Type::State,
			Type::NoBlock,
			Type::Goodbye,
		] {
			stranger
				.send_to(&packet(kind, [1; 16]), server.addr)
				.unwrap();
		}
		stranger
			.send_to(&packet(Type::Tip, [3; 16]), server.addr)
			.unwrap();
		stranger.send_to(&ping([1; 16]), server.addr).unwrap();
		// Only the TIP and the PING are answered: each with a header-only
		// RESET repeating its ID. The reader handles packets in order, so a
		// reply to any of the others would have come first.
		let (reset, len, _) = next_reply(&stranger);
		assert_eq!((reset.kind, reset.id, len), (Type::Reset, [3; 16], 22));
		let (reset, len, _) = next_reply(&stranger);
		assert_eq!((reset.kind, reset.id, len), (Type::Reset, [1; 16], 22));
		// Neither the RESET nor the answer to an introduction leaves a trace:
		// the server stores nothing for a stranger until it completes the
		// handshake.
		introduce(&stranger, server.addr, [2; 16]);
		assert_eq!(
			server.peers.lock().unwrap().state(&address_of(&stranger)),
			None
		);
		server.stop();
		let _ = fs::remove_dir_all(dir);
	}

	/// Where a `PEERS` says it sees us, in tests not about that.
	const ELSEWHERE: SocketAddrV4 = SocketAddrV4::new(Ipv4Addr::new(192, 0, 2, 99), 9);

	/// The biggest challenge there is. A test peer using it is never the
	/// pinger: the server's random challenge is smaller, except with
	/// probability 2^-128.
	const HIGH_ID: [u8; 16] = [0xFF; 16];

	/// A server with `peer` as its fixed peer, connected at `now` by the server's
	/// own introduction, so the server is the pinger (see `HIGH_ID`). It isn't
	/// running: tests call `on_packet` with times of their choosing. Debug
	/// mode, so drops are logged.
	fn server_with_fixed_peer(dir: &Path, peer: &UdpSocket, now: Instant) -> Server {
		let peer_addr = address_of(peer);
		let config = NodeConfig {
			peers: vec![peer_addr.to_string()],
			..test_config(dir, true)
		};
		let mut server = Server::bind(&config).unwrap();
		let mut due = Vec::new();
		server
			.peers
			.lock()
			.unwrap()
			.due(now, &mut due, &mut Vec::new());
		let [Due::Hello { id: server_id, .. }] = due[..] else {
			panic!("expected an introduction: {due:?}");
		};
		server.on_packet(&packet::hello(HIGH_ID, server_id), peer_addr, now);
		let mut peers = server.peers.lock().unwrap();
		assert!(peers.is_connected(&peer_addr));
		peers.settle(&peer_addr, now);
		drop(peers);
		server
	}

	/// A GOODBYE carrying our challenge drops the connection, unanswered; a
	/// fixed peer is introduced to again. One without it changes nothing.
	#[test]
	fn a_goodbye_drops_the_connection() {
		let dir = temp_dir("goodbye");
		let peer = client();
		let peer_addr = address_of(&peer);
		let now = Instant::now();
		let mut server = server_with_fixed_peer(&dir, &peer, now);
		assert_eq!(next_reply(&peer).0.kind, Type::Hello);
		let server_id = server.peers.lock().unwrap().our_id(&peer_addr).unwrap();
		server.on_packet(&packet(Type::Goodbye, HIGH_ID), peer_addr, now);
		assert!(server.peers.lock().unwrap().is_connected(&peer_addr));
		server.on_packet(&packet(Type::Goodbye, server_id), peer_addr, now);
		let state = server.peers.lock().unwrap().state(&peer_addr);
		assert_eq!(state, Some(State::Introducing));
		assert_eq!(server.stats.totals().peer_drops, 1);
		// Neither is answered: the next it gets is what's sent after.
		server.socket.send_to(b"no more", peer_addr).unwrap();
		assert_eq!(next_packet(&peer).0, b"no more");
		let _ = fs::remove_dir_all(dir);
	}

	/// What a peer sends for other threads goes to their queues, which all peers share: no
	/// more of it than it may send, and nothing that someone else may have sent.
	#[test]
	fn a_peer_cant_fill_the_queues() {
		let dir = temp_dir("allowance");
		let mut server = bind(&dir, true);
		let (peer, now) = (client(), Instant::now());
		let addr = address_of(&peer);
		let hello = packet::hello([9; 16], NO_ECHO);
		server.on_packet(&hello, addr, now);
		let ours = next_reply(&peer).0.id;
		server.on_packet(&packet::hello([9; 16], ours), addr, now);
		assert!(server.peers.lock().unwrap().is_connected(&addr));
		server.on_packet(&packet(Type::Tip, [7; 16]), addr, now);
		server.on_packet(&packet(Type::GetBlock, ours), addr, now);
		for _ in 0..600 {
			server.on_packet(&packet(Type::Tip, ours), addr, now);
		}
		drop(server);
		let logged = logged(&dir);
		let count = |kind: &str, why: &str| {
			let line = format!("dropped {kind} from {addr}: {why}");
			logged.iter().filter(|logged| **logged == line).count()
		};
		assert_eq!(count("TIP", "not carrying our challenge"), 1);
		assert_eq!(count("GET_BLOCK", "not carrying our challenge"), 1);
		assert_eq!(count("TIP", "over its allowance"), 600 - 512);
		let _ = fs::remove_dir_all(dir);
	}

	/// A TIP from a fixed peer we're introducing ourselves to isn't answered
	/// with a RESET: our introduction will reconnect us. From an address with
	/// no entry, it is; and from a connected peer, it's the network thread's.
	#[test]
	fn a_tip_gets_a_reset_only_from_an_address_with_no_entry() {
		let dir = temp_dir("tip_reset");
		let peer = client();
		let peer_addr = address_of(&peer);
		let now = Instant::now();
		let config = NodeConfig {
			peers: vec![peer_addr.to_string()],
			..test_config(&dir, false)
		};
		let mut server = Server::bind(&config).unwrap();
		server.on_packet(&packet(Type::Tip, [3; 16]), peer_addr, now);
		// Its introduction is answered, and is the first reply it gets.
		server.on_packet(&packet::hello([4; 16], NO_ECHO), peer_addr, now);
		assert_eq!(next_reply(&peer).0.kind, Type::Hello);
		let stranger = client();
		let stranger_addr = address_of(&stranger);
		server.on_packet(&packet(Type::Tip, [5; 16]), stranger_addr, now);
		let (reset, len, _) = next_reply(&stranger);
		assert_eq!((reset.kind, reset.id, len), (Type::Reset, [5; 16], 22));
		assert_eq!(server.peers.lock().unwrap().state(&stranger_addr), None);
		let _ = fs::remove_dir_all(dir);
	}

	/// The timer's side of sending `peer` a PING at `at`, with `NONCE`: the
	/// peer table then waits for the answer. (The PING itself isn't needed.)
	fn server_pings(server: &Server, peer: SocketAddrV4, at: Instant) {
		let mut due = Vec::new();
		let mut nonces = vec![NONCE];
		server.peers.lock().unwrap().due(at, &mut due, &mut nonces);
		// Its first pass also asks the fixed peer for addresses.
		due.retain(|d| !matches!(d, Due::GetPeers { .. }));
		assert_eq!(
			due,
			[Due::Ping {
				to: peer,
				id: HIGH_ID,
				nonce: NONCE
			}]
		);
	}

	#[test]
	fn a_pong_records_the_round_trip() {
		let dir = temp_dir("round_trip");
		let peer = client();
		let peer_addr = address_of(&peer);
		let now = Instant::now();
		let mut server = server_with_fixed_peer(&dir, &peer, now);
		let sent = now + PING_AFTER;
		server_pings(&server, peer_addr, sent);
		let rtt = Duration::from_millis(25);
		// Not repeating the PING's nonce: dropped.
		server.on_packet(&packet::pong(HIGH_ID, [0; NONCE_SIZE]), peer_addr, sent);
		assert_eq!(server.peers.lock().unwrap().round_trip(&peer_addr), None);
		server.on_packet(&packet::pong(HIGH_ID, NONCE), peer_addr, sent + rtt);
		assert_eq!(
			server.peers.lock().unwrap().round_trip(&peer_addr),
			Some(RoundTrip {
				last: rtt,
				min: rtt
			})
		);
		assert!(logged(&dir).contains(&format!("round trip to {peer_addr}: 25000us")));
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_reset_drops_the_connection_and_a_fixed_peer_is_introduced_to_again() {
		let dir = temp_dir("reset");
		let peer = client();
		let peer_addr = address_of(&peer);
		let now = Instant::now();
		let mut server = server_with_fixed_peer(&dir, &peer, now);
		let t = now + PING_AFTER;
		server_pings(&server, peer_addr, t);
		// The stat log's counts, kept by the peer table.
		let fixed_peer = |outbound, introducing| Connections {
			outbound,
			introducing,
			..Connections::default()
		};
		assert_eq!(server.stats.connections(), fixed_peer(1, 0));
		// The peer restarted and doesn't know the server, so it answers the
		// PING with a RESET.
		server.on_packet(&packet(Type::Reset, HIGH_ID), peer_addr, t);
		assert_eq!(server.stats.totals().peer_drops, 1);
		assert_eq!(server.stats.connections(), fixed_peer(0, 1));
		let mut peers = server.peers.lock().unwrap();
		assert_eq!(peers.state(&peer_addr), Some(State::Introducing));
		// The timer's next tick introduces the server again.
		let mut due = Vec::new();
		peers.due(t + Duration::from_secs(1), &mut due, &mut Vec::new());
		assert!(matches!(due[..], [Due::Hello { to, .. }] if to == peer_addr));
		drop(peers);
		assert!(logged(&dir).contains(&format!(
			"dropped peer {peer_addr}: it doesn't know us; introducing again"
		)));
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_final_hello_must_echo_the_real_cookie() {
		let dir = temp_dir("cookies");
		let server = spawn(bind(&dir, false));
		let stranger = client();
		let me = address_of(&stranger);
		// Echoing a made-up cookie connects nothing, even after a real
		// introduction.
		let cookie = introduce(&stranger, server.addr, LOW_ID);
		let mut forged = cookie;
		forged[0] ^= 1;
		stranger
			.send_to(&packet::hello(LOW_ID, forged), server.addr)
			.unwrap();
		// Nor does echoing the real cookie with another challenge, since the
		// cookie covers the challenge too.
		stranger
			.send_to(&packet::hello([9; 16], cookie), server.addr)
			.unwrap();
		// The reader handles packets in order, so once this introduction is
		// answered, the two before it have been handled.
		introduce(&stranger, server.addr, LOW_ID);
		assert!(!server.is_connected(me));
		// The real one connects.
		stranger
			.send_to(&packet::hello(LOW_ID, cookie), server.addr)
			.unwrap();
		wait_until("connected", || server.is_connected(me));
		server.stop();
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_node_connects_to_its_peers_through_the_timer() {
		let (dir_a, dir_b) = (temp_dir("node_a"), temp_dir("node_b"));
		let b = spawn(bind(&dir_b, false));
		let mut config = test_config(&dir_a, false);
		config.peers = vec![b.addr.to_string()];
		let a = spawn(Server::bind(&config).unwrap());
		// A's timer introduces A to B at once; the reader threads do the rest.
		wait_until("both connected", || {
			a.is_connected(b.addr) && b.is_connected(a.addr)
		});
		a.stop();
		b.stop();
		let _ = fs::remove_dir_all(dir_a);
		let _ = fs::remove_dir_all(dir_b);
	}

	#[test]
	fn harmless_receive_errors_are_ignored() {
		let dir = temp_dir("harmless_errors");
		let mut server = bind(&dir, true);
		for kind in [io::ErrorKind::Interrupted, io::ErrorKind::ConnectionReset] {
			server.on_recv_error(&io::Error::from(kind));
		}
		let counters = server.counters();
		assert_eq!(counters.packets(), 0);
		assert_eq!(counters.oversized(), 0);
		assert!(logged(&dir).is_empty());
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn other_receive_errors_are_logged() {
		let dir = temp_dir("logged_errors");
		let mut server = bind(&dir, false);
		// A burst of them is logged once; the rest are held back and counted
		// (see `Throttle`), for the stat log too.
		for _ in 0..5 {
			server.on_recv_error(&io::Error::other("boom"));
		}
		assert_eq!(
			logged(&dir),
			[format!(
				"receive failed: unknown I/O error: {}",
				io::ErrorKind::Other
			)]
		);
		assert_eq!(server.stats.totals().held, 4);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn send_errors_are_counted_and_logged_once_a_minute() {
		let dir = temp_dir("send_errors");
		let mut server = bind(&dir, false);
		let to = SocketAddrV4::new(Ipv4Addr::new(203, 0, 113, 9), 3737);
		for _ in 0..3 {
			server.on_send_error(to, &io::Error::other("boom"));
		}
		assert_eq!(
			logged(&dir),
			[format!(
				"send to {to} failed: unknown I/O error: {}",
				io::ErrorKind::Other
			)]
		);
		let totals = server.stats.totals();
		assert_eq!((totals.send_errors, totals.held), (3, 2));
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn counts_packets_and_the_requests_acted_on() {
		let dir = temp_dir("stat_counts");
		let server = spawn(bind(&dir, false));
		let client = client();
		// Counted as packets: a bad header, an introduction and the final
		// HELLO, then a PING. The final HELLO and the PING are requests.
		client.send_to(b"hello", server.addr).unwrap();
		let server_id = connect(&client, &server);
		client.send_to(&ping(server_id), server.addr).unwrap();
		next_answer(&client);
		// The reader counts a request after sending its reply, so the PONG
		// can arrive first. Each packet is counted before its request.
		let stats = Arc::clone(&server.stats);
		wait_until("2 requests", || stats.totals().requests == 2);
		let totals = stats.totals();
		assert_eq!(totals.packets, 4);
		assert!(totals.latency_nanos > 0);
		assert_eq!(totals.log_dropped, 0);
		server.stop();
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_node_told_no_proofs_mines_and_a_peer_told_so_takes_its_blocks() {
		mines_and_a_peer_takes(["no_proofs_mines", "no_proofs_takes"], false);
	}

	#[test]
	fn a_node_told_full_blocks_mines_them_and_a_peer_takes_them() {
		mines_and_a_peer_takes(["full_mines", "full_takes"], true);
	}

	/// Two nodes of the dev network, without proofs: one mines two blocks, `full` ones or
	/// not, and the other takes them.
	fn mines_and_a_peer_takes(names: [&str; 2], full: bool) {
		let dirs = names.map(temp_dir);
		let told = |dir: &Path| {
			let mut config = test_config(dir, false);
			config.dev = crate::dev::Dev {
				network: true,
				no_proofs: true,
				fill: full.then_some(crate::dev::FULL),
				..crate::dev::Dev::default()
			};
			config
		};
		let logged = |dir: &Path, what: &str| {
			let log = fs::read_to_string(dir.join("main.log")).unwrap_or_default();
			log.contains(what)
		};
		let mut config = told(&dirs[0]);
		(config.no_mine, config.no_wallet) = (false, false);
		config.dev.blocks = Some(2);
		config.dev.block_every = Some(Duration::from_millis(1));
		config.dev.full_blocks = full;
		let miner = spawn(Server::bind(&config).unwrap());
		// Its own blocks are taken as any are.
		wait_until("mined", || logged(&dirs[0], "] Mined block 2 "));
		let mut config = told(&dirs[1]);
		config.peers = vec![miner.addr.to_string()];
		let peer = spawn(Server::bind(&config).unwrap());
		wait_until("taken", || logged(&dirs[1], "] Took block 2 "));
		let log = fs::read_to_string(dirs[1].join("main.log")).unwrap();
		let took = log.lines().filter(|line| line.contains("] Took block "));
		for line in took {
			let bytes = line.split_once('(').unwrap().1.split(' ').next().unwrap();
			let bytes: usize = bytes.parse().unwrap();
			assert_eq!(bytes > crate::state::MAX_BODY, full, "{line}");
		}
		// (Nor does it go on past the last it's told to.)
		assert!(!logged(&dirs[0], "] Mined block 3 "));
		peer.stop();
		miner.stop();
		for dir in dirs {
			let _ = fs::remove_dir_all(dir);
		}
	}

	#[test]
	fn a_verbose_request_log_has_every_packet_from_every_thread() {
		let dir = temp_dir("verbose_request_log");
		let mut config = test_config(&dir, false);
		config.verbose_request_log = true;
		config.request_log.max_size = NodeConfig::VERBOSE_LOG_MAX_SIZE;
		config.dev = crate::dev::Dev {
			network: true,
			no_proofs: true,
			..crate::dev::Dev::default()
		};
		// A peer to be: the timer's HELLO is the first it hears.
		let called = client();
		config.peers = vec![address_of(&called).to_string()];
		let server = spawn(Server::bind(&config).unwrap());
		let addr = server.addr;
		let client = client();
		let from = address_of(&client);
		let hex =
			|bytes: &[u8]| -> String { bytes.iter().map(|byte| format!("{byte:02x}")).collect() };
		// Not a packet, too long a one, and a stranger's: dropped, and
		// answered.
		let long = [7u8; MAX_PACKET_SIZE + 9];
		client.send_to(b"hello", addr).unwrap();
		client.send_to(&long, addr).unwrap();
		client.send_to(&ping([1; 16]), addr).unwrap();
		let (reset, _) = next_packet(&client);
		// The introduction and its answer, and then a PING's.
		client
			.send_to(&packet::hello(LOW_ID, NO_ECHO), addr)
			.unwrap();
		let (answer, _) = next_packet(&client);
		let id = Header::parse(&answer).unwrap().id;
		client.send_to(&packet::hello(LOW_ID, id), addr).unwrap();
		wait_until("connected", || server.is_connected(from));
		client.send_to(&ping(id), addr).unwrap();
		// (The network thread's FOLLOWS, to a peer that connected, may come first.)
		let (pong, _) = next_of(&client, Type::Pong);
		// A packet that is one, but false.
		let false_hello = packet::hello([5; 16], [6; 16]);
		client.send_to(&false_hello, addr).unwrap();
		// What the network thread answers.
		let mut runs = [packet::Run::default(); packet::MAX_RUNS];
		runs[0] = packet::Run { first: 0, count: 1 };
		let ask = packet::GetBlock {
			asked: packet::Asked::Block,
			challenge: id,
			block: [5; 32],
			height: 1,
			rate: 1_000_000,
			burst: 4,
			runs,
			len: 1,
		};
		let mut out = [0; MAX_PACKET_SIZE];
		let len = packet::get_block([3; 16], &ask, &mut out);
		client.send_to(&out[..len], addr).unwrap();
		let none = packet::no_block([3; 16]);
		while next_packet(&client).0 != none {}
		let path = dir.join("request.log");
		let of = |kind: Type| format!("{kind} {}", kind as u8);
		let long = format!("{}+9", hex(&long[..MAX_PACKET_SIZE]));
		let get = of(Header::parse(&out[..len]).unwrap().kind);
		let lines = [
			format!("? 0 -> dropped data={}", hex(b"hello")),
			format!("? 0 -> dropped data={long}"),
			format!("PING 1 -> RESET data={}", hex(&ping([1; 16]))),
			format!("<- {} data={}", of(Type::Reset), hex(&reset)),
			format!(
				"HELLO 3 -> HELLO data={}",
				hex(&packet::hello(LOW_ID, NO_ECHO))
			),
			format!("<- HELLO 3 data={}", hex(&answer)),
			format!("HELLO 3 -> none data={}", hex(&packet::hello(LOW_ID, id))),
			format!("PING 1 -> PONG data={}", hex(&ping(id))),
			format!("<- PONG 2 data={}", hex(&pong)),
			format!("HELLO 3 -> dropped data={}", hex(&false_hello)),
			format!("{get} -> queued data={}", hex(&out[..len])),
			format!("<- {} data={}", of(Type::NoBlock), hex(&none)),
		];
		let peer = format!("{from} ");
		// The lines, without their times and latencies.
		let logged = || -> Vec<String> {
			let log = fs::read_to_string(&path).unwrap_or_default();
			let of_client = log
				.lines()
				.filter_map(|line| line.get(26..)?.strip_prefix(&peer));
			of_client
				.map(|line| {
					let words = line.split(' ').filter(|word| {
						let micros = word.strip_suffix("us").map(str::parse::<u64>);
						!matches!(micros, Some(Ok(_)))
					});
					words.collect::<Vec<_>>().join(" ")
				})
				.collect()
		};
		wait_until("the lines", || {
			lines.iter().all(|line| logged().contains(line))
		});
		// In order, those of one thread; and what went between them is what
		// the timer sent.
		let logged = logged();
		let at = |line: &String| logged.iter().position(|other| other == line).unwrap();
		let places: Vec<usize> = lines[..11].iter().map(at).collect();
		assert!(places.is_sorted(), "{places:?}");
		for line in &logged {
			assert!(lines.contains(line) || line.starts_with("<- "), "{line}");
		}
		let (first, _) = next_packet(&called);
		let called = address_of(&called);
		let first = format!("] {called} <- HELLO 3 data={}", hex(&first));
		wait_until("the timer's", || {
			let log = fs::read_to_string(&path).unwrap();
			log.lines().any(|line| line.ends_with(&first))
		});
		server.stop();
		let log = fs::read_to_string(dir.join("main.log")).unwrap();
		for said in [
			"] verbose_request_log:     true\n",
			"] request_log_max_size:    1 GiB\n",
			"\nWARNING: --verbose-request-log set: anyone's packets fill the disk. Must not be \
			 set in prod environment.\n",
			"\nWARNING: --no-proofs set: blocks are taken whether or not they're proven.\n",
		] {
			assert!(log.contains(said), "{said}: {log}");
		}
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn without_a_request_log_packets_are_still_acted_on_and_counted() {
		let dir = temp_dir("no_request_log");
		let config = NodeConfig {
			disable_request_log: true,
			..test_config(&dir, false)
		};
		let mut server = Server::bind(&config).unwrap();
		let (now, from) = (
			Instant::now(),
			SocketAddrV4::new(Ipv4Addr::LOCALHOST, 20_699),
		);
		let id = [1; 16];
		let cookie = server.cookies.make(from, id, now);
		server.on_packet(&packet::hello(id, cookie), from, now);
		assert!(server.peers.lock().unwrap().is_connected(&from));
		let totals = server.stats.totals();
		assert_eq!((totals.requests, totals.log_dropped), (1, 0));
		drop(server);
		assert!(!dir.join("request.log").exists());
		let log = fs::read_to_string(dir.join("main.log")).unwrap();
		assert!(
			log.contains("] request_log:             disabled\n"),
			"{log}"
		);
		assert!(!log.contains("request_log_"), "{log}");
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn request_log_entries_dropped_for_a_full_queue_are_counted() {
		let dir = temp_dir("log_dropped");
		let config = NodeConfig {
			request_log_queue: 1,
			..test_config(&dir, false)
		};
		let mut server = Server::bind(&config).unwrap();
		// Ten strangers complete handshakes, each a request, faster than the
		// request-log thread empties a queue of one. How many it takes
		// depends on when it wakes (now and then, then taking all it can),
		// so the test checks the accounting: every request is either logged
		// or counted as dropped.
		for i in 0..10 {
			let from = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 30_000 + i);
			let now = Instant::now();
			let id = [i as u8 + 1; 16];
			let cookie = server.cookies.make(from, id, now);
			server.on_packet(&packet::hello(id, cookie), from, now);
		}
		let totals = server.stats.totals();
		assert_eq!(totals.requests, 10);
		let dropped = totals.log_dropped as usize;
		assert!(dropped >= 1, "{totals:?}");
		// All that's to be written is, once its thread has ended.
		server.requests.take().unwrap().finish();
		drop(server);
		let log = fs::read_to_string(dir.join("request.log")).unwrap();
		assert_eq!(log.lines().count(), 10 - dropped, "{totals:?}");
		let _ = fs::remove_dir_all(dir);
	}

	/// See `peers::tests::audit`.
	mod audit {
		use super::*;

		/// Far more than an honest peer sends at one moment.
		const MOST_LOGGED: u64 = 20;

		/// A server with a stranger connected, its address, and the server's
		/// challenge to it.
		fn connected(dir: &Path, id: [u8; 16], now: Instant) -> (Server, SocketAddrV4, [u8; 16]) {
			let mut server = bind(dir, false);
			let from = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 30_000);
			let cookie = server.cookies.make(from, id, now);
			server.on_packet(&packet::hello(id, cookie), from, now);
			(server, from, cookie)
		}

		#[test]
		fn a_peer_cannot_flood_the_request_log_with_announces() {
			let dir = temp_dir("audit_announces");
			let now = Instant::now();
			let (mut server, from, our_id) = connected(&dir, [1; 16], now);
			// Empty ones, so they use none of its allowance.
			let mut packet = [0u8; MAX_PACKET_SIZE];
			let len = packet::announce(our_id, &[], &mut packet);
			for _ in 0..1000 {
				server.on_packet(&packet[..len], from, now);
			}
			let logged = server.stats.totals().requests;
			let _ = fs::remove_dir_all(dir);
			assert!(logged <= MOST_LOGGED, "{logged} requests logged");
		}

		#[test]
		fn a_peer_cannot_flood_the_request_log_over_its_allowance() {
			let dir = temp_dir("audit_allowance");
			let now = Instant::now();
			let (mut server, from, our_id) = connected(&dir, [1; 16], now);
			// Not empty: 10 addresses each, all but the first beyond it.
			let addrs = [SocketAddrV4::new(Ipv4Addr::new(9, 9, 9, 9), 3737); 10];
			let mut packet = [0u8; MAX_PACKET_SIZE];
			let len = packet::announce(our_id, &addrs, &mut packet);
			for _ in 0..1000 {
				server.on_packet(&packet[..len], from, now);
			}
			let logged = server.stats.totals().requests;
			let _ = fs::remove_dir_all(dir);
			assert!(logged <= MOST_LOGGED, "{logged} requests logged");
		}

		#[test]
		fn a_node_with_no_room_answers_with_a_reset() {
			let dir = temp_dir("audit_full");
			let now = Instant::now();
			let config = NodeConfig {
				max_peers: 1,
				max_outbound_peers: Some(1),
				..test_config(&dir, false)
			};
			let mut server = Server::bind(&config).unwrap();
			let peer = client();
			let from = address_of(&peer);
			let cookie = server.cookies.make(from, [1; 16], now);
			server.on_packet(&packet::hello([1; 16], cookie), from, now);
			let header = next_reply(&peer).0;
			assert_eq!((header.kind, header.id), (Type::Reset, cookie));
			assert!(!server.peers.lock().unwrap().is_connected(&from));
			assert_eq!(server.stats.totals().requests, 0);
			let _ = fs::remove_dir_all(dir);
		}

		#[test]
		fn a_peer_trying_everything_logs_a_few_lines_a_minute() {
			let dir = temp_dir("audit_everything");
			let start = Instant::now();
			// Small challenges, so it's the pinger, and we accept its PINGs.
			let small = |n: u16| {
				let mut id = [0; 16];
				id[14..].copy_from_slice(&n.to_be_bytes());
				id
			};
			let (mut server, from, our_id) = connected(&dir, small(1), start);
			let mut packet = [0u8; MAX_PACKET_SIZE];
			// Every second for 10 minutes: a new address, a PING, a request
			// for addresses, and a restart.
			for s in 1..=600u16 {
				let now = start + Duration::from_secs(s.into());
				let [high, low] = s.to_be_bytes();
				let addr = SocketAddrV4::new(Ipv4Addr::new(9, 9, high, low), 3737);
				let len = packet::announce(our_id, &[addr], &mut packet);
				let id = small(s + 1);
				server.on_packet(&packet[..len], from, now);
				server.on_packet(&ping(our_id), from, now);
				server.on_packet(&packet::get_peers(our_id), from, now);
				server.on_packet(&packet::hello(id, NO_ECHO), from, now);
				server.on_packet(&packet::hello(id, our_id), from, now);
			}
			let logged = server.stats.totals().requests;
			let _ = fs::remove_dir_all(dir);
			// 6 announcements, 5 PINGs, 3 requests and a restart a minute.
			assert!((140..=200).contains(&logged), "{logged} in 10 minutes");
		}

		#[test]
		fn a_peer_cannot_flood_the_request_log_by_restarting() {
			let dir = temp_dir("audit_restarts");
			let now = Instant::now();
			let (mut server, from, our_id) = connected(&dir, [1; 16], now);
			// Each restart lets it ask for addresses again.
			for n in 2..=200 {
				server.on_packet(&packet::hello([n; 16], NO_ECHO), from, now);
				server.on_packet(&packet::hello([n; 16], our_id), from, now);
				server.on_packet(&packet::get_peers(our_id), from, now);
			}
			let logged = server.stats.totals().requests;
			let _ = fs::remove_dir_all(dir);
			assert!(logged <= MOST_LOGGED, "{logged} requests logged");
		}
	}

	#[test]
	fn a_running_server_writes_the_stat_log() {
		let dir = temp_dir("stat_log");
		let server = spawn(bind(&dir, false));
		// Its first summary comes at once: a header, the totals, a line.
		let path = dir.join("stat.log");
		wait_until("the first summary", || {
			fs::read_to_string(&path).is_ok_and(|log| log.lines().count() == 3)
		});
		let log = fs::read_to_string(&path).unwrap();
		assert!(log.starts_with("Uptime: 0:00:00 "), "{log}");
		server.stop();
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn bind_error_codes() {
		let code = |kind| bind_error(&io::Error::from(kind)).code().clone();
		assert_eq!(code(io::ErrorKind::AddrInUse), Code::ListenerAddressInUse);
		assert_eq!(
			code(io::ErrorKind::AddrNotAvailable),
			Code::ListenerAddressNotAvailable
		);
		assert_eq!(
			code(io::ErrorKind::PermissionDenied),
			Code::ListenerPermissionDenied
		);
		let other = io::Error::from_raw_os_error(12345);
		assert_eq!(
			bind_error(&other).code(),
			&Code::UnknownIOError {
				kind: other.kind(),
				errno: Some(12345)
			}
		);
	}

	/// Packets of every sort, from noise to nearly right, as the reader gets
	/// them. Never a panic. (Only from 127.x addresses: it really answers.)
	#[test]
	#[ignore = "fuzz: slow, has its own CI job"]
	#[cfg(not(coverage))]
	fn fuzz_packets() {
		let dir = temp_dir("fuzz_packets");
		let mut server = bind(&dir, false);
		let mut now = Instant::now();
		fuzz("packets", |seed| {
			let mut r = FuzzRng::new(seed);
			let mut buf = [0u8; 2 * MAX_PACKET_SIZE];
			for _ in 0..200 {
				now += Duration::from_millis(r.next() % 3000);
				let ip = Ipv4Addr::new(127, 0, 0, 1 + r.below(4) as u8);
				let from = SocketAddrV4::new(ip, 20_600 + r.below(8) as u16);
				let ours = server.peers.lock().unwrap().our_id(&from);
				if ours.is_none() && r.one_in(3) {
					let id = [r.next() as u8; 16];
					let cookie = server.cookies.make(from, id, now);
					server.on_packet(&packet::hello(id, cookie), from, now);
					continue;
				}
				buf[..64].fill_with(|| r.next() as u8);
				// Mostly a good header, mostly with our challenge.
				let kind = 1 + r.below(9) as u8;
				if !r.one_in(8) {
					buf[..2].copy_from_slice(&[1, kind]);
				}
				if let Some(id) = ours
					&& !r.one_in(4)
				{
					buf[2..18].copy_from_slice(&id);
				}
				if !r.one_in(8) {
					buf[18..22].copy_from_slice(&[0, 0, 0, 1]);
				}
				let count = r.below(12);
				let right = match kind {
					1 | 2 => PING_SIZE,
					3 => HELLO_SIZE,
					4 => GET_PEERS_SIZE,
					5 => {
						buf[28..30].copy_from_slice(&[0, count as u8]);
						30 + 6 * count
					}
					9 => {
						buf[22..24].copy_from_slice(&[0, count as u8]);
						24 + 6 * count
					}
					_ => HEADER_SIZE,
				};
				let len = match r.below(6) {
					0 => r.below(buf.len()),
					1 => r.below(64),
					_ => right,
				};
				server.on_packet(&buf[..len], from, now);
			}
			let (mut due, mut nonces) = (Vec::new(), vec![NONCE; 600]);
			let mut peers = server.peers.lock().unwrap();
			peers.due(now, &mut due, &mut nonces);
		});
		assert!(server.stats.totals().requests > 1000);
		drop(server);
		let _ = fs::remove_dir_all(dir);
	}
}
