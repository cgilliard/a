use crate::config::NodeConfig;
use crate::error::{Code, Error};
use crate::logger::Logger;
use crate::packet::{self, Header, MAX_PACKET_SIZE, NO_ECHO, Type};
use crate::peers::{HelloEvent, Peers};
use crate::platform;
use crate::rand::Rng;
use crate::timer;
use std::io;
use std::net::{SocketAddr, SocketAddrV4, UdpSocket};
#[cfg(test)]
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;

/// Unit tests only: what the reader has done, so tests can tell when packets
/// have arrived. Nothing in a normal build would read them, so they don't
/// exist there; production monitoring will pick its own counters and how to
/// report them.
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

/// A UDP peer-to-peer server. `bind` opens the socket; `run` starts the timer
/// thread and reads packets on the calling thread.
pub struct Server {
	socket: UdpSocket,
	local_addr: SocketAddrV4,
	logger: Logger,
	debug: bool,
	/// Shared with the timer thread. Locked briefly, never across a system
	/// call; see `peers`.
	peers: Arc<Mutex<Peers>>,
	/// The reader's own generator, for new peers' IDs.
	rng: Rng,
	/// The timer thread's copy of the socket, until `run` starts it.
	timer_socket: Option<UdpSocket>,
	#[cfg(test)]
	counters: Arc<TestCounters>,
	/// Unit tests only: tells the timer thread to exit.
	#[cfg(test)]
	timer_stop: Arc<AtomicBool>,
}

impl Server {
	/// Creates the server: opens its logger from `config.log`, seeds its
	/// random number generator, binds a UDP socket to `config.listener`, and
	/// sets up the peer table with `config.peers` to introduce itself to. The
	/// address is IPv4, so the socket is IPv4-only and can never receive IPv6
	/// traffic.
	///
	/// Fails with the logger's errors (`LogDirNotFound`,
	/// `LogFilePermissionDenied`, `LogFileIsDirectory`), the random number
	/// generator's (`EntropySourceNotFound`, `EntropySourcePermissionDenied`,
	/// `EntropySourceFailed`), or with `ListenerAddressInUse`,
	/// `ListenerAddressNotAvailable`, `ListenerPermissionDenied`, or
	/// `UnknownIOError`.
	pub fn bind(config: &NodeConfig) -> Result<Self, Error> {
		let logger = Logger::new(config.log.clone())?;
		let mut rng = Rng::new()?;
		let socket = UdpSocket::bind(config.listener).map_err(|e| bind_error(&e))?;
		let local_addr = match socket.local_addr().map_err(|e| unknown_io_error(&e))? {
			SocketAddr::V4(addr) => addr,
			// An IPv4 socket only has IPv4 addresses.
			SocketAddr::V6(_) => unreachable!("IPv4 socket has an IPv6 address"),
		};
		let timer_socket = socket.try_clone().map_err(|e| unknown_io_error(&e))?;
		let seeds = config.peers.iter().map(|&addr| (addr, rng.bytes()));
		let peers = Peers::new(config.max_peers, seeds, Instant::now());
		Ok(Self {
			socket,
			local_addr,
			logger,
			debug: config.debug,
			peers: Arc::new(Mutex::new(peers)),
			rng,
			timer_socket: Some(timer_socket),
			#[cfg(test)]
			counters: Arc::default(),
			#[cfg(test)]
			timer_stop: Arc::default(),
		})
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
	/// ends it and the timer thread.
	///
	/// Per packet, outside debug logging: one `recvfrom` system call, a size
	/// check and a header check, a lookup in the peer table under its lock,
	/// and at most one `sendto` for a reply. No allocation.
	pub fn run(&mut self) {
		self.logger
			.log(format_args!("listening on udp://{}", self.local_addr));
		if let Some(socket) = self.timer_socket.take() {
			#[cfg(not(test))]
			timer::spawn(socket, Arc::clone(&self.peers));
			#[cfg(test)]
			timer::spawn(
				socket,
				Arc::clone(&self.peers),
				Arc::clone(&self.timer_stop),
			);
		}
		let mut buf = [0u8; RECV_BUFFER_SIZE];
		loop {
			match self.socket.recv_from(&mut buf) {
				Ok((len, SocketAddr::V4(from))) => {
					#[cfg(test)]
					if is_test_stop(&buf[..len]) {
						self.timer_stop.store(true, Ordering::Release);
						self.logger.log("stopped");
						return;
					}
					self.on_packet(&buf[..len], from);
				}
				// An IPv4 socket never receives from IPv6 addresses.
				Ok((_, SocketAddr::V6(_))) => {}
				Err(e) => self.on_recv_error(&e),
			}
		}
	}

	fn on_packet(&mut self, packet: &[u8], from: SocketAddrV4) {
		if packet.len() > MAX_PACKET_SIZE {
			self.on_oversized(from);
			return;
		}
		#[cfg(test)]
		{
			self.counters.packets.fetch_add(1, Ordering::Relaxed);
			self.counters
				.bytes
				.fetch_add(packet.len() as u64, Ordering::Relaxed);
		}
		let header = match Header::parse(packet) {
			Ok(header) => header,
			Err(e) => {
				#[cfg(test)]
				self.counters.invalid.fetch_add(1, Ordering::Relaxed);
				if self.debug {
					self.logger
						.log(format_args!("dropped invalid packet from {from}: {e}"));
				}
				return;
			}
		};
		if self.debug {
			self.logger.log(format_args!(
				"received {} ({} bytes) from {from}",
				header.kind,
				packet.len()
			));
		}
		// Strangers may only say HELLO; everything else needs a connection.
		// Each lock is released at the end of its statement, before any send.
		match header.kind {
			Type::Hello => self.on_hello(packet, header.id, from),
			Type::Ping => {
				let now = Instant::now();
				let checked = self.peers.lock().unwrap().on_ping(&from, header.id, now);
				match checked {
					// A header-only PONG with the PING's ID, so the sender can
					// match it up. At 22 bytes it's never bigger than the PING.
					Ok(()) => {
						let pong = Header::single(Type::Pong, header.id).to_bytes();
						self.send(&pong, Type::Pong, from);
					}
					Err(reason) => self.dropped(Type::Ping, from, reason),
				}
			}
			Type::Pong => {
				let now = Instant::now();
				let checked = self.peers.lock().unwrap().on_pong(&from, header.id, now);
				if let Err(reason) = checked {
					self.dropped(Type::Pong, from, reason);
				}
			}
			kind => {
				let connected = self.peers.lock().unwrap().is_connected(&from);
				let reason = if connected {
					"not handled yet"
				} else {
					"not connected"
				};
				self.dropped(kind, from, reason);
			}
		}
	}

	/// A HELLO: see `Peers::on_hello`. Every HELLO is the same size, so an
	/// answer is never bigger than what it answers.
	fn on_hello(&mut self, packet: &[u8], id: [u8; 16], from: SocketAddrV4) {
		let Some(echo) = packet::hello_echo(packet) else {
			self.dropped(Type::Hello, from, "wrong size");
			return;
		};
		// An introduction may start a new entry, which needs a fresh ID.
		// Drawn before locking, so the lock stays short.
		let fresh_id = if echo == NO_ECHO {
			self.rng.bytes()
		} else {
			NO_ECHO
		};
		let now = Instant::now();
		let outcome = self
			.peers
			.lock()
			.unwrap()
			.on_hello(from, id, echo, fresh_id, now);
		match outcome.event {
			HelloEvent::Connected if self.debug => {
				self.logger.log(format_args!("connected to {from}"));
			}
			HelloEvent::Dropped(reason) => self.dropped(Type::Hello, from, reason),
			_ => {}
		}
		if let Some((our_id, echo)) = outcome.reply {
			self.send(&packet::hello(our_id, echo), Type::Hello, from);
		}
	}

	fn send(&mut self, packet: &[u8], kind: Type, to: SocketAddrV4) {
		match self.socket.send_to(packet, to) {
			Ok(_) => {
				if self.debug {
					self.logger.log(format_args!("sent {kind} to {to}"));
				}
			}
			Err(e) => {
				let error = unknown_io_error(&e);
				self.logger
					.log(format_args!("send to {to} failed: {error}"));
			}
		}
	}

	fn dropped(&mut self, kind: Type, from: SocketAddrV4, reason: &str) {
		if self.debug {
			self.logger
				.log(format_args!("dropped {kind} from {from}: {reason}"));
		}
	}

	fn on_oversized(&mut self, from: SocketAddrV4) {
		#[cfg(test)]
		self.counters.oversized.fetch_add(1, Ordering::Relaxed);
		if self.debug {
			self.logger
				.log(format_args!("dropped oversized packet from {from}"));
		}
	}

	fn on_recv_error(&mut self, e: &io::Error) {
		match e.kind() {
			// A signal interrupted the call; just read again.
			io::ErrorKind::Interrupted => {}
			_ if platform::is_icmp_error_report(e) => {}
			_ => {
				let error = unknown_io_error(e);
				self.logger.log(format_args!("receive failed: {error}"));
			}
		}
	}
}

/// Unit tests only: a packet that ends the reader loop. Normal builds don't
/// have this check at all, and don't even recognize its type.
#[cfg(test)]
fn is_test_stop(packet: &[u8]) -> bool {
	matches!(Header::parse(packet), Ok(h) if h.kind == Type::TestStop)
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

fn unknown_io_error(e: &io::Error) -> Error {
	Error::new(Code::UnknownIOError {
		kind: e.kind(),
		errno: e.raw_os_error(),
	})
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::allocations_during;
	use std::fs;
	use std::net::Ipv4Addr;
	use std::path::{Path, PathBuf};
	use std::thread;
	use std::time::{Duration, Instant};

	const LOCALHOST_ANY_PORT: SocketAddrV4 = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 0);

	fn temp_dir(name: &str) -> PathBuf {
		crate::test_support::temp_dir(&format!("server-{name}"))
	}

	/// A config for 127.0.0.1 (any free port), logging to `dir/node.log`.
	fn test_config(dir: &Path, debug: bool) -> NodeConfig {
		let mut config = NodeConfig {
			listener: LOCALHOST_ANY_PORT,
			debug,
			..NodeConfig::default()
		};
		config.log.path = Some(dir.join("node.log"));
		config
	}

	fn bind(dir: &Path, debug: bool) -> Server {
		Server::bind(&test_config(dir, debug)).unwrap()
	}

	fn bind_err(config: &NodeConfig) -> Code {
		match Server::bind(config) {
			Ok(_) => panic!("binding should fail"),
			Err(e) => e.code().clone(),
		}
	}

	fn listening_on(listener: SocketAddrV4) -> NodeConfig {
		NodeConfig {
			listener,
			..NodeConfig::default()
		}
	}

	/// A server running on its own thread.
	struct Running {
		addr: SocketAddrV4,
		counters: Arc<TestCounters>,
		peers: Arc<Mutex<Peers>>,
		thread: thread::JoinHandle<()>,
	}

	fn spawn(mut server: Server) -> Running {
		Running {
			addr: server.local_addr(),
			counters: server.counters(),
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
			let deadline = Instant::now() + Duration::from_secs(5);
			while !self.thread.is_finished() {
				assert!(Instant::now() < deadline, "server didn't stop");
				client.send_to(&packet, self.addr).unwrap();
				thread::sleep(Duration::from_millis(1));
			}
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

	fn wait_until(what: &str, mut done: impl FnMut() -> bool) {
		let deadline = Instant::now() + Duration::from_secs(5);
		while !done() {
			assert!(Instant::now() < deadline, "timed out waiting for {what}");
			thread::sleep(Duration::from_millis(1));
		}
	}

	fn client() -> UdpSocket {
		let socket = UdpSocket::bind(LOCALHOST_ANY_PORT).unwrap();
		// Only for tests that wait for a reply; keeps a missing one from
		// hanging the test.
		socket
			.set_read_timeout(Some(Duration::from_secs(5)))
			.unwrap();
		socket
	}

	fn address_of(socket: &UdpSocket) -> SocketAddrV4 {
		match socket.local_addr().unwrap() {
			SocketAddr::V4(a) => a,
			SocketAddr::V6(_) => unreachable!(),
		}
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

	/// Connects `client` to the running server with the three HELLOs, as a
	/// peer would. Returns the server's challenge, which `client`'s `PING`s
	/// must carry.
	fn connect(client: &UdpSocket, server: &Running) -> [u8; 16] {
		let id = [0xC1; 16];
		let server_id = introduce(client, server.addr, id);
		client
			.send_to(&packet::hello(id, server_id), server.addr)
			.unwrap();
		let me = address_of(client);
		wait_until("connected", || server.is_connected(me));
		server_id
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
		let server = spawn(bind(&dir, false));
		let asked = Instant::now();
		server.stop();
		// No read timeout to wait out: it stops as soon as the packet lands.
		// The limit only leaves slack for slow CI machines.
		assert!(
			asked.elapsed() < Duration::from_millis(500),
			"{:?}",
			asked.elapsed()
		);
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
		client.send_to(&packet(Type::Ping, [1; 16]), addr).unwrap();
		client.send_to(&packet(Type::Hello, [2; 16]), addr).unwrap();
		let server_id = connect(&client, &server);
		client
			.send_to(&packet(Type::Ping, server_id), addr)
			.unwrap();
		next_reply(&client);
		// Just over the limit, and far over it (9,000 bytes still fits macOS's
		// default maximum UDP send size of 9,216).
		client.send_to(&[0u8; MAX_PACKET_SIZE + 1], addr).unwrap();
		client.send_to(&[0u8; 9000], addr).unwrap();
		let counters = Arc::clone(&server.counters);
		wait_until("8 packets", || {
			counters.packets() + counters.oversized() == 8
		});
		server.stop();
		let log = fs::read_to_string(dir.join("node.log")).unwrap();
		let lines: Vec<&str> = log.lines().map(|l| &l[26..]).collect();
		assert_eq!(
			lines,
			[
				format!("listening on udp://{addr}"),
				format!("dropped invalid packet from {from}: too short for a header"),
				format!("received PING (22 bytes) from {from}"),
				format!("dropped PING from {from}: not connected"),
				format!("received HELLO (22 bytes) from {from}"),
				format!("dropped HELLO from {from}: wrong size"),
				format!("received HELLO (38 bytes) from {from}"),
				format!("sent HELLO to {from}"),
				format!("received HELLO (38 bytes) from {from}"),
				format!("connected to {from}"),
				format!("received PING (22 bytes) from {from}"),
				format!("sent PONG to {from}"),
				format!("dropped oversized packet from {from}"),
				format!("dropped oversized packet from {from}"),
				"stopped".to_string(),
			]
		);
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
		let log = fs::read_to_string(dir.join("node.log")).unwrap();
		let lines: Vec<&str> = log.lines().map(|l| &l[26..]).collect();
		assert_eq!(
			lines,
			[format!("listening on udp://{addr}"), "stopped".into()]
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn bind_errors_are_specific() {
		// Taken by another socket.
		let taken = client();
		let taken_addr = match taken.local_addr().unwrap() {
			SocketAddr::V4(a) => a,
			SocketAddr::V6(_) => unreachable!(),
		};
		assert_eq!(
			bind_err(&listening_on(taken_addr)),
			Code::ListenerAddressInUse
		);
		// 192.0.2.1 is reserved for documentation, so no machine has it.
		assert_eq!(
			bind_err(&listening_on(SocketAddrV4::new(
				Ipv4Addr::new(192, 0, 2, 1),
				0
			))),
			Code::ListenerAddressNotAvailable
		);
	}

	#[test]
	fn logger_errors_come_from_bind() {
		let dir = temp_dir("logger_errors");
		let mut config = test_config(&dir, false);
		config.log.path = Some(dir.join("no-such-dir").join("node.log"));
		assert_eq!(bind_err(&config), Code::LogDirNotFound);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn default_config_logs_to_stdout_without_locking() {
		let log = NodeConfig::default().log;
		assert_eq!(log.path, None);
		assert!(!log.sync);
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
		server.on_packet(&packet::hello([1; 16], NO_ECHO), peer_addr);
		let server_id = next_reply(&peer).0.id;
		let final_hello = packet::hello([1; 16], server_id);
		server.on_packet(&final_hello, peer_addr);
		assert!(server.peers.lock().unwrap().is_connected(&peer_addr));
		let ping = packet(Type::Ping, server_id);
		let intro = packet::hello([3; 16], NO_ECHO);
		let n = allocations_during(|| {
			for _ in 0..100 {
				server.on_packet(&ping, peer_addr); // answered with a PONG
				server.on_packet(&packet(Type::Ping, [8; 16]), peer_addr); // wrong ID
				server.on_packet(&final_hello, peer_addr); // already connected
				server.on_packet(&intro, peer_addr); // answered
				server.on_packet(&packet(Type::Pong, [9; 16]), peer_addr); // unexpected
				server.on_packet(&packet(Type::GetPeers, [4; 16]), peer_addr); // not handled yet
				server.on_packet(&intro, stranger_addr); // a new handshake, then answered
				server.on_packet(&ping, stranger_addr); // not connected
				server.on_packet(b"hello", peer_addr); // invalid header
				server.on_packet(&[0u8; MAX_PACKET_SIZE + 1], peer_addr); // oversized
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
		// A PING with some payload; the PONG is still header-only.
		let mut ping = packet(Type::Ping, id).to_vec();
		ping.extend_from_slice(&[0xAB; 100]);
		client.send_to(&ping, server.addr).unwrap();
		let (pong, len, from) = next_reply(&client);
		assert_eq!(
			pong,
			Header {
				kind: Type::Pong,
				id,
				seq: 0,
				count: 1
			}
		);
		assert_eq!(len, 22);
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
		let mut bad_count = packet(Type::Ping, server_id);
		bad_count[21] = 2; // a PING must have count 1
		for packet in [
			&b"hello"[..],
			&bad_count,
			&packet(Type::Ping, [3; 16]), // not the server's challenge
			&packet(Type::Pong, [4; 16]),
			&packet(Type::Hello, [5; 16]),
			&packet(Type::GetPeers, [6; 16]),
		] {
			client.send_to(packet, server.addr).unwrap();
		}
		// The reader handles packets in order, so if any of the above had been
		// answered, that reply would arrive before this PING's PONG.
		client
			.send_to(&packet(Type::Ping, server_id), server.addr)
			.unwrap();
		let (reply, _, _) = next_reply(&client);
		assert_eq!((reply.kind, reply.id), (Type::Pong, server_id));
		let counters = Arc::clone(&server.counters);
		assert_eq!(counters.invalid(), 2);
		server.stop();
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn strangers_may_only_say_hello() {
		let dir = temp_dir("strangers");
		let server = spawn(bind(&dir, false));
		let stranger = client();
		for kind in [Type::Ping, Type::Pong, Type::GetPeers, Type::Peers] {
			stranger
				.send_to(&packet(kind, [1; 16]), server.addr)
				.unwrap();
		}
		// None of those get a reply, so the first reply is the HELLO's.
		let server_id = introduce(&stranger, server.addr, [2; 16]);
		// Still not connected, so a PING still gets nothing: the next reply
		// is the answer to a second introduction, with the same server ID.
		stranger
			.send_to(&packet(Type::Ping, [3; 16]), server.addr)
			.unwrap();
		assert_eq!(introduce(&stranger, server.addr, [2; 16]), server_id);
		assert!(!server.is_connected(address_of(&stranger)));
		server.stop();
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_node_connects_to_its_peers_through_the_timer() {
		let (dir_a, dir_b) = (temp_dir("node_a"), temp_dir("node_b"));
		let b = spawn(bind(&dir_b, false));
		let mut config = test_config(&dir_a, false);
		config.peers = vec![b.addr];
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
		assert_eq!(fs::read_to_string(dir.join("node.log")).unwrap(), "");
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn other_receive_errors_are_logged() {
		let dir = temp_dir("logged_errors");
		let mut server = bind(&dir, false);
		server.on_recv_error(&io::Error::other("boom"));
		let log = fs::read_to_string(dir.join("node.log")).unwrap();
		assert_eq!(
			&log[26..],
			format!(
				"receive failed: unknown I/O error: {}\n",
				io::ErrorKind::Other
			)
		);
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
}
