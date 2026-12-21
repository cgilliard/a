use crate::config::NodeConfig;
use crate::error::{Code, Error};
use crate::logger::Logger;
use crate::packet::{Header, MAX_PACKET_SIZE, Type};
use std::io;
use std::net::{SocketAddr, SocketAddrV4, UdpSocket};
#[cfg(test)]
use std::sync::{
	Arc,
	atomic::{AtomicU64, Ordering},
};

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

/// A UDP peer-to-peer server. `bind` opens the socket; `run` reads packets on
/// the calling thread.
pub struct Server {
	socket: UdpSocket,
	local_addr: SocketAddrV4,
	logger: Logger,
	debug: bool,
	#[cfg(test)]
	counters: Arc<TestCounters>,
}

impl Server {
	/// Creates the server: opens its logger from `config.log`, then binds a
	/// UDP socket to `config.listener`. The address is IPv4, so the socket is
	/// IPv4-only and can never receive IPv6 traffic.
	///
	/// Fails with the logger's errors (`LogDirNotFound`,
	/// `LogFilePermissionDenied`, `LogFileIsDirectory`), or with
	/// `ListenerAddressInUse`, `ListenerAddressNotAvailable`,
	/// `ListenerPermissionDenied`, or `UnknownIOError`.
	pub fn bind(config: &NodeConfig) -> Result<Self, Error> {
		let logger = Logger::new(config.log.clone())?;
		let socket = UdpSocket::bind(config.listener).map_err(|e| bind_error(&e))?;
		let local_addr = match socket.local_addr().map_err(|e| unknown_io_error(&e))? {
			SocketAddr::V4(addr) => addr,
			// An IPv4 socket only has IPv4 addresses.
			SocketAddr::V6(_) => unreachable!("IPv4 socket has an IPv6 address"),
		};
		Ok(Self {
			socket,
			local_addr,
			logger,
			debug: config.debug,
			#[cfg(test)]
			counters: Arc::default(),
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

	/// The reader loop. It blocks in `recv_from` until a packet arrives, so an
	/// idle node uses no CPU, and it runs until the process is killed:
	/// shutdown is crash-only (see `docs/protocol.md`). In unit tests, a
	/// `TestStop` packet ends it.
	///
	/// Per packet, outside debug logging: one `recvfrom` system call, a size
	/// check and a header check, plus one `sendto` to answer a `PING`. No
	/// allocation, no locks.
	pub fn run(&mut self) {
		self.logger
			.log(format_args!("listening on udp://{}", self.local_addr));
		// One byte more than the largest packet, so an oversized one can be
		// told apart from one that exactly fits.
		let mut buf = [0u8; MAX_PACKET_SIZE + 1];
		loop {
			match self.socket.recv_from(&mut buf) {
				Ok((len, SocketAddr::V4(from))) => {
					#[cfg(test)]
					if is_test_stop(&buf[..len]) {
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
		match header.kind {
			Type::Ping => self.send_pong(header.id, from),
			_ => {
				if self.debug {
					self.logger.log(format_args!(
						"dropped {} from {from}: not handled yet",
						header.kind
					));
				}
			}
		}
	}

	/// Answers a `PING` with a header-only `PONG` carrying the same ID, so the
	/// sender can match it up. At 22 bytes it's never bigger than the `PING`,
	/// so a forged source address gets no amplification.
	fn send_pong(&mut self, id: [u8; 16], to: SocketAddrV4) {
		let pong = Header {
			kind: Type::Pong,
			id,
			seq: 0,
			count: 1,
		}
		.to_bytes();
		match self.socket.send_to(&pong, to) {
			Ok(_) => {
				if self.debug {
					self.logger.log(format_args!("sent PONG to {to}"));
				}
			}
			Err(e) => {
				let error = unknown_io_error(&e);
				self.logger
					.log(format_args!("send to {to} failed: {error}"));
			}
		}
	}

	fn on_oversized(&mut self, from: impl std::fmt::Display) {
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
			// Windows reports an ICMP "port unreachable" for an earlier
			// send_to as an error on the next receive. It says nothing about
			// this socket.
			io::ErrorKind::ConnectionReset => {}
			_ if is_message_too_long(e) => self.on_oversized("an unknown sender"),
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

/// A packet too big even for the reader's `MAX_PACKET_SIZE + 1` buffer: Unix
/// truncates it to fit (so the size check catches it), while Windows fails the
/// receive with WSAEMSGSIZE, and std returns that as an error without the
/// sender's address.
fn is_message_too_long(e: &io::Error) -> bool {
	const WSAEMSGSIZE: i32 = 10040;
	cfg!(windows) && e.raw_os_error() == Some(WSAEMSGSIZE)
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
		thread: thread::JoinHandle<()>,
	}

	fn spawn(mut server: Server) -> Running {
		Running {
			addr: server.local_addr(),
			counters: server.counters(),
			thread: thread::spawn(move || server.run()),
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
		let mut buf = [0u8; MAX_PACKET_SIZE + 1];
		let (len, from) = client.recv_from(&mut buf).expect("no reply");
		(Header::parse(&buf[..len]).unwrap(), len, from)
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
		// Fits the reader's MAX_PACKET_SIZE + 1 buffer, so on every platform it
		// arrives normally and the size check drops it.
		client.send_to(&[0u8; MAX_PACKET_SIZE + 1], addr).unwrap();
		// Doesn't fit: Unix truncates it to the buffer, so it's dropped the
		// same way; Windows fails the receive with WSAEMSGSIZE instead, and
		// std doesn't pass on the sender with the error.
		client.send_to(&[0u8; 9000], addr).unwrap();
		let counters = Arc::clone(&server.counters);
		wait_until("5 packets", || {
			counters.packets() + counters.oversized() == 5
		});
		server.stop();
		let log = fs::read_to_string(dir.join("node.log")).unwrap();
		let lines: Vec<&str> = log.lines().map(|l| &l[26..]).collect();
		let too_big_for_buffer_from = if cfg!(windows) {
			"an unknown sender".to_string()
		} else {
			from.to_string()
		};
		assert_eq!(
			lines,
			[
				format!("listening on udp://{addr}"),
				format!("dropped invalid packet from {from}: too short for a header"),
				format!("received PING (22 bytes) from {from}"),
				format!("sent PONG to {from}"),
				format!("received HELLO (22 bytes) from {from}"),
				format!("dropped HELLO from {from}: not handled yet"),
				format!("dropped oversized packet from {from}"),
				format!("dropped oversized packet from {too_big_for_buffer_from}"),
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
		// A real socket, so the PONGs have somewhere to go.
		let client = client();
		let from = address_of(&client);
		let ping = packet(Type::Ping, [1; 16]);
		let hello = packet(Type::Hello, [2; 16]);
		// Warm up once, in case the first send sets anything up lazily.
		server.on_packet(&ping, from);
		let n = allocations_during(|| {
			for _ in 0..100 {
				server.on_packet(&ping, from); // answered with a PONG
				server.on_packet(&hello, from); // valid, not handled yet
				server.on_packet(b"hello", from); // invalid header
				server.on_packet(&[0u8; MAX_PACKET_SIZE + 1], from); // oversized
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
		let id = [7; 16];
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
		let mut bad_count = packet(Type::Ping, [3; 16]);
		bad_count[21] = 2; // a PING must have count 1
		for packet in [
			&b"hello"[..],
			&bad_count,
			&packet(Type::Pong, [4; 16]),
			&packet(Type::Hello, [5; 16]),
			&packet(Type::GetPeers, [6; 16]),
		] {
			client.send_to(packet, server.addr).unwrap();
		}
		// The reader handles packets in order, so if any of the above had been
		// answered, that reply would arrive before this PING's PONG.
		client
			.send_to(&packet(Type::Ping, [9; 16]), server.addr)
			.unwrap();
		let (reply, _, _) = next_reply(&client);
		assert_eq!((reply.kind, reply.id), (Type::Pong, [9; 16]));
		let counters = Arc::clone(&server.counters);
		assert_eq!(counters.invalid(), 2);
		server.stop();
		let _ = fs::remove_dir_all(dir);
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
	fn windows_message_too_long_counts_as_oversized() {
		let dir = temp_dir("msgsize");
		let mut server = bind(&dir, false);
		server.on_recv_error(&io::Error::from_raw_os_error(10040)); // WSAEMSGSIZE
		let oversized = server.counters().oversized();
		// Elsewhere 10040 is just an unknown error number, so it's logged.
		assert_eq!(oversized, if cfg!(windows) { 1 } else { 0 });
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
