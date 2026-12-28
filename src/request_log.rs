//! The request log: a line for every packet the reader acts on, written by
//! a thread of its own. See `docs/protocol.md`, "Logs".
//!
//! The reader hands each entry over through a fixed-size queue without
//! waiting: if the queue is full, the entry is dropped and counted. Only the
//! request-log thread writes the request log, so it isn't sync (no lock).
//! Each line is stamped when that thread writes it.
//!
//! The thread polls: every `POLL_INTERVAL` it writes everything queued, then
//! sleeps again. It never waits on the queue, so the reader never has to
//! wake it, and handing over an entry never takes a lock or makes a system
//! call. The cost: lines are written up to 100 ms late, and the thread
//! wakes 10 times a second even when idle. The queue must hold one interval's
//! worth of entries: the default 8,192 covers up to about 80,000 a second.
//!
//! Entries are small (24 bytes), so even a big queue costs little memory. A
//! future entry that must carry a whole packet (e.g. a block, about once
//! every 10 minutes) can hold it in a heap allocation made just for that
//! entry, so the queue's slots stay small.
//!
//! # Verbose
//!
//! With `--verbose-request-log`, for debugging, there's a line for every
//! packet that comes or goes, on any thread, with its bytes: so what came
//! can be sent again (see `docs/load-test.md`). Those lines ([`Line`]) have
//! another queue ([`PacketLog`]), in place of the entries'. Without the
//! option there's no such queue, and nothing of this is run: each thread
//! that takes or sends packets has an `Option`, which it looks at once a
//! packet, and it's `None`.

use crate::logger::Logger;
use crate::packet::{HEADER_SIZE, MAX_PACKET_SIZE, Type};
use crate::panic_log::named_thread;
use crate::stats::Counters;
use std::fmt;
use std::net::SocketAddrV4;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::mpsc::{self, Receiver, SyncSender, TryRecvError};
use std::thread;
use std::time::{Duration, Instant, SystemTime};

/// How often the request-log thread wakes to write what's queued. Unit tests
/// wait for it, so for them it's shorter.
pub const POLL_INTERVAL: Duration = Duration::from_millis(if cfg!(test) { 10 } else { 100 });

/// A request log line: a packet the reader acted on. The reader copies what
/// the log needs from its `request::Request` into one of these.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
	pub from: SocketAddrV4,
	pub kind: Type,
	/// What the reader sent back, if anything.
	pub response: Option<Type>,
	/// From the reader waking up with the packet to handing this entry to
	/// the request-log thread.
	pub latency: Duration,
}

impl fmt::Display for Entry {
	/// The log line, e.g. `127.0.0.1:3738 PING 1 -> PONG 11us`.
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		write!(f, "{} {} {} -> ", self.from, self.kind, self.kind as u8)?;
		match self.response {
			Some(response) => write!(f, "{response}")?,
			None => f.write_str("none")?,
		}
		write!(f, " {}us", self.latency.as_micros())
	}
}

/// The reader's end of the queue to the request-log thread.
pub struct RequestLog {
	queue: SyncSender<Entry>,
}

impl RequestLog {
	/// Starts the request-log thread, writing to `logger`. The queue holds
	/// `capacity` entries, allocated here, once. The thread exits when this
	/// `RequestLog` is dropped (within `POLL_INTERVAL`), after writing what's
	/// left in the queue.
	pub fn start(logger: Logger, capacity: usize) -> Self {
		let (log, entries) = Self::with_capacity(capacity);
		spawn_writer(entries, logger, |logger, entry| logger.log(entry), |_| {});
		log
	}

	/// The queue, without a thread reading it.
	fn with_capacity(capacity: usize) -> (Self, Receiver<Entry>) {
		let (queue, entries) = mpsc::sync_channel(capacity);
		(Self { queue }, entries)
	}

	/// Hands `entry` to the request-log thread without waiting. Returns
	/// false if the queue was full, so the entry was dropped (the stat log
	/// counts those). A few atomic operations: no allocation, no lock, no
	/// system call, since the thread polls rather than waiting to be woken.
	pub fn push(&mut self, entry: Entry) -> bool {
		self.queue.try_send(entry).is_ok()
	}
}

/// What became of a packet that came.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fate {
	/// The reader acted on it, and sent this back, if anything.
	Acted(Option<Type>),
	/// It was handed to the thread it's for.
	Queued,
	/// It was dropped: not a packet, not from a peer, or one too many.
	Dropped,
}

/// Which way a packet went.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Way {
	/// It came: what became of it, and how long the reader took.
	Came(Fate, Duration),
	Sent,
}

/// A line of the verbose log: a packet that came or was sent.
struct Line {
	/// When it came, or was about to be sent.
	at: SystemTime,
	peer: SocketAddrV4,
	/// Its type: none, of what isn't a packet.
	kind: Option<Type>,
	way: Way,
	/// How long it is, and its bytes: the first `held` of them.
	len: usize,
	held: usize,
	bytes: [u8; MAX_PACKET_SIZE],
}

impl Line {
	fn new(
		(at, way): (SystemTime, Way),
		(peer, kind): (SocketAddrV4, Option<Type>),
		packet: &[u8],
		most: usize,
	) -> Self {
		let held = packet.len().min(most);
		let mut bytes = [0; MAX_PACKET_SIZE];
		bytes[..held].copy_from_slice(&packet[..held]);
		Self {
			at,
			peer,
			kind,
			way,
			len: packet.len(),
			held,
			bytes,
		}
	}
}

impl fmt::Display for Line {
	/// The log line: as an [`Entry`]'s, then the packet's bytes in hex, and
	/// how many more it had, if they aren't all there. Of one sent, the
	/// arrow is the other way. E.g.
	/// `127.0.0.1:3738 HAVE 18 -> queued 4us data=0112a4...` and
	/// `127.0.0.1:3738 <- BLOCK_FRAGMENT 6 data=0106...+1378`.
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		let kind = |f: &mut fmt::Formatter<'_>| match self.kind {
			Some(kind) => write!(f, "{kind} {}", kind as u8),
			None => f.write_str("? 0"),
		};
		write!(f, "{} ", self.peer)?;
		match self.way {
			Way::Came(fate, latency) => {
				kind(f)?;
				match fate {
					Fate::Acted(Some(response)) => write!(f, " -> {response}")?,
					Fate::Acted(None) => f.write_str(" -> none")?,
					Fate::Queued => f.write_str(" -> queued")?,
					Fate::Dropped => f.write_str(" -> dropped")?,
				}
				write!(f, " {}us", latency.as_micros())?;
			}
			Way::Sent => {
				f.write_str("<- ")?;
				kind(f)?;
			}
		}
		f.write_str(" data=")?;
		hex(&self.bytes[..self.held], f)?;
		match self.len - self.held {
			0 => Ok(()),
			more => write!(f, "+{more}"),
		}
	}
}

/// `bytes` as digits of base sixteen, many at a time: a byte at a time takes
/// ten times as long.
fn hex(bytes: &[u8], f: &mut fmt::Formatter<'_>) -> fmt::Result {
	const DIGITS: &[u8; 16] = b"0123456789abcdef";
	let mut digits = [0; 128];
	for some in bytes.chunks(digits.len() / 2) {
		for (two, byte) in digits.as_chunks_mut::<2>().0.iter_mut().zip(some) {
			*two = [
				DIGITS[usize::from(byte >> 4)],
				DIGITS[usize::from(byte & 15)],
			];
		}
		let digits = std::str::from_utf8(&digits[..2 * some.len()]);
		f.write_str(digits.expect("digits"))?;
	}
	Ok(())
}

/// Whether what's sent of the type `kind` is a part of something the node
/// has: its header alone is logged. At a full block's rate the rest would
/// be more than all that comes, and it's nothing new.
fn is_served(kind: Type) -> bool {
	matches!(
		kind,
		Type::BlockFragment
			| Type::Headers
			| Type::State
			| Type::TxFragment
			| Type::Leaves
			| Type::File
	)
}

/// A thread's end of the verbose log's queue: each thread that takes or
/// sends packets has one, if the log is verbose. Handing over a line copies
/// the packet: no allocation, and it never waits. If the queue is full the
/// line is dropped, and counted: in the stat log, and in the log itself, so
/// one that isn't whole says so.
pub struct PacketLog {
	queue: SyncSender<Line>,
	missing: Arc<AtomicU64>,
	stats: Arc<Counters>,
	/// What the reader sent back, to come after what it's an answer to.
	reply: Option<Line>,
}

impl PacketLog {
	/// Starts the request-log thread, writing to `logger`. The queue holds
	/// `capacity` packets (1.5 KB each), allocated here, once. The thread
	/// exits when every thread's end is dropped, as [`RequestLog`]'s does.
	pub fn start(logger: Logger, capacity: usize, stats: &Arc<Counters>) -> Self {
		let (log, lines) = Self::with_capacity(capacity, stats);
		let missing = Arc::clone(&log.missing);
		spawn_writer(
			lines,
			logger,
			|logger, line| logger.log_at(line.at, line),
			move |logger| match missing.swap(0, Relaxed) {
				0 => {}
				n => logger.log(format_args!("# {n} packets missing: the log fell behind")),
			},
		);
		log
	}

	/// The queue, without a thread reading it.
	fn with_capacity(capacity: usize, stats: &Arc<Counters>) -> (Self, Receiver<Line>) {
		let (queue, lines) = mpsc::sync_channel(capacity);
		let log = Self {
			queue,
			missing: Arc::default(),
			stats: Arc::clone(stats),
			reply: None,
		};
		(log, lines)
	}

	/// Another thread's end.
	pub fn another(&self) -> Self {
		Self {
			queue: self.queue.clone(),
			missing: Arc::clone(&self.missing),
			stats: Arc::clone(&self.stats),
			reply: None,
		}
	}

	/// `packet`, of the type `kind` if it's one, came from `from`, at
	/// `start`, and the reader is done with it. What it sent back
	/// ([`PacketLog::replies`]) comes after.
	///
	/// (This and the others are `cold`, so they're out of the way of what's
	/// run when the log isn't verbose.)
	#[cold]
	#[inline(never)]
	pub fn came(
		&mut self,
		(packet, kind): (&[u8], Option<Type>),
		from: SocketAddrV4,
		fate: Fate,
		start: Instant,
	) {
		let latency = start.elapsed();
		let now = SystemTime::now();
		let at = now.checked_sub(latency).unwrap_or(now);
		let way = Way::Came(fate, latency);
		self.push(Line::new((at, way), (from, kind), packet, MAX_PACKET_SIZE));
		if let Some(reply) = self.reply.take() {
			self.push(reply);
		}
	}

	/// `packet` is about to be sent to `to`: before, so it comes before what
	/// answers it.
	#[cold]
	#[inline(never)]
	pub fn sends(&self, packet: &[u8], to: SocketAddrV4) {
		self.push(Self::sent(packet, to));
	}

	/// The reader is about to send `packet` to `to`, for the packet it's on.
	#[cold]
	#[inline(never)]
	pub fn replies(&mut self, packet: &[u8], to: SocketAddrV4) {
		self.reply = Some(Self::sent(packet, to));
	}

	fn sent(packet: &[u8], to: SocketAddrV4) -> Line {
		let kind = packet.get(1).and_then(|&kind| Type::from_u8(kind));
		let most = match kind {
			Some(kind) if is_served(kind) => HEADER_SIZE,
			_ => MAX_PACKET_SIZE,
		};
		Line::new((SystemTime::now(), Way::Sent), (to, kind), packet, most)
	}

	fn push(&self, line: Line) {
		if self.queue.try_send(line).is_err() {
			self.missing.fetch_add(1, Relaxed);
			self.stats.log_dropped();
		}
	}
}

/// Starts the request-log thread: it writes each of `entries` to `logger`
/// with `write`, and after each round of them calls `after`.
fn spawn_writer<T: Send + 'static>(
	entries: Receiver<T>,
	mut logger: Logger,
	mut write: impl FnMut(&mut Logger, T) + Send + 'static,
	mut after: impl FnMut(&mut Logger) + Send + 'static,
) -> thread::JoinHandle<()> {
	named_thread("request log", move || {
		loop {
			let woke = Instant::now();
			// Everything queued; `try_recv` never waits, so the reader never
			// has to wake this thread.
			let gone = loop {
				match entries.try_recv() {
					Ok(entry) => write(&mut logger, entry),
					Err(TryRecvError::Empty) => break false,
					// Every end is gone, and the queue is empty.
					Err(TryRecvError::Disconnected) => break true,
				}
			};
			after(&mut logger);
			if gone {
				return;
			}
			thread::sleep(sleep_after(woke.elapsed()));
		}
	})
}

/// How long to sleep after a round of writing that took `ran`, so rounds
/// start every `POLL_INTERVAL`.
fn sleep_after(ran: Duration) -> Duration {
	POLL_INTERVAL.saturating_sub(ran)
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::logger::{LogConfig, LogName};
	use crate::test_support::{allocations_during, temp_dir};
	use std::fs;
	use std::net::Ipv4Addr;
	use std::path::Path;

	const FROM: SocketAddrV4 = SocketAddrV4::new(Ipv4Addr::new(62, 210, 163, 171), 3737);

	fn request(kind: Type, response: Option<Type>, micros: u64) -> Entry {
		Entry {
			from: FROM,
			kind,
			response,
			latency: Duration::from_micros(micros),
		}
	}

	fn logger(dir: &Path) -> Logger {
		Logger::without_stderr(LogConfig {
			name: LogName::Request,
			sync: false,
			path: Some(dir.join("request.log")),
			..LogConfig::default()
		})
		.unwrap()
	}

	#[test]
	fn lines() {
		let line = |r: Entry| r.to_string();
		assert_eq!(
			line(request(Type::Pong, None, 11)),
			"62.210.163.171:3737 PONG 2 -> none 11us"
		);
		assert_eq!(
			line(request(Type::Ping, Some(Type::Pong), 7)),
			"62.210.163.171:3737 PING 1 -> PONG 7us"
		);
		assert_eq!(
			line(request(Type::Hello, Some(Type::Hello), 1234)),
			"62.210.163.171:3737 HELLO 3 -> HELLO 1234us"
		);
	}

	#[test]
	fn a_full_queue_drops_and_says_so() {
		let (mut log, entries) = RequestLog::with_capacity(2);
		let pushed: Vec<bool> = (0..5)
			.map(|micros| log.push(request(Type::Pong, None, micros)))
			.collect();
		assert_eq!(pushed, [true, true, false, false, false]);
		// The first two made it, in order.
		let kept: Vec<u64> = entries
			.try_iter()
			.map(|r| r.latency.as_micros() as u64)
			.collect();
		assert_eq!(kept, [0, 1]);
	}

	#[test]
	fn the_thread_writes_every_entry_then_exits() {
		let dir = temp_dir("request_log_writes");
		let (mut log, entries) = RequestLog::with_capacity(16);
		let thread = spawn_writer(entries, logger(&dir), |l, entry| l.log(entry), |_| {});
		log.push(request(Type::Ping, Some(Type::Pong), 5));
		log.push(request(Type::Pong, None, 6));
		drop(log);
		thread.join().unwrap();
		let written = fs::read_to_string(dir.join("request.log")).unwrap();
		let lines: Vec<&str> = written.lines().map(|l| &l[26..]).collect();
		assert_eq!(
			lines,
			[
				"62.210.163.171:3737 PING 1 -> PONG 5us",
				"62.210.163.171:3737 PONG 2 -> none 6us"
			]
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn rounds_start_every_poll_interval() {
		let interval = POLL_INTERVAL;
		assert_eq!(sleep_after(Duration::ZERO), interval);
		assert_eq!(sleep_after(interval * 3 / 10), interval * 7 / 10);
		// A round that ran over doesn't sleep at all.
		assert_eq!(sleep_after(interval), Duration::ZERO);
		assert_eq!(sleep_after(interval * 5 / 2), Duration::ZERO);
	}

	#[test]
	fn entries_are_written_within_a_poll_interval() {
		let dir = temp_dir("request_log_polls");
		let mut log = RequestLog::start(logger(&dir), 16);
		let path = dir.join("request.log");
		let lines = || {
			fs::read_to_string(&path)
				.unwrap_or_default()
				.lines()
				.count()
		};
		for n in 1..=3 {
			log.push(request(Type::Pong, None, n));
			let pushed = Instant::now();
			while lines() < n as usize {
				assert!(pushed.elapsed() < Duration::from_secs(5), "never written");
				thread::sleep(Duration::from_millis(1));
			}
			// Generous, for slow CI machines; normally within `POLL_INTERVAL`.
			assert!(
				pushed.elapsed() < Duration::from_secs(1),
				"{:?}",
				pushed.elapsed()
			);
		}
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn pushing_does_not_allocate() {
		let dir = temp_dir("request_log_no_alloc");
		let mut log = RequestLog::start(logger(&dir), 64);
		// Warm up once, in case anything is set up lazily.
		log.push(request(Type::Pong, None, 1));
		let n = allocations_during(|| {
			for micros in 0..1000 {
				log.push(request(Type::Pong, None, micros));
			}
		});
		assert_eq!(n, 0);
		let _ = fs::remove_dir_all(dir);
	}

	/// A packet of the type `kind`, `len` bytes long.
	fn packet(kind: Type, len: usize) -> Vec<u8> {
		let mut packet: Vec<u8> = (0..len).map(|i| i as u8).collect();
		(packet[0], packet[1]) = (1, kind as u8);
		packet
	}

	/// The lines waiting in `lines`, as they'd be written.
	fn waiting(lines: &Receiver<Line>) -> Vec<String> {
		lines.try_iter().map(|line| line.to_string()).collect()
	}

	/// `line`, its latency left out.
	fn untimed(line: &str) -> String {
		let words = line.split(' ').filter(|word| {
			let number = word.strip_suffix("us").unwrap_or("x");
			!number.bytes().all(|digit| digit.is_ascii_digit())
		});
		words.collect::<Vec<_>>().join(" ")
	}

	#[test]
	fn bytes_in_hex() {
		struct Shown(Vec<u8>);
		impl fmt::Display for Shown {
			fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
				hex(&self.0, f)
			}
		}
		for len in [0, 1, 22, 63, 64, 65, 128, 300, MAX_PACKET_SIZE] {
			let bytes: Vec<u8> = (0..len).map(|i| (i * 7 % 256) as u8).collect();
			let one_by_one: String = bytes.iter().map(|byte| format!("{byte:02x}")).collect();
			assert_eq!(Shown(bytes).to_string(), one_by_one, "{len}");
		}
	}

	#[test]
	fn a_verbose_log_has_every_packet_with_its_bytes() {
		let stats = Arc::default();
		let (mut log, lines) = PacketLog::with_capacity(16, &stats);
		let now = Instant::now();
		// What came, and what became of it.
		let acted = Fate::Acted(None);
		log.came((&packet(Type::Pong, 4), Some(Type::Pong)), FROM, acted, now);
		let have = packet(Type::Have, 5);
		log.came((&have, Some(Type::Have)), FROM, Fate::Queued, now);
		log.came((b"hi", None), FROM, Fate::Dropped, now);
		log.came((b"", None), FROM, Fate::Dropped, now);
		// More than a packet may have is cut, and said.
		log.came((&[7; 9000], None), FROM, Fate::Dropped, now);
		let shown = waiting(&lines);
		assert!(shown[0].contains(" -> none ") && shown[0].contains("us data="));
		let from = "62.210.163.171:3737";
		let shown: Vec<String> = shown.iter().map(|line| untimed(line)).collect();
		assert_eq!(
			shown[..4],
			[
				format!("{from} PONG 2 -> none data=01020203"),
				format!(
					"{from} HAVE {} -> queued data=01{:02x}020304",
					Type::Have as u8,
					Type::Have as u8
				),
				format!("{from} ? 0 -> dropped data=6869"),
				format!("{from} ? 0 -> dropped data="),
			]
		);
		let cut = format!(
			"data={}+{}",
			"07".repeat(MAX_PACKET_SIZE),
			9000 - MAX_PACKET_SIZE
		);
		assert!(shown[4].ends_with(&cut), "{}", shown[4]);
		// What the reader sends back comes after what it answers, whatever
		// another thread sends meanwhile.
		let other = log.another();
		log.replies(&packet(Type::Pong, 3), FROM);
		other.sends(&packet(Type::Ping, 3), FROM);
		let ping = packet(Type::Ping, 2);
		let acted = Fate::Acted(Some(Type::Pong));
		log.came((&ping, Some(Type::Ping)), FROM, acted, now);
		log.came((&ping, Some(Type::Ping)), FROM, Fate::Dropped, now);
		let shown: Vec<String> = waiting(&lines).iter().map(|line| untimed(line)).collect();
		assert_eq!(
			shown,
			[
				format!("{from} <- PING 1 data=010102"),
				format!("{from} PING 1 -> PONG data=0101"),
				format!("{from} <- PONG 2 data=010202"),
				format!("{from} PING 1 -> dropped data=0101"),
			]
		);
		assert_eq!(stats.totals().log_dropped, 0);
	}

	#[test]
	fn of_what_a_node_serves_only_the_headers_are_logged() {
		let stats = Arc::default();
		let (mut log, lines) = PacketLog::with_capacity(1, &stats);
		let served = [
			Type::BlockFragment,
			Type::Headers,
			Type::State,
			Type::TxFragment,
			Type::Leaves,
			Type::File,
		];
		for kind in (0..=u8::MAX).filter_map(Type::from_u8) {
			log.sends(&packet(kind, MAX_PACKET_SIZE), FROM);
			let sent = waiting(&lines).remove(0);
			let data = sent.split_once(" data=").unwrap().1;
			let more = format!("+{}", MAX_PACKET_SIZE - HEADER_SIZE);
			match served.contains(&kind) {
				true => {
					let (header, rest) = data.split_at(2 * HEADER_SIZE);
					assert!(header.starts_with(&format!("01{:02x}02", kind as u8)));
					assert_eq!(rest, more, "{kind}");
				}
				false => assert_eq!(data.len(), 2 * MAX_PACKET_SIZE, "{kind}"),
			}
			// What comes is all there, so it can be sent again.
			let bytes = packet(kind, MAX_PACKET_SIZE);
			log.came((&bytes, Some(kind)), FROM, Fate::Queued, Instant::now());
			let came = waiting(&lines).remove(0);
			let data = came.split_once(" data=").unwrap().1;
			assert_eq!(data.len(), 2 * MAX_PACKET_SIZE, "{kind}");
		}
	}

	#[test]
	fn packets_a_verbose_log_has_no_room_for_are_missing_and_said_to_be() {
		let dir = temp_dir("request_log_missing");
		let stats = Arc::default();
		let (mut log, lines) = PacketLog::with_capacity(2, &stats);
		let ping = packet(Type::Ping, 2);
		for _ in 0..4 {
			log.sends(&ping, FROM);
		}
		log.another().sends(&ping, FROM);
		log.came((&ping, None), FROM, Fate::Dropped, Instant::now());
		assert_eq!(waiting(&lines).len(), 2);
		assert_eq!(log.missing.load(Relaxed), 4);
		assert_eq!(stats.totals().log_dropped, 4);
		drop(log);
		// In the log itself: once for each time some were. A queue of one,
		// filled faster than it's emptied.
		let log = PacketLog::start(logger(&dir), 1, &stats);
		for _ in 0..500 {
			log.sends(&ping, FROM);
		}
		let missing = Arc::clone(&log.missing);
		drop(log);
		let written = || fs::read_to_string(dir.join("request.log")).unwrap_or_default();
		let deadline = Instant::now() + Duration::from_secs(5);
		let count = || {
			let (mut sent, mut lost) = (0, 0);
			for line in written().lines() {
				match line[26..].strip_prefix("# ") {
					Some(said) => {
						let (n, rest) = said.split_once(' ').unwrap();
						assert_eq!(rest, "packets missing: the log fell behind");
						lost += n.parse::<u64>().unwrap();
					}
					None => sent += 1,
				}
			}
			(sent, lost)
		};
		// (The file is read as it's written: its last line may be cut.)
		while missing.load(Relaxed) > 0 || !written().ends_with("behind\n") {
			assert!(Instant::now() < deadline, "{}", written());
			thread::sleep(Duration::from_millis(5));
		}
		let (sent, lost) = count();
		assert_eq!(sent + lost, 500);
		assert!(lost > 0);
		assert_eq!(stats.totals().log_dropped, 4 + lost);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_verbose_line_s_time_is_when_the_packet_came() {
		let stats = Arc::default();
		let (mut log, lines) = PacketLog::with_capacity(2, &stats);
		let ago = Duration::from_millis(300);
		let start = Instant::now().checked_sub(ago).unwrap();
		let before = SystemTime::now();
		log.came((b"", None), FROM, Fate::Dropped, start);
		log.sends(b"", FROM);
		let after = SystemTime::now();
		let (came, sent) = (lines.recv().unwrap(), lines.recv().unwrap());
		assert!(came.at <= after - ago);
		// (The two clocks aren't read at once.)
		assert!(came.at >= before - ago - Duration::from_millis(100));
		assert!((before..=after).contains(&sent.at));
		let Way::Came(_, latency) = came.way else {
			panic!("it came")
		};
		assert!(latency >= ago);
		// And so in the file, whenever it's written.
		let dir = temp_dir("request_log_when");
		let mut log = PacketLog::start(logger(&dir), 2, &stats);
		let start = Instant::now().checked_sub(10 * ago).unwrap();
		let when = SystemTime::now() - start.elapsed();
		log.came((b"", None), FROM, Fate::Dropped, start);
		let written = || fs::read_to_string(dir.join("request.log")).unwrap_or_default();
		let deadline = Instant::now() + Duration::from_secs(5);
		while !written().ends_with('\n') {
			assert!(Instant::now() < deadline, "not written");
			thread::sleep(Duration::from_millis(5));
		}
		// (To the second, and the clocks aren't read at once.)
		let second = Duration::from_secs(1);
		let stamps = [when - second, when, when + second];
		let stamps = stamps.map(|at| format!("[{}:", crate::logger::UtcTime(at)));
		let line = written();
		assert!(stamps.iter().any(|at| line.starts_with(at)), "{line}");
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_verbose_log_does_not_allocate_where_packets_come() {
		let dir = temp_dir("request_log_verbose_no_alloc");
		let mut log = PacketLog::start(logger(&dir), 64, &Arc::default());
		let bytes = packet(Type::Have, MAX_PACKET_SIZE);
		let mut each = |n: usize| {
			for _ in 0..n {
				log.replies(&bytes, FROM);
				log.came(
					(&bytes, Some(Type::Have)),
					FROM,
					Fate::Queued,
					Instant::now(),
				);
				log.sends(&bytes, FROM);
			}
		};
		each(1);
		assert_eq!(allocations_during(|| each(1000)), 0);
		// Nor does writing it.
		let line = Line::new(
			(SystemTime::now(), Way::Sent),
			(FROM, Some(Type::Have)),
			&bytes,
			MAX_PACKET_SIZE,
		);
		let mut to = logger(&dir);
		to.log_at(line.at, &line);
		assert_eq!(allocations_during(|| to.log_at(line.at, &line)), 0);
		let _ = fs::remove_dir_all(dir);
	}
}
