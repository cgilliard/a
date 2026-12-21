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

use crate::logger::Logger;
use crate::packet::Type;
use std::fmt;
use std::net::SocketAddrV4;
use std::sync::mpsc::{self, Receiver, SyncSender, TryRecvError};
use std::thread;
use std::time::{Duration, Instant};

/// How often the request-log thread wakes to write what's queued.
pub const POLL_INTERVAL: Duration = Duration::from_millis(100);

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
	/// Entries dropped because the queue was full. Only the reader counts
	/// them, so it's a plain number; it'll be reported through the stat log.
	dropped: u64,
}

impl RequestLog {
	/// Starts the request-log thread, writing to `logger`. The queue holds
	/// `capacity` entries, allocated here, once. The thread exits when this
	/// `RequestLog` is dropped (within `POLL_INTERVAL`), after writing what's
	/// left in the queue.
	pub fn start(logger: Logger, capacity: usize) -> Self {
		let (log, entries) = Self::with_capacity(capacity);
		spawn_writer(entries, logger);
		log
	}

	/// The queue, without a thread reading it.
	fn with_capacity(capacity: usize) -> (Self, Receiver<Entry>) {
		let (queue, entries) = mpsc::sync_channel(capacity);
		(Self { queue, dropped: 0 }, entries)
	}

	/// Hands `entry` to the request-log thread without waiting. If the
	/// queue is full, the entry is dropped and counted. A few atomic
	/// operations: no allocation, no lock, no system call, since the thread
	/// polls rather than waiting to be woken.
	pub fn push(&mut self, entry: Entry) {
		if self.queue.try_send(entry).is_err() {
			self.dropped += 1;
		}
	}

	/// Entries dropped so far because the queue was full.
	pub fn dropped(&self) -> u64 {
		self.dropped
	}
}

fn spawn_writer(entries: Receiver<Entry>, mut logger: Logger) -> thread::JoinHandle<()> {
	thread::spawn(move || {
		loop {
			let woke = Instant::now();
			// Everything queued; `try_recv` never waits, so the reader never
			// has to wake this thread.
			loop {
				match entries.try_recv() {
					Ok(entry) => logger.log(entry),
					Err(TryRecvError::Empty) => break,
					// The reader's end is gone, and the queue is empty.
					Err(TryRecvError::Disconnected) => return,
				}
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
	fn a_full_queue_drops_and_counts() {
		let (mut log, entries) = RequestLog::with_capacity(2);
		for micros in 0..5 {
			log.push(request(Type::Pong, None, micros));
		}
		assert_eq!(log.dropped(), 3);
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
		let thread = spawn_writer(entries, logger(&dir));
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
		let ms = Duration::from_millis;
		assert_eq!(sleep_after(ms(0)), ms(100));
		assert_eq!(sleep_after(ms(30)), ms(70));
		// A round that ran over doesn't sleep at all.
		assert_eq!(sleep_after(ms(100)), ms(0));
		assert_eq!(sleep_after(ms(250)), ms(0));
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
			// Generous, for slow CI machines; normally within 100 ms.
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
}
