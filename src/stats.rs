//! The stat log: counters the reader and timer keep, and the thread that
//! writes them out. See `docs/protocol.md`, "Logs".
//!
//! Every interval (`--stat-log-interval`, 10 seconds by default) the stat
//! thread writes what happened in that interval, and every `SUMMARY_EVERY`
//! intervals the totals since startup, under a header:
//!
//! ```text
//! Uptime: 0:01:00           Requests___Packets____AvgLatency(us)_Peers__Inbound_Seeking_SendErrors_LogDropped_Held___PeerDrops_AddrIn___AddrNew
//! [2026-12-16 03:52:30:428] 1,983      66,689     3,765.0        4      2       0       0          0          0      0         12       3
//! ---------------------------------------------------------------------------------------------------------------------------------------------
//! 10s ending 03:52:40:      25         25         243.7          4      2       0       0          0          0      0         0        0
//! ```
//!
//! The counters are atomics, so the reader and timer update them without a
//! lock, and the stat thread reads them without stopping either. A counter
//! only the reader writes is bumped with a plain load and store, as cheap as
//! an ordinary write; one that more than one thread writes uses `fetch_add`,
//! only on rare paths (errors, dropped peers). The peer table keeps its
//! connection counts here too, rather than in itself, so the stat thread
//! never takes its lock: the thread locks nothing at all.

use crate::logger::Logger;
use crate::panic_log::named_thread;
use crate::units::Count;
use std::fmt::{self, Write as _};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed};
use std::sync::{Arc, Weak};
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

/// A summary every 6 intervals: each minute, at the default interval.
pub const SUMMARY_EVERY: u32 = 6;

/// The columns, each with its width: a value is padded to its column's
/// width, with at least one space after it. The last has no padding.
const COLUMNS: [(&str, usize); 12] = [
	("Requests", 11),
	("Packets", 11),
	("AvgLatency(us)", 15),
	("Peers", 7),
	("Inbound", 8),
	("Seeking", 8),
	("SendErrors", 11),
	("LogDropped", 11),
	("Held", 7),
	("PeerDrops", 10),
	("AddrIn", 9),
	("AddrNew", 0),
];

/// The width of a line's label: the same as a log line's timestamp header,
/// `[2026-12-16 03:52:30:428] `, which a summary has instead.
const LABEL_WIDTH: usize = 26;

/// What the reader and timer count, and the peer table's connections.
/// Shared with the stat thread.
#[derive(Debug, Default)]
pub struct Counters {
	/// Reader only: every packet received, including those dropped.
	packets: AtomicU64,
	/// Reader only: packets acted on, one request-log entry each.
	requests: AtomicU64,
	/// Reader only: their latencies added up, in nanoseconds.
	latency_nanos: AtomicU64,
	/// Reader, and every thread that sends if the log is verbose:
	/// request-log lines dropped because its queue was full.
	log_dropped: AtomicU64,
	/// Reader and timer: failed sends.
	send_errors: AtomicU64,
	/// Reader and timer: error lines throttling held back.
	held: AtomicU64,
	/// Reader and timer: connections dropped, for silence or a `RESET`.
	peer_drops: AtomicU64,
	/// Reader only: addresses accepted from `ANNOUNCE`s (within each peer's
	/// rate limit).
	addr_in: AtomicU64,
	/// Reader only: of those, the ones new to the address book.
	addr_new: AtomicU64,
	/// Peer table: addresses waiting to be announced. Not in the stat log:
	/// the timer reads it, without the lock, to see whether a batch is due.
	queued_announcements: AtomicUsize,
	/// Peer table: addresses added to the address book from `PEERS` and
	/// `ANNOUNCE`s, ever. Not in the stat log: the timer reads it, without
	/// the lock, so the dialer looks again as soon as there's something new.
	learned: AtomicU64,
	/// Peer table: connected strangers. This and the next two are how many
	/// there are now, not totals. Only the table's methods change them, with
	/// its lock held, so they never race, and a plain load and store is
	/// enough. They're here, not in the table, so the stat thread can read
	/// them without the lock.
	inbound: AtomicUsize,
	/// Peer table: our outbound connections, to fixed peers and to addresses the
	/// dialer chose.
	outbound: AtomicUsize,
	/// Peer table: fixed peers we're introducing ourselves to.
	introducing: AtomicUsize,
	/// Peer table: addresses the dialer is introducing us to, and seeds. The
	/// timer reads these counts, without the lock, to see whether there's
	/// room to dial.
	dialing: AtomicUsize,
	/// Peer table: of the `outbound` ones besides seeds, those that showed
	/// they took us as a peer (see `Peers`' `took_us`). Not in the stat log:
	/// the timer reads it, without the lock, to tell when there are enough.
	accepted: AtomicUsize,
	/// Peer table: seed entries, connected or being dialed, and of those the
	/// connected ones (also counted in `outbound`). Not in the stat log: the
	/// timer reads them, without the lock, to decide when to use the seeds
	/// and when to let them go.
	seeds_active: AtomicUsize,
	seeds_connected: AtomicUsize,
}

impl Counters {
	/// Reader only: a packet received.
	pub fn packet(&self) {
		bump(&self.packets, 1);
	}

	/// Reader only: a packet acted on, `latency` after the reader woke with
	/// it.
	pub fn request(&self, latency: Duration) {
		bump(&self.requests, 1);
		bump(&self.latency_nanos, nanos(latency));
	}

	/// Any thread: a request-log line dropped, the queue being full. (The
	/// reader's alone, unless the log is verbose.)
	pub fn log_dropped(&self) {
		self.log_dropped.fetch_add(1, Relaxed);
	}

	/// Any thread: a failed send.
	pub fn send_error(&self) {
		self.send_errors.fetch_add(1, Relaxed);
	}

	/// Any thread: an error line held back by throttling.
	pub fn held(&self) {
		self.held.fetch_add(1, Relaxed);
	}

	/// Any thread: a connection dropped.
	pub fn peer_drop(&self) {
		self.peer_drops.fetch_add(1, Relaxed);
	}

	/// Reader only: an `ANNOUNCE` from which `accepted` addresses were taken,
	/// `new` of them new to the address book.
	pub fn announced(&self, accepted: usize, new: usize) {
		bump(&self.addr_in, accepted as u64);
		bump(&self.addr_new, new as u64);
	}

	/// Peer table, with its lock held: how many addresses are waiting to be
	/// announced now.
	pub fn set_queued_announcements(&self, n: usize) {
		self.queued_announcements.store(n, Relaxed);
	}

	pub fn queued_announcements(&self) -> usize {
		self.queued_announcements.load(Relaxed)
	}

	/// Peer table, with its lock held: `n` addresses were added to the
	/// address book from a `PEERS` or an `ANNOUNCE`.
	pub fn learned(&self, n: usize) {
		bump(&self.learned, n as u64);
	}

	/// How many addresses were ever added to the address book from `PEERS`
	/// and `ANNOUNCE`s: when it changes, there may be something new to dial.
	pub fn addresses_learned(&self) -> u64 {
		self.learned.load(Relaxed)
	}

	/// Peer table, at startup: the fixed peers, all to be introduced to.
	pub fn fixed_peers(&self, n: usize) {
		self.introducing.store(n, Relaxed);
	}

	/// Peer table: a stranger connected.
	pub fn inbound_connected(&self) {
		up(&self.inbound);
	}

	/// Peer table: a stranger's connection dropped.
	pub fn inbound_dropped(&self) {
		down(&self.inbound);
	}

	/// Peer table: a fixed peer we were introducing ourselves to connected.
	pub fn fixed_connected(&self) {
		down(&self.introducing);
		up(&self.outbound);
	}

	/// Peer table: a fixed peer's connection dropped; we introduce ourselves again.
	pub fn fixed_disconnected(&self) {
		down(&self.outbound);
		up(&self.introducing);
	}

	/// Peer table: an outbound connection (not to a seed) took us as a peer.
	pub fn peer_accepted(&self) {
		up(&self.accepted);
	}

	/// Peer table: one of those ended.
	pub fn accepted_ended(&self) {
		down(&self.accepted);
	}

	pub fn accepted(&self) -> usize {
		self.accepted.load(Relaxed)
	}

	/// Peer table: we started introducing ourselves to a seed.
	pub fn seed_dial_started(&self) {
		up(&self.dialing);
		up(&self.seeds_active);
	}

	/// Peer table: a seed answered; it's an outbound connection.
	pub fn seed_connected(&self) {
		down(&self.dialing);
		up(&self.outbound);
		up(&self.seeds_connected);
	}

	/// Peer table: a seed we were introducing ourselves to was given up on,
	/// or let go.
	pub fn seed_dial_ended(&self) {
		down(&self.dialing);
		down(&self.seeds_active);
	}

	/// Peer table: a connection to a seed ended (dropped, or let go).
	pub fn seed_disconnected(&self) {
		down(&self.outbound);
		down(&self.seeds_connected);
		down(&self.seeds_active);
	}

	pub fn seeds_active(&self) -> usize {
		self.seeds_active.load(Relaxed)
	}

	pub fn seeds_connected(&self) -> usize {
		self.seeds_connected.load(Relaxed)
	}

	/// Peer table: the dialer started introducing us to an address.
	pub fn dial_started(&self) {
		up(&self.dialing);
	}

	/// Peer table: a dialed address answered; it's an outbound connection.
	pub fn dial_connected(&self) {
		down(&self.dialing);
		up(&self.outbound);
	}

	/// Peer table: the dialer gave up on an address (or it was ours).
	pub fn dial_ended(&self) {
		down(&self.dialing);
	}

	/// Peer table: an outbound connection to a dialed address dropped (the
	/// dialer picks another).
	pub fn dialed_disconnected(&self) {
		down(&self.outbound);
	}

	/// The peer table's connections now. A line written while a fixed peer moves
	/// between the two fixed peer counts may be off by one, for that line only.
	pub fn connections(&self) -> Connections {
		Connections {
			inbound: self.inbound.load(Relaxed),
			outbound: self.outbound.load(Relaxed),
			introducing: self.introducing.load(Relaxed),
			dialing: self.dialing.load(Relaxed),
		}
	}

	/// The counts so far.
	pub fn totals(&self) -> Totals {
		Totals {
			packets: self.packets.load(Relaxed),
			requests: self.requests.load(Relaxed),
			latency_nanos: self.latency_nanos.load(Relaxed),
			log_dropped: self.log_dropped.load(Relaxed),
			send_errors: self.send_errors.load(Relaxed),
			held: self.held.load(Relaxed),
			peer_drops: self.peer_drops.load(Relaxed),
			addr_in: self.addr_in.load(Relaxed),
			addr_new: self.addr_new.load(Relaxed),
		}
	}
}

/// Adds `n` to a counter only one thread writes: a plain load and store, with
/// no locked instruction. Other threads may read a value a moment old, never
/// a torn one.
fn bump(counter: &AtomicU64, n: u64) {
	counter.store(counter.load(Relaxed).wrapping_add(n), Relaxed);
}

/// Adds one to a peer-table count. The table's lock keeps its writers
/// apart, so a plain load and store is enough, as in `bump`.
fn up(count: &AtomicUsize) {
	count.store(count.load(Relaxed) + 1, Relaxed);
}

/// Takes one from a peer-table count, like `up`: never below none, as a
/// count gone wrong would else wrap, and the table look full for good.
fn down(count: &AtomicUsize) {
	let n = count.load(Relaxed);
	debug_assert!(n > 0, "a count taken from below none");
	count.store(n.saturating_sub(1), Relaxed);
}

fn nanos(d: Duration) -> u64 {
	u64::try_from(d.as_nanos()).unwrap_or(u64::MAX)
}

/// The counters at one moment, or the difference between two moments.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Totals {
	pub packets: u64,
	pub requests: u64,
	pub latency_nanos: u64,
	pub log_dropped: u64,
	pub send_errors: u64,
	pub held: u64,
	pub peer_drops: u64,
	pub addr_in: u64,
	pub addr_new: u64,
}

impl std::ops::Sub for Totals {
	type Output = Self;

	fn sub(self, earlier: Self) -> Self {
		Self {
			packets: self.packets.wrapping_sub(earlier.packets),
			requests: self.requests.wrapping_sub(earlier.requests),
			latency_nanos: self.latency_nanos.wrapping_sub(earlier.latency_nanos),
			log_dropped: self.log_dropped.wrapping_sub(earlier.log_dropped),
			send_errors: self.send_errors.wrapping_sub(earlier.send_errors),
			held: self.held.wrapping_sub(earlier.held),
			peer_drops: self.peer_drops.wrapping_sub(earlier.peer_drops),
			addr_in: self.addr_in.wrapping_sub(earlier.addr_in),
			addr_new: self.addr_new.wrapping_sub(earlier.addr_new),
		}
	}
}

/// The peer table's connections at one moment.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Connections {
	/// Strangers that connected to us.
	pub inbound: usize,
	/// Fixed peers and dialed addresses we connected to.
	pub outbound: usize,
	/// Fixed peers we're introducing ourselves to.
	pub introducing: usize,
	/// Addresses the dialer is introducing us to.
	pub dialing: usize,
}

/// The stat thread: everything it needs.
pub struct StatLog {
	logger: Logger,
	/// Weak, like the timer's handle on the peer table: once the counters'
	/// owners are gone, the thread exits.
	counters: Weak<Counters>,
	interval: Duration,
}

impl StatLog {
	pub fn new(logger: Logger, counters: &Arc<Counters>, interval: Duration) -> Self {
		Self {
			logger,
			counters: Arc::downgrade(counters),
			interval,
		}
	}

	/// Starts the stat thread. It runs until the counters' owners are gone:
	/// the server with its peer table, and then the timer, at its next tick
	/// (in a node, until the process is killed).
	pub fn spawn(self) -> thread::JoinHandle<()> {
		named_thread("stat log", move || self.run())
	}

	/// A summary at once, then a line every interval, and a summary every
	/// `SUMMARY_EVERY`.
	fn run(self) {
		self.run_on(SystemTime::now, thread::sleep);
	}

	/// As `run`, by the clock `now`, sleeping with `sleep`. Each line is due
	/// at an exact multiple of the interval from the start, by the wall
	/// clock, however long writing the last one took: so time asleep (a
	/// laptop's lid shut) counts. A line after such a gap covers all of it,
	/// and says how long that was; the uptime counts it. A clock set back
	/// is gone on from as if no time had passed.
	fn run_on(mut self, mut now: impl FnMut() -> SystemTime, mut sleep: impl FnMut(Duration)) {
		let mut start = now();
		let Some((mut last, connections)) = self.read() else {
			return;
		};
		self.summary(Duration::ZERO, last, connections);
		// Intervals done.
		let mut done: u32 = 0;
		loop {
			let next = self.interval * (done + 1);
			let elapsed = loop {
				let at = now();
				let elapsed = match at.duration_since(start) {
					Ok(elapsed) if elapsed >= self.interval * done => elapsed,
					// Set back: from where the last line was.
					_ => {
						start = at - self.interval * done;
						self.interval * done
					}
				};
				if elapsed >= next {
					break elapsed;
				}
				// At most an interval: `elapsed` is at least `done`.
				sleep(next - elapsed);
			};
			let reached = (elapsed.as_nanos() / self.interval.as_nanos()) as u32;
			let Some((totals, connections)) = self.read() else {
				return;
			};
			let span = self.interval * (reached - done);
			let end = start + self.interval * reached;
			self.interval_line(span, end, totals - last, connections);
			last = totals;
			if reached / SUMMARY_EVERY > done / SUMMARY_EVERY {
				self.summary(self.interval * reached, totals, connections);
			}
			done = reached;
		}
	}

	/// The counters now, or `None` once their owners are gone. Takes no
	/// lock, and lets go of the counters again before the thread sleeps.
	fn read(&self) -> Option<(Totals, Connections)> {
		let counters = self.counters.upgrade()?;
		Some((counters.totals(), counters.connections()))
	}

	/// The header, the totals since startup (after the usual timestamp, which
	/// takes the label's place), and a line under them.
	fn summary(&mut self, uptime: Duration, totals: Totals, connections: Connections) {
		self.logger.log_no_header(Header { uptime });
		self.logger.log(Values {
			totals,
			connections,
		});
		self.logger.log_no_header(Separator);
	}

	/// What happened in the `span` ending at `end`: an interval, or more
	/// after a gap.
	fn interval_line(
		&mut self,
		span: Duration,
		end: SystemTime,
		delta: Totals,
		connections: Connections,
	) {
		let label = IntervalLabel {
			interval: span,
			end,
		};
		self.logger.log_no_header(format_args!(
			"{}{}",
			Padded(label, LABEL_WIDTH),
			Values {
				totals: delta,
				connections,
			}
		));
	}
}

/// `Uptime: 0:01:00`, padded, then the column names padded with `_`.
struct Header {
	uptime: Duration,
}

impl fmt::Display for Header {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		write!(f, "{}", Padded(Uptime(self.uptime), LABEL_WIDTH))?;
		for (name, width) in COLUMNS {
			f.write_str(name)?;
			for _ in name.len()..width {
				f.write_char('_')?;
			}
		}
		Ok(())
	}
}

/// `Uptime: 0:01:00`: hours, minutes and seconds.
struct Uptime(Duration);

impl fmt::Display for Uptime {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		let secs = self.0.as_secs();
		write!(
			f,
			"Uptime: {}:{:02}:{:02}",
			secs / 3600,
			secs / 60 % 60,
			secs % 60
		)
	}
}

/// A line of dashes as long as the header.
struct Separator;

impl fmt::Display for Separator {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		let last = COLUMNS[COLUMNS.len() - 1].0;
		let width = LABEL_WIDTH + COLUMNS.iter().map(|c| c.1).sum::<usize>() + last.len();
		for _ in 0..width {
			f.write_char('-')?;
		}
		Ok(())
	}
}

/// `10s ending 03:52:40:` (UTC).
struct IntervalLabel {
	interval: Duration,
	end: SystemTime,
}

impl fmt::Display for IntervalLabel {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		// Whole seconds, as the option allows; tests use milliseconds.
		if self.interval.subsec_nanos() == 0 {
			write!(f, "{}s", self.interval.as_secs())?;
		} else {
			write!(f, "{}ms", self.interval.as_millis())?;
		}
		let secs = self
			.end
			.duration_since(UNIX_EPOCH)
			.unwrap_or_default()
			.as_secs()
			% 86_400;
		write!(
			f,
			" ending {:02}:{:02}:{:02}:",
			secs / 3600,
			secs / 60 % 60,
			secs % 60
		)
	}
}

/// The values, each padded to its column.
struct Values {
	totals: Totals,
	connections: Connections,
}

impl fmt::Display for Values {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		let (t, c) = (self.totals, self.connections);
		let latency = AvgLatency {
			nanos: t.latency_nanos,
			requests: t.requests,
		};
		let columns: [&dyn fmt::Display; 12] = [
			&Count(t.requests),
			&Count(t.packets),
			&latency,
			&Count((c.inbound + c.outbound) as u64),
			&Count(c.inbound as u64),
			&Count((c.introducing + c.dialing) as u64),
			&Count(t.send_errors),
			&Count(t.log_dropped),
			&Count(t.held),
			&Count(t.peer_drops),
			&Count(t.addr_in),
			&Count(t.addr_new),
		];
		for (value, (_, width)) in columns.into_iter().zip(COLUMNS) {
			write!(f, "{}", Padded(value, width))?;
		}
		Ok(())
	}
}

/// The average latency in microseconds, to one decimal place (`3,765.0`),
/// or `-` if there were no requests.
struct AvgLatency {
	nanos: u64,
	requests: u64,
}

impl fmt::Display for AvgLatency {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		if self.requests == 0 {
			return f.write_str("-");
		}
		// Tenths of a microsecond, rounded.
		let tenths = (self.nanos / self.requests + 50) / 100;
		write!(f, "{}.{}", Count(tenths / 10), tenths % 10)
	}
}

/// `value`, then spaces up to `width`, but at least one (none for a width of
/// 0, the last column). Formats into a stack buffer first, to know its
/// length, so it doesn't allocate.
struct Padded<T>(T, usize);

impl<T: fmt::Display> fmt::Display for Padded<T> {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		let mut buf = StackStr::default();
		write!(buf, "{}", self.0)?;
		f.write_str(buf.as_str())?;
		if self.1 > 0 {
			for _ in 0..self.1.saturating_sub(buf.len).max(1) {
				f.write_char(' ')?;
			}
		}
		Ok(())
	}
}

/// A short string on the stack: a label or a value. Longer text is an
/// error, which never happens with these.
#[derive(Default)]
struct StackStr {
	bytes: [u8; 32],
	len: usize,
}

impl StackStr {
	fn as_str(&self) -> &str {
		// Only whole `&str`s are ever copied in.
		std::str::from_utf8(&self.bytes[..self.len]).unwrap_or_default()
	}
}

impl fmt::Write for StackStr {
	fn write_str(&mut self, s: &str) -> fmt::Result {
		let end = self.len + s.len();
		self.bytes
			.get_mut(self.len..end)
			.ok_or(fmt::Error)?
			.copy_from_slice(s.as_bytes());
		self.len = end;
		Ok(())
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::logger::{LogConfig, LogName};
	use crate::test_support::{allocations_during, temp_dir};
	use std::fs;
	use std::path::Path;

	/// Not sync, like the node's stat log (its thread is the only writer).
	/// A sync logger would take a `Mutex`, which on some platforms (macOS)
	/// allocates on its first lock.
	fn logger(dir: &Path) -> Logger {
		Logger::new(LogConfig {
			name: LogName::Stat,
			sync: false,
			path: Some(dir.join("stat.log")),
			..LogConfig::default()
		})
		.unwrap()
	}

	fn lines(dir: &Path) -> Vec<String> {
		let log = fs::read_to_string(dir.join("stat.log")).unwrap();
		log.lines().map(str::to_string).collect()
	}

	fn values(totals: Totals, connections: Connections) -> String {
		Values {
			totals,
			connections,
		}
		.to_string()
	}

	#[test]
	fn lines_line_up_under_the_header() {
		assert_eq!(
			Header {
				uptime: Duration::from_secs(60)
			}
			.to_string(),
			"Uptime: 0:01:00           Requests___Packets____AvgLatency(us)_Peers__Inbound_Seeking_SendErrors_LogDropped_Held___PeerDrops_AddrIn___AddrNew"
		);
		assert_eq!(Separator.to_string(), "-".repeat(141));
		// 4 peers, 2 of them inbound.
		let peers = Connections {
			inbound: 2,
			outbound: 2,
			..Connections::default()
		};
		let totals = Totals {
			packets: 66_689,
			requests: 1_983,
			latency_nanos: 1_983 * 3_765_000,
			addr_in: 1_204,
			addr_new: 37,
			..Totals::default()
		};
		assert_eq!(
			values(totals, peers),
			"1,983      66,689     3,765.0        4      2       0       0          0          0      0         1,204    37"
		);
		// An interval, labeled with its length and end, in UTC.
		let end = UNIX_EPOCH + Duration::from_secs(20_000 * 86_400 + 3 * 3600 + 52 * 60 + 40);
		let label = IntervalLabel {
			interval: Duration::from_secs(10),
			end,
		};
		let totals = Totals {
			packets: 25,
			requests: 25,
			latency_nanos: 25 * 243_700,
			..Totals::default()
		};
		assert_eq!(
			format!("{}{}", Padded(label, LABEL_WIDTH), values(totals, peers)),
			"10s ending 03:52:40:      25         25         243.7          4      2       0       0          0          0      0         0        0"
		);
		// No requests: no average.
		assert!(
			values(Totals::default(), peers).starts_with("0          0          -              4")
		);
	}

	#[test]
	fn values_have_thousands_separators_and_one_decimal() {
		let latency = |nanos, requests| AvgLatency { nanos, requests }.to_string();
		assert_eq!(latency(0, 0), "-");
		assert_eq!(latency(166_500, 1), "166.5");
		assert_eq!(latency(7_681_249, 1), "7,681.2");
		assert_eq!(latency(7_681_250, 1), "7,681.3");
		assert_eq!(latency(1_000, 3), "0.3");
		// A value too wide for its column still gets a space after it.
		assert_eq!(
			Padded(Count(1_234_567_890), 11).to_string(),
			"1,234,567,890 "
		);
		assert_eq!(Padded("x", 0).to_string(), "x");
		let uptime = |s| {
			Header {
				uptime: Duration::from_secs(s),
			}
			.to_string()
		};
		assert!(uptime(0).starts_with("Uptime: 0:00:00 "));
		assert!(uptime(3 * 3600 + 4 * 60 + 5).starts_with("Uptime: 3:04:05 "));
		assert!(uptime(123 * 3600).starts_with("Uptime: 123:00:00 "));
	}

	#[test]
	fn counters_add_up_and_intervals_subtract() {
		let c = Counters::default();
		c.packet();
		c.packet();
		c.request(Duration::from_micros(10));
		c.request(Duration::from_micros(20));
		c.log_dropped();
		c.send_error();
		c.held();
		c.peer_drop();
		c.announced(7, 3);
		let first = c.totals();
		assert_eq!(
			first,
			Totals {
				packets: 2,
				requests: 2,
				latency_nanos: 30_000,
				log_dropped: 1,
				send_errors: 1,
				held: 1,
				peer_drops: 1,
				addr_in: 7,
				addr_new: 3,
			}
		);
		c.packet();
		c.peer_drop();
		c.announced(2, 0);
		assert_eq!(
			c.totals() - first,
			Totals {
				packets: 1,
				peer_drops: 1,
				addr_in: 2,
				..Totals::default()
			}
		);
		// Not a column: the queue's length now.
		c.set_queued_announcements(4);
		assert_eq!(c.queued_announcements(), 4);
	}

	#[test]
	fn connections_move_between_counts() {
		let c = Counters::default();
		c.fixed_peers(3);
		c.fixed_connected();
		c.fixed_connected();
		c.inbound_connected();
		c.inbound_connected();
		assert_eq!(
			c.connections(),
			Connections {
				inbound: 2,
				outbound: 2,
				introducing: 1,
				dialing: 0,
			}
		);
		c.fixed_disconnected();
		c.inbound_dropped();
		assert_eq!(
			c.connections(),
			Connections {
				inbound: 1,
				outbound: 1,
				introducing: 2,
				dialing: 0,
			}
		);
		let peers = values(Totals::default(), c.connections());
		assert!(
			peers.contains("-              2      1       2  "),
			"{peers}"
		);
		// Dials: two start; one connects, one is given up on; the connection
		// later drops. Seeking counts dials as well as fixed peers.
		c.dial_started();
		c.dial_started();
		assert_eq!(c.connections().dialing, 2);
		let peers = values(Totals::default(), c.connections());
		assert!(
			peers.contains("-              2      1       4  "),
			"{peers}"
		);
		c.dial_connected();
		c.dial_ended();
		assert_eq!(
			c.connections(),
			Connections {
				inbound: 1,
				outbound: 2,
				introducing: 2,
				dialing: 0,
			}
		);
		c.dialed_disconnected();
		// Seeds: counted as dials while being dialed, as outbound when
		// connected, and on their own as well.
		c.seed_dial_started();
		c.seed_dial_started();
		assert_eq!((c.connections().dialing, c.seeds_active()), (2, 2));
		c.seed_connected();
		c.seed_dial_ended();
		assert_eq!(c.connections().outbound, 2);
		assert_eq!((c.seeds_active(), c.seeds_connected()), (1, 1));
		c.seed_disconnected();
		assert_eq!(c.connections().outbound, 1);
		assert_eq!((c.seeds_active(), c.seeds_connected()), (0, 0));
		assert_eq!(
			(c.connections().outbound, c.connections().introducing),
			(1, 2)
		);
	}

	#[test]
	fn writes_a_line_each_interval_and_a_summary_every_six() {
		let dir = temp_dir("stats_thread");
		let counters = Arc::new(Counters::default());
		// A fixed peer, to introduce ourselves to.
		counters.fixed_peers(1);
		// Counted before the thread starts, so in every summary.
		counters.packet();
		counters.request(Duration::from_micros(150));
		counters.send_error();
		let interval = Duration::from_millis(5);
		let stats = StatLog::new(logger(&dir), &counters, interval);
		// By a clock that each sleep moves on as far. After the seventh,
		// the counters' owners go away, and the thread ends.
		let clock = std::rc::Rc::new(std::cell::Cell::new(SystemTime::now()));
		let (moved, mut owner, mut sleeps) = (clock.clone(), Some(counters), 0);
		stats.run_on(
			move || clock.get(),
			move |d| {
				sleeps += 1;
				moved.set(moved.get() + d);
				if sleeps == SUMMARY_EVERY + 1 {
					drop(owner.take());
				}
			},
		);
		let lines = lines(&dir);
		assert_eq!(lines.len(), 2 * 3 + SUMMARY_EVERY as usize);
		let header = Header {
			uptime: Duration::ZERO,
		}
		.to_string();
		let peers = Connections {
			introducing: 1,
			..Connections::default()
		};
		let summary = values(
			Totals {
				packets: 1,
				requests: 1,
				latency_nanos: 150_000,
				send_errors: 1,
				..Totals::default()
			},
			peers,
		);
		let quiet = values(Totals::default(), peers);
		// A summary at once, six intervals with nothing new, then a summary
		// with the same totals. (30 ms of uptime shows as 0:00:00.)
		assert_eq!(lines[0], header);
		assert_eq!(lines[1][LABEL_WIDTH..], summary);
		assert_eq!(lines[2], Separator.to_string());
		for line in &lines[3..9] {
			assert!(line.starts_with("5ms ending "), "{line}");
			assert_eq!(line[LABEL_WIDTH..], quiet);
		}
		assert_eq!(lines[9], header);
		assert_eq!(lines[10][LABEL_WIDTH..], summary);
		assert_eq!(lines[11], Separator.to_string());
		let _ = fs::remove_dir_all(dir);
	}

	/// The thread itself: it writes lines until the counters' owners go,
	/// and then ends. (However late it's woken: a line then covers all the
	/// intervals since the last.)
	#[test]
	fn the_thread_writes_until_its_counters_go() {
		let dir = temp_dir("stats_thread_ends");
		let counters = Arc::new(Counters::default());
		let interval = Duration::from_millis(5);
		let thread = StatLog::new(logger(&dir), &counters, interval).spawn();
		while lines(&dir).len() < 5 {
			thread::sleep(Duration::from_millis(1));
		}
		drop(counters);
		thread.join().unwrap();
		let lines = lines(&dir);
		assert!(lines[0].starts_with("Uptime: 0:00:00"));
		// If it's woken late, there may be a summary among them, or a line of
		// whole seconds.
		let mut spans = 0;
		for line in &lines[3..] {
			let Some((span, _)) = line.split_once(" ending ") else {
				continue;
			};
			let (count, each) = match span.strip_suffix("ms") {
				Some(count) => (count, 1),
				None => (span.strip_suffix('s').unwrap(), 1000),
			};
			let ms = count.parse::<u128>().unwrap() * each;
			assert!(ms > 0 && ms.is_multiple_of(5), "{line}");
			spans += 1;
		}
		assert!(spans > 0, "{lines:?}");
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn time_asleep_is_counted_and_a_clock_set_back_gone_on_from() {
		use std::cell::Cell;
		use std::rc::Rc;
		let dir = temp_dir("stats_asleep");
		let interval = Duration::from_secs(10);
		let mut owner = Some(Arc::new(Counters::default()));
		let stats = StatLog::new(logger(&dir), owner.as_ref().unwrap(), interval);
		// 00:00:00 UTC. Each sleep moves the clock on as far, and some
		// besides.
		let clock = Rc::new(Cell::new(UNIX_EPOCH + Duration::from_secs(1_798_070_400)));
		let (moved, mut sleeps) = (Rc::clone(&clock), 0);
		let sleep = move |d: Duration| {
			sleeps += 1;
			let mut at = moved.get() + d;
			match sleeps {
				// Asleep for an hour and 3 s, in the third interval.
				3 => at += Duration::from_secs(3603),
				// Then set back by 15 s.
				4 => at -= Duration::from_secs(15),
				// The counters' owners go: the thread ends.
				9 => drop(owner.take()),
				_ => {}
			}
			moved.set(at);
		};
		stats.run_on(move || clock.get(), sleep);
		let labels: Vec<String> = lines(&dir)
			.iter()
			.filter(|l| l.contains(" ending ") || l.starts_with("Uptime"))
			.map(|l| l[..LABEL_WIDTH].trim_end().to_string())
			.collect();
		assert_eq!(
			labels,
			[
				"Uptime: 0:00:00",
				"10s ending 00:00:10:",
				"10s ending 00:00:20:",
				// The hour asleep: one line, and the uptime counts it.
				"3610s ending 01:00:30:",
				"Uptime: 1:00:30",
				// Set back to 01:00:25: on from the last line, at 01:00:35.
				"10s ending 01:00:35:",
				"10s ending 01:00:45:",
				"10s ending 01:00:55:",
				"Uptime: 1:01:00",
				"10s ending 01:01:05:",
			]
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn writing_lines_does_not_allocate() {
		let dir = temp_dir("stats_no_alloc");
		let counters = Arc::new(Counters::default());
		let mut stats = StatLog::new(logger(&dir), &counters, Duration::from_secs(10));
		let n = allocations_during(|| {
			for i in 0..10u64 {
				counters.packet();
				counters.request(Duration::from_micros(i));
				counters.inbound_connected();
				let (totals, connections) = stats.read().unwrap();
				let span = Duration::from_secs(10 + 3600 * i);
				stats.interval_line(span, SystemTime::now(), totals, connections);
				stats.summary(Duration::from_secs(i), totals, connections);
			}
		});
		assert_eq!(n, 0);
		let _ = fs::remove_dir_all(dir);
	}
}
