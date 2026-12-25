use crate::error::{Code, Error};
use crate::platform;
use std::ffi::{OsStr, OsString};
use std::fmt::{self, Write as _};
use std::fs::File;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

/// Which of the node's logs a logger writes. Its errors name it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LogName {
	Main,
	Request,
	Stat,
}

impl LogName {
	/// The file's name in the logs directory, e.g. `main.log`.
	pub fn file_name(self) -> &'static str {
		match self {
			LogName::Main => "main.log",
			LogName::Request => "request.log",
			LogName::Stat => "stat.log",
		}
	}
}

impl fmt::Display for LogName {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		f.write_str(match self {
			LogName::Main => "main log",
			LogName::Request => "request log",
			LogName::Stat => "stat log",
		})
	}
}

/// Options for a [`Logger`].
#[derive(Clone, Debug)]
pub struct LogConfig {
	/// Which log this is, for error messages.
	pub name: LogName,
	/// Whether the logger can be shared between threads with
	/// [`Logger::try_clone`]. A sync logger takes a lock on every write; a
	/// non-sync logger has a single owner and writes without locking.
	pub sync: bool,
	/// File to append to, created if it doesn't exist. `None` logs to stdout.
	pub path: Option<PathBuf>,
	/// Rotate the log file once this long has passed since the logger was
	/// created, and after that since the last rotation. Ignored when logging
	/// to stdout.
	pub max_age: Duration,
	/// Rotate the log file before a line would make it larger than this many
	/// bytes. A single line longer than this still goes into the file whole.
	/// Ignored when logging to stdout.
	pub max_size: u64,
}

impl LogConfig {
	pub const DEFAULT_MAX_AGE: Duration = Duration::from_secs(60 * 60);
	pub const DEFAULT_MAX_SIZE: u64 = 1024 * 1024;
}

impl Default for LogConfig {
	fn default() -> Self {
		Self {
			name: LogName::Main,
			sync: true,
			path: None,
			max_age: Self::DEFAULT_MAX_AGE,
			max_size: Self::DEFAULT_MAX_SIZE,
		}
	}
}

type Writer = Box<dyn Write + Send>;

/// The log output that isn't stderr.
enum Main {
	File(LogFile),
	/// Stdout, or a test buffer. Never rotated.
	Other(Writer),
}

/// Where lines go: the log output (file or stdout), plus stderr for
/// `log_all`.
struct Writers {
	main: Main,
	stderr: Writer,
}

impl Writers {
	/// Writes `line` to the log, and `stderr_line` (usually the same line)
	/// to stderr if there is one.
	fn write(&mut self, line: &[u8], stderr_line: Option<&[u8]>) {
		match &mut self.main {
			Main::File(file) => {
				if let Err(e) = file.rotate_if_due(line.len()) {
					// Rare path, so allocating here is fine.
					let msg = format!(
						"[{}] log rotation failed: {e}\n",
						Timestamp(SystemTime::now())
					);
					file.write(msg.as_bytes());
					write_line(self.stderr.as_mut(), msg.as_bytes());
					file.retry_rotation_later();
				}
				file.write(line);
			}
			Main::Other(out) => write_line(out.as_mut(), line),
		}
		if let Some(stderr_line) = stderr_line {
			write_line(self.stderr.as_mut(), stderr_line);
		}
	}
}

/// A log file that rotates by size and age. Rotation renames the file, e.g.
/// `request.log` to `request.<UTC time of rotation>.log`, and starts a new
/// file at `path`.
struct LogFile {
	name: LogName,
	file: File,
	path: PathBuf,
	archive: ArchiveName,
	max_size: u64,
	max_age: Duration,
	/// Bytes in the current file.
	size: u64,
	/// When the logger was created, or the last rotation: by the wall
	/// clock, so time asleep (a laptop's lid shut) counts toward `max_age`.
	started: SystemTime,
	/// Unit tests only: makes every rotation fail with permission denied,
	/// without touching the filesystem.
	#[cfg(test)]
	fail_rotations: bool,
}

impl LogFile {
	fn open(name: LogName, path: PathBuf, max_size: u64, max_age: Duration) -> Result<Self, Error> {
		let file = open_log_file(name, &path)?;
		// An existing file is appended to, and counts toward max_size.
		let size = file.metadata().map(|m| m.len()).unwrap_or(0);
		let archive = ArchiveName::new(&path);
		Ok(Self {
			name,
			file,
			path,
			archive,
			max_size,
			max_age,
			size,
			started: SystemTime::now(),
			#[cfg(test)]
			fail_rotations: false,
		})
	}

	/// The normal path: one write system call, no allocation, no locks.
	fn write(&mut self, line: &[u8]) {
		write_line(&mut self.file, line);
		self.size += line.len() as u64;
	}

	/// Rotates first if writing `next_line_len` more bytes would go over
	/// `max_size`, or `max_age` has passed since the logger was created or
	/// last rotated. An empty file is never rotated, so there are no empty
	/// archives.
	fn rotate_if_due(&mut self, next_line_len: usize) -> Result<(), Error> {
		let due = self.size > 0
			&& (self.size + next_line_len as u64 > self.max_size || self.age() >= self.max_age);
		if !due {
			return Ok(());
		}
		self.rotate()?;
		self.restart_limits();
		Ok(())
	}

	/// After a failed rotation, keep writing to the current file and try again
	/// after another `max_size` bytes or `max_age`, rather than on every line.
	fn retry_rotation_later(&mut self) {
		self.restart_limits();
	}

	fn restart_limits(&mut self) {
		self.size = 0;
		self.started = SystemTime::now();
	}

	/// How long since the logger was created or last rotated. If the clock
	/// was set back past then, the age begins again from now, rather than
	/// waiting for the clock to come back.
	fn age(&mut self) -> Duration {
		let now = SystemTime::now();
		now.duration_since(self.started).unwrap_or_else(|_| {
			self.started = now;
			Duration::ZERO
		})
	}

	/// A few system calls: `stat` per archive name tried, `rename`, `open`,
	/// `close`. Doesn't allocate unless rotation fails, on every platform, for
	/// paths of up to about 250 characters (see `platform`).
	fn rotate(&mut self) -> Result<(), Error> {
		#[cfg(test)]
		if self.fail_rotations {
			return Err(rotate_error(
				self.name,
				&io::ErrorKind::PermissionDenied.into(),
			));
		}
		let archive = self.archive.set(SystemTime::now());
		match platform::rename(&self.path, archive) {
			Ok(()) => {}
			// Someone removed or moved the file; just start a new one.
			Err(e) if e.kind() == io::ErrorKind::NotFound => {}
			Err(e) => return Err(rotate_error(self.name, &e)),
		}
		// If this fails, we keep writing to the old file under its new name.
		self.file = open_log_file(self.name, &self.path)?;
		Ok(())
	}
}

fn rotate_error(name: LogName, e: &io::Error) -> Error {
	Error::new(match e.kind() {
		io::ErrorKind::PermissionDenied => Code::LogRotatePermissionDenied(name),
		kind => Code::UnknownIOError {
			kind,
			errno: e.raw_os_error(),
		},
	})
}

/// Room for what an archive name adds to the log path:
/// `.YYYY-MM-DD_HH-MM-SS-mmm` (24 bytes) plus a `.N` collision counter (at
/// most 11 bytes).
const ARCHIVE_SUFFIX_BYTES: usize = 48;

/// Builds archive names in a reusable buffer, so rotating doesn't allocate.
struct ArchiveName {
	/// The log path without its extension, e.g. `/var/log/request`.
	base: PathBuf,
	/// The extension without its dot, e.g. `log`, if there is one.
	ext: Option<OsString>,
	/// The latest name. Created with room for the longest possible name.
	path: PathBuf,
}

impl ArchiveName {
	/// Allocates once, up front.
	fn new(log_path: &Path) -> Self {
		Self {
			base: log_path.with_extension(""),
			ext: log_path
				.extension()
				.filter(|ext| !ext.is_empty())
				.map(OsStr::to_os_string),
			path: PathBuf::with_capacity(log_path.as_os_str().len() + ARCHIVE_SUFFIX_BYTES),
		}
	}

	/// Returns `<base>.YYYY-MM-DD_HH-MM-SS-mmm.<ext>` (UTC, no `:` so it's
	/// valid on Windows), e.g. `request.2026-12-18_05-24-55-993.log`. If that
	/// name is taken, adds `.1`, `.2`, ... before the extension. Doesn't
	/// allocate.
	fn set(&mut self, now: SystemTime) -> &Path {
		let t = DateTime::from(now);
		let mut stamp: LineBuf<ARCHIVE_SUFFIX_BYTES> = LineBuf::new();
		let _ = write!(
			stamp,
			".{:04}-{:02}-{:02}_{:02}-{:02}-{:02}-{:03}",
			t.year, t.month, t.day, t.hour, t.minute, t.second, t.millis
		);
		let mut n: u32 = 0;
		loop {
			let name = self.path.as_mut_os_string();
			name.clear();
			name.push(&self.base);
			name.push(stamp.as_str());
			if n > 0 {
				let mut counter: LineBuf<ARCHIVE_SUFFIX_BYTES> = LineBuf::new();
				let _ = write!(counter, ".{n}");
				name.push(counter.as_str());
			}
			if let Some(ext) = &self.ext {
				name.push(".");
				name.push(ext);
			}
			if !platform::exists(&self.path) {
				return &self.path;
			}
			n += 1;
		}
	}
}

enum Output {
	/// Only this logger can reach the writers, so no lock is needed.
	Owned(Writers),
	/// Shared with clones (possibly on other threads); writes take the lock.
	/// `log_all` writes both outputs under one lock, so lines appear in the
	/// same order in each.
	Shared(Arc<Mutex<Writers>>),
}

/// Writes timestamped lines: `[2026-12-18 05:24:55:993] <message>`.
///
/// Timestamps are UTC. Each line is written with a single `write_all`, so
/// lines from different threads never interleave.
pub struct Logger {
	out: Output,
	/// Whether `log_all_warning` may color stderr.
	color: bool,
}

impl Logger {
	/// Creates a logger writing to `config.path`, or to stdout if it's `None`.
	///
	/// Fails if the log file can't be opened: `LogDirNotFound`,
	/// `LogFilePermissionDenied`, `LogFileIsDirectory`, or `UnknownIOError`.
	pub fn new(config: LogConfig) -> Result<Self, Error> {
		Self::with_stderr(config, Box::new(io::stderr()))
	}

	/// Unit tests only: like `new`, but what would go to stderr is thrown
	/// away, so tests don't fill the terminal.
	#[cfg(test)]
	pub(crate) fn without_stderr(config: LogConfig) -> Result<Self, Error> {
		Self::with_stderr(config, Box::new(io::sink()))
	}

	fn with_stderr(config: LogConfig, stderr: Writer) -> Result<Self, Error> {
		let main = match config.path {
			Some(path) => Main::File(LogFile::open(
				config.name,
				path,
				config.max_size,
				config.max_age,
			)?),
			None => Main::Other(Box::new(io::stdout())),
		};
		let mut logger = Self::with_main(config.sync, main, stderr);
		logger.color = color_allowed(std::env::var_os("NO_COLOR").as_deref());
		Ok(logger)
	}

	fn with_main(sync: bool, main: Main, stderr: Writer) -> Self {
		let writers = Writers { main, stderr };
		let out = if sync {
			Output::Shared(Arc::new(Mutex::new(writers)))
		} else {
			Output::Owned(writers)
		};
		Self { out, color: false }
	}

	/// Returns another logger writing to the same output, e.g. to move to
	/// another thread. Fails with `LoggerNotSync` unless created with
	/// `LogConfig { sync: true, .. }`.
	pub fn try_clone(&self) -> Result<Self, Error> {
		match &self.out {
			Output::Shared(out) => Ok(Self {
				out: Output::Shared(Arc::clone(out)),
				color: self.color,
			}),
			Output::Owned(_) => Err(Error::new(Code::LoggerNotSync)),
		}
	}

	/// Writes one log line stamped with the current time.
	///
	/// Write failures (e.g. disk full, stdout closed) are ignored, so logging
	/// can never take down the caller.
	pub fn log(&mut self, msg: impl fmt::Display) {
		self.log_at(SystemTime::now(), msg);
	}

	/// Writes one log line stamped with `time` instead of the current time,
	/// for when the caller already has a timestamp. Failures are ignored, as
	/// with [`log`](Self::log).
	pub fn log_at(&mut self, time: SystemTime, msg: impl fmt::Display) {
		self.write(Some(time), msg, false);
	}

	/// Like [`log`](Self::log), but also writes the line to stderr, e.g. for
	/// messages an operator should see even when logging to a file. Both
	/// copies get the same timestamp. With no `path` configured, the line
	/// goes to both stdout and stderr.
	pub fn log_all(&mut self, msg: impl fmt::Display) {
		self.log_all_at(SystemTime::now(), msg);
	}

	/// Like [`log_at`](Self::log_at), but also writes the line to stderr.
	pub fn log_all_at(&mut self, time: SystemTime, msg: impl fmt::Display) {
		self.write(Some(time), msg, true);
	}

	/// Writes `msg` as a line without the `[timestamp] ` header, e.g. for a
	/// separator or a warning that should stand out.
	pub fn log_no_header(&mut self, msg: impl fmt::Display) {
		self.write(None, msg, false);
	}

	/// Like [`log_no_header`](Self::log_no_header), but also writes the line
	/// to stderr.
	pub fn log_all_no_header(&mut self, msg: impl fmt::Display) {
		self.write(None, msg, true);
	}

	fn write(&mut self, time: Option<SystemTime>, msg: impl fmt::Display, also_stderr: bool) {
		let mut line: LineBuf = LineBuf::new();
		// Writing into a LineBuf never fails. If `msg`'s Display impl returns
		// an error, the line is cut short at that point.
		let _ = match time {
			Some(time) => writeln!(line, "[{}] {msg}", Timestamp(time)),
			None => writeln!(line, "{msg}"),
		};
		let line = line.as_bytes();
		self.write_line(line, also_stderr.then_some(line));
	}

	/// Writes `WARNING: <msg>` without a header, to the log and stderr. On
	/// stderr, `WARNING` is red, unless the `NO_COLOR` environment variable
	/// is set (to anything but an empty string; see <https://no-color.org>).
	/// The log file always gets plain text, since color codes would show up
	/// there as stray characters.
	pub fn log_all_warning(&mut self, msg: impl fmt::Display) {
		let mut plain: LineBuf = LineBuf::new();
		let _ = writeln!(plain, "WARNING: {msg}");
		if !self.color {
			self.write_line(plain.as_bytes(), Some(plain.as_bytes()));
			return;
		}
		let mut red: LineBuf = LineBuf::new();
		let _ = writeln!(red, "{RED}WARNING{RESET}: {msg}");
		self.write_line(plain.as_bytes(), Some(red.as_bytes()));
	}

	fn write_line(&mut self, line: &[u8], stderr_line: Option<&[u8]>) {
		match &mut self.out {
			Output::Owned(writers) => writers.write(line, stderr_line),
			Output::Shared(writers) => {
				// A panic on another thread mid-write shouldn't stop all logging.
				let mut writers = writers.lock().unwrap_or_else(|e| e.into_inner());
				writers.write(line, stderr_line);
			}
		}
	}
}

/// How often each kind of recurring error may be logged; see `Throttle`.
pub const ERROR_INTERVAL: Duration = Duration::from_secs(60);

/// Lets a recurring log message through at most once per interval, and
/// counts the ones it holds back, so a burst of errors (or someone causing
/// them on purpose) can't flood the log. One per kind of message, owned by
/// the thread that logs it, so it needs no lock or atomics.
pub struct Throttle {
	interval: Duration,
	last: Option<Instant>,
	held_back: u64,
}

impl Throttle {
	pub const fn new(interval: Duration) -> Self {
		Self {
			interval,
			last: None,
			held_back: 0,
		}
	}

	/// Whether to log an occurrence at `now`. If so, returns how many were
	/// held back since the last one logged, to mention with it (see
	/// `HeldBack`); if not, counts this one. Check this before building the
	/// message (e.g. an `Error`, which can allocate), so held-back
	/// occurrences cost nothing.
	pub fn check(&mut self, now: Instant) -> Option<HeldBack> {
		if self
			.last
			.is_some_and(|t| now.saturating_duration_since(t) < self.interval)
		{
			self.held_back += 1;
			return None;
		}
		self.last = Some(now);
		Some(HeldBack(std::mem::take(&mut self.held_back)))
	}
}

/// How many occurrences a `Throttle` held back, for the end of a log line:
/// nothing if none, else ` (1,234 more not logged)`.
pub struct HeldBack(pub u64);

impl fmt::Display for HeldBack {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self.0 {
			0 => Ok(()),
			n => write!(f, " ({} more not logged)", crate::units::Count(n)),
		}
	}
}

/// Terminal escape codes: red text, and back to normal.
const RED: &str = "\x1b[31m";
const RESET: &str = "\x1b[0m";

/// Whether to use color, given the `NO_COLOR` environment variable: yes,
/// unless it's set to something other than an empty string.
fn color_allowed(no_color: Option<&std::ffi::OsStr>) -> bool {
	no_color.is_none_or(|v| v.is_empty())
}

/// How many bytes of a log line are formatted on the stack. A longer line
/// moves to the heap, so it's still logged in full.
const LINE_STACK_BYTES: usize = 8 * 1024;

/// Text built in an `N`-byte stack buffer, so formatting doesn't allocate.
/// Used for log lines (the default size) and archive file names.
struct LineBuf<const N: usize = LINE_STACK_BYTES> {
	/// The text so far is `stack[..len]`. Zeroed on every log call: tens of
	/// nanoseconds, against about a microsecond to write the line, and it
	/// keeps this free of `unsafe`.
	stack: [u8; N],
	len: usize,
	/// Holds the whole text once it outgrows `stack`.
	heap: Option<Vec<u8>>,
}

impl<const N: usize> LineBuf<N> {
	fn new() -> Self {
		Self {
			stack: [0; N],
			len: 0,
			heap: None,
		}
	}

	fn as_bytes(&self) -> &[u8] {
		match &self.heap {
			Some(heap) => heap,
			None => self.stack_bytes(),
		}
	}

	fn as_str(&self) -> &str {
		// Only whole `&str`s are ever written, so this is always valid UTF-8.
		std::str::from_utf8(self.as_bytes()).unwrap_or_default()
	}

	fn stack_bytes(&self) -> &[u8] {
		&self.stack[..self.len]
	}
}

impl<const N: usize> fmt::Write for LineBuf<N> {
	fn write_str(&mut self, s: &str) -> fmt::Result {
		let s = s.as_bytes();
		if let Some(heap) = &mut self.heap {
			heap.extend_from_slice(s);
		} else if self.len + s.len() <= N {
			self.stack[self.len..self.len + s.len()].copy_from_slice(s);
			self.len += s.len();
		} else {
			let mut heap = Vec::with_capacity(2 * (self.len + s.len()));
			heap.extend_from_slice(self.stack_bytes());
			heap.extend_from_slice(s);
			self.heap = Some(heap);
		}
		Ok(())
	}
}

pub fn open_log_file(name: LogName, path: &Path) -> Result<File, Error> {
	platform::open_append(path).map_err(|e| {
		Error::new(match e.kind() {
			io::ErrorKind::NotFound => Code::LogDirNotFound(name),
			io::ErrorKind::PermissionDenied => Code::LogFilePermissionDenied(name),
			io::ErrorKind::IsADirectory => Code::LogFileIsDirectory(name),
			kind => Code::UnknownIOError {
				kind,
				errno: e.raw_os_error(),
			},
		})
	})
}

/// The main log's line for a panic on `thread`, `message` being std's, which
/// says where: on one line, like every other.
pub fn panic_line(time: SystemTime, thread: &str, message: &str) -> String {
	let message = message.replace('\n', " ");
	format!(
		"[{}] PANIC in thread '{thread}': {message}\n",
		Timestamp(time)
	)
}

/// No `flush`: a `File` and stderr are unbuffered, and stdout flushes at each
/// newline. Flushing would only take std's stdout/stderr lock a second time.
/// A buffered writer would need a flush added here.
fn write_line(out: &mut dyn Write, line: &[u8]) {
	let _ = out.write_all(line);
}

/// Displays as `YYYY-MM-DD HH:MM:SS` in UTC (no milliseconds, unlike log
/// line headers), without allocating.
pub struct UtcTime(pub SystemTime);

impl fmt::Display for UtcTime {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		let t = DateTime::from(self.0);
		write!(
			f,
			"{:04}-{:02}-{:02} {:02}:{:02}:{:02}",
			t.year, t.month, t.day, t.hour, t.minute, t.second
		)
	}
}

/// Displays as `YYYY-MM-DD HH:MM:SS:mmm` in UTC, without allocating.
struct Timestamp(SystemTime);

impl fmt::Display for Timestamp {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		let t = DateTime::from(self.0);
		write!(
			f,
			"{:04}-{:02}-{:02} {:02}:{:02}:{:02}:{:03}",
			t.year, t.month, t.day, t.hour, t.minute, t.second, t.millis
		)
	}
}

/// A UTC calendar date and time, split into fields.
struct DateTime {
	year: u64,
	month: u64,
	day: u64,
	hour: u64,
	minute: u64,
	second: u64,
	millis: u32,
}

impl From<SystemTime> for DateTime {
	fn from(t: SystemTime) -> Self {
		// A clock set before 1970 is clamped to the epoch.
		let since_epoch = t.duration_since(UNIX_EPOCH).unwrap_or_default();
		let secs = since_epoch.as_secs();
		let (year, month, day) = civil_from_days(secs / 86_400);
		let rem = secs % 86_400;
		Self {
			year,
			month,
			day,
			hour: rem / 3600,
			minute: rem % 3600 / 60,
			second: rem % 60,
			millis: since_epoch.subsec_millis(),
		}
	}
}

/// Converts days since 1970-01-01 to (year, month, day) in the proleptic
/// Gregorian calendar. Howard Hinnant's `civil_from_days` algorithm:
/// https://howardhinnant.github.io/date_algorithms.html#civil_from_days
fn civil_from_days(days: u64) -> (u64, u64, u64) {
	let z = days + 719_468; // shift the epoch to 0000-03-01
	let era = z / 146_097; // 400-year eras
	let doe = z - era * 146_097; // day of era [0, 146096]
	let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365; // [0, 399]
	let doy = doe - (365 * yoe + yoe / 4 - yoe / 100); // day of year, from March [0, 365]
	let mp = (5 * doy + 2) / 153; // month, from March [0, 11]
	let day = doy - (153 * mp + 2) / 5 + 1;
	let month = if mp < 10 { mp + 3 } else { mp - 9 };
	let year = era * 400 + yoe + u64::from(month <= 2);
	(year, month, day)
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::{allocations_during, temp_dir};
	use std::fs;
	use std::thread;
	use std::time::Duration;

	/// A writer the test can read back after the logger has written to it.
	#[derive(Clone, Default)]
	struct Buffer(Arc<Mutex<Vec<u8>>>);

	impl Write for Buffer {
		fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
			self.0.lock().unwrap().write(buf)
		}
		fn flush(&mut self) -> io::Result<()> {
			Ok(())
		}
	}

	impl Buffer {
		fn contents(&self) -> String {
			String::from_utf8(self.0.lock().unwrap().clone()).unwrap()
		}
	}

	/// A logger whose main output is a readable buffer; stderr is discarded.
	fn to_buffer(sync: bool) -> (Logger, Buffer) {
		let (logger, main, _) = to_buffers(sync);
		(logger, main)
	}

	/// A logger whose main output and stderr are both readable buffers.
	fn to_buffers(sync: bool) -> (Logger, Buffer, Buffer) {
		let main = Buffer::default();
		let stderr = Buffer::default();
		let logger = Logger::with_main(
			sync,
			Main::Other(Box::new(main.clone())),
			Box::new(stderr.clone()),
		);
		(logger, main, stderr)
	}

	fn file_config(path: PathBuf) -> LogConfig {
		LogConfig {
			path: Some(path),
			..LogConfig::default()
		}
	}

	fn open_err(config: LogConfig) -> Code {
		match Logger::new(config) {
			Ok(_) => panic!("expected opening the log file to fail"),
			Err(e) => e.code().clone(),
		}
	}

	fn at(secs: u64, millis: u64) -> SystemTime {
		UNIX_EPOCH + Duration::from_secs(secs) + Duration::from_millis(millis)
	}

	fn timestamp(t: SystemTime) -> String {
		Timestamp(t).to_string()
	}

	/// A logger that discards everything, so only the logger's own
	/// allocations are counted.
	fn to_sink(sync: bool) -> Logger {
		Logger::with_main(
			sync,
			Main::Other(Box::new(io::sink())),
			Box::new(io::sink()),
		)
	}

	#[test]
	fn formats_timestamps() {
		assert_eq!(timestamp(at(0, 0)), "1970-01-01 00:00:00:000");
		assert_eq!(timestamp(at(1_797_571_495, 993)), "2026-12-18 05:24:55:993");
		assert_eq!(timestamp(at(1_709_251_199, 999)), "2024-02-29 23:59:59:999");
		assert_eq!(timestamp(at(946_684_799, 7)), "1999-12-31 23:59:59:007");
		assert_eq!(timestamp(at(946_684_800, 0)), "2000-01-01 00:00:00:000");
		// 2100 is not a leap year, so Feb 28 is followed by Mar 1.
		assert_eq!(timestamp(at(4_107_542_400, 0)), "2100-03-01 00:00:00:000");
		assert_eq!(timestamp(at(4_107_456_000, 0)), "2100-02-28 00:00:00:000");
	}

	#[test]
	fn clock_before_epoch_is_clamped() {
		let before = UNIX_EPOCH - Duration::from_secs(10);
		assert_eq!(timestamp(before), "1970-01-01 00:00:00:000");
	}

	#[test]
	fn default_config_is_sync_stdout() {
		let config = LogConfig::default();
		assert!(config.sync);
		assert_eq!(config.path, None);
		assert_eq!(config.max_age, Duration::from_secs(3600));
		assert_eq!(config.max_size, 1024 * 1024);
		assert!(Logger::new(config).is_ok());
	}

	#[test]
	fn writes_formatted_line() {
		for sync in [true, false] {
			let (mut logger, buf) = to_buffer(sync);
			logger.log_at(at(1_797_571_495, 993), "server started");
			logger.log_at(at(1_797_571_496, 0), format_args!("port {}", 3737));
			assert_eq!(
				buf.contents(),
				"[2026-12-18 05:24:55:993] server started\n\
				 [2026-12-18 05:24:56:000] port 3737\n"
			);
		}
	}

	#[test]
	fn log_uses_current_time() {
		let (mut logger, buf) = to_buffer(true);
		let before = timestamp(SystemTime::now());
		logger.log("hello");
		let line = buf.contents();
		// "[YYYY-MM-DD HH:MM:SS:mmm] hello\n"
		assert_eq!(line.len(), 1 + 23 + 2 + "hello".len() + 1);
		assert!(line.ends_with("] hello\n"));
		assert!(line[1..24] >= *before.as_str());
	}

	#[test]
	fn log_does_not_write_to_stderr() {
		let (mut logger, main, stderr) = to_buffers(true);
		logger.log("main only");
		logger.log_at(at(0, 0), "main only");
		assert_eq!(main.contents().lines().count(), 2);
		assert_eq!(stderr.contents(), "");
	}

	#[test]
	fn log_all_at_writes_to_both() {
		for sync in [true, false] {
			let (mut logger, main, stderr) = to_buffers(sync);
			logger.log_at(at(0, 0), "file only");
			logger.log_all_at(at(1_797_571_495, 993), "everywhere");
			assert_eq!(
				main.contents(),
				"[1970-01-01 00:00:00:000] file only\n\
				 [2026-12-18 05:24:55:993] everywhere\n"
			);
			assert_eq!(stderr.contents(), "[2026-12-18 05:24:55:993] everywhere\n");
		}
	}

	#[test]
	fn log_all_uses_one_timestamp_for_both() {
		let (mut logger, main, stderr) = to_buffers(false);
		logger.log_all("hello");
		let line = main.contents();
		assert!(line.ends_with("] hello\n"));
		assert_eq!(stderr.contents(), line);
	}

	#[test]
	fn log_all_from_many_threads_keeps_both_outputs_in_the_same_order() {
		let (logger, main, stderr) = to_buffers(true);
		let handles: Vec<_> = (0..8)
			.map(|t| {
				let mut logger = logger.try_clone().unwrap();
				thread::spawn(move || {
					for i in 0..100 {
						logger.log_all(format_args!("thread {t} line {i}"));
					}
				})
			})
			.collect();
		for h in handles {
			h.join().unwrap();
		}
		assert_eq!(main.contents().lines().count(), 800);
		assert_eq!(main.contents(), stderr.contents());
	}

	#[test]
	fn non_sync_logger_cannot_be_cloned() {
		let (logger, _) = to_buffer(false);
		match logger.try_clone() {
			Ok(_) => panic!("non-sync logger was cloned"),
			Err(e) => assert_eq!(e.code(), &Code::LoggerNotSync),
		}
	}

	#[test]
	fn clones_share_the_output() {
		let (mut a, buf) = to_buffer(true);
		let mut b = a.try_clone().unwrap();
		a.log_at(at(0, 0), "from a");
		b.log_at(at(0, 1), "from b");
		assert_eq!(
			buf.contents(),
			"[1970-01-01 00:00:00:000] from a\n[1970-01-01 00:00:00:001] from b\n"
		);
	}

	#[test]
	fn lines_from_many_threads_do_not_interleave() {
		let (logger, buf) = to_buffer(true);
		let handles: Vec<_> = (0..8)
			.map(|t| {
				let mut logger = logger.try_clone().unwrap();
				thread::spawn(move || {
					for i in 0..100 {
						logger.log(format_args!("thread {t} line {i}"));
					}
				})
			})
			.collect();
		for h in handles {
			h.join().unwrap();
		}
		let contents = buf.contents();
		let lines: Vec<&str> = contents.lines().collect();
		assert_eq!(lines.len(), 800);
		for line in lines {
			assert!(line.starts_with('[') && line[24..].starts_with("] thread "));
		}
	}

	#[test]
	fn logs_to_file() {
		let dir = temp_dir("logs_to_file");
		let path = dir.join("node.log");
		for sync in [true, false] {
			let config = LogConfig {
				sync,
				path: Some(path.clone()),
				..LogConfig::default()
			};
			let mut logger = Logger::new(config).unwrap();
			logger.log_at(at(0, 0), format_args!("sync={sync}"));
		}
		// The second logger appended rather than truncating.
		assert_eq!(
			fs::read_to_string(&path).unwrap(),
			"[1970-01-01 00:00:00:000] sync=true\n[1970-01-01 00:00:00:000] sync=false\n"
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn appends_to_existing_file() {
		let dir = temp_dir("appends_to_existing_file");
		let path = dir.join("node.log");
		fs::write(&path, "earlier line\n").unwrap();
		let mut logger = Logger::new(file_config(path.clone())).unwrap();
		logger.log_at(at(0, 0), "new line");
		assert_eq!(
			fs::read_to_string(&path).unwrap(),
			"earlier line\n[1970-01-01 00:00:00:000] new line\n"
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn missing_directory() {
		let dir = temp_dir("missing_directory");
		let path = dir.join("no-such-dir").join("node.log");
		assert_eq!(
			open_err(file_config(path)),
			Code::LogDirNotFound(LogName::Main)
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn path_is_a_directory() {
		let dir = temp_dir("path_is_a_directory");
		assert_eq!(
			open_err(file_config(dir.clone())),
			Code::LogFileIsDirectory(LogName::Main)
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn lines_without_a_header() {
		for sync in [true, false] {
			let (mut logger, out, err) = to_buffers(sync);
			logger.log_no_header("-----");
			logger.log_all_no_header("WARNING: careful");
			assert_eq!(out.contents(), "-----\nWARNING: careful\n", "sync={sync}");
			assert_eq!(err.contents(), "WARNING: careful\n", "sync={sync}");
		}
	}

	#[test]
	fn warnings_are_red_on_stderr_only() {
		for color in [false, true] {
			let (mut logger, out, err) = to_buffers(false);
			logger.color = color;
			logger.log_all_warning("careful");
			assert_eq!(out.contents(), "WARNING: careful\n", "color={color}");
			let expected = if color {
				"\x1b[31mWARNING\x1b[0m: careful\n"
			} else {
				"WARNING: careful\n"
			};
			assert_eq!(err.contents(), expected);
		}
	}

	#[test]
	fn no_color_turns_color_off_unless_empty() {
		assert!(color_allowed(None));
		assert!(color_allowed(Some(OsStr::new(""))));
		assert!(!color_allowed(Some(OsStr::new("1"))));
		assert!(!color_allowed(Some(OsStr::new("0"))));
	}

	#[test]
	fn throttle_lets_one_through_per_interval_and_counts_the_rest() {
		let start = Instant::now();
		let at = |s: u64| start + Duration::from_secs(s);
		let mut throttle = Throttle::new(Duration::from_secs(60));
		let shown = |h: Option<HeldBack>| h.map(|h| h.to_string());
		assert_eq!(shown(throttle.check(at(0))), Some(String::new()));
		for s in 1..60 {
			assert_eq!(shown(throttle.check(at(s))), None, "{s}");
		}
		assert_eq!(
			shown(throttle.check(at(60))),
			Some(" (59 more not logged)".to_string())
		);
		// Counted from the last one let through, and reset each time.
		assert_eq!(shown(throttle.check(at(119))), None);
		assert_eq!(
			shown(throttle.check(at(500))),
			Some(" (1 more not logged)".to_string())
		);
		assert_eq!(HeldBack(1234).to_string(), " (1,234 more not logged)");
	}

	#[test]
	fn utc_time_has_no_milliseconds() {
		assert_eq!(UtcTime(at(0, 999)).to_string(), "1970-01-01 00:00:00");
		let t = at(1_797_710_973, 22);
		assert_eq!(UtcTime(t).to_string(), timestamp(t)[..19]);
	}

	#[test]
	fn log_names() {
		let names = [LogName::Main, LogName::Request, LogName::Stat];
		let files: Vec<&str> = names.iter().map(|n| n.file_name()).collect();
		assert_eq!(files, ["main.log", "request.log", "stat.log"]);
		let shown: Vec<String> = names.iter().map(|n| n.to_string()).collect();
		assert_eq!(shown, ["main log", "request log", "stat log"]);
	}

	#[test]
	fn logging_does_not_allocate() {
		for sync in [true, false] {
			let mut logger = to_sink(sync);
			// Warm up once, in case the platform's mutex sets itself up lazily.
			logger.log("warm up");
			let n = allocations_during(|| {
				for i in 0..100 {
					logger.log(format_args!("request {i} from {}", "127.0.0.1:9000"));
					logger.log_at(at(0, 0), "fixed time");
					logger.log_all_no_header("no header");
					logger.log_all_warning("warning");
					logger.log_all("everywhere");
				}
			});
			assert_eq!(n, 0, "sync={sync}");
		}
	}

	#[test]
	fn only_lines_longer_than_the_stack_buffer_allocate() {
		let mut logger = to_sink(false);
		// "[timestamp] " is 26 bytes and the newline is 1.
		let fits = "x".repeat(LINE_STACK_BYTES - 27);
		let too_long = "x".repeat(LINE_STACK_BYTES - 26);
		assert_eq!(allocations_during(|| logger.log(&fits)), 0);
		assert!(allocations_during(|| logger.log(&too_long)) > 0);
	}

	#[test]
	fn long_lines_are_written_in_full() {
		for len in [
			LINE_STACK_BYTES - 27, // exactly fills the stack buffer
			LINE_STACK_BYTES - 26, // one byte over
			3 * LINE_STACK_BYTES,
		] {
			let (mut logger, buf) = to_buffer(false);
			let msg = "y".repeat(len);
			logger.log_at(at(0, 0), format_args!("{msg}"));
			assert_eq!(
				buf.contents(),
				format!("[1970-01-01 00:00:00:000] {msg}\n"),
				"len={len}"
			);
		}
	}

	// Rotation. Every test line is "[1970-01-01 00:00:00:000] line N\n",
	// 33 bytes for N < 10.

	const LINE_LEN: u64 = 33;
	const HOUR: Duration = Duration::from_secs(3600);

	fn file_logger(path: &Path, sync: bool, max_size: u64, max_age: Duration) -> Logger {
		Logger::new(LogConfig {
			name: LogName::Main,
			sync,
			path: Some(path.to_path_buf()),
			max_size,
			max_age,
		})
		.unwrap()
	}

	fn log_line(logger: &mut Logger, n: u32) {
		logger.log_at(at(0, 0), format_args!("line {n}"));
	}

	fn lines(ns: &[u32]) -> String {
		ns.iter()
			.map(|n| format!("[1970-01-01 00:00:00:000] line {n}\n"))
			.collect()
	}

	/// Rotated files in `dir` (everything but `node.log`), oldest first.
	fn archives(dir: &Path) -> Vec<PathBuf> {
		let mut found: Vec<PathBuf> = fs::read_dir(dir)
			.unwrap()
			.map(|entry| entry.unwrap().path())
			.filter(|p| p.file_name().unwrap() != "node.log")
			.collect();
		// `node.<time>.log`, then `node.<time>.1.log`, `node.<time>.2.log`, ...
		found.sort_by_key(|p| {
			let stem = p.file_stem().unwrap().to_string_lossy().into_owned();
			match stem.rsplit_once('.') {
				Some((time, n)) if n.bytes().all(|b| b.is_ascii_digit()) => {
					(time.to_owned(), n.parse::<u32>().unwrap())
				}
				_ => (stem, 0),
			}
		});
		found
	}

	fn read(path: &Path) -> String {
		fs::read_to_string(path).unwrap()
	}

	#[test]
	fn archive_names_keep_the_extension_and_never_collide() {
		let dir = temp_dir("archive_names");
		let t = at(1_797_571_495, 993);
		let mut name = ArchiveName::new(&dir.join("request.log"));
		let first = name.set(t).to_path_buf();
		assert_eq!(first, dir.join("request.2026-12-18_05-24-55-993.log"));
		fs::write(&first, "").unwrap();
		// Taken: the counter goes before the extension.
		let second = name.set(t).to_path_buf();
		assert_eq!(second, dir.join("request.2026-12-18_05-24-55-993.1.log"));
		fs::write(&second, "").unwrap();
		assert_eq!(
			name.set(t),
			dir.join("request.2026-12-18_05-24-55-993.2.log")
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn archive_names_for_other_file_names() {
		let t = at(1_797_571_495, 993);
		let dir = temp_dir("archive_names_other");
		let cases = [
			("node", "node.2026-12-18_05-24-55-993"), // no extension
			("app.tar.log", "app.tar.2026-12-18_05-24-55-993.log"), // only the last
			(".log", ".log.2026-12-18_05-24-55-993"), // hidden file, no extension
			("node.", "node.2026-12-18_05-24-55-993"), // empty extension
		];
		for (log, archive) in cases {
			assert_eq!(
				ArchiveName::new(&dir.join(log)).set(t),
				dir.join(archive),
				"{log}"
			);
		}
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn rotation_does_not_allocate() {
		let dir = temp_dir("rotation_does_not_allocate");
		let path = dir.join("node.log");
		// With max_age zero, every line after the first rotates. Lines land in
		// the same millisecond, so archive names collide and need counters too.
		let mut logger = file_logger(&path, false, u64::MAX, Duration::ZERO);
		log_line(&mut logger, 0);
		let n = allocations_during(|| {
			for i in 1..=20 {
				log_line(&mut logger, i);
			}
		});
		assert_eq!(n, 0);
		assert_eq!(archives(&dir).len(), 20);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn rotates_before_exceeding_max_size() {
		for sync in [true, false] {
			let dir = temp_dir(&format!("rotates_by_size_{sync}"));
			let path = dir.join("node.log");
			let mut logger = file_logger(&path, sync, 2 * LINE_LEN + 4, HOUR);
			for n in 1..=3 {
				log_line(&mut logger, n);
			}
			let archived = archives(&dir);
			assert_eq!(archived.len(), 1, "sync={sync}");
			assert_eq!(read(&archived[0]), lines(&[1, 2]));
			assert_eq!(read(&path), lines(&[3]));
			let _ = fs::remove_dir_all(dir);
		}
	}

	#[test]
	fn a_line_longer_than_max_size_still_goes_in_whole() {
		let dir = temp_dir("oversized_line");
		let path = dir.join("node.log");
		let mut logger = file_logger(&path, false, 10, HOUR);
		log_line(&mut logger, 1); // into the empty file, no rotation
		log_line(&mut logger, 2); // rotates first
		let archived = archives(&dir);
		assert_eq!(archived.len(), 1);
		assert_eq!(read(&archived[0]), lines(&[1]));
		assert_eq!(read(&path), lines(&[2]));
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn an_existing_file_counts_toward_max_size() {
		let dir = temp_dir("existing_file_size");
		let path = dir.join("node.log");
		fs::write(&path, "x".repeat(LINE_LEN as usize)).unwrap();
		let mut logger = file_logger(&path, false, LINE_LEN + 4, HOUR);
		log_line(&mut logger, 1);
		let archived = archives(&dir);
		assert_eq!(archived.len(), 1);
		assert_eq!(read(&archived[0]), "x".repeat(LINE_LEN as usize));
		assert_eq!(read(&path), lines(&[1]));
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn rotates_once_max_age_has_passed() {
		let dir = temp_dir("rotates_by_age");
		let path = dir.join("node.log");
		// With max_age zero, every line after the first finds the file too old.
		let mut logger = file_logger(&path, false, u64::MAX, Duration::ZERO);
		for n in 1..=3 {
			log_line(&mut logger, n);
		}
		let archived = archives(&dir);
		assert_eq!(archived.len(), 2);
		assert_eq!(read(&archived[0]), lines(&[1]));
		assert_eq!(read(&archived[1]), lines(&[2]));
		assert_eq!(read(&path), lines(&[3]));
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_panic_is_one_line_saying_where() {
		let time = UNIX_EPOCH + Duration::from_millis(1);
		assert_eq!(
			panic_line(time, "timer", "panicked at src/x.rs:1:2:\nit broke"),
			"[1970-01-01 00:00:00:001] PANIC in thread 'timer': panicked at src/x.rs:1:2: it broke\n"
		);
	}

	#[test]
	fn age_restarts_after_each_rotation() {
		let dir = temp_dir("age_restarts");
		let path = dir.join("node.log");
		let max_age = Duration::from_secs(10);
		// Made as if 10 seconds ago, rather than waiting.
		let mut file = LogFile::open(LogName::Main, path.clone(), u64::MAX, max_age).unwrap();
		file.started = SystemTime::now().checked_sub(max_age).unwrap();
		let mut logger = Logger::with_main(false, Main::File(file), Box::new(Buffer::default()));
		log_line(&mut logger, 1); // an empty file isn't rotated
		log_line(&mut logger, 2); // too old: rotates, restarting the clock
		log_line(&mut logger, 3); // right after the rotation: no rotation
		let archived = archives(&dir);
		assert_eq!(archived.len(), 1);
		assert_eq!(read(&archived[0]), lines(&[1]));
		assert_eq!(read(&path), lines(&[2, 3]));
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_clock_set_back_begins_the_age_again() {
		let dir = temp_dir("age_clock_back");
		let path = dir.join("node.log");
		let max_age = Duration::from_secs(10);
		let mut file = LogFile::open(LogName::Main, path, u64::MAX, max_age).unwrap();
		// As if the clock was an hour ahead when it was made.
		file.started = SystemTime::now() + HOUR;
		assert_eq!(file.age(), Duration::ZERO);
		assert!(file.started <= SystemTime::now());
		assert!(file.age() < max_age);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn sync_clones_rotate_without_losing_or_mixing_lines() {
		let dir = temp_dir("sync_rotation");
		let path = dir.join("node.log");
		let logger = file_logger(&path, true, 1000, HOUR);
		let handles: Vec<_> = (0..8)
			.map(|t| {
				let mut logger = logger.try_clone().unwrap();
				thread::spawn(move || {
					for i in 0..50 {
						logger.log(format_args!("thread {t} line {i}"));
					}
				})
			})
			.collect();
		for h in handles {
			h.join().unwrap();
		}
		let mut files = archives(&dir);
		assert!(!files.is_empty());
		files.push(path);
		let mut total = 0;
		for file in &files {
			let contents = read(file);
			assert!(contents.len() as u64 <= 1000, "{file:?} is over max_size");
			for line in contents.lines() {
				assert!(line.starts_with('[') && line[24..].starts_with("] thread "));
				total += 1;
			}
		}
		assert_eq!(total, 400);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn file_logging_does_not_allocate() {
		let dir = temp_dir("file_logging_does_not_allocate");
		for sync in [true, false] {
			let mut logger = file_logger(&dir.join("node.log"), sync, u64::MAX, HOUR);
			logger.log("warm up");
			let n = allocations_during(|| {
				for i in 0..100 {
					logger.log(format_args!("request {i}"));
				}
			});
			assert_eq!(n, 0, "sync={sync}");
		}
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_log_file_moved_away_is_recreated_at_rotation() {
		let dir = temp_dir("moved_log_file");
		let path = dir.join("node.log");
		let moved = dir.join("moved.log");
		let mut logger = file_logger(&path, false, LINE_LEN + 4, HOUR);
		log_line(&mut logger, 1);
		// Someone else moves (or deletes) the file while it's open.
		fs::rename(&path, &moved).unwrap();
		log_line(&mut logger, 2); // rotation finds nothing to rename
		assert_eq!(read(&moved), lines(&[1]));
		assert_eq!(read(&path), lines(&[2]));
		assert_eq!(archives(&dir), [moved]);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn rotation_error_codes() {
		let code = |kind| {
			rotate_error(LogName::Main, &io::Error::from(kind))
				.code()
				.clone()
		};
		assert_eq!(
			code(io::ErrorKind::PermissionDenied),
			Code::LogRotatePermissionDenied(LogName::Main)
		);
		assert!(matches!(
			code(io::ErrorKind::Other),
			Code::UnknownIOError { .. }
		));
	}

	#[test]
	fn a_failed_rotation_is_reported_and_logging_continues() {
		let dir = temp_dir("failed_rotation");
		let path = dir.join("node.log");
		let stderr = Buffer::default();
		// Room for three lines.
		let mut file = LogFile::open(LogName::Main, path.clone(), 3 * LINE_LEN + 4, HOUR).unwrap();
		file.fail_rotations = true;
		let mut logger = Logger::with_main(false, Main::File(file), Box::new(stderr.clone()));
		for n in 1..=7 {
			log_line(&mut logger, n);
		}
		assert!(archives(&dir).is_empty());
		let failure = "log rotation failed: permission denied renaming main log to rotate it";
		let contents = read(&path);
		let got: Vec<&str> = contents.lines().collect();
		// Line 4 triggers a failed rotation. The retry waits for another three
		// lines' worth (the failure message itself doesn't count), so line 7
		// triggers the next attempt.
		let expected = [
			"] line 1", "] line 2", "] line 3", failure, "] line 4", "] line 5", "] line 6",
			failure, "] line 7",
		];
		assert_eq!(got.len(), expected.len(), "{contents}");
		for (line, want) in got.iter().zip(expected) {
			assert!(line.ends_with(want), "{line:?} should end with {want:?}");
		}
		assert_eq!(stderr.contents().lines().count(), 2);
		assert!(stderr.contents().lines().all(|l| l.ends_with(failure)));
		let _ = fs::remove_dir_all(dir);
	}
}
