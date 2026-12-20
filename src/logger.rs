use crate::error::{Code, Error};
use std::fmt::{self, Write as _};
use std::fs::{File, OpenOptions};
use std::io::{self, Write};
use std::mem::MaybeUninit;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::{SystemTime, UNIX_EPOCH};

/// Options for a [`Logger`].
#[derive(Clone, Debug)]
pub struct LogConfig {
	/// Whether the logger can be shared between threads with
	/// [`Logger::try_clone`]. A sync logger takes a lock on every write; a
	/// non-sync logger has a single owner and writes without locking.
	pub sync: bool,
	/// File to append to, created if it doesn't exist. `None` logs to stdout.
	pub path: Option<PathBuf>,
}

impl Default for LogConfig {
	fn default() -> Self {
		Self {
			sync: true,
			path: None,
		}
	}
}

type Writer = Box<dyn Write + Send>;

/// Where lines go: the log output (file or stdout), plus stderr for
/// `log_all`.
struct Writers {
	main: Writer,
	stderr: Writer,
}

impl Writers {
	fn write(&mut self, line: &[u8], also_stderr: bool) {
		write_line(self.main.as_mut(), line);
		if also_stderr {
			write_line(self.stderr.as_mut(), line);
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
}

impl Logger {
	/// Creates a logger writing to `config.path`, or to stdout if it's `None`.
	///
	/// Fails if the log file can't be opened: `LogDirNotFound`,
	/// `LogFilePermissionDenied`, `LogFileIsDirectory`, or `UnknownIOError`.
	pub fn new(config: LogConfig) -> Result<Self, Error> {
		let main: Writer = match &config.path {
			Some(path) => Box::new(open_log_file(path)?),
			None => Box::new(io::stdout()),
		};
		Ok(Self::with_writers(
			config.sync,
			main,
			Box::new(io::stderr()),
		))
	}

	fn with_writers(sync: bool, main: Writer, stderr: Writer) -> Self {
		let writers = Writers { main, stderr };
		let out = if sync {
			Output::Shared(Arc::new(Mutex::new(writers)))
		} else {
			Output::Owned(writers)
		};
		Self { out }
	}

	/// Returns another logger writing to the same output, e.g. to move to
	/// another thread. Fails with `LoggerNotSync` unless created with
	/// `LogConfig { sync: true, .. }`.
	pub fn try_clone(&self) -> Result<Self, Error> {
		match &self.out {
			Output::Shared(out) => Ok(Self {
				out: Output::Shared(Arc::clone(out)),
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
		self.write(time, msg, false);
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
		self.write(time, msg, true);
	}

	fn write(&mut self, time: SystemTime, msg: impl fmt::Display, also_stderr: bool) {
		let mut line = LineBuf::new();
		// Writing into a LineBuf never fails. If `msg`'s Display impl returns
		// an error, the line is cut short at that point.
		let _ = writeln!(line, "[{}] {msg}", Timestamp(time));
		let line = line.as_bytes();
		match &mut self.out {
			Output::Owned(writers) => writers.write(line, also_stderr),
			Output::Shared(writers) => {
				// A panic on another thread mid-write shouldn't stop all logging.
				let mut writers = writers.lock().unwrap_or_else(|e| e.into_inner());
				writers.write(line, also_stderr);
			}
		}
	}
}

/// How many bytes of a log line are formatted on the stack. A longer line
/// moves to the heap, so it's still logged in full.
const LINE_STACK_BYTES: usize = 8 * 1024;

/// One log line, built in a stack buffer so formatting doesn't allocate.
struct LineBuf {
	/// Left uninitialized rather than zeroed on every log call. Only
	/// `stack[..len]` has been written, and only that part is ever read.
	stack: [MaybeUninit<u8>; LINE_STACK_BYTES],
	len: usize,
	/// Holds the whole line once it outgrows `stack`.
	heap: Option<Vec<u8>>,
}

impl LineBuf {
	fn new() -> Self {
		Self {
			stack: [MaybeUninit::uninit(); LINE_STACK_BYTES],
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

	fn stack_bytes(&self) -> &[u8] {
		// SAFETY: `write_str` is the only code that changes `len`, and it
		// writes every byte of `stack[old_len..new_len]` before raising `len`
		// to `new_len`. So `stack[..len]` is always initialized.
		unsafe { self.stack[..self.len].assume_init_ref() }
	}
}

impl fmt::Write for LineBuf {
	fn write_str(&mut self, s: &str) -> fmt::Result {
		let s = s.as_bytes();
		if let Some(heap) = &mut self.heap {
			heap.extend_from_slice(s);
		} else if self.len + s.len() <= LINE_STACK_BYTES {
			self.stack[self.len..self.len + s.len()].write_copy_of_slice(s);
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

fn open_log_file(path: &Path) -> Result<File, Error> {
	OpenOptions::new()
		.create(true)
		.append(true)
		.open(path)
		.map_err(|e| {
			Error::new(match e.kind() {
				io::ErrorKind::NotFound => Code::LogDirNotFound,
				io::ErrorKind::PermissionDenied => Code::LogFilePermissionDenied,
				io::ErrorKind::IsADirectory => Code::LogFileIsDirectory,
				kind => Code::UnknownIOError {
					kind,
					errno: e.raw_os_error(),
				},
			})
		})
}

/// No `flush`: a `File` and stderr are unbuffered, and stdout flushes at each
/// newline. Flushing would only take std's stdout/stderr lock a second time.
/// A buffered writer would need a flush added here.
fn write_line(out: &mut dyn Write, line: &[u8]) {
	let _ = out.write_all(line);
}

/// Displays as `YYYY-MM-DD HH:MM:SS:mmm` in UTC, without allocating.
struct Timestamp(SystemTime);

impl fmt::Display for Timestamp {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		// A clock set before 1970 is clamped to the epoch.
		let since_epoch = self.0.duration_since(UNIX_EPOCH).unwrap_or_default();
		let secs = since_epoch.as_secs();
		let (year, month, day) = civil_from_days(secs / 86_400);
		let rem = secs % 86_400;
		write!(
			f,
			"{year:04}-{month:02}-{day:02} {:02}:{:02}:{:02}:{:03}",
			rem / 3600,
			rem % 3600 / 60,
			rem % 60,
			since_epoch.subsec_millis(),
		)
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
		let logger = Logger::with_writers(sync, Box::new(main.clone()), Box::new(stderr.clone()));
		(logger, main, stderr)
	}

	/// A fresh, empty directory unique to this test run.
	fn temp_dir(name: &str) -> PathBuf {
		let dir = std::env::temp_dir().join(format!("tabminer-{}-{name}", std::process::id()));
		let _ = fs::remove_dir_all(&dir);
		fs::create_dir_all(&dir).unwrap();
		dir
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

	// Counts heap allocations per thread, so tests can check that logging
	// doesn't allocate. Per thread because tests run in parallel.
	thread_local! {
		static ALLOCATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
	}

	struct CountingAlloc;

	fn count_allocation() {
		let _ = ALLOCATIONS.try_with(|n| n.set(n.get() + 1));
	}

	// SAFETY: forwards every call unchanged to the system allocator.
	unsafe impl std::alloc::GlobalAlloc for CountingAlloc {
		unsafe fn alloc(&self, layout: std::alloc::Layout) -> *mut u8 {
			count_allocation();
			unsafe { std::alloc::System.alloc(layout) }
		}
		unsafe fn dealloc(&self, ptr: *mut u8, layout: std::alloc::Layout) {
			unsafe { std::alloc::System.dealloc(ptr, layout) }
		}
		unsafe fn realloc(
			&self,
			ptr: *mut u8,
			layout: std::alloc::Layout,
			new_size: usize,
		) -> *mut u8 {
			count_allocation();
			unsafe { std::alloc::System.realloc(ptr, layout, new_size) }
		}
	}

	#[global_allocator]
	static GLOBAL: CountingAlloc = CountingAlloc;

	fn allocations_during(f: impl FnOnce()) -> usize {
		let before = ALLOCATIONS.with(|n| n.get());
		f();
		ALLOCATIONS.with(|n| n.get()) - before
	}

	/// A logger that discards everything, so only the logger's own
	/// allocations are counted.
	fn to_sink(sync: bool) -> Logger {
		Logger::with_writers(sync, Box::new(io::sink()), Box::new(io::sink()))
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
		assert_eq!(open_err(file_config(path)), Code::LogDirNotFound);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn path_is_a_directory() {
		let dir = temp_dir("path_is_a_directory");
		// Windows reports opening a directory for writing as access denied.
		let expected = if cfg!(windows) {
			Code::LogFilePermissionDenied
		} else {
			Code::LogFileIsDirectory
		};
		assert_eq!(open_err(file_config(dir.clone())), expected);
		let _ = fs::remove_dir_all(dir);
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
}
