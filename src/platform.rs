//! Everything that differs by operating system.
//!
//! Each function here gives the same results on every platform: where the OS
//! reports something differently, it's translated here into one
//! platform-independent outcome. Only the OS calls themselves are behind
//! `cfg`; the translations are plain functions, compiled and tested on every
//! platform. Code elsewhere, tests included, has no platform conditions, so a
//! platform-specific problem starts here.
//!
//! Supported: Unix (Linux on x86-64, arm64 and riscv64; macOS) and Windows.

use crate::error::{Code, Error};
use std::fs::File;
use std::io;
use std::net::UdpSocket;
use std::path::{Path, PathBuf};

#[cfg(not(any(unix, windows)))]
compile_error!("tabminer supports Unix and Windows only");

// The default data directory, following Bitcoin Core's conventions.

/// Where the data directory goes under the home directory (Windows:
/// `%LOCALAPPDATA%`).
#[cfg(all(unix, not(target_os = "macos")))]
const DATA_DIR_IN_BASE: &str = ".tabminer";
#[cfg(target_os = "macos")]
const DATA_DIR_IN_BASE: &str = "Library/Application Support/Tabminer";
#[cfg(windows)]
const DATA_DIR_IN_BASE: &str = "Tabminer";

/// The default data directory: `~/.tabminer` on Linux and other Unix
/// systems, `~/Library/Application Support/Tabminer` on macOS, and
/// `%LOCALAPPDATA%\Tabminer` on Windows. `None` if there's no home directory
/// (on Windows, no `%LOCALAPPDATA%`), or it isn't an absolute path.
pub fn default_data_dir() -> Option<PathBuf> {
	#[cfg(not(windows))]
	let base = std::env::home_dir();
	#[cfg(windows)]
	let base = std::env::var_os("LOCALAPPDATA").map(PathBuf::from);
	Some(base.filter(|p| p.is_absolute())?.join(DATA_DIR_IN_BASE))
}

// Entropy, for seeding `rand::Rng`.

/// Fills `seed` from the OS's random number source: `/dev/urandom` on Unix,
/// `BCryptGenRandom` on Windows. Fails with `EntropySourceNotFound`,
/// `EntropySourcePermissionDenied`, `EntropySourceFailed`, or
/// `UnknownIOError`.
pub fn fill_entropy(seed: &mut [u8; 32]) -> Result<(), Error> {
	#[cfg(unix)]
	{
		use std::io::Read;
		let mut file = File::open("/dev/urandom").map_err(|e| entropy_open_error(&e))?;
		file.read_exact(seed).map_err(|e| unknown_io_error(&e))
	}
	#[cfg(windows)]
	{
		entropy_status(windows::bcrypt_gen_random(seed))
	}
}

/// Translates a failure to open the entropy source (Unix: `/dev/urandom`,
/// e.g. missing in a container without `/dev`).
#[cfg_attr(not(unix), allow(dead_code))]
fn entropy_open_error(e: &io::Error) -> Error {
	match e.kind() {
		io::ErrorKind::NotFound => Error::new(Code::EntropySourceNotFound),
		io::ErrorKind::PermissionDenied => Error::new(Code::EntropySourcePermissionDenied),
		_ => unknown_io_error(e),
	}
}

/// Translates the status the entropy source returned (Windows:
/// `BCryptGenRandom`'s NTSTATUS, where 0 is success and failures are
/// negative).
#[cfg_attr(not(windows), allow(dead_code))]
fn entropy_status(status: i32) -> Result<(), Error> {
	if status == 0 {
		Ok(())
	} else {
		Err(Error::new(Code::EntropySourceFailed(status)))
	}
}

// Files and directories, at startup.

/// Creates `dir`, which must not exist, for its owner only: on Unix with mode
/// 0700. On Windows it takes its parent's permissions, which in the default
/// place, the user's profile, already keep others out. Missing parents are
/// created as usual.
pub fn create_private_dir(dir: &Path) -> io::Result<()> {
	if let Some(parent) = dir.parent() {
		std::fs::create_dir_all(parent)?;
	}
	#[cfg(unix)]
	{
		use std::os::unix::fs::DirBuilderExt;
		std::fs::DirBuilder::new().mode(0o700).create(dir)
	}
	#[cfg(windows)]
	std::fs::create_dir(dir)
}

/// Whether there's something at `path` other than a file or a directory: a
/// link (whatever it leads to), a device or a pipe. On Windows, devices have
/// names that work in any directory.
pub fn is_special(path: &Path) -> bool {
	if cfg!(windows) && path.file_name().is_some_and(is_windows_device) {
		return true;
	}
	std::fs::symlink_metadata(path).is_ok_and(|m| !m.is_file() && !m.is_dir())
}

/// Whether Windows takes a file name for a device: `NUL`, `con`, `COM1`.
fn is_windows_device(name: &std::ffi::OsStr) -> bool {
	let name = name.to_string_lossy().to_ascii_uppercase();
	match name.as_str() {
		"NUL" | "CON" | "PRN" | "AUX" => true,
		_ => ["COM", "LPT"].iter().any(|port| {
			let number = name.strip_prefix(port).unwrap_or_default();
			number.len() == 1 && number.as_bytes()[0].is_ascii_digit()
		}),
	}
}

/// For tests: a device that's always there and swallows what's written to it.
#[cfg(all(test, not(windows)))]
pub const NULL_DEVICE: &str = "/dev/null";
#[cfg(all(test, windows))]
pub const NULL_DEVICE: &str = "NUL";

/// For tests: makes `link` a symbolic link to `target`. False if it can't:
/// Windows may not let an ordinary user.
#[cfg(test)]
pub fn make_link(target: &Path, link: &Path) -> bool {
	#[cfg(unix)]
	let made = std::os::unix::fs::symlink(target, link);
	#[cfg(windows)]
	let made = std::os::windows::fs::symlink_file(target, link);
	made.is_ok()
}

/// For tests: whether other users can get at `path`. On Windows that's up to
/// the directory it's in, so this has nothing to look at.
#[cfg(test)]
pub fn open_to_others(path: &Path) -> bool {
	#[cfg(unix)]
	{
		use std::os::unix::fs::PermissionsExt;
		std::fs::metadata(path).unwrap().permissions().mode() & 0o077 != 0
	}
	#[cfg(windows)]
	{
		let _ = path;
		false
	}
}

// Files, for the logger. On Unix these are std's own functions, which pass
// paths shorter than 384 bytes to the OS from the stack. On Windows, std
// copies every path to a UTF-16 buffer on the heap, so these call Windows
// directly with the copy on the stack instead. If that fails for any reason,
// they retry through std, so the result is always std's: only failures, and
// paths too long for the stack buffer, allocate.

/// Opens `path` for appending, creating it if needed, like
/// `OpenOptions::new().create(true).append(true).open(path)`. Opening a
/// directory fails with `ErrorKind::IsADirectory` on every platform.
pub fn open_append(path: &Path) -> io::Result<File> {
	#[cfg(windows)]
	if let Some(file) = windows::open_append(path) {
		return Ok(file);
	}
	std::fs::OpenOptions::new()
		.create(true)
		.append(true)
		.open(path)
		.map_err(|e| open_error(e, path))
}

/// Creates `path` for writing, emptying it if it already exists, like
/// `File::create`. Creating over a directory fails with
/// `ErrorKind::IsADirectory` on every platform.
pub fn create(path: &Path) -> io::Result<File> {
	#[cfg(windows)]
	if let Some(file) = windows::create(path) {
		return Ok(file);
	}
	File::create(path).map_err(|e| open_error(e, path))
}

/// The blocks in which the OS keeps files in memory: Macs with Apple's own
/// processors have pages of 16 KiB.
pub const FILE_BLOCK: usize = if cfg!(target_os = "macos") {
	16384
} else {
	4096
};

/// Opens the file at `path` for reading, like `File::open`, without allocating.
pub fn open_read(path: &Path) -> io::Result<File> {
	#[cfg(windows)]
	if let Some(file) = windows::open_read(path) {
		return Ok(file);
	}
	File::open(path)
}

/// Opens the file at `path`, which must exist, for reading and writing.
pub fn open_read_write(path: &Path) -> io::Result<File> {
	#[cfg(windows)]
	if let Some(file) = windows::open_read_write(path) {
		return Ok(file);
	}
	std::fs::OpenOptions::new()
		.read(true)
		.write(true)
		.open(path)
		.map_err(|e| open_error(e, path))
}

/// Fills `buf` from what's at `offset` in `file`, wherever its cursor is.
/// Fails with `ErrorKind::UnexpectedEof` if the file ends first.
pub fn read_exact_at(file: &File, buf: &mut [u8], offset: u64) -> io::Result<()> {
	#[cfg(unix)]
	{
		std::os::unix::fs::FileExt::read_exact_at(file, buf, offset)
	}
	#[cfg(windows)]
	{
		let (mut buf, mut offset) = (buf, offset);
		while !buf.is_empty() {
			match std::os::windows::fs::FileExt::seek_read(file, buf, offset) {
				Ok(0) => return Err(io::ErrorKind::UnexpectedEof.into()),
				Ok(n) => {
					buf = &mut buf[n..];
					offset += n as u64;
				}
				Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
				Err(e) => return Err(e),
			}
		}
		Ok(())
	}
}

/// Writes all of `data` at `offset` in `file`, wherever its cursor is. Past
/// the end, the file grows.
pub fn write_all_at(file: &File, data: &[u8], offset: u64) -> io::Result<()> {
	#[cfg(unix)]
	{
		std::os::unix::fs::FileExt::write_all_at(file, data, offset)
	}
	#[cfg(windows)]
	{
		let (mut data, mut offset) = (data, offset);
		while !data.is_empty() {
			match std::os::windows::fs::FileExt::seek_write(file, data, offset) {
				Ok(0) => return Err(io::ErrorKind::WriteZero.into()),
				Ok(n) => {
					data = &data[n..];
					offset += n as u64;
				}
				Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
				Err(e) => return Err(e),
			}
		}
		Ok(())
	}
}

/// Returns once what's written to `file` is on disk, and its length.
///
/// Not in the crate's own tests: they'd wait for the disk thousands of times,
/// and none could tell. (Those that cut the power do it to a simulated disk,
/// and the programs that `tests/` runs do sync.)
pub fn sync(file: &File) -> io::Result<()> {
	if cfg!(test) {
		return Ok(());
	}
	file.sync_all()
}

/// The same, but for what's not needed to read it back, as when it was last
/// changed.
pub fn sync_data(file: &File) -> io::Result<()> {
	if cfg!(test) {
		return Ok(());
	}
	file.sync_data()
}

/// Makes the names in directory `dir` durable, so a file just created or
/// renamed there is still there after a power cut. Windows has no such call
/// for directories, so there it does nothing. Nor does it in the crate's own
/// tests, as [`sync`] doesn't.
pub fn sync_dir(dir: &Path) -> io::Result<()> {
	if cfg!(test) {
		return Ok(());
	}
	#[cfg(unix)]
	{
		File::open(dir)?.sync_all()
	}
	#[cfg(windows)]
	{
		let _ = dir;
		Ok(())
	}
}

/// The same for the directory that `path` is in: a file just given that name has it
/// for good.
pub fn sync_name(path: &Path) -> io::Result<()> {
	let dir = path.parent().filter(|dir| *dir != Path::new(""));
	sync_dir(dir.unwrap_or(Path::new(".")))
}

/// Unix reports opening a directory for writing as `IsADirectory`; Windows
/// reports it as access denied, so look at what's there.
fn open_error(e: io::Error, path: &Path) -> io::Error {
	if e.kind() == io::ErrorKind::PermissionDenied && path.is_dir() {
		io::ErrorKind::IsADirectory.into()
	} else {
		e
	}
}

/// Renames `from` to `to`, replacing `to` if it exists, like `fs::rename`.
pub fn rename(from: &Path, to: &Path) -> io::Result<()> {
	#[cfg(windows)]
	if windows::rename(from, to) {
		return Ok(());
	}
	std::fs::rename(from, to)
}

/// Removes the file `path`, like `fs::remove_file`. One that isn't there
/// fails with `ErrorKind::NotFound`, without allocating.
pub fn remove_file(path: &Path) -> io::Result<()> {
	#[cfg(windows)]
	match windows::remove_file(path) {
		Some(true) => return Ok(()),
		Some(false) => return Err(io::ErrorKind::NotFound.into()),
		None => {}
	}
	std::fs::remove_file(path)
}

/// Whether something (a file, directory, or symlink, even a broken one)
/// already has the name `path`.
pub fn exists(path: &Path) -> bool {
	#[cfg(windows)]
	if let Some(exists) = windows::exists(path) {
		return exists;
	}
	std::fs::symlink_metadata(path).is_ok()
}

// Another process's memory, for the tests that measure nodes.

/// How much memory the process `pid` has now, in bytes, and the most it has had, if the OS
/// says: what's resident. On macOS it's what's compressed too. The system does that to what
/// isn't in use when memory is short, so by what's resident (as `ps` has it) a node seems to
/// have less than it has. `None` if it can't be told, as of a process that's gone. Allocates.
pub fn memory_of(pid: u32) -> Option<(u64, Option<u64>)> {
	#[cfg(target_os = "macos")]
	{
		macos::memory_of(pid)
	}
	#[cfg(all(unix, not(target_os = "macos")))]
	{
		let status = std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
		status_memory(&status)
	}
	#[cfg(windows)]
	{
		windows::memory_of(pid)
	}
}

/// Of Linux's `/proc/<pid>/status`: what's resident (`VmRSS`), and the
/// most that was (`VmHWM`).
// Windows and macOS say it otherwise; tested everywhere all the same.
#[cfg_attr(any(windows, target_os = "macos"), allow(dead_code))]
fn status_memory(status: &str) -> Option<(u64, Option<u64>)> {
	let field = |name: &str| {
		let line = status.lines().find_map(|line| line.strip_prefix(name))?;
		kilobytes(line.trim_end().strip_suffix("kB")?)
	};
	Some((field("VmRSS:")?, Some(field("VmHWM:")?)))
}

/// Where the memory of the process `pid` is, a line for each kind, if the OS says: Linux
/// does, and macOS as its own tool has it. It's for the tests that measure nodes, to tell why
/// one has more on some machine. Allocates.
pub fn memory_by_kind(pid: u32) -> Vec<String> {
	if cfg!(target_os = "macos") {
		let vmmap = std::process::Command::new("vmmap");
		let out = { vmmap }.args(["--summary", &pid.to_string()]).output();
		return out.map_or_else(|_| Vec::new(), |out| own_kinds(&out.stdout));
	}
	// (There's no such file elsewhere.)
	let maps = std::fs::read_to_string(format!("/proc/{pid}/smaps"));
	maps.map_or_else(|_| Vec::new(), |maps| kinds_of_memory(&maps))
}

/// Of what macOS's `vmmap --summary` says: the lines of what a process takes for itself, and
/// of what its allocator keeps of what was freed (`MALLOC_LARGE (empty)`).
fn own_kinds(said: &[u8]) -> Vec<String> {
	let said = String::from_utf8_lossy(said);
	let begins = |line: &str| {
		let kinds = [
			"Physical footprint",
			"REGION TYPE",
			"MALLOC",
			"Stack",
			"VM_ALLOCATE",
			"TOTAL",
		];
		kinds.iter().any(|kind| line.starts_with(kind))
	};
	let lines = said.lines().filter(|line| begins(line));
	lines.map(|line| line.trim_end().to_string()).collect()
}

/// Of Linux's `/proc/<pid>/smaps`: what's resident, by what it's of. That's a file or what
/// the system names, such as `[heap]`; and the rest, rooms and threads' stacks, by how long
/// it is, as the stacks are all as long. The most first, but for what's under 1 MB in all.
fn kinds_of_memory(maps: &str) -> Vec<String> {
	#[derive(Default)]
	struct Kind {
		count: u64,
		resident: u64,
		huge: u64,
		page: u64,
	}
	let mut kinds = std::collections::BTreeMap::<String, Kind>::new();
	let mut name = String::new();
	for line in maps.lines() {
		let mut words = line.split_whitespace();
		let Some(first) = words.next() else {
			continue;
		};
		let value = || kilobytes(line.strip_prefix(first)?.strip_suffix("kB")?);
		if let Some((begin, end)) = first.split_once('-') {
			let at = |hex| u64::from_str_radix(hex, 16).unwrap_or(0);
			let long = at(end).saturating_sub(at(begin)) >> 10;
			// After its rights, offset, device and inode.
			name = match words.nth(4) {
				Some(path) if path.starts_with('/') => "files".to_string(),
				Some(named) => named.to_string(),
				None => format!("{long} KiB long"),
			};
			kinds.entry(name.clone()).or_default().count += 1;
			continue;
		}
		let kind = kinds.entry(name.clone()).or_default();
		match first {
			"Rss:" => kind.resident += value().unwrap_or(0),
			"AnonHugePages:" => kind.huge += value().unwrap_or(0),
			"KernelPageSize:" => kind.page = value().unwrap_or(0),
			_ => {}
		}
	}
	let mut kinds: Vec<_> = kinds.into_iter().collect();
	kinds.retain(|(_, kind)| kind.resident >= 1 << 20);
	kinds.sort_by_key(|(_, kind)| std::cmp::Reverse(kind.resident));
	let line = |(name, kind): &(String, Kind)| {
		let mb = |bytes: u64| bytes as f64 / f64::from(1 << 20);
		format!(
			"{:.1} MB in {} {name}, {:.1} of it in huge pages, else in those of {} KiB",
			mb(kind.resident),
			kind.count,
			mb(kind.huge),
			kind.page >> 10
		)
	};
	kinds.iter().map(line).collect()
}

/// Kilobytes, as a number of them written: in bytes.
// Windows and macOS say it otherwise; tested everywhere all the same.
#[cfg_attr(any(windows, target_os = "macos"), allow(dead_code))]
fn kilobytes(written: &str) -> Option<u64> {
	written.trim().parse::<u64>().ok()?.checked_mul(1024)
}

// UDP receive quirks, for the server's reader.

/// Has the OS keep up to `size` bytes of the packets that come to `socket` before
/// they're read, unless it keeps as many anyway: how many it keeps now, which
/// may be fewer. (Most systems have a limit. What's kept about each packet may
/// count too: on Linux, about 1 KB.)
pub fn keep_unread(socket: &UdpSocket, size: usize) -> io::Result<usize> {
	let kept = || socket::kept(socket).map(|n| kept_of(n, cfg!(target_os = "linux")));
	let before = kept()?;
	if before < size {
		// (If it's refused, what's kept says so.)
		socket::keep(socket, i32::try_from(size).unwrap_or(i32::MAX));
	}
	kept()
}

/// How many bytes are kept, as asked for, when the OS says `said`: on Linux
/// (`doubled`), that's twice what it was asked for.
fn kept_of(said: i32, doubled: bool) -> usize {
	let said = usize::try_from(said).unwrap_or(0);
	if doubled { said / 2 } else { said }
}

/// Whether a failed receive is really a report about an *earlier send*:
/// Windows turns an ICMP "port unreachable" for a previous `send_to` into a
/// `ConnectionReset` error on the next receive. It says nothing about the
/// socket, so the reader ignores it. Other platforms don't report these on
/// unconnected UDP sockets, so checking everywhere is harmless.
pub fn is_icmp_error_report(e: &io::Error) -> bool {
	e.kind() == io::ErrorKind::ConnectionReset
}

/// `units` followed by a NUL, in a stack buffer of `N`, or `None` if they
/// contain a NUL or don't fit. Used on Windows to pass UTF-16 paths.
#[cfg_attr(not(windows), allow(dead_code))]
fn nul_terminated<const N: usize>(mut units: impl Iterator<Item = u16>) -> Option<[u16; N]> {
	let mut buf = [0u16; N];
	// The last slot stays 0: the terminating NUL.
	for (slot, unit) in buf[..N - 1].iter_mut().zip(&mut units) {
		if unit == 0 {
			return None;
		}
		*slot = unit;
	}
	// Anything left over means it doesn't fit.
	units.next().is_none().then_some(buf)
}

fn unknown_io_error(e: &io::Error) -> Error {
	Error::new(Code::UnknownIOError {
		kind: e.kind(),
		errno: e.raw_os_error(),
	})
}

/// Whether stdin is a terminal: one a person types at.
pub fn typed() -> bool {
	use std::io::IsTerminal;
	io::stdin().is_terminal()
}

/// Turns what's typed at the terminal being shown on or off, as a password
/// is typed: on Unix by the system's `stty`, on Windows by the console's
/// mode. Whether it could be.
pub fn echo(on: bool) -> bool {
	#[cfg(windows)]
	return windows::echo(on);
	#[cfg(unix)]
	return std::process::Command::new("stty")
		.arg(if on { "echo" } else { "-echo" })
		.stdin(std::process::Stdio::inherit())
		.stderr(std::process::Stdio::null())
		.status()
		.is_ok_and(|status| status.success());
	#[cfg(not(any(unix, windows)))]
	{
		let _ = on;
		false
	}
}

/// A socket's receive buffer, which std has no call for.
#[allow(unsafe_code)] // One of the few places: see [lints] in Cargo.toml.
mod socket {
	use std::io;
	use std::net::UdpSocket;
	#[cfg(unix)]
	use std::os::fd::AsRawFd;
	#[cfg(windows)]
	use std::os::windows::io::AsRawSocket;

	#[cfg(unix)]
	type Socket = i32;
	#[cfg(windows)]
	type Socket = usize;

	/// SOL_SOCKET and SO_RCVBUF. (Linux's are these on the processors we
	/// support; the rest have BSD's.)
	#[cfg(target_os = "linux")]
	const RECEIVE_BUFFER: (i32, i32) = (1, 8);
	#[cfg(not(target_os = "linux"))]
	const RECEIVE_BUFFER: (i32, i32) = (0xffff, 0x1002);

	#[cfg_attr(windows, link(name = "ws2_32"))]
	unsafe extern "system" {
		fn getsockopt(
			socket: Socket,
			level: i32,
			option: i32,
			value: *mut i32,
			len: *mut i32,
		) -> i32;
		fn setsockopt(socket: Socket, level: i32, option: i32, value: *const i32, len: i32) -> i32;
	}

	/// An `i32`'s bytes, as the calls take a value's length.
	const INT: i32 = size_of::<i32>() as i32;

	fn raw(socket: &UdpSocket) -> Socket {
		#[cfg(unix)]
		return socket.as_raw_fd();
		#[cfg(windows)]
		return socket.as_raw_socket() as Socket;
	}

	/// How many bytes the OS says it keeps.
	pub fn kept(socket: &UdpSocket) -> io::Result<i32> {
		let (level, option) = RECEIVE_BUFFER;
		let (mut value, mut len) = (0, INT);
		// SAFETY: the socket is open while it's borrowed, and `value` and `len`
		// are written while they're borrowed: an i32, as `len` says.
		let result = unsafe { getsockopt(raw(socket), level, option, &mut value, &mut len) };
		match result {
			0 => Ok(value),
			_ => Err(io::Error::last_os_error()),
		}
	}

	/// Asks the OS to keep `size` bytes. It may keep fewer, or refuse.
	pub fn keep(socket: &UdpSocket, size: i32) {
		let (level, option) = RECEIVE_BUFFER;
		// SAFETY: the socket is open while it's borrowed, and `size` is an i32,
		// as the length says, only read.
		unsafe { setsockopt(raw(socket), level, option, &size, INT) };
	}
}

#[cfg(target_os = "macos")]
#[allow(unsafe_code)] // One of the few places: see [lints] in Cargo.toml.
mod macos {
	/// `rusage_info_v4` of sys/resource.h: a process's id and 35 counters, of which two are
	/// asked for.
	#[repr(C)]
	#[derive(Default)]
	struct Usage {
		id: [u8; 16],
		before: [u64; 7],
		footprint: u64,
		between: [u64; 20],
		most_footprint: u64,
		after: [u64; 6],
	}
	const _: () = assert!(size_of::<Usage>() == 16 + 35 * 8);
	/// RUSAGE_INFO_V4.
	const USAGE: i32 = 4;

	unsafe extern "C" {
		fn proc_pid_rusage(pid: i32, which: i32, usage: *mut Usage) -> i32;
	}

	/// What the system counts as the process's own: resident or compressed.
	pub fn memory_of(pid: u32) -> Option<(u64, Option<u64>)> {
		let mut usage = Usage::default();
		// SAFETY: any process id may be asked for; it writes a `rusage_info_v4` to `usage`,
		// which is laid out as one and lives on the stack for the call.
		let result = unsafe { proc_pid_rusage(pid as i32, USAGE, &mut usage) };
		(result == 0).then_some((usage.footprint, Some(usage.most_footprint)))
	}
}

/// The Windows calls. Each returns `None` (or `false`) to mean "couldn't do
/// it here; ask std", never a final failure.
#[cfg(windows)]
#[allow(unsafe_code)] // One of the few places: see [lints] in Cargo.toml.
mod windows {
	use std::ffi::c_void;
	use std::fs::File;
	use std::io;
	use std::os::windows::ffi::OsStrExt;
	use std::os::windows::io::FromRawHandle;
	use std::path::Path;

	/// Windows' classic path limit, in UTF-16 units including the final NUL.
	/// Longer paths need the `\\?\` form, which std handles.
	const MAX_PATH: usize = 260;

	// What std passes to CreateFileW for `.create(true).append(true)`.
	/// FILE_GENERIC_WRITE without FILE_WRITE_DATA, so every write appends.
	const APPEND_ACCESS: u32 = 0x0012_0114;
	/// FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE.
	const SHARE_ALL: u32 = 0x0000_0007;
	const OPEN_ALWAYS: u32 = 4;
	// For creating or emptying a file. std's `File::create` opens with
	// OPEN_ALWAYS and then truncates, because CREATE_ALWAYS is refused for an
	// existing hidden or system file; here that failure goes to std, which
	// handles it.
	const GENERIC_WRITE: u32 = 0x4000_0000;
	const CREATE_ALWAYS: u32 = 2;
	// For opening a file that's there to read and write, as std does.
	const GENERIC_READ: u32 = 0x8000_0000;
	const OPEN_EXISTING: u32 = 3;
	const MOVEFILE_REPLACE_EXISTING: u32 = 0x0000_0001;
	const INVALID_FILE_ATTRIBUTES: u32 = u32::MAX;
	const ERROR_FILE_NOT_FOUND: i32 = 2;
	const ERROR_PATH_NOT_FOUND: i32 = 3;
	const BCRYPT_USE_SYSTEM_PREFERRED_RNG: u32 = 0x0000_0002;

	#[link(name = "kernel32")]
	unsafe extern "system" {
		fn CreateFileW(
			name: *const u16,
			access: u32,
			share_mode: u32,
			security_attributes: *mut c_void,
			creation_disposition: u32,
			flags_and_attributes: u32,
			template: *mut c_void,
		) -> *mut c_void;
		fn MoveFileExW(from: *const u16, to: *const u16, flags: u32) -> i32;
		fn DeleteFileW(name: *const u16) -> i32;
		fn GetFileAttributesW(name: *const u16) -> u32;
		fn OpenProcess(access: u32, inherit: i32, pid: u32) -> *mut c_void;
		fn CloseHandle(handle: *mut c_void) -> i32;
		fn K32GetProcessMemoryInfo(
			process: *mut c_void,
			counters: *mut MemoryCounters,
			size: u32,
		) -> i32;
	}

	/// PROCESS_QUERY_LIMITED_INFORMATION | PROCESS_VM_READ: what reading a
	/// process's memory counters needs.
	const QUERY_MEMORY: u32 = 0x1000 | 0x0010;

	/// PROCESS_MEMORY_COUNTERS.
	#[repr(C)]
	#[derive(Default)]
	struct MemoryCounters {
		size: u32,
		page_faults: u32,
		peak_working_set: usize,
		working_set: usize,
		pools: [usize; 4],
		pagefile: usize,
		peak_pagefile: usize,
	}

	pub fn memory_of(pid: u32) -> Option<(u64, Option<u64>)> {
		// SAFETY: any process id may be asked for; a null handle is failure.
		let process = unsafe { OpenProcess(QUERY_MEMORY, 0, pid) };
		if process.is_null() {
			return None;
		}
		let mut counters = MemoryCounters {
			size: size_of::<MemoryCounters>() as u32,
			..MemoryCounters::default()
		};
		// SAFETY: `process` is a handle we opened, and `counters` is the
		// structure, as long as it says.
		let read = unsafe { K32GetProcessMemoryInfo(process, &mut counters, counters.size) };
		// SAFETY: `process` is ours, closed once.
		unsafe { CloseHandle(process) };
		let (now, peak) = (counters.working_set, counters.peak_working_set);
		(read != 0).then_some((now as u64, Some(peak as u64)))
	}

	#[link(name = "bcrypt")]
	unsafe extern "system" {
		fn BCryptGenRandom(
			algorithm: *mut c_void,
			buffer: *mut u8,
			buffer_len: u32,
			flags: u32,
		) -> i32;
	}

	#[link(name = "kernel32")]
	unsafe extern "system" {
		fn GetStdHandle(which: u32) -> *mut c_void;
		fn GetConsoleMode(console: *mut c_void, mode: *mut u32) -> i32;
		fn SetConsoleMode(console: *mut c_void, mode: u32) -> i32;
	}

	/// STD_INPUT_HANDLE, as a DWORD: -10.
	const STD_INPUT: u32 = -10i32 as u32;
	const ENABLE_ECHO_INPUT: u32 = 0x0004;

	/// The console's echo on or off: whether it could be.
	pub fn echo(on: bool) -> bool {
		// SAFETY: GetStdHandle takes no pointer. GetConsoleMode writes one
		// u32 to `mode`, which lives on the stack for the call; it fails, and
		// writes nothing to be read, where the handle is no console's.
		// SetConsoleMode takes the handle and a value.
		unsafe {
			let console = GetStdHandle(STD_INPUT);
			let mut mode = 0u32;
			if console.is_null() || GetConsoleMode(console, &mut mode) == 0 {
				return false;
			}
			let mode = match on {
				true => mode | ENABLE_ECHO_INPUT,
				false => mode & !ENABLE_ECHO_INPUT,
			};
			SetConsoleMode(console, mode) != 0
		}
	}

	/// Returns the NTSTATUS.
	pub fn bcrypt_gen_random(seed: &mut [u8; 32]) -> i32 {
		// SAFETY: `seed` is valid for writes of its 32 bytes. A null algorithm
		// handle with BCRYPT_USE_SYSTEM_PREFERRED_RNG is the documented way to
		// use the system's preferred RNG.
		unsafe {
			BCryptGenRandom(
				std::ptr::null_mut(),
				seed.as_mut_ptr(),
				seed.len() as u32,
				BCRYPT_USE_SYSTEM_PREFERRED_RNG,
			)
		}
	}

	/// `path` as a NUL-terminated UTF-16 string on the stack, or `None` if it
	/// contains a NUL or is too long (std reports or handles those).
	fn wide(path: &Path) -> Option<[u16; MAX_PATH]> {
		super::nul_terminated(path.as_os_str().encode_wide())
	}

	pub fn open_append(path: &Path) -> Option<File> {
		create_file(path, APPEND_ACCESS, OPEN_ALWAYS)
	}

	pub fn create(path: &Path) -> Option<File> {
		create_file(path, GENERIC_WRITE, CREATE_ALWAYS)
	}

	pub fn open_read(path: &Path) -> Option<File> {
		create_file(path, GENERIC_READ, OPEN_EXISTING)
	}

	pub fn open_read_write(path: &Path) -> Option<File> {
		create_file(path, GENERIC_READ | GENERIC_WRITE, OPEN_EXISTING)
	}

	/// Whether it was removed (`false`: there was nothing to remove).
	pub fn remove_file(path: &Path) -> Option<bool> {
		let name = wide(path)?;
		// SAFETY: `name` is NUL-terminated.
		if unsafe { DeleteFileW(name.as_ptr()) } != 0 {
			return Some(true);
		}
		match io::Error::last_os_error().raw_os_error() {
			Some(ERROR_FILE_NOT_FOUND | ERROR_PATH_NOT_FOUND) => Some(false),
			_ => None,
		}
	}

	fn create_file(path: &Path, access: u32, disposition: u32) -> Option<File> {
		let name = wide(path)?;
		// SAFETY: `name` is NUL-terminated; null security attributes and
		// template are allowed.
		let handle = unsafe {
			CreateFileW(
				name.as_ptr(),
				access,
				SHARE_ALL,
				std::ptr::null_mut(),
				disposition,
				0,
				std::ptr::null_mut(),
			)
		};
		// INVALID_HANDLE_VALUE.
		if handle as isize == -1 {
			return None;
		}
		// SAFETY: `handle` is a valid file handle we own; `File` closes it.
		Some(unsafe { File::from_raw_handle(handle) })
	}

	pub fn rename(from: &Path, to: &Path) -> bool {
		let (Some(from), Some(to)) = (wide(from), wide(to)) else {
			return false;
		};
		// SAFETY: both names are NUL-terminated.
		unsafe { MoveFileExW(from.as_ptr(), to.as_ptr(), MOVEFILE_REPLACE_EXISTING) != 0 }
	}

	pub fn exists(path: &Path) -> Option<bool> {
		let name = wide(path)?;
		// SAFETY: `name` is NUL-terminated.
		let attributes = unsafe { GetFileAttributesW(name.as_ptr()) };
		if attributes != INVALID_FILE_ATTRIBUTES {
			return Some(true);
		}
		// Only "no such file" is a definite no; anything else, ask std.
		match io::Error::last_os_error().raw_os_error() {
			Some(ERROR_FILE_NOT_FOUND) => Some(false),
			_ => None,
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::{allocations_during, temp_dir};
	use std::fs;
	use std::io::Write;

	#[test]
	fn default_data_dir_is_absolute_and_named_for_tabminer() {
		let dir = default_data_dir().expect("home directory");
		assert!(dir.is_absolute(), "{}", dir.display());
		let name = dir.file_name().unwrap().to_str().unwrap();
		assert_eq!(name.trim_start_matches('.').to_lowercase(), "tabminer");
	}

	#[test]
	fn devices_and_links_are_told_from_files() {
		let dir = temp_dir("devices");
		let file = dir.join("file");
		assert!(is_special(Path::new(NULL_DEVICE)));
		assert!(!is_special(&file), "nothing there");
		fs::write(&file, "").unwrap();
		assert!(!is_special(&file));
		assert!(!is_special(&dir));
		let link = dir.join("link");
		assert!(!make_link(&file, &link) || is_special(&link));
		let _ = fs::remove_dir_all(dir);

		for name in ["NUL", "nul", "Con", "COM1", "lpt9"] {
			assert!(is_windows_device(name.as_ref()), "{name}");
		}
		for name in ["main.log", "null", "COM", "COM10", "COMX", "é"] {
			assert!(!is_windows_device(name.as_ref()), "{name}");
		}
	}

	#[test]
	fn fill_entropy_gives_fresh_bytes() {
		let mut a = [0u8; 32];
		let mut b = [0u8; 32];
		fill_entropy(&mut a).unwrap();
		fill_entropy(&mut b).unwrap();
		assert_ne!(a, [0; 32]);
		assert_ne!(a, b);
	}

	#[test]
	fn entropy_errors_are_specific() {
		let code = |kind| entropy_open_error(&io::Error::from(kind)).code().clone();
		assert_eq!(code(io::ErrorKind::NotFound), Code::EntropySourceNotFound);
		assert_eq!(
			code(io::ErrorKind::PermissionDenied),
			Code::EntropySourcePermissionDenied
		);
		assert!(matches!(
			code(io::ErrorKind::Other),
			Code::UnknownIOError { .. }
		));
		assert!(entropy_status(0).is_ok());
		// STATUS_INVALID_PARAMETER, as a signed NTSTATUS.
		let status = 0xC000_000D_u32 as i32;
		assert_eq!(
			entropy_status(status).unwrap_err().code(),
			&Code::EntropySourceFailed(status)
		);
	}

	#[test]
	fn open_append_creates_then_appends() {
		let dir = temp_dir("platform_open_append");
		let path = dir.join("a.log");
		open_append(&path).unwrap().write_all(b"one\n").unwrap();
		open_append(&path).unwrap().write_all(b"two\n").unwrap();
		assert_eq!(fs::read_to_string(&path).unwrap(), "one\ntwo\n");
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn create_empties_an_existing_file() {
		let dir = temp_dir("platform_create");
		let path = dir.join("a.dat");
		create(&path).unwrap().write_all(b"long contents").unwrap();
		create(&path).unwrap().write_all(b"new").unwrap();
		assert_eq!(fs::read_to_string(&path).unwrap(), "new");
		// Like `open_append`: the same errors everywhere.
		assert_eq!(
			create(&dir).unwrap_err().kind(),
			io::ErrorKind::IsADirectory
		);
		assert_eq!(
			create(&dir.join("missing").join("a.dat"))
				.unwrap_err()
				.kind(),
			io::ErrorKind::NotFound
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn open_append_errors_are_the_same_everywhere() {
		let dir = temp_dir("platform_open_errors");
		let kind = |path: &Path| open_append(path).unwrap_err().kind();
		assert_eq!(kind(&dir), io::ErrorKind::IsADirectory);
		assert_eq!(
			kind(&dir.join("missing").join("a.log")),
			io::ErrorKind::NotFound
		);
		// The translation: access denied means "is a directory" only when
		// there's a directory at the path.
		let denied = || io::Error::from(io::ErrorKind::PermissionDenied);
		assert_eq!(
			open_error(denied(), &dir).kind(),
			io::ErrorKind::IsADirectory
		);
		let file = dir.join("file");
		assert_eq!(
			open_error(denied(), &file).kind(),
			io::ErrorKind::PermissionDenied
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn files_are_read_and_written_anywhere() {
		let dir = temp_dir("platform_read_write_at");
		let path = dir.join("f");
		assert_eq!(
			open_read_write(&path).unwrap_err().kind(),
			io::ErrorKind::NotFound
		);
		assert_eq!(
			open_read_write(&dir).unwrap_err().kind(),
			io::ErrorKind::IsADirectory
		);
		std::fs::write(&path, b"0123456789").unwrap();
		let file = open_read_write(&path).unwrap();
		write_all_at(&file, b"abc", 4).unwrap();
		let mut buf = [0; 5];
		read_exact_at(&file, &mut buf, 3).unwrap();
		assert_eq!(&buf, b"3abc7");
		// Past the end: zeros up to there.
		write_all_at(&file, b"xy", 12).unwrap();
		assert_eq!(std::fs::read(&path).unwrap(), b"0123abc789\0\0xy");
		for offset in [10, 14, 1000] {
			let e = read_exact_at(&file, &mut buf, offset).unwrap_err();
			assert_eq!(e.kind(), io::ErrorKind::UnexpectedEof, "at {offset}");
		}
		sync_dir(&dir).unwrap();
		drop(file);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn rename_and_exists() {
		let dir = temp_dir("platform_rename");
		let (a, b) = (dir.join("a.log"), dir.join("b.log"));
		assert!(!exists(&a));
		assert!(exists(&dir));
		fs::write(&a, "x").unwrap();
		assert!(exists(&a));
		rename(&a, &b).unwrap();
		assert!(!exists(&a));
		assert_eq!(fs::read_to_string(&b).unwrap(), "x");
		// Replaces an existing file, like fs::rename.
		fs::write(&a, "y").unwrap();
		rename(&a, &b).unwrap();
		assert_eq!(fs::read_to_string(&b).unwrap(), "y");
		assert_eq!(rename(&a, &b).unwrap_err().kind(), io::ErrorKind::NotFound);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn an_open_file_can_be_renamed() {
		// Rotation renames the log file while it's open.
		let dir = temp_dir("platform_rename_open");
		let (a, b) = (dir.join("a.log"), dir.join("b.log"));
		let mut file = open_append(&a).unwrap();
		file.write_all(b"one\n").unwrap();
		rename(&a, &b).unwrap();
		file.write_all(b"two\n").unwrap();
		drop(file);
		assert_eq!(fs::read_to_string(&b).unwrap(), "one\ntwo\n");
		assert!(!exists(&a));
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn long_paths_work_too() {
		// Past Windows' 260-unit limit, so std handles it there.
		let dir = temp_dir("platform_long_paths");
		let long = dir.join("d".repeat(200)).join("a".repeat(200));
		fs::create_dir(long.parent().unwrap()).unwrap();
		let renamed = long.with_extension("old");
		assert!(!exists(&long));
		open_append(&long).unwrap().write_all(b"x").unwrap();
		assert!(exists(&long));
		rename(&long, &renamed).unwrap();
		assert!(!exists(&long));
		assert!(exists(&renamed));
		open_read_write(&renamed).unwrap().write_all(b"y").unwrap();
		remove_file(&renamed).unwrap();
		assert!(!exists(&renamed));
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_processes_memory_is_told() {
		let (now, peak) = memory_of(std::process::id()).unwrap();
		assert!(now > 1 << 20, "{now}");
		// What's written to is all there.
		let held = std::hint::black_box(vec![1u8; 32 << 20]);
		let (with, _) = memory_of(std::process::id()).unwrap();
		assert!(with >= held.len() as u64, "{with}");
		assert!(peak.is_none_or(|peak| peak >= now), "{peak:?} {now}");
		assert_eq!(memory_of(u32::MAX), None);
		// What each OS says, read.
		let status = "Name:\tx\nVmHWM:\t    2048 kB\nVmRSS:\t    1024 kB\nThreads:\t1\n";
		assert_eq!(status_memory(status), Some((1 << 20, Some(2 << 20))));
		assert_eq!(status_memory("VmRSS:\t1 kB\n"), None);
		assert_eq!(status_memory("VmRSS:\t1 MB\nVmHWM:\t1 kB\n"), None);
		assert_eq!(kilobytes("  4321\n"), Some(4321 * 1024));
		assert_eq!(
			(
				kilobytes(""),
				kilobytes("x"),
				kilobytes(&u64::MAX.to_string())
			),
			(None, None, None)
		);
	}

	#[test]
	fn where_a_processes_memory_is_is_told() {
		let map = |at: &str, name: &str, resident: u32, huge: u32| {
			format!(
				"{at} rw-p 00000000 00:00 0 {name}\nSize: 9 kB\nKernelPageSize: 4 kB\n\
				 Rss: {resident} kB\nAnonHugePages: {huge} kB\nVmFlags: rd wr\n"
			)
		};
		let maps = [
			map("10000-20000", "/a/program", 1024, 0),
			map("20000-30000", "/a/library (deleted)", 512, 0),
			map("30000-40000", "[heap]", 1023, 0),
			map("7f0000000000-7f0000200000", "", 2048, 2048),
			map("7f0000400000-7f0000600000", "", 1024, 0),
			map("7f0000600000-7f0000601000", "", 4, 0),
		];
		assert_eq!(
			kinds_of_memory(&maps.concat()),
			[
				"3.0 MB in 2 2048 KiB long, 2.0 of it in huge pages, else in those of 4 KiB",
				"1.5 MB in 2 files, 0.0 of it in huge pages, else in those of 4 KiB",
			]
		);
		assert!(kinds_of_memory("").is_empty());
		assert!(kinds_of_memory("no-map\n\nRss: x kB\n").is_empty());
		// What macOS says, but for what isn't the process's own.
		let said = "Process:  x [1]\nPhysical footprint:         9.1M\n\nREGION TYPE  SIZE  \n\
		            __TEXT  1K\nMALLOC_LARGE (empty)  3M \nStack  2M\nTOTAL  5M\n";
		assert_eq!(
			own_kinds(said.as_bytes()),
			[
				"Physical footprint:         9.1M",
				"REGION TYPE  SIZE",
				"MALLOC_LARGE (empty)  3M",
				"Stack  2M",
				"TOTAL  5M"
			]
		);
		// This one's, where the OS says.
		let own = memory_by_kind(std::process::id());
		assert!(own.iter().all(|line| !line.is_empty()), "{own:?}");
		assert!(memory_by_kind(u32::MAX).is_empty());
	}

	#[test]
	fn as_many_unread_bytes_are_kept_as_the_os_lets() {
		assert_eq!(
			(kept_of(425_984, true), kept_of(65_536, false)),
			(212_992, 65_536)
		);
		assert_eq!((kept_of(-1, false), kept_of(-1, true)), (0, 0));
		let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
		let first = keep_unread(&socket, 0).unwrap();
		assert!(first > 0);
		// Never fewer than it kept before; and more if it's asked to, unless that's
		// over its limit. (What it kept at first isn't.)
		assert_eq!(keep_unread(&socket, first / 2).unwrap(), first);
		socket::keep(&socket, (first / 2) as i32);
		assert!(keep_unread(&socket, 0).unwrap() < first);
		assert_eq!(keep_unread(&socket, first).unwrap(), first);
		let more = keep_unread(&socket, 1 << 20).unwrap();
		assert!(more >= first, "{more} {first}");
		assert_eq!(keep_unread(&socket, 1).unwrap(), more);
		// Packets come as ever.
		socket
			.send_to(b"abc", socket.local_addr().unwrap())
			.unwrap();
		let mut read = [0; 8];
		assert_eq!(socket.recv(&mut read).unwrap(), 3);
	}

	#[test]
	fn files_are_opened_and_removed_as_std_does() {
		let dir = temp_dir("platform_remove");
		let a = dir.join("a.dat");
		// Not there: neither opened nor removed.
		let kind = |e: io::Error| e.kind();
		assert_eq!(
			open_read_write(&a).map_err(kind).err(),
			Some(io::ErrorKind::NotFound)
		);
		assert_eq!(
			remove_file(&a).map_err(kind).err(),
			Some(io::ErrorKind::NotFound)
		);
		let missing = dir.join("none").join("a.dat");
		assert_eq!(
			remove_file(&missing).map_err(kind).err(),
			Some(io::ErrorKind::NotFound)
		);
		// There: read and written, wherever; then removed.
		fs::write(&a, b"abcd").unwrap();
		let file = open_read_write(&a).unwrap();
		write_all_at(&file, b"XY", 1).unwrap();
		let mut read = [0; 4];
		read_exact_at(&file, &mut read, 0).unwrap();
		assert_eq!(&read, b"aXYd");
		drop(file);
		remove_file(&a).unwrap();
		assert!(!exists(&a));
		// A directory isn't a file to remove.
		assert!(remove_file(&dir).is_err());
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn file_operations_do_not_allocate() {
		let dir = temp_dir("platform_no_alloc");
		let (a, b) = (dir.join("a.log"), dir.join("b.log"));
		let n = allocations_during(|| {
			for _ in 0..10 {
				let file = open_append(&a).unwrap();
				assert!(exists(&a));
				assert!(!exists(&b));
				rename(&a, &b).unwrap();
				drop(file);
				rename(&b, &a).unwrap();
				drop(create(&b).unwrap());
				rename(&b, &a).unwrap();
				drop(open_read_write(&a).unwrap());
				remove_file(&a).unwrap();
				assert!(remove_file(&a).is_err());
			}
		});
		assert_eq!(n, 0);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn nul_terminated_paths() {
		let units = |s: &str| s.encode_utf16().collect::<Vec<u16>>();
		let wide = |s: &str| nul_terminated::<6>(units(s).into_iter());
		assert_eq!(wide(""), Some([0; 6]));
		let abc = units("abc");
		assert_eq!(wide("abc"), Some([abc[0], abc[1], abc[2], 0, 0, 0]));
		// Five units plus the NUL fill it exactly; six don't fit.
		let full = wide("abcde").unwrap();
		assert_eq!((full[4], full[5]), (units("e")[0], 0));
		assert_eq!(wide("abcdef"), None);
		// An embedded NUL would cut the path short.
		assert_eq!(wide("a\0b"), None);
		// Non-ASCII takes one or two UTF-16 units.
		assert_eq!(wide("é𝄞").unwrap()[..4], [0xE9, 0xD834, 0xDD1E, 0]);
	}

	#[test]
	fn icmp_error_reports() {
		assert!(is_icmp_error_report(&io::Error::from(
			io::ErrorKind::ConnectionReset
		)));
		assert!(!is_icmp_error_report(&io::Error::from(
			io::ErrorKind::Interrupted
		)));
	}
}
