//! The address book: every peer address we know, with a little history,
//! kept across restarts in `<data dir>/state/peers.dat`. See
//! `docs/protocol.md`, "Address book (peers.dat)".
//!
//! For now its addresses come from completed handshakes, both ways: a node
//! sends everything from its listening socket, so the address a peer
//! connects from is usually where it listens. `PEERS` messages will add
//! more. The peer table owns the book and changes it under its lock, only on
//! rare events (a handshake completing, a seed connecting or dropping). The
//! timer thread writes it out, through `BookFile`.
//!
//! The file is replaced whole each time: written to `peers.dat.tmp`, synced
//! to disk, then renamed over `peers.dat`. So `peers.dat` is always a whole
//! file, the old one or the new one, even after a crash or a power cut. A
//! checksum covers all of it, and anything wrong with it at startup stops
//! the node (see `AddressBook::decode`).
//!
//! The format, little-endian:
//!
//! ```text
//! header, 40 bytes
//!   0..8    magic "TABPEERS"
//!   8..12   format version (1)
//!   12..16  record size (40)
//!   16..20  record count
//!   20..24  reserved, zero
//!   24..40  checksum: the first 16 bytes of BLAKE3 of bytes 0..24, then
//!           every record
//! record, 40 bytes
//!   0..4    IPv4 address
//!   4..6    port
//!   6       flags: 1 tried, 2 anchor
//!   7       failed attempts since the last success
//!   8..16   last seen (Unix seconds)
//!   16..24  last success (Unix seconds)
//!   24..32  last attempt (Unix seconds, 0 for none)
//!   32..40  reserved, zero
//! ```

use crate::blake3;
use crate::error::{Code, Error, PeersFileProblem};
use crate::platform;
use std::collections::HashMap;
use std::ffi::OsString;
use std::fs;
use std::io::{self, Write};
use std::net::{Ipv4Addr, SocketAddrV4};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

/// The most addresses the book holds. Fixed, so it's the same on every run
/// and a file written by one run always fits the next.
pub const MAX_ADDRESSES: usize = 65_536;

/// A connected peer's last-seen time is brought up to date only once it's
/// this far behind, so steady connections don't make every interval
/// rewrite the file. (Bitcoin updates its addresses' times as rarely.)
pub const SEEN_STEP: Duration = Duration::from_secs(20 * 60);

const MAGIC: [u8; 8] = *b"TABPEERS";
const VERSION: u32 = 1;
pub const HEADER_SIZE: usize = 40;
pub const RECORD_SIZE: usize = 40;
/// Where in the header the checksum starts; it runs to the header's end.
const CHECKSUM_AT: usize = 24;

// Record flags.
const TRIED: u8 = 1;
const ANCHOR: u8 = 2;

/// What the book knows about an address. Times are Unix seconds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Entry {
	/// We've completed a handshake with it. So far every entry is, since
	/// that's the only way addresses get in.
	pub tried: bool,
	/// One of our outbound connections: now, or (if loaded from the file
	/// and not connected since) when the file was last written. These are
	/// the ones to reconnect to first after a restart.
	pub anchor: bool,
	/// Failed attempts to connect since the last success. For the dialer;
	/// nothing records them yet.
	pub attempts: u8,
	/// When we last heard from it, to within `SEEN_STEP` while connected.
	pub last_seen: u64,
	/// When we last completed a handshake with it.
	pub last_success: u64,
	/// When we last tried to connect to it; 0 for never. For the dialer.
	pub last_attempt: u64,
}

pub struct AddressBook {
	entries: HashMap<SocketAddrV4, Entry>,
	capacity: usize,
	/// The book's clock: `base` was `base_unix` in Unix seconds. Times come
	/// in as `Instant`s, like everywhere in the peer table (so tests can use
	/// a made-up clock), and are stored as Unix seconds from this.
	base: Instant,
	base_unix: u64,
	/// Something changed since the last `encode`.
	changed: bool,
}

impl AddressBook {
	/// An empty book with room for `capacity` addresses, allocated now:
	/// twice over, as the peer table's map is, so adding and removing never
	/// allocates.
	pub fn new(capacity: usize, now: Instant) -> Self {
		let unix = SystemTime::now()
			.duration_since(UNIX_EPOCH)
			.map_or(0, |d| d.as_secs());
		Self {
			entries: HashMap::with_capacity(2 * capacity),
			capacity,
			base: now,
			base_unix: unix,
			changed: false,
		}
	}

	pub fn len(&self) -> usize {
		self.entries.len()
	}

	pub fn is_empty(&self) -> bool {
		self.entries.is_empty()
	}

	pub fn get(&self, addr: &SocketAddrV4) -> Option<&Entry> {
		self.entries.get(addr)
	}

	/// Whether something changed since the last `encode`.
	pub fn changed(&self) -> bool {
		self.changed
	}

	/// `t` in Unix seconds, by the book's clock.
	fn unix(&self, t: Instant) -> u64 {
		self.base_unix + t.saturating_duration_since(self.base).as_secs()
	}

	/// A handshake with `addr` completed: it's tried, and seen and
	/// successful now. If we connected to it (`outbound`), it's an anchor
	/// while connected. Not added if the book is full.
	pub fn connected(&mut self, addr: SocketAddrV4, outbound: bool, now: Instant) {
		if self.entries.len() >= self.capacity && !self.entries.contains_key(&addr) {
			return;
		}
		let t = self.unix(now);
		let entry = self.entries.entry(addr).or_default();
		*entry = Entry {
			tried: true,
			anchor: entry.anchor || outbound,
			attempts: 0,
			last_seen: t,
			last_success: t,
			last_attempt: entry.last_attempt,
		};
		self.changed = true;
	}

	/// Our outbound connection to `addr` ended: it's no longer an anchor.
	pub fn disconnected(&mut self, addr: &SocketAddrV4) {
		if let Some(entry) = self.entries.get_mut(addr)
			&& entry.anchor
		{
			entry.anchor = false;
			self.changed = true;
		}
	}

	/// We heard from connected peer `addr` at `heard`: its last-seen time
	/// moves up, if it's at least `SEEN_STEP` behind.
	pub fn seen(&mut self, addr: &SocketAddrV4, heard: Instant) {
		let t = self.unix(heard);
		if let Some(entry) = self.entries.get_mut(addr)
			&& t >= entry.last_seen + SEEN_STEP.as_secs()
		{
			entry.last_seen = t;
			self.changed = true;
		}
	}

	/// The most bytes `encode` writes: a full book's file.
	pub fn max_file_size(&self) -> usize {
		HEADER_SIZE + RECORD_SIZE * self.capacity
	}

	/// Puts the file's contents in `out` (emptied first): the header, then a
	/// record per address. The checksum is left as zeros for `seal`, which
	/// runs after the peer table is unlocked. With `max_file_size` room in
	/// `out`, this never allocates.
	pub fn encode(&mut self, out: &mut Vec<u8>) {
		out.clear();
		out.extend_from_slice(&MAGIC);
		out.extend_from_slice(&VERSION.to_le_bytes());
		out.extend_from_slice(&(RECORD_SIZE as u32).to_le_bytes());
		out.extend_from_slice(&(self.entries.len() as u32).to_le_bytes());
		// Reserved, then the checksum.
		out.extend_from_slice(&[0; HEADER_SIZE - 20]);
		for (addr, entry) in &self.entries {
			let mut flags = 0;
			if entry.tried {
				flags |= TRIED;
			}
			if entry.anchor {
				flags |= ANCHOR;
			}
			out.extend_from_slice(&addr.ip().octets());
			out.extend_from_slice(&addr.port().to_le_bytes());
			out.extend_from_slice(&[flags, entry.attempts]);
			out.extend_from_slice(&entry.last_seen.to_le_bytes());
			out.extend_from_slice(&entry.last_success.to_le_bytes());
			out.extend_from_slice(&entry.last_attempt.to_le_bytes());
			out.extend_from_slice(&[0; 8]);
		}
		self.changed = false;
	}

	/// Reads a peers file's contents into this book, which must be empty.
	/// Returns how many addresses it held. Any problem means the file isn't
	/// one we wrote, or was damaged: the node stops rather than guess.
	pub fn decode(&mut self, file: &[u8]) -> Result<usize, PeersFileProblem> {
		use PeersFileProblem::*;
		// The magic first, as far as the file goes: something else that's
		// short is still something else, not a short peers file.
		let start = &file[..file.len().min(MAGIC.len())];
		if *start != MAGIC[..start.len()] {
			return Err(NotAPeersFile);
		}
		let header = file.get(..HEADER_SIZE).ok_or(WrongLength)?;
		let version = u32_at(header, 8);
		if version != VERSION {
			return Err(UnsupportedVersion(version));
		}
		let record_size = u32_at(header, 12);
		if record_size as usize != RECORD_SIZE {
			return Err(WrongRecordSize(record_size));
		}
		let count = u32_at(header, 16);
		if header[20..CHECKSUM_AT] != [0; 4] {
			return Err(BadHeader);
		}
		if file.len() != HEADER_SIZE + RECORD_SIZE * count as usize {
			return Err(WrongLength);
		}
		if count as usize > self.capacity {
			return Err(TooManyAddresses(count));
		}
		if header[CHECKSUM_AT..] != checksum(file) {
			return Err(BadChecksum);
		}
		// The length check above means there's nothing left over.
		let (records, _) = file[HEADER_SIZE..].as_chunks::<RECORD_SIZE>();
		for (i, record) in records.iter().enumerate() {
			let ip = Ipv4Addr::new(record[0], record[1], record[2], record[3]);
			let addr = SocketAddrV4::new(ip, u16::from_le_bytes([record[4], record[5]]));
			let flags = record[6];
			let entry = Entry {
				tried: flags & TRIED != 0,
				anchor: flags & ANCHOR != 0,
				attempts: record[7],
				last_seen: u64_at(record, 8),
				last_success: u64_at(record, 16),
				last_attempt: u64_at(record, 24),
			};
			let valid = flags & !(TRIED | ANCHOR) == 0
				&& record[32..] == [0; 8]
				&& !ip.is_unspecified()
				&& addr.port() != 0;
			// An address already listed is invalid too.
			if !valid || self.entries.insert(addr, entry).is_some() {
				return Err(BadRecord(i as u32));
			}
		}
		Ok(count as usize)
	}
}

/// Fills in the checksum of a file `AddressBook::encode` made.
pub fn seal(file: &mut [u8]) {
	let sum = checksum(file);
	file[CHECKSUM_AT..HEADER_SIZE].copy_from_slice(&sum);
}

/// The first 16 bytes of BLAKE3 of the file, leaving out the checksum.
fn checksum(file: &[u8]) -> [u8; HEADER_SIZE - CHECKSUM_AT] {
	let mut hasher = blake3::Hasher::new();
	hasher
		.update(&file[..CHECKSUM_AT])
		.update(&file[HEADER_SIZE..]);
	let mut sum = [0; HEADER_SIZE - CHECKSUM_AT];
	hasher.finalize_xof(&mut sum);
	sum
}

fn u32_at(bytes: &[u8], at: usize) -> u32 {
	u32::from_le_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

fn u64_at(bytes: &[u8], at: usize) -> u64 {
	let mut b = [0; 8];
	b.copy_from_slice(&bytes[at..at + 8]);
	u64::from_le_bytes(b)
}

/// Where a write goes first: `peers.dat.tmp`, next to `peers.dat`.
pub fn tmp_path(path: &Path) -> PathBuf {
	let mut tmp = OsString::from(path.as_os_str());
	tmp.push(".tmp");
	tmp.into()
}

/// The peers file's contents, or `None` if there isn't one (the first run,
/// or it was moved away). A leftover `peers.dat.tmp`, from a write cut
/// short, is removed first; `peers.dat` itself is whole either way.
pub fn read(path: &Path) -> Result<Option<Vec<u8>>, Error> {
	let _ = fs::remove_file(tmp_path(path));
	// Checked first because OSes report reading a directory differently.
	if path.is_dir() {
		return Err(peers_file_error(path, PeersFileProblem::IsDirectory));
	}
	match fs::read(path) {
		Ok(bytes) => Ok(Some(bytes)),
		Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
		Err(e) => Err(io_error(path, &e)),
	}
}

/// Loads the peers file at `path` into `book`, which must be empty, if
/// there is one, and returns how many addresses it held. A file that's
/// invalid stops the node: `PeersFile`, saying what's wrong with it.
pub fn load(book: &mut AddressBook, path: &Path) -> Result<usize, Error> {
	let Some(file) = read(path)? else {
		return Ok(0);
	};
	book.decode(&file)
		.map_err(|problem| peers_file_error(path, problem))
}

/// The timer thread's end of the peers file: where it goes, how often it's
/// written, and a buffer for its contents.
pub struct BookFile {
	path: PathBuf,
	tmp: PathBuf,
	/// The file's contents: encoded under the peer table's lock, then sealed
	/// and written after. Room for a full book, allocated here.
	buf: Vec<u8>,
	/// `--peers-write-interval`.
	interval: Duration,
	/// When it was last time to write (whether or not anything was).
	last_due: Instant,
	/// The last write failed, so the next one is due even if nothing
	/// changed.
	retry: bool,
}

impl BookFile {
	/// Writes go to `path` every `interval` from `now`, when something
	/// changed. `max_file_size` is the book's (`AddressBook::max_file_size`).
	pub fn new(path: PathBuf, max_file_size: usize, interval: Duration, now: Instant) -> Self {
		Self {
			tmp: tmp_path(&path),
			path,
			buf: Vec::with_capacity(max_file_size),
			interval,
			last_due: now,
			retry: false,
		}
	}

	pub fn path(&self) -> &Path {
		&self.path
	}

	/// Whether it's time to look at the book again: `interval` since last
	/// time.
	pub fn due(&mut self, now: Instant) -> bool {
		if now.saturating_duration_since(self.last_due) < self.interval {
			return false;
		}
		self.last_due = now;
		true
	}

	/// Whether to write even if the book hasn't changed: the last write
	/// failed.
	pub fn retry(&self) -> bool {
		self.retry
	}

	/// The buffer for `AddressBook::encode`.
	pub fn buffer(&mut self) -> &mut Vec<u8> {
		&mut self.buf
	}

	/// Seals what `encode` put in the buffer and writes it: to the temporary
	/// file, synced to disk, then renamed over the real one. Holds no lock.
	/// Allocates only if it fails. After a failure, the real file is as it
	/// was, what's left of the temporary one is removed, and the next
	/// interval writes again. The error names the file that failed.
	pub fn write(&mut self) -> Result<(), Error> {
		seal(&mut self.buf);
		let result = write_synced(&self.tmp, &self.buf)
			.map_err(|e| io_error(&self.tmp, &e))
			.and_then(|()| {
				platform::rename(&self.tmp, &self.path).map_err(|e| io_error(&self.path, &e))
			});
		if result.is_err() {
			let _ = fs::remove_file(&self.tmp);
		}
		self.retry = result.is_err();
		result
	}
}

/// Writes `contents` to a new file at `path`, and syncs it to disk.
fn write_synced(path: &Path, contents: &[u8]) -> io::Result<()> {
	let mut file = platform::create(path)?;
	file.write_all(contents)?;
	// Before the rename: otherwise a power cut could leave `peers.dat`
	// naming a file whose contents never reached the disk.
	file.sync_all()
}

fn peers_file_error(path: &Path, problem: PeersFileProblem) -> Error {
	Error::new(Code::PeersFile {
		path: path.into(),
		problem,
	})
}

/// An error reading or writing the peers file at `path`.
fn io_error(path: &Path, e: &io::Error) -> Error {
	let problem = match e.kind() {
		io::ErrorKind::PermissionDenied => PeersFileProblem::PermissionDenied,
		io::ErrorKind::IsADirectory => PeersFileProblem::IsDirectory,
		io::ErrorKind::StorageFull => PeersFileProblem::DiskFull,
		kind => {
			return Error::new(Code::UnknownIOError {
				kind,
				errno: e.raw_os_error(),
			});
		}
	};
	peers_file_error(path, problem)
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::{allocations_during, temp_dir};

	fn addr(last: u8, port: u16) -> SocketAddrV4 {
		SocketAddrV4::new(Ipv4Addr::new(203, 0, 113, last), port)
	}

	fn encoded(book: &mut AddressBook) -> Vec<u8> {
		let mut file = Vec::new();
		book.encode(&mut file);
		seal(&mut file);
		file
	}

	fn decoded(file: &[u8], capacity: usize) -> Result<AddressBook, PeersFileProblem> {
		let mut book = AddressBook::new(capacity, Instant::now());
		book.decode(file)?;
		Ok(book)
	}

	/// A book of three: an inbound peer, a seed (an anchor), and a seed
	/// that dropped.
	fn three(now: Instant) -> AddressBook {
		let mut book = AddressBook::new(8, now);
		book.connected(addr(1, 3737), false, now);
		book.connected(addr(2, 4000), true, now + Duration::from_secs(5));
		book.connected(addr(3, 3737), true, now);
		book.disconnected(&addr(3, 3737));
		book
	}

	#[test]
	fn handshakes_add_addresses_and_outbound_ones_are_anchors() {
		let now = Instant::now();
		let book = three(now);
		assert_eq!(book.len(), 3);
		let t = book.unix(now);
		let inbound = book.get(&addr(1, 3737)).unwrap();
		assert_eq!(
			*inbound,
			Entry {
				tried: true,
				anchor: false,
				attempts: 0,
				last_seen: t,
				last_success: t,
				last_attempt: 0,
			}
		);
		let seed = book.get(&addr(2, 4000)).unwrap();
		assert!(seed.anchor);
		assert_eq!((seed.last_seen, seed.last_success), (t + 5, t + 5));
		// A seed that dropped is no longer an anchor, but it's remembered.
		assert!(!book.get(&addr(3, 3737)).unwrap().anchor);
		// An anchor stays one through an inbound handshake from it: it's
		// still one to connect out to.
		let mut book = book;
		book.connected(addr(2, 4000), false, now);
		assert!(book.get(&addr(2, 4000)).unwrap().anchor);
		// The book's clock is the wall clock.
		let wall = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
		assert!(t.abs_diff(wall.as_secs()) <= 1, "{t} vs {wall:?}");
	}

	#[test]
	fn changes_are_noticed_and_encoding_clears_them() {
		let now = Instant::now();
		let mut book = AddressBook::new(8, now);
		assert!(!book.changed());
		book.connected(addr(1, 3737), false, now);
		assert!(book.changed());
		encoded(&mut book);
		assert!(!book.changed());
		// Not an anchor, so nothing to change.
		book.disconnected(&addr(1, 3737));
		book.disconnected(&addr(9, 3737));
		assert!(!book.changed());
		// Heard from just now, and less than SEEN_STEP later: no change.
		book.seen(&addr(1, 3737), now);
		book.seen(&addr(1, 3737), now + SEEN_STEP - Duration::from_secs(1));
		assert!(!book.changed());
		// SEEN_STEP later, it moves up.
		book.seen(&addr(1, 3737), now + SEEN_STEP);
		assert!(book.changed());
		let t = book.unix(now + SEEN_STEP);
		assert_eq!(book.get(&addr(1, 3737)).unwrap().last_seen, t);
		// An address that isn't in the book stays out.
		book.seen(&addr(9, 3737), now + SEEN_STEP);
		assert_eq!(book.len(), 1);
	}

	#[test]
	fn a_full_book_adds_nothing_new() {
		let now = Instant::now();
		let mut book = AddressBook::new(2, now);
		book.connected(addr(1, 1), false, now);
		book.connected(addr(2, 2), false, now);
		book.connected(addr(3, 3), false, now);
		assert_eq!(book.len(), 2);
		assert!(book.get(&addr(3, 3)).is_none());
		// One already in it is still updated.
		book.connected(addr(2, 2), true, now);
		assert!(book.get(&addr(2, 2)).unwrap().anchor);
	}

	#[test]
	fn a_file_reads_back_as_it_was_written() {
		let now = Instant::now();
		let mut book = three(now);
		let file = encoded(&mut book);
		assert_eq!(file.len(), HEADER_SIZE + 3 * RECORD_SIZE);
		assert_eq!(&file[..8], b"TABPEERS");
		let mut loaded = AddressBook::new(8, now);
		assert_eq!(loaded.decode(&file), Ok(3));
		for a in [addr(1, 3737), addr(2, 4000), addr(3, 3737)] {
			assert_eq!(loaded.get(&a), book.get(&a), "{a}");
		}
		// Loading isn't a change: the file already says it.
		assert!(!loaded.changed());
		// An empty book makes a file of just the header, which reads back.
		let empty = encoded(&mut AddressBook::new(8, now));
		assert_eq!(empty.len(), HEADER_SIZE);
		assert_eq!(decoded(&empty, 8).unwrap().len(), 0);
	}

	#[test]
	fn every_field_has_its_place() {
		let now = Instant::now();
		let mut book = AddressBook::new(1, now);
		book.entries.insert(
			addr(7, 0x1234),
			Entry {
				tried: true,
				anchor: true,
				attempts: 9,
				last_seen: 0x0102_0304_0506_0708,
				last_success: 0x1112_1314_1516_1718,
				last_attempt: 0x2122_2324_2526_2728,
			},
		);
		let file = encoded(&mut book);
		let mut expected = Vec::new();
		expected.extend_from_slice(b"TABPEERS");
		expected.extend_from_slice(&[1, 0, 0, 0, 40, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]);
		expected.extend_from_slice(&file[24..40]);
		expected.extend_from_slice(&[203, 0, 113, 7, 0x34, 0x12, 3, 9]);
		expected.extend_from_slice(&[8, 7, 6, 5, 4, 3, 2, 1]);
		expected.extend_from_slice(&[0x18, 0x17, 0x16, 0x15, 0x14, 0x13, 0x12, 0x11]);
		expected.extend_from_slice(&[0x28, 0x27, 0x26, 0x25, 0x24, 0x23, 0x22, 0x21]);
		expected.extend_from_slice(&[0; 8]);
		assert_eq!(file, expected);
		// The checksum: BLAKE3 of everything else, first 16 bytes.
		let mut hasher = blake3::Hasher::new();
		hasher.update(&file[..24]).update(&file[40..]);
		assert_eq!(file[24..40], hasher.finalize()[..16]);
	}

	#[test]
	fn anything_wrong_with_a_file_is_caught() {
		use PeersFileProblem::*;
		let now = Instant::now();
		let good = encoded(&mut three(now));
		// A change at `at` (then sealed again, unless `reseal` is false).
		let changed = |at: usize, value: u8, reseal: bool| {
			let mut file = good.clone();
			file[at] = value;
			if reseal {
				seal(&mut file);
			}
			decoded(&file, 8).err()
		};
		assert_eq!(changed(0, b'X', true), Some(NotAPeersFile));
		assert_eq!(changed(8, 2, true), Some(UnsupportedVersion(2)));
		assert_eq!(changed(12, 32, true), Some(WrongRecordSize(32)));
		assert_eq!(changed(16, 4, true), Some(WrongLength));
		assert_eq!(changed(21, 1, true), Some(BadHeader));
		// Any byte outside the checksum, changed without resealing.
		for at in [0, 9, 13, 17, 20, 40, 47, 100, good.len() - 1] {
			let expected = match at {
				0 => NotAPeersFile,
				9 => UnsupportedVersion(1 + 256),
				13 => WrongRecordSize(40 + 256),
				17 => WrongLength,
				20 => BadHeader,
				_ => BadChecksum,
			};
			assert_eq!(changed(at, good[at] ^ 1, false), Some(expected), "{at}");
		}
		// Records: unknown flags, reserved bytes, no address or port.
		let record = |i: usize, at: usize| HEADER_SIZE + i * RECORD_SIZE + at;
		assert_eq!(changed(record(1, 6), 4, true), Some(BadRecord(1)));
		assert_eq!(changed(record(2, 39), 1, true), Some(BadRecord(2)));
		let mut file = good.clone();
		file[record(0, 0)..record(0, 4)].fill(0);
		seal(&mut file);
		assert_eq!(decoded(&file, 8).err(), Some(BadRecord(0)));
		let mut file = good.clone();
		file[record(1, 4)..record(1, 6)].fill(0);
		seal(&mut file);
		assert_eq!(decoded(&file, 8).err(), Some(BadRecord(1)));
		// The same address twice.
		let mut file = good.clone();
		file.copy_within(record(0, 0)..record(0, 6), record(2, 0));
		seal(&mut file);
		assert_eq!(decoded(&file, 8).err(), Some(BadRecord(2)));
		// Cut short, or too long.
		assert_eq!(decoded(&good[..30], 8).err(), Some(WrongLength));
		assert_eq!(decoded(&good[..good.len() - 1], 8).err(), Some(WrongLength));
		let mut longer = good.clone();
		longer.push(0);
		assert_eq!(decoded(&longer, 8).err(), Some(WrongLength));
		// More than the book holds.
		assert_eq!(decoded(&good, 2).err(), Some(TooManyAddresses(3)));
		assert_eq!(decoded(&[], 8).err(), Some(WrongLength));
		// Something else entirely, even if it's short.
		assert_eq!(decoded(b"hello\n", 8).err(), Some(NotAPeersFile));
		assert_eq!(decoded(b"TABP", 8).err(), Some(WrongLength));
	}

	#[test]
	fn writes_replace_the_file_whole() {
		let dir = temp_dir("book_file_writes");
		let path = dir.join("peers.dat");
		let now = Instant::now();
		let mut book = three(now);
		let mut file = BookFile::new(path.clone(), book.max_file_size(), SEEN_STEP, now);
		assert_eq!(read(&path).unwrap(), None);
		book.encode(file.buffer());
		file.write().unwrap();
		let written = read(&path).unwrap().unwrap();
		assert_eq!(decoded(&written, 8).unwrap().len(), 3);
		assert!(!tmp_path(&path).exists());
		// A smaller book replaces it whole.
		let mut one = AddressBook::new(8, now);
		one.connected(addr(9, 9), false, now);
		one.encode(file.buffer());
		file.write().unwrap();
		let written = read(&path).unwrap().unwrap();
		assert_eq!(written.len(), HEADER_SIZE + RECORD_SIZE);
		assert_eq!(decoded(&written, 8).unwrap().len(), 1);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn a_failed_write_leaves_the_file_and_tries_again() {
		let dir = temp_dir("book_file_fails");
		let path = dir.join("peers.dat");
		let now = Instant::now();
		let mut book = three(now);
		let mut file = BookFile::new(path.clone(), book.max_file_size(), SEEN_STEP, now);
		book.encode(file.buffer());
		file.write().unwrap();
		let before = fs::read(&path).unwrap();
		// Something in the way of the temporary file: the write fails.
		fs::create_dir(tmp_path(&path)).unwrap();
		book.connected(addr(9, 9), false, now);
		book.encode(file.buffer());
		let e = file.write().unwrap_err();
		assert_eq!(
			e.code(),
			&Code::PeersFile {
				path: tmp_path(&path).into(),
				problem: PeersFileProblem::IsDirectory,
			}
		);
		assert!(file.retry());
		assert_eq!(fs::read(&path).unwrap(), before);
		// Cleared up, the next write works and stops retrying.
		fs::remove_dir(tmp_path(&path)).unwrap();
		file.write().unwrap();
		assert!(!file.retry());
		assert_eq!(decoded(&fs::read(&path).unwrap(), 8).unwrap().len(), 4);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn reading_removes_a_leftover_and_reports_problems() {
		let dir = temp_dir("book_file_read");
		let path = dir.join("peers.dat");
		fs::write(tmp_path(&path), b"half a write").unwrap();
		assert_eq!(read(&path).unwrap(), None);
		assert!(!tmp_path(&path).exists());
		fs::create_dir(&path).unwrap();
		assert_eq!(
			read(&path).unwrap_err().code(),
			&Code::PeersFile {
				path: path.clone().into(),
				problem: PeersFileProblem::IsDirectory,
			}
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn loading_reads_the_file_or_says_what_is_wrong() {
		let dir = temp_dir("book_load");
		let path = dir.join("peers.dat");
		let now = Instant::now();
		let mut book = AddressBook::new(8, now);
		assert_eq!(load(&mut book, &path).unwrap(), 0);
		let mut file = encoded(&mut three(now));
		fs::write(&path, &file).unwrap();
		assert_eq!(load(&mut book, &path).unwrap(), 3);
		assert_eq!(book.len(), 3);
		file[50] ^= 1;
		fs::write(&path, &file).unwrap();
		assert_eq!(
			load(&mut AddressBook::new(8, now), &path)
				.unwrap_err()
				.code(),
			&Code::PeersFile {
				path: path.clone().into(),
				problem: PeersFileProblem::BadChecksum,
			}
		);
		let _ = fs::remove_dir_all(dir);
	}

	#[test]
	fn io_error_codes() {
		let path = Path::new("peers.dat");
		let code = |kind| io_error(path, &io::Error::from(kind)).code().clone();
		let problem = |problem| Code::PeersFile {
			path: path.into(),
			problem,
		};
		assert_eq!(
			code(io::ErrorKind::PermissionDenied),
			problem(PeersFileProblem::PermissionDenied)
		);
		assert_eq!(
			code(io::ErrorKind::StorageFull),
			problem(PeersFileProblem::DiskFull)
		);
		assert!(matches!(
			code(io::ErrorKind::Other),
			Code::UnknownIOError { .. }
		));
	}

	#[test]
	fn the_interval_decides_when_to_look() {
		let now = Instant::now();
		let mut file = BookFile::new("peers.dat".into(), 0, Duration::from_secs(60), now);
		assert!(!file.due(now));
		assert!(!file.due(now + Duration::from_secs(59)));
		assert!(file.due(now + Duration::from_secs(60)));
		assert!(!file.due(now + Duration::from_secs(61)));
		assert!(file.due(now + Duration::from_secs(120)));
		assert_eq!(tmp_path(file.path()), PathBuf::from("peers.dat.tmp"));
	}

	#[test]
	fn encoding_and_writing_do_not_allocate() {
		let dir = temp_dir("book_no_alloc");
		let now = Instant::now();
		let mut book = AddressBook::new(64, now);
		for i in 0..64 {
			book.connected(addr(i, 3737), i % 2 == 0, now);
		}
		let path = dir.join("peers.dat");
		let mut file = BookFile::new(path, book.max_file_size(), SEEN_STEP, now);
		let n = allocations_during(|| {
			for _ in 0..3 {
				book.encode(file.buffer());
				file.write().unwrap();
			}
		});
		assert_eq!(n, 0);
		let _ = fs::remove_dir_all(dir);
	}
}
