//! `headers.dat`: the final headers, those at least `state::MAX_REORG`
//! below the tip, which no reorg can reach. Header N is at a fixed place,
//! and the file is only ever appended to.
//!
//! ```text
//!   0..8    magic: TABHEADS
//!   8..12   format version 1, little-endian
//!  12..16   zeros
//!  16..     the headers, 236 bytes each (see `header::Header::to_bytes`),
//!           header N at 16 + N × 236
//! ```
//!
//! Each header is appended and then synced. A power cut while one is
//! written can leave it cut short, or whole but with sectors of it not
//! written. One cut short isn't read: only whole headers count. A whole one
//! that's wrong can only be the last, the one that was being written: its
//! block is still in `blocks.dat` (a height goes from there only after its
//! header is synced here), so the store holds the two up when it opens, and
//! drops this one ([`Headers::cut`]) to write it again if they differ.
//!
//! Nothing is allocated after opening.

use crate::error::{Code, Error, StoreFileProblem};
use crate::header::{self, Header};
use crate::page_file::{Disk, io_error};
use crate::platform;
use std::ffi::OsString;
use std::fs::{self, File};
use std::io;
use std::path::{Path, PathBuf};

const MAGIC: [u8; 8] = *b"TABHEADS";
const VERSION: u32 = 1;
/// The bytes before the first header.
const HEAD: u64 = 16;
const BYTES: u64 = header::BYTES as u64;

/// Creates an empty `headers.dat` at `path`, which must not exist. It's
/// made under a temporary name and then renamed, so there's never a
/// half-made file at `path`.
pub fn create(path: &Path) -> Result<(), Error> {
	let fail = |e: io::Error| io_error(path, &e);
	if platform::exists(path) {
		return Err(fail(io::ErrorKind::AlreadyExists.into()));
	}
	let mut tmp: OsString = path.into();
	tmp.push(".tmp");
	let tmp = PathBuf::from(tmp);
	let result = platform::create(&tmp).and_then(|mut file| {
		init(&mut file)?;
		drop(file);
		platform::rename(&tmp, path)?;
		platform::sync_dir(
			path.parent()
				.filter(|p| *p != Path::new(""))
				.unwrap_or(Path::new(".")),
		)
	});
	if result.is_err() {
		let _ = fs::remove_file(&tmp);
	}
	result.map_err(fail)
}

/// Opens `headers.dat` at `path`.
pub fn open(path: &Path) -> Result<Headers<File>, Error> {
	// Checked first because OSes report opening a directory differently.
	if path.is_dir() {
		return Err(problem(path, StoreFileProblem::IsDirectory));
	}
	let file = platform::open_read_write(path).map_err(|e| io_error(path, &e))?;
	open_on(file, path)
}

/// Opens the headers on `disk`. `path` is for errors.
pub fn open_on<D: Disk>(disk: D, path: &Path) -> Result<Headers<D>, Error> {
	let fail = |e: io::Error| io_error(path, &e);
	let size = disk.size().map_err(fail)?;
	let mut head = [0; HEAD as usize];
	if size < HEAD {
		return Err(problem(path, StoreFileProblem::WrongKind));
	}
	disk.read_at(&mut head, 0).map_err(fail)?;
	let (magic, rest) = head.split_at(MAGIC.len());
	if magic != MAGIC {
		return Err(problem(path, StoreFileProblem::WrongKind));
	}
	let version = u32::from_le_bytes(rest[..4].try_into().expect("4 bytes"));
	if version != VERSION {
		return Err(problem(path, StoreFileProblem::UnsupportedVersion(version)));
	}
	Ok(Headers {
		disk,
		path: path.into(),
		len: (size - HEAD) / BYTES,
		failed: false,
	})
}

/// The head of a new file, synced.
fn init(disk: &mut impl Disk) -> io::Result<()> {
	let mut head = [0; HEAD as usize];
	head[..8].copy_from_slice(&MAGIC);
	head[8..12].copy_from_slice(&VERSION.to_le_bytes());
	disk.write_at(&head, 0)?;
	disk.sync()
}

fn problem(path: &Path, problem: StoreFileProblem) -> Error {
	Error::new(Code::StoreFile {
		path: path.into(),
		problem,
	})
}

/// The headers from the height `first` into `out`, a whole number of them, of
/// the file at `path`, which `disk` is.
fn read_run((disk, path): (&impl Disk, &Path), first: u32, out: &mut [u8]) -> Result<(), Error> {
	let offset = HEAD + u64::from(first) * BYTES;
	(disk.read_at(out, offset)).map_err(|e| io_error(path, &e))?;
	for (at, line) in out.as_chunks::<{ header::BYTES }>().0.iter().enumerate() {
		if Header::from_bytes(line).height != first + at as u32 {
			let offset = offset + at as u64 * BYTES;
			return Err(problem(path, StoreFileProblem::BadPage(offset)));
		}
	}
	Ok(())
}

/// What a thread other than the one that appends reads the headers by.
pub struct Reader<D> {
	disk: D,
	path: PathBuf,
}

impl<D: Disk> Reader<D> {
	/// See [`Headers::read_run`]. Whether they're there is for the caller to
	/// know.
	pub fn read_run(&self, first: u32, out: &mut [u8]) -> Result<(), Error> {
		read_run((&self.disk, &self.path), first, out)
	}
}

impl Headers<File> {
	/// What another thread reads these by: their file, opened once more.
	pub fn file_reader(&self) -> Result<Reader<File>, Error> {
		let file = File::open(&self.path).map_err(|e| io_error(&self.path, &e))?;
		Ok(self.reader(file))
	}
}

/// The final headers, on a disk.
pub struct Headers<D> {
	disk: D,
	path: PathBuf,
	/// How many there are: the height of the next.
	len: u64,
	/// An append failed: nothing more is written until the file is opened
	/// again, since the OS may have dropped what it had and report success
	/// the next time.
	failed: bool,
}

impl<D: Disk> Headers<D> {
	/// How many headers there are: the height of the next one.
	pub fn len(&self) -> u64 {
		self.len
	}

	pub fn is_empty(&self) -> bool {
		self.len == 0
	}

	/// The header at `height`, if there's one. One whose height isn't its
	/// place is a bad file: [`StoreFileProblem::BadPage`], at its offset.
	pub fn get(&self, height: u32) -> Result<Option<Header>, Error> {
		if u64::from(height) >= self.len {
			return Ok(None);
		}
		let offset = HEAD + u64::from(height) * BYTES;
		let mut bytes = [0; header::BYTES];
		(self.disk.read_at(&mut bytes, offset)).map_err(|e| io_error(&self.path, &e))?;
		let header = Header::from_bytes(&bytes);
		if header.height != height {
			return Err(problem(&self.path, StoreFileProblem::BadPage(offset)));
		}
		Ok(Some(header))
	}

	/// The headers from the height `first` into `out`, a whole number of
	/// them, in one read: they must be there. One whose height isn't its
	/// place is a bad file, as for [`Headers::get`].
	pub fn read_run(&self, first: u32, out: &mut [u8]) -> Result<(), Error> {
		let (lines, rest) = out.as_chunks_mut::<{ header::BYTES }>();
		assert!(rest.is_empty(), "whole headers");
		assert!(
			u64::from(first) + lines.len() as u64 <= self.len,
			"headers that are there"
		);
		read_run((&self.disk, &self.path), first, out)
	}

	/// What another thread reads these by, while more are appended. `disk` is
	/// their file, opened once more.
	pub fn reader<R: Disk>(&self, disk: R) -> Reader<R> {
		Reader {
			disk,
			path: self.path.clone(),
		}
	}

	/// Appends `header`, the next one, and syncs: it's there for good when
	/// this returns. Its height must be [`Headers::len`].
	pub fn append(&mut self, header: &Header) -> Result<(), Error> {
		assert_eq!(u64::from(header.height), self.len, "the next height");
		if self.failed {
			return Err(problem(&self.path, StoreFileProblem::EarlierFailure));
		}
		let offset = HEAD + self.len * BYTES;
		let written = self.disk.write_at(&header.to_bytes(), offset);
		if let Err(e) = written.and_then(|()| self.disk.sync()) {
			self.failed = true;
			return Err(io_error(&self.path, &e));
		}
		self.len += 1;
		Ok(())
	}

	/// Appends `headers`, the next ones in order, and syncs once: they're
	/// there for good when this returns. (A power cut can leave any of them
	/// cut short or wrong; the store finds the first that's wrong, as it does
	/// the last header.)
	pub fn append_all(&mut self, headers: &[Header]) -> Result<(), Error> {
		const RUN: usize = 64;
		if self.failed {
			return Err(problem(&self.path, StoreFileProblem::EarlierFailure));
		}
		let mut buf = [0; RUN * header::BYTES];
		for (run, i) in headers.chunks(RUN).zip(0..) {
			for (header, j) in run.iter().zip(0..) {
				let height = self.len + (i * RUN + j) as u64;
				assert_eq!(u64::from(header.height), height, "the next height");
				buf[j * header::BYTES..][..header::BYTES].copy_from_slice(&header.to_bytes());
			}
			let offset = HEAD + (self.len + (i * RUN) as u64) * BYTES;
			let bytes = &buf[..run.len() * header::BYTES];
			if let Err(e) = self.disk.write_at(bytes, offset) {
				self.failed = true;
				return Err(io_error(&self.path, &e));
			}
		}
		if let Err(e) = self.disk.sync() {
			self.failed = true;
			return Err(io_error(&self.path, &e));
		}
		self.len += headers.len() as u64;
		Ok(())
	}

	/// Drops the headers from `len` on, so the next append is at `len`:
	/// for a last header that isn't the one in `blocks.dat`. They're written
	/// over by what's appended next.
	pub fn cut(&mut self, len: u64) {
		assert!(len <= self.len, "only headers that are there");
		self.len = len;
	}

	#[cfg(test)]
	pub(crate) fn disk(&self) -> &D {
		&self.disk
	}

	#[cfg(test)]
	pub(crate) fn into_disk(self) -> D {
		self.disk
	}
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::page_file::tests::{Fault, SimDisk};
	use crate::test_support::{FuzzRng, allocations_during, temp_dir};

	/// `n` headers, each after the one before.
	fn chain(n: u32) -> Vec<Header> {
		let mut headers: Vec<Header> = Vec::new();
		for height in 0..n {
			let before = headers.last().map_or([0; 32], Header::id);
			let mut header = Header {
				before,
				height,
				time: 1000 + u64::from(height),
				..Header::default()
			};
			header.nonce[..4].copy_from_slice(&height.to_le_bytes());
			headers.push(header);
		}
		headers
	}

	pub(crate) fn empty_disk() -> SimDisk {
		let mut disk = SimDisk::default();
		init(&mut disk).unwrap();
		disk
	}

	fn on(disk: SimDisk) -> Headers<SimDisk> {
		open_on(disk, Path::new("test")).unwrap()
	}

	fn problem_of<T>(result: Result<T, Error>) -> StoreFileProblem {
		match result.map(|_| ()).unwrap_err().code() {
			Code::StoreFile { problem, .. } => *problem,
			code => panic!("{code:?}"),
		}
	}

	fn all(headers: &Headers<SimDisk>) -> Vec<Header> {
		(0..headers.len() as u32)
			.map(|h| headers.get(h).unwrap().unwrap())
			.collect()
	}

	#[test]
	fn headers_in_a_file() {
		let dir = temp_dir("headers-file");
		let path = dir.join("headers.dat");
		create(&path).unwrap();
		let mut headers = open(&path).unwrap();
		assert!(headers.is_empty());
		assert_eq!(headers.get(0).unwrap(), None);
		let chain = chain(5);
		for header in &chain {
			headers.append(header).unwrap();
		}
		drop(headers);
		// Header N at its place, after the head.
		let bytes = fs::read(&path).unwrap();
		assert_eq!(bytes.len() as u64, HEAD + 5 * BYTES);
		assert_eq!(&bytes[..16], b"TABHEADS\x01\0\0\0\0\0\0\0");
		let third = &bytes[(HEAD + 3 * BYTES) as usize..][..header::BYTES];
		assert_eq!(third, chain[3].to_bytes());
		let headers = open(&path).unwrap();
		assert_eq!(headers.len(), 5);
		for (height, header) in chain.iter().enumerate() {
			assert_eq!(headers.get(height as u32).unwrap(), Some(*header));
		}
		assert_eq!(headers.get(5).unwrap(), None);
		assert_eq!(headers.get(u32::MAX).unwrap(), None);
		// A run of them in one read.
		let mut run = [0; 3 * header::BYTES];
		headers.read_run(2, &mut run).unwrap();
		assert_eq!(
			run[..],
			chain[2..]
				.iter()
				.flat_map(Header::to_bytes)
				.collect::<Vec<_>>()
		);
		headers.read_run(5, &mut []).unwrap();
		// No temporary file is left.
		assert_eq!(fs::read_dir(&dir).unwrap().count(), 1);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn files_that_cant_be_opened() {
		let dir = temp_dir("headers-bad");
		let path = dir.join("headers.dat");
		assert_eq!(problem_of(open(&path)), StoreFileProblem::NotFound);
		create(&path).unwrap();
		assert_eq!(problem_of(create(&path)), StoreFileProblem::AlreadyExists);
		assert_eq!(problem_of(open(&dir)), StoreFileProblem::IsDirectory);
		let mut head = fs::read(&path).unwrap();
		for (at, problem) in [
			(0, StoreFileProblem::WrongKind),
			(7, StoreFileProblem::WrongKind),
			(8, StoreFileProblem::UnsupportedVersion(0)),
			(11, StoreFileProblem::UnsupportedVersion(0x0100_0001)),
		] {
			let was = head[at];
			head[at] ^= 1;
			fs::write(&path, &head).unwrap();
			assert_eq!(problem_of(open(&path)), problem, "byte {at}");
			head[at] = was;
		}
		// What's after the version isn't read.
		head[12] = 1;
		fs::write(&path, &head).unwrap();
		assert!(open(&path).is_ok());
		for len in [0, 15] {
			fs::write(&path, &head[..len]).unwrap();
			assert_eq!(problem_of(open(&path)), StoreFileProblem::WrongKind);
		}
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_header_out_of_its_place_is_a_bad_file() {
		let mut headers = on(empty_disk());
		for header in &chain(3) {
			headers.append(header).unwrap();
		}
		let mut disk = headers.into_disk();
		let offset = HEAD + BYTES;
		// The height is after the id of the one before.
		disk.write_at(&[9], offset + 32).unwrap();
		let headers = on(disk);
		assert_eq!(headers.get(0).unwrap().unwrap().height, 0);
		assert_eq!(
			problem_of(headers.get(1)),
			StoreFileProblem::BadPage(offset)
		);
		let mut run = [0; 3 * header::BYTES];
		assert_eq!(
			problem_of(headers.read_run(0, &mut run)),
			StoreFileProblem::BadPage(offset)
		);
		headers.read_run(2, &mut run[..header::BYTES]).unwrap();
	}

	#[test]
	#[should_panic(expected = "headers that are there")]
	fn a_run_past_the_last_header() {
		let mut headers = on(empty_disk());
		headers.append(&chain(1)[0]).unwrap();
		headers.read_run(0, &mut [0; 2 * header::BYTES]).unwrap();
	}

	#[test]
	#[should_panic(expected = "whole headers")]
	fn a_run_of_part_of_a_header() {
		on(empty_disk()).read_run(0, &mut [0; 10]).unwrap();
	}

	#[test]
	fn only_whole_headers_count() {
		let chain = chain(3);
		let mut headers = on(empty_disk());
		headers.append(&chain[0]).unwrap();
		let mut disk = headers.into_disk();
		disk.write_at(&chain[1].to_bytes()[..235], HEAD + BYTES)
			.unwrap();
		let mut headers = on(disk);
		assert_eq!(headers.len(), 1);
		// The next is written over it.
		headers.append(&chain[1]).unwrap();
		headers.append(&chain[2]).unwrap();
		assert_eq!(all(&on(headers.into_disk())), chain);
	}

	#[test]
	fn cut_and_written_again() {
		let chain = chain(4);
		let mut headers = on(empty_disk());
		for header in &chain[..3] {
			headers.append(header).unwrap();
		}
		headers.cut(3);
		assert_eq!(headers.len(), 3);
		headers.cut(1);
		assert_eq!(headers.len(), 1);
		assert_eq!(headers.get(1).unwrap(), None);
		for header in &chain[1..] {
			headers.append(header).unwrap();
		}
		assert_eq!(all(&on(headers.into_disk())), chain);
	}

	#[test]
	#[should_panic(expected = "the next height")]
	fn only_the_next_height_is_appended() {
		let mut headers = on(empty_disk());
		headers.append(&chain(2)[1]).unwrap();
	}

	#[test]
	#[should_panic(expected = "only headers that are there")]
	fn only_headers_that_are_there_are_cut() {
		on(empty_disk()).cut(1);
	}

	#[test]
	fn after_a_failed_write_nothing_more_is_written() {
		let chain = chain(3);
		// Each append is a write and a sync: the second's write, or its sync.
		for at in [2, 3] {
			let mut headers = on(empty_disk().with(Fault::Fails(at)));
			headers.append(&chain[0]).unwrap();
			assert_eq!(
				problem_of(headers.append(&chain[1])),
				StoreFileProblem::DiskFull
			);
			assert_eq!(headers.len(), 1);
			assert_eq!(
				problem_of(headers.append(&chain[1])),
				StoreFileProblem::EarlierFailure
			);
			// Opened again, it goes on.
			let mut headers = on(headers.into_disk());
			headers.cut(1);
			headers.append(&chain[1]).unwrap();
			headers.append(&chain[2]).unwrap();
			assert_eq!(all(&on(headers.into_disk())), chain);
		}
	}

	/// Runs of headers, of more than are written at once, with one sync
	/// each; and runs after a write or a sync that failed: nothing is.
	#[test]
	fn runs_appended() {
		let chain = chain(300);
		let mut headers = on(empty_disk());
		headers.append(&chain[0]).unwrap();
		headers.append_all(&chain[1..1]).unwrap();
		headers.append_all(&chain[1..130]).unwrap();
		headers.append_all(&chain[130..300]).unwrap();
		assert_eq!(headers.len(), 300);
		assert_eq!(all(&on(headers.into_disk())), chain);
		// The run's second write, or its sync (after three).
		for at in [3, 5] {
			let mut headers = on(empty_disk().with(Fault::Fails(at)));
			headers.append(&chain[0]).unwrap();
			let failed = headers.append_all(&chain[1..130]);
			assert_eq!(problem_of(failed), StoreFileProblem::DiskFull);
			assert_eq!(headers.len(), 1);
			let failed = headers.append_all(&chain[1..2]);
			assert_eq!(problem_of(failed), StoreFileProblem::EarlierFailure);
		}
	}

	#[test]
	#[should_panic(expected = "the next height")]
	fn only_the_next_heights_are_appended() {
		let mut headers = on(empty_disk());
		let chain = chain(3);
		headers.append_all(&[chain[0], chain[2]]).unwrap();
	}

	#[test]
	fn power_cuts() {
		// The power goes at each write or sync of 4 appends. Every header
		// synced is there after; the one being written may be, cut short
		// or whole, right or not. Held up against what it should be, as the
		// store does with `blocks.dat`, it's put right, and the rest goes on.
		let chain = chain(5);
		let mut rng = FuzzRng::new(7);
		for at in 0..8 {
			for odds in 0..=4 {
				for torn in [false, true] {
					let mut headers = on(empty_disk().with(Fault::PowerCut(at)));
					let appended = chain[..4]
						.iter()
						.take_while(|h| headers.append(h).is_ok())
						.count();
					// Append k's sync is operation 2k + 1.
					assert_eq!(appended, at / 2);
					let disk = headers.into_disk().after_power_cut(&mut rng, odds, torn);
					let mut headers = on(disk);
					let len = headers.len() as usize;
					assert!(len == appended || len == appended + 1, "{at} {odds}: {len}");
					for (height, header) in chain[..appended].iter().enumerate() {
						assert_eq!(headers.get(height as u32).unwrap(), Some(*header));
					}
					if len > appended
						&& headers.get(appended as u32).ok() != Some(Some(chain[appended]))
					{
						headers.cut(appended as u64);
					}
					for header in &chain[headers.len() as usize..] {
						headers.append(header).unwrap();
					}
					assert_eq!(all(&on(headers.into_disk())), chain, "{at} {odds} {torn}");
				}
			}
		}
	}

	#[test]
	fn nothing_is_allocated_after_opening() {
		// A test's disk allocates as it grows, and a file doesn't, so a
		// file is what's counted.
		let chain = chain(3);
		let dir = temp_dir("headers-allocations");
		let path = dir.join("headers.dat");
		create(&path).unwrap();
		let mut headers = open(&path).unwrap();
		let allocations = allocations_during(|| {
			for header in &chain {
				headers.append(header).unwrap();
			}
			headers.cut(2);
			headers.append(&chain[2]).unwrap();
			for height in 0..4 {
				let _ = headers.get(height).unwrap();
			}
		});
		assert_eq!(allocations, 0);
		fs::remove_dir_all(&dir).unwrap();
	}
}
