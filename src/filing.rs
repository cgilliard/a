//! The files thread: it does what waits for the disk, for the network thread
//! ([`crate::networking`]), which answers peers and never waits. What's to be done is
//! a [`Job`], and what came of it goes back ([`Filed`]).
//!
//! - **The node's small files**, each written whole ([`Small`]): the index of the files
//!   held, our own leaves, and our follow rules. The network thread writes one out to a
//!   [`Sheet`], in memory. Here that goes to a file beside it, synced, and renamed over it:
//!   so a power cut leaves what was there before, or what's there now. (The wallet's is
//!   one more, which its own thread writes, as that can wait: [`Small::write`].)
//! - **Stamps**, as a tip has them made ([`crate::stamp::Batch`]).
//! - **A file that was fetched**: synced, and named as one held
//!   ([`crate::aux_file::Whole`]).
//! - **Files that are to go**: a long one takes a while to remove. They have names of
//!   their own by then, so what comes in their place isn't taken for them.
//!
//! A small file has one sheet, which is away while it's written ([`Page`]). What changes
//! meanwhile goes with the next one. So however often it changes, and however slow the
//! disk is, there's one to write at most; and there's one batch at a time of the rest,
//! and one file from each of the two fetches there can be. The queue has room for all
//! that ([`QUEUE`]), so it's never full, and nobody waits to put something in it.
//!
//! A small file that can't be written is told of, and tried again each minute, or as soon
//! as it changes. What was to be in it stands meanwhile, for as long as the node runs.

use crate::aux_file::{Names, Whole};
use crate::domain::Hash;
use crate::error::{Code, Error};
use crate::panic_log::named_thread;
use crate::platform;
use crate::stamp::{Batch, Stamp};
use crate::touch;
use std::fmt::{self, Write as _};
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::mpsc::Receiver;
use std::thread;

/// The most jobs there are at once: a sheet of each small file, a file of each fetch, the
/// stamps and what's to go.
pub const QUEUE: usize = Which::ALL.len() + 4;

/// How long until a small file that couldn't be written is tried again, in seconds.
const AGAIN: u64 = 60;

/// One of the node's small files.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Which {
	Refused,
	Index,
	Leaves,
	Rules,
}

impl Which {
	pub const ALL: [Self; 4] = [Self::Refused, Self::Index, Self::Leaves, Self::Rules];
}

impl fmt::Display for Which {
	fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
		f.write_str(match self {
			Self::Refused => "The list of files refused",
			Self::Index => "The index of held files",
			Self::Leaves => "The file of our leaves",
			Self::Rules => "The file of our rules",
		})
	}
}

/// What a small file is to have, and where it goes.
pub struct Sheet {
	path: PathBuf,
	tmp: PathBuf,
	bytes: Vec<u8>,
}

impl Sheet {
	/// The file is this. Waits for the disk.
	fn write(&self) -> Result<(), Error> {
		write_whole(&self.path, &self.tmp, &self.bytes).map_err(|e| io_error(&e))
	}
}

/// The file at `path` has `bytes`, and no others: they're written to `tmp`, beside it,
/// and synced, and that's renamed over it. If that fails, it's as it was. Once this
/// returns, it's there whatever happens: it waits for the disk.
pub fn write_whole(path: &Path, tmp: &Path, bytes: &[u8]) -> io::Result<()> {
	let written = platform::create(tmp)
		.and_then(|mut file| {
			file.write_all(bytes)?;
			// Before it's renamed, or after a power cut the name might be of a file
			// whose bytes never got to the disk.
			platform::sync(&file)
		})
		.and_then(|()| platform::rename(tmp, path));
	if written.is_err() {
		let _ = fs::remove_file(tmp);
	}
	// (Its new name too.)
	written.and_then(|()| platform::sync_name(path))
}

pub fn io_error(e: &io::Error) -> Error {
	Error::new(Code::UnknownIOError {
		kind: e.kind(),
		errno: e.raw_os_error(),
	})
}

/// `path`, with `.tmp` after it.
pub fn beside(path: &Path) -> PathBuf {
	let mut tmp = path.as_os_str().to_owned();
	tmp.push(".tmp");
	tmp.into()
}

/// Where a small file stands, as what's in it is kept with ([`Small`]).
pub struct Page {
	/// None while it's away, to be written.
	sheet: Option<Sheet>,
	/// There's what neither the file has nor the sheet that's away.
	changed: bool,
	changes: u64,
	/// Why it couldn't be written, if it couldn't, and when that was, in seconds.
	trouble: Option<(Error, u64)>,
}

impl Page {
	/// That of the file at `path`, taken to have all there is.
	pub fn new(path: &Path) -> Self {
		Self::with_room(path, 0)
	}

	/// The same, with room for so many bytes of it from the start.
	pub fn with_room(path: &Path, bytes: usize) -> Self {
		let sheet = Sheet {
			path: path.into(),
			tmp: beside(path),
			bytes: touch::room(bytes, 0),
		};
		Self {
			sheet: Some(sheet),
			changed: false,
			changes: 0,
			trouble: None,
		}
	}

	/// There's something new to be in the file.
	pub fn change(&mut self) {
		self.changed = true;
		self.changes += 1;
		self.trouble = None;
	}

	/// The same, if `is`.
	pub fn change_if(&mut self, is: bool) {
		if is {
			self.change();
		}
	}

	/// How many times there was.
	pub fn changes(&self) -> u64 {
		self.changes
	}

	/// Where the file is.
	#[cfg(test)]
	pub fn path(&self) -> PathBuf {
		self.sheet.as_ref().expect("here").path.clone()
	}

	/// Whether there's something new that isn't on its way.
	pub fn is_changed(&self) -> bool {
		self.changed
	}

	/// Whether there's nothing to wait for: the file has all there is, or can't be
	/// written now.
	pub fn is_settled(&self) -> bool {
		self.sheet.is_some() && (!self.changed || self.trouble.is_some())
	}

	/// Why it can't be written, if it can't.
	pub fn trouble(&self) -> Option<&Error> {
		self.trouble.as_ref().map(|(error, _)| error)
	}

	/// Its sheet, to be written out and given to the files thread, if it's here and
	/// there's something new, at `secs`.
	fn take(&mut self, secs: u64) -> Option<Sheet> {
		let waits = (self.trouble.as_ref()).is_some_and(|(_, at)| secs.abs_diff(*at) < AGAIN);
		if !self.changed || waits {
			return None;
		}
		let sheet = self.sheet.take()?;
		self.changed = false;
		Some(sheet)
	}

	/// `sheet` is back, and so it went (`wrote`), at `secs`.
	pub fn back(&mut self, sheet: Sheet, wrote: Result<(), Error>, secs: u64) {
		self.sheet = Some(sheet);
		self.changed |= wrote.is_err();
		self.trouble = wrote.err().map(|error| (error, secs));
	}
}

/// What's kept in a small file of its own, written whole.
pub trait Small {
	fn page(&self) -> &Page;
	fn page_mut(&mut self) -> &mut Page;
	/// What the file is to have, into `out`, which is empty.
	fn write_out(&mut self, out: &mut Vec<u8>);

	/// The sheet to be given to the files thread, if one is to be at `secs`: it comes
	/// back by [`Page::back`].
	fn sheet(&mut self, secs: u64) -> Option<Sheet> {
		let mut sheet = self.page_mut().take(secs)?;
		sheet.bytes.clear();
		self.write_out(&mut sheet.bytes);
		Some(sheet)
	}

	/// The same, written at once, by a thread that can wait for the disk: whether there was
	/// one to be. ([`Page::trouble`] says if it couldn't be.)
	fn write(&mut self, secs: u64) -> bool {
		let Some(sheet) = self.sheet(secs) else {
			return false;
		};
		let wrote = sheet.write();
		self.page_mut().back(sheet, wrote, secs);
		true
	}

	/// The file has all there is once this returns: for as the node starts, as it waits
	/// for the disk.
	fn save(&mut self) -> Result<(), Error> {
		self.page_mut().change();
		let sheet = self.sheet(0).expect("nothing's away as the node starts");
		let wrote = sheet.write();
		self.page_mut().sheet = Some(sheet);
		wrote
	}
}

/// A file that's to go.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Gone {
	At(Arc<Path>),
	/// The one of this number in a directory ([`Gone::name`]).
	In(Arc<Path>, u64),
}

impl Gone {
	/// The name of the one of the number `n`.
	pub fn name(n: u64) -> impl fmt::Display {
		fmt::from_fn(move |f| write!(f, "gone.{n}"))
	}
}

/// Files that are to go, and room for the path of one. It's used again and again.
pub struct Going {
	pub files: Vec<Gone>,
	path: PathBuf,
}

impl Going {
	/// None, with room for as many as go at once: those of a block, and their trees.
	pub fn new() -> Self {
		const FILES: usize = 64;
		const PATH: usize = 1024;
		Self {
			files: Vec::with_capacity(FILES),
			path: PathBuf::with_capacity(PATH),
		}
	}

	/// They're removed: none is left. (If one can't be, it goes as the node starts again.)
	fn remove(&mut self) {
		for file in self.files.drain(..) {
			self.path.clear();
			match file {
				Gone::At(path) => self.path.push(path),
				Gone::In(dir, n) => {
					self.path.push(dir);
					self.path.push("");
					let _ = write!(self.path.as_mut_os_string(), "{}", Gone::name(n));
				}
			}
			let _ = platform::remove_file(&self.path);
		}
	}
}

impl Default for Going {
	fn default() -> Self {
		Self::new()
	}
}

/// Something that waits for the disk.
pub enum Job {
	Write(Which, Sheet),
	Stamps(Batch),
	Name(Whole),
	Remove(Going),
}

/// What came of it.
pub enum Filed {
	Wrote(Which, Sheet, Result<(), Error>),
	/// Each stamp, and whether it's written.
	Stamped(Vec<(Stamp, Result<(), Error>)>),
	/// The file of this hash is named as one held, or isn't; and what it was named by.
	Named(Hash, Names, Result<(), Error>),
	/// The list is empty, to be filled again.
	Removed(Going),
}

impl Job {
	/// Does it.
	pub fn carry_out(self) -> Filed {
		match self {
			Self::Write(which, sheet) => {
				let wrote = sheet.write();
				Filed::Wrote(which, sheet, wrote)
			}
			Self::Stamps(batch) => Filed::Stamped(batch.write()),
			Self::Name(whole) => {
				let hash = whole.hash;
				let (names, named) = whole.name_it();
				Filed::Named(hash, names, named)
			}
			Self::Remove(mut going) => {
				going.remove();
				Filed::Removed(going)
			}
		}
	}
}

/// Starts the files thread, which does what `jobs` has, one after another, and says what
/// came of each by `back`. It runs until there are no more to come, and does all there
/// are: as the node stops too.
pub fn spawn(
	jobs: Receiver<Job>,
	mut back: impl FnMut(Filed) + Send + 'static,
) -> thread::JoinHandle<()> {
	named_thread("files", move || {
		while let Ok(job) = jobs.recv() {
			back(job.carry_out());
		}
	})
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::temp_dir;
	use std::sync::mpsc::{channel, sync_channel};

	/// Some bytes kept in a small file.
	struct Note {
		page: Page,
		text: Vec<u8>,
	}

	impl Note {
		fn new(path: &Path) -> Self {
			Self {
				page: Page::new(path),
				text: Vec::new(),
			}
		}

		fn set(&mut self, text: &str) {
			self.text = text.into();
			self.page.change();
		}
	}

	impl Small for Note {
		fn page(&self) -> &Page {
			&self.page
		}

		fn page_mut(&mut self) -> &mut Page {
			&mut self.page
		}

		fn write_out(&mut self, out: &mut Vec<u8>) {
			assert!(out.is_empty());
			out.extend(&self.text);
		}
	}

	/// What came of writing `sheet`, given back to `note` at `secs`.
	fn written(note: &mut Note, sheet: Sheet, secs: u64) {
		let Filed::Wrote(Which::Rules, sheet, wrote) = Job::Write(Which::Rules, sheet).carry_out()
		else {
			panic!("not what it was given");
		};
		note.page.back(sheet, wrote, secs);
	}

	#[test]
	fn a_small_file_is_written_once_for_all_that_changed() {
		let dir = temp_dir("filing-note");
		let path = dir.join("note");
		let read = || fs::read_to_string(&path).unwrap();
		let mut note = Note::new(&path);
		// Nothing's new.
		assert!(note.page.is_settled() && note.sheet(5).is_none());
		note.set("one");
		assert!(note.page.is_changed() && !note.page.is_settled());
		let sheet = note.sheet(5).unwrap();
		// It's on its way: what comes meanwhile is for the next, as this one's away.
		assert!(!note.page.is_changed() && !note.page.is_settled());
		note.set("two, longer");
		note.set("two");
		assert_eq!(note.page.changes(), 3);
		assert!(note.sheet(5).is_none());
		written(&mut note, sheet, 6);
		assert_eq!(read(), "one");
		assert!(note.page.is_changed() && !note.page.is_settled());
		let sheet = note.sheet(6).unwrap();
		written(&mut note, sheet, 6);
		assert_eq!(read(), "two");
		assert!(note.page.is_settled() && note.sheet(1000).is_none());
		// The next is shorter: whole, all the same. What a crash left of another is no
		// trouble.
		fs::write(beside(&path), "half of anoth").unwrap();
		note.set("3");
		note.save().unwrap();
		assert_eq!(read(), "3");
		assert!(note.page.is_settled() && !beside(&path).exists());
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_small_file_that_cant_be_written_is_tried_again_in_a_minute_or_as_it_changes() {
		let dir = temp_dir("filing-trouble");
		let path = dir.join("note");
		let mut note = Note::new(&path);
		note.set("one");
		note.save().unwrap();
		let blocked = beside(&path);
		fs::create_dir(&blocked).unwrap();
		note.set("two");
		let sheet = note.sheet(100).unwrap();
		written(&mut note, sheet, 101);
		// There's nothing to wait for, though it isn't there; and what was is whole.
		assert!(note.page.is_settled() && note.page.is_changed());
		assert!(note.page.trouble().is_some());
		assert_eq!(fs::read(&path).unwrap(), b"one");
		assert!(note.sheet(101 + AGAIN - 1).is_none());
		let sheet = note.sheet(101 + AGAIN).unwrap();
		written(&mut note, sheet, 170);
		assert!(note.page.trouble().is_some());
		// Changed, it's tried at once.
		fs::remove_dir(&blocked).unwrap();
		note.set("three");
		assert!(note.page.trouble().is_none() && !note.page.is_settled());
		let sheet = note.sheet(171).unwrap();
		written(&mut note, sheet, 171);
		assert!(note.page.is_settled() && note.page.trouble().is_none());
		assert_eq!(fs::read(&path).unwrap(), b"three");
		// (As it is if the clock's been put back.)
		fs::create_dir(&blocked).unwrap();
		note.set("four");
		let sheet = note.sheet(5000).unwrap();
		written(&mut note, sheet, 5000);
		assert!(note.sheet(5001).is_none() && note.sheet(1000).is_some());
		// One that can't be named leaves nothing beside it.
		let path = dir.join("a directory");
		fs::create_dir_all(path.join("inside")).unwrap();
		let mut note = Note::new(&path);
		assert!(note.save().is_err() && !beside(&path).exists());
		fs::remove_dir_all(&dir).unwrap();
	}

	/// All that was given is done, in order, though who gave it has gone; and then it
	/// ends.
	#[test]
	fn the_files_thread_does_all_there_is_and_ends() {
		let dir = temp_dir("filing-thread");
		let (jobs, orders) = sync_channel(QUEUE);
		let (told, back) = channel();
		let path = dir.join("note");
		let mut note = Note::new(&path);
		note.set("written");
		let gone = [
			dir.join("gone.1"),
			dir.join("never was"),
			dir.join("gone.2"),
		];
		fs::write(&gone[0], "x").unwrap();
		fs::write(&gone[2], "x").unwrap();
		jobs.try_send(Job::Write(Which::Leaves, note.sheet(0).unwrap()))
			.ok()
			.unwrap();
		let mut going = Going::new();
		let [first, never, _] = &gone;
		going.files.push(Gone::At(first.as_path().into()));
		going.files.push(Gone::At(never.as_path().into()));
		going.files.push(Gone::In(dir.as_path().into(), 2));
		jobs.try_send(Job::Remove(going)).ok().unwrap();
		drop(jobs);
		let thread = spawn(orders, move |filed| told.send(filed).unwrap());
		thread.join().unwrap();
		let filed: Vec<_> = back.iter().collect();
		assert!(matches!(
			filed[..],
			[Filed::Wrote(Which::Leaves, _, Ok(())), Filed::Removed(_)]
		));
		assert_eq!(fs::read(&path).unwrap(), b"written");
		assert_eq!(fs::read_dir(&dir).unwrap().count(), 1);
		fs::remove_dir_all(&dir).unwrap();
	}
}
