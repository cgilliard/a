//! Reading many pages of a page file (see `page_file`) at once, ahead of the
//! thread that needs them.
//!
//! A disk takes about as long for one small read as for dozens at once, so a
//! thread that reads a block's pages one after another spends nearly all its
//! time waiting. Here it says which pages it's about to read, and other
//! threads read them first. They only make the OS read them from disk: what
//! they get is thrown away, and the OS has it in memory when the page is
//! really read.
//!
//! So nothing depends on this. A page not read ahead, or not in time, or that
//! couldn't be read is just read from disk when it's needed, which is also
//! where its checksum is checked and errors are found.
//!
//! The threads and their memory are there from the start, and reading ahead
//! doesn't allocate.

use crate::error::Error;
use crate::page_file::{PageRef, io_error};
use crate::panic_log::named_thread;
use crate::platform;
use crate::touch;
use std::collections::VecDeque;
use std::fs::File;
use std::path::Path;
#[cfg(test)]
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::JoinHandle;
use std::time::Duration;

/// How many pages can wait to be read. More than the threads read at once,
/// so they don't run out while the next are looked up.
const QUEUE: usize = 1024;
/// Longer pages are read a piece at a time.
const BUFFER: usize = 1 << 16;

/// Threads that read pages ahead. Dropping it stops them, after the page
/// each is reading.
pub struct ReadAhead {
	shared: Arc<Shared>,
	threads: Vec<JoinHandle<()>>,
}

struct Shared {
	queue: Mutex<Queue>,
	/// There are pages in the queue, or it's closed.
	filled: Condvar,
	/// There's room in the queue.
	taken: Condvar,
	/// How many pages were read, or couldn't be.
	#[cfg(test)]
	done: AtomicUsize,
}

struct Queue {
	pages: VecDeque<PageRef>,
	closed: bool,
}

impl ReadAhead {
	/// Starts `threads` threads that read the page file at `path`.
	pub fn start(path: &Path, threads: usize) -> Result<Self, Error> {
		let mut ahead = Self::without_threads();
		for _ in 0..threads {
			// Each opens the file itself: Windows does the reads of one open
			// file one at a time.
			let file = File::open(path).map_err(|e| io_error(path, &e))?;
			let mut buffer = Vec::with_capacity(BUFFER);
			touch::vec(&mut buffer, 1);
			buffer.resize(BUFFER, 0);
			let shared = Arc::clone(&ahead.shared);
			let run = move || read_pages(&shared, &file, &mut buffer);
			ahead.threads.push(named_thread("read ahead", run));
		}
		Ok(ahead)
	}

	pub(crate) fn without_threads() -> Self {
		let shared = Shared {
			queue: Mutex::new(Queue {
				pages: VecDeque::with_capacity(QUEUE),
				closed: false,
			}),
			filled: Condvar::new(),
			taken: Condvar::new(),
			#[cfg(test)]
			done: AtomicUsize::new(0),
		};
		// Some systems (macOS) allocate a lock, and what's waited on, when
		// it's first used. So that's now.
		for waited_on in [&shared.filled, &shared.taken] {
			let queue = shared.queue.lock().unwrap();
			drop(waited_on.wait_timeout(queue, Duration::ZERO));
		}
		Self {
			shared: Arc::new(shared),
			threads: Vec::new(),
		}
	}

	/// Has `pages` read, in about this order. Returns once they're all in the
	/// queue, so it waits while that's full.
	pub fn fetch(&self, pages: &[PageRef]) {
		let mut pages = pages;
		let mut queue = self.shared.queue.lock().unwrap();
		while !pages.is_empty() {
			let room = QUEUE - queue.pages.len();
			if room == 0 {
				queue = self.shared.taken.wait(queue).unwrap();
				continue;
			}
			let (now, later) = pages.split_at(room.min(pages.len()));
			queue.pages.extend(now);
			pages = later;
			if now.len() == 1 {
				self.shared.filled.notify_one();
			} else {
				self.shared.filled.notify_all();
			}
		}
	}
}

#[cfg(test)]
impl ReadAhead {
	/// Takes all that's waiting to be read.
	pub(crate) fn queued(&self) -> Vec<PageRef> {
		self.shared.queue.lock().unwrap().pages.drain(..).collect()
	}
}

impl Drop for ReadAhead {
	fn drop(&mut self) {
		if let Ok(mut queue) = self.shared.queue.lock() {
			queue.closed = true;
			queue.pages.clear();
		}
		self.shared.filled.notify_all();
		for thread in self.threads.drain(..) {
			let _ = thread.join();
		}
	}
}

impl Shared {
	/// The next page to read; waits for one. `None` once it's closed.
	fn next(&self) -> Option<PageRef> {
		let mut queue = self.queue.lock().unwrap();
		loop {
			if queue.closed {
				return None;
			}
			if let Some(page) = queue.pages.pop_front() {
				// Only `fetch` waits for room, and it's one thread.
				if queue.pages.len() == QUEUE - 1 {
					self.taken.notify_one();
				}
				return Some(page);
			}
			queue = self.filled.wait(queue).unwrap();
		}
	}
}

/// What each thread does.
fn read_pages(shared: &Shared, file: &File, buffer: &mut [u8]) {
	while let Some(page) = shared.next() {
		let mut at = page.offset();
		let end = at + page.len() as u64;
		while at < end {
			let n = (end - at).min(buffer.len() as u64) as usize;
			// If this fails, so will reading it when it's needed.
			if platform::read_exact_at(file, &mut buffer[..n], at).is_err() {
				break;
			}
			at += n as u64;
		}
		#[cfg(test)]
		shared.done.fetch_add(1, Ordering::Relaxed);
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::error::{Code, StoreFileProblem};
	use crate::test_support::{allocations_during, temp_dir};
	use std::fs;
	use std::time::Instant;

	fn page(start: u64, len: u32) -> PageRef {
		let mut bytes = [0; 16];
		bytes[..5].copy_from_slice(&start.to_le_bytes()[..5]);
		bytes[5..8].copy_from_slice(&len.to_le_bytes()[..3]);
		PageRef::from_bytes(&bytes)
	}

	/// Waits until `n` pages are done.
	fn wait_for(ahead: &ReadAhead, n: usize) {
		let start = Instant::now();
		while ahead.shared.done.load(Ordering::Relaxed) < n {
			assert!(start.elapsed() < Duration::from_secs(20));
			std::thread::sleep(Duration::from_millis(1));
		}
	}

	/// More pages than the queue holds, some longer than the buffer, and some
	/// that aren't there: all are gone through, without allocating.
	#[test]
	fn every_page_is_read() {
		let dir = temp_dir("read_ahead");
		let path = dir.join("test.dat");
		fs::write(&path, vec![1; 300_000]).unwrap();
		let ahead = ReadAhead::start(&path, 4).unwrap();
		let some = [
			page(0, 1),
			page(3, 5000),
			page(9, 200_000),
			page(500, 200_000),
			page(1 << 39, 9),
		];
		let pages = some.repeat(QUEUE);
		let allocations = allocations_during(|| {
			ahead.fetch(&pages);
			ahead.fetch(&[]);
			ahead.fetch(&pages[..1]);
		});
		assert_eq!(allocations, 0);
		wait_for(&ahead, pages.len() + 1);
		assert!(ahead.shared.queue.lock().unwrap().pages.is_empty());
		drop(ahead);
		fs::remove_dir_all(&dir).unwrap();
	}

	/// A full queue isn't added to until there's room, and pages come out in
	/// order.
	#[test]
	fn fetching_waits_for_room() {
		let ahead = ReadAhead::without_threads();
		let pages: Vec<PageRef> = (0..QUEUE as u64 + 10).map(|i| page(i, 1)).collect();
		std::thread::scope(|threads| {
			let fetch = threads.spawn(|| ahead.fetch(&pages));
			let start = Instant::now();
			while ahead.shared.queue.lock().unwrap().pages.len() < QUEUE {
				assert!(start.elapsed() < Duration::from_secs(20));
				std::thread::yield_now();
			}
			assert!(!fetch.is_finished());
			for page in &pages {
				assert_eq!(ahead.shared.next(), Some(*page));
			}
			fetch.join().unwrap();
		});
	}

	/// Dropping it stops the threads, also when there's more to read.
	#[test]
	fn dropping_it_stops_the_threads() {
		let dir = temp_dir("read_ahead_drop");
		let path = dir.join("test.dat");
		fs::write(&path, [1; 1000]).unwrap();
		drop(ReadAhead::start(&path, 3).unwrap());
		let ahead = ReadAhead::start(&path, 3).unwrap();
		ahead.fetch(&vec![page(0, 1000); QUEUE]);
		let shared = Arc::downgrade(&ahead.shared);
		drop(ahead);
		assert_eq!(shared.strong_count(), 0);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_file_that_is_not_there_is_reported() {
		let dir = temp_dir("read_ahead_missing");
		let e = ReadAhead::start(&dir.join("none.dat"), 1).err().unwrap();
		assert!(matches!(
			e.code(),
			Code::StoreFile {
				problem: StoreFileProblem::NotFound,
				..
			}
		));
		fs::remove_dir_all(&dir).unwrap();
	}
}
