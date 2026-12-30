//! Who is reading which version of a page file (see `page_file`), while the
//! next is written.
//!
//! A commit changes no page there is: it writes others, and a root record
//! that says which are current. So whoever has a root record can read that
//! whole version of the file, for as long as the space of its pages isn't
//! used again. This is how the thread that writes knows for how long that is.
//!
//! There's a small table, with the last root record, and a place for each
//! thread that reads. A thread that begins to read copies the record, and
//! notes in its place which one it was. The thread that writes puts each new
//! record there, and finds which is the oldest being read. Each of these is
//! done under a lock held for as long as copying a record takes: so neither
//! ever waits for the other's work.

use std::sync::{Arc, Mutex};

/// The most threads that read one file. (Each has a place from when it starts
/// until it ends.)
pub const READERS: usize = 16;

/// The versions of a file that are there to be read: of root records `R`.
pub struct Versions<R>(Mutex<Table<R>>);

struct Table<R> {
	/// The last commit's.
	root: R,
	/// Which commit that is.
	sequence: u64,
	places: [Place; READERS],
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
	/// No thread's.
	Free,
	/// Of a thread that isn't reading.
	Idle,
	/// Of one that reads the version of this commit.
	Reads(u64),
}

impl<R: Copy> Versions<R> {
	pub fn new(root: R, sequence: u64) -> Arc<Self> {
		let versions = Self(Mutex::new(Table {
			root,
			sequence,
			places: [Place::Free; READERS],
		}));
		// Some systems (macOS) allocate a lock when it's first used: that's now.
		drop(versions.0.lock());
		Arc::new(versions)
	}

	/// The next commit is on disk, whose root record is `root`. From now on
	/// it's the one that's read. Returns what [`Versions::oldest`] does.
	pub fn publish(&self, root: R, sequence: u64) -> u64 {
		let mut table = self.0.lock().unwrap();
		table.root = root;
		table.sequence = sequence;
		table.oldest()
	}

	/// The oldest commit whose version is being read, or the last if no older
	/// one is. None before it will be read again.
	pub fn oldest(&self) -> u64 {
		self.0.lock().unwrap().oldest()
	}

	/// A place for one more thread. Panics if there's none left: how many
	/// there are is known when the program is written.
	pub fn join(self: &Arc<Self>) -> Seat<R> {
		let mut table = self.0.lock().unwrap();
		let at = table.places.iter().position(|place| *place == Place::Free);
		let at = at.expect("a place for each thread that reads");
		table.places[at] = Place::Idle;
		Seat {
			versions: Arc::clone(self),
			at,
		}
	}
}

impl<R> Table<R> {
	fn oldest(&self) -> u64 {
		let reads = self.places.iter().filter_map(|place| match place {
			Place::Reads(sequence) => Some(*sequence),
			_ => None,
		});
		reads.fold(self.sequence, u64::min)
	}
}

/// A thread's place in the table, given back when it's dropped.
pub struct Seat<R> {
	versions: Arc<Versions<R>>,
	at: usize,
}

impl<R: Copy> Seat<R> {
	/// Begins to read the last version: its root record, and which commit's it
	/// is. It stays as it is until [`Seat::leave`].
	pub fn enter(&self) -> (R, u64) {
		let mut table = self.versions.0.lock().unwrap();
		assert!(table.places[self.at] == Place::Idle, "one at a time");
		table.places[self.at] = Place::Reads(table.sequence);
		(table.root, table.sequence)
	}
}

impl<R> Seat<R> {
	/// It's read: its space can be used again.
	pub fn leave(&self) {
		self.set(Place::Idle);
	}

	fn set(&self, place: Place) {
		// (Poisoned: the program is ending.)
		if let Ok(mut table) = self.versions.0.lock() {
			table.places[self.at] = place;
		}
	}
}

impl<R> Drop for Seat<R> {
	fn drop(&mut self) {
		self.set(Place::Free);
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn the_oldest_version_read_is_known() {
		let versions = Versions::new('a', 7);
		assert_eq!(versions.oldest(), 7);
		let (one, other) = (versions.join(), versions.join());
		assert_eq!(versions.publish('b', 8), 8);
		assert_eq!(one.enter(), ('b', 8));
		assert_eq!(versions.publish('c', 9), 8);
		assert_eq!(other.enter(), ('c', 9));
		assert_eq!(versions.publish('d', 10), 8);
		one.leave();
		assert_eq!(versions.oldest(), 9);
		assert_eq!(one.enter(), ('d', 10));
		assert_eq!(versions.oldest(), 9);
		// One that's gone reads nothing.
		drop(other);
		assert_eq!(versions.oldest(), 10);
		assert_eq!(versions.publish('e', 11), 10);
	}

	#[test]
	fn a_place_is_given_back() {
		let versions = Versions::new((), 0);
		let mut seats: Vec<_> = (0..READERS).map(|_| versions.join()).collect();
		assert_eq!(seats[READERS - 1].at, READERS - 1);
		drop(seats.remove(3));
		assert_eq!(versions.join().at, 3);
	}

	#[test]
	#[should_panic(expected = "a place for each thread")]
	fn there_are_no_more_places_than_that() {
		let versions = Versions::new((), 0);
		let _seats: Vec<_> = (0..=READERS).map(|_| versions.join()).collect();
	}
}
