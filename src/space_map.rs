//! Which parts of a page file (see `page_file`) are in use, by unit
//! (`UNIT` bytes).
//!
//! Changes come in transactions. In memory, two bits for each unit say
//! whether the state on disk uses it, and whether the state after this
//! transaction will. Only a unit with neither can be taken, since until the
//! transaction commits, the state on disk still needs what it has. Committing
//! copies the second bit over the first, and aborting the first over the
//! second.
//!
//! # What's still read
//!
//! A commit frees pages that others may be reading, of the version before it
//! (see `views`). Those units are **held**: they can't be taken until nobody
//! reads a version that has them. A third bit says which can't be taken, for
//! any of these reasons, so that's the only one looked at to find room.
//!
//! If there were always somebody reading a version before the last, as there
//! may be on a busy node, waiting for a moment when nobody does could take
//! forever, and the file would grow all that time. So they're let go in
//! rounds. A fourth bit says which units were held when the round began, and
//! they wait only for whoever was reading then. Once those are done, they're
//! free, and the next round begins with what's been held since. So a unit
//! waits for two rounds at the most, however many read, and however often.
//!
//! None of this is on disk, as nobody reads any more when the file is opened.
//!
//! # Memory
//!
//! That's 1/1024 of the file: 13 MB for 13 GB. The map is as large as the
//! file is at the start, with room for it to grow by `GROWTH`. Each time the
//! file has grown that much more, the map gets more memory: once in days, at
//! the most.
//!
//! # On disk
//!
//! The file is divided into regions of `REGION` units, and each region's bits
//! are one page of the map. Each region starts with two places for its page,
//! which are never given out for anything else. A commit writes the pages that
//! changed, each to the place the state on disk doesn't use, so saving the map
//! never changes it. Which place is current is the page file's to keep.
//!
//! The list of where the map's pages are is in pages too, each for
//! `LIST_REGIONS` regions, and the first of those regions starts with two
//! places for that page as well, after its map page's. So the list is
//! written as the map is, never changing it, and however large the file
//! grows, a commit writes only the list pages of the regions it changed.
//!
//! No run of units crosses into another region.
//!
//! # Areas
//!
//! Some pages are small, few, and all needed to find the others. Scattered
//! over the file, a hard disk would go over all of it for them, so they have
//! regions of their own (`Area::Index`). A region is of the area that first
//! takes units in it, until it's empty again. That's kept on disk next to
//! which place its page of the map is in.

use crate::touch;

/// The file is counted in units of this many bytes: what a disk writes whole.
pub const UNIT: usize = 512;
/// The bytes in a page of the map. (Tiny in the unit tests, so that small
/// files have many regions.)
pub const MAP_PAGE: usize = if cfg!(test) { 16 } else { 4096 };
/// How many units a page of the map covers: 16 MiB of the file.
pub const REGION: u64 = MAP_PAGE as u64 * 8;
/// The units at the start of the file kept for the root records.
pub const HEADER: u64 = 16;
/// The units a page of the map takes.
const PLACE: u64 = MAP_PAGE.div_ceil(UNIT) as u64;
/// The bytes of an entry in the list of the map's pages: where it is, and
/// its checksum (see `page_file`).
pub const MAP_ENTRY: usize = 8;
/// How many regions a page of that list is for: 8 GiB of the file, in 4 KiB.
/// (Few in the unit tests, so that small files have many.)
pub const LIST_REGIONS: u64 = if cfg!(test) { 4 } else { 512 };
/// The most bytes of a page of the list.
pub const LIST_PAGE: usize = LIST_REGIONS as usize * MAP_ENTRY;
/// The units a page of the list takes.
const LIST_PLACE: u64 = LIST_PAGE.div_ceil(UNIT) as u64;

/// Bits in a word of the map.
const WORD: u64 = 64;
/// The map grows by this many units at a time: 1 GiB of the file, 512 KB of
/// the map. Less in the unit tests, which make thousands of maps.
const GROWTH: u64 = if cfg!(test) { 1 << 15 } else { 1 << 21 };
/// Runs shorter than this many units are common enough that the search for
/// each length keeps its place.
const LENGTHS: usize = 64;
/// The first unit that can be given out.
const FIRST: u64 = first_of(0);

/// Where the two places for `region`'s page of the map start, in units.
pub const fn places(region: u64) -> [u64; 2] {
	let start = region * REGION + if region == 0 { HEADER } else { 0 };
	[start, start + PLACE]
}

/// Where the two places for the page of the list for the regions from
/// `first` start, in units: in `first`, after its map page's. `first` is a
/// multiple of `LIST_REGIONS`.
pub const fn list_places(first: u64) -> [u64; 2] {
	assert!(first.is_multiple_of(LIST_REGIONS));
	let start = places(first)[1] + PLACE;
	[start, start + LIST_PLACE]
}

/// The first unit of `region` that can be given out.
const fn first_of(region: u64) -> u64 {
	match region.is_multiple_of(LIST_REGIONS) {
		true => list_places(region)[1] + LIST_PLACE,
		false => places(region)[1] + PLACE,
	}
}

/// What a region is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Area {
	Main,
	/// Pages that say where others are.
	Index,
}

/// How many areas there are.
pub const AREAS: usize = 2;

/// Which versions of the file are being read (see `views`), by their commits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Views {
	/// The oldest: the last, if nobody reads one before it.
	pub oldest: u64,
	pub last: u64,
}

/// No words.
const NONE: (usize, usize) = (usize::MAX, 0);

pub struct SpaceMap {
	/// In use by the state on disk.
	on_disk: Vec<u64>,
	/// In use by the state after this transaction.
	after: Vec<u64>,
	/// Can't be taken: in use by either, or held.
	taken: Vec<u64>,
	/// Held since before this round.
	waiting: Vec<u64>,
	/// The words with units held are in this range.
	held: (usize, usize),
	/// The last commit before this round: what's `waiting` was freed by it or
	/// by one before.
	round: u64,
	/// Each region's area; `None` if nothing is in use there.
	areas: Vec<Option<Area>>,
	/// The words this transaction changed are in this range.
	changed: (usize, usize),
	/// One past the last unit that can't be taken, leaving out regions with
	/// none after it.
	end: u64,
	/// For each area and length, a unit before which no run that long was free when the
	/// transaction started. What it takes and frees again itself may be
	/// missed until the next. So however many runs it takes, it goes through
	/// the map only once for each length.
	searched: [[u64; LENGTHS]; AREAS],
	/// The same for one longer length: the length, and the unit.
	searched_long: [(u64, u64); AREAS],
}

impl SpaceMap {
	/// A map for a file of `units` units, with nothing in use but what's kept
	/// for the root records and the map.
	pub fn new(units: u64) -> Self {
		let mut map = Self {
			on_disk: Vec::new(),
			after: Vec::new(),
			taken: Vec::new(),
			waiting: Vec::new(),
			held: NONE,
			round: 0,
			areas: Vec::new(),
			changed: NONE,
			end: FIRST,
			searched: [[FIRST; LENGTHS]; AREAS],
			searched_long: [(LENGTHS as u64, FIRST); AREAS],
		};
		map.grow(units);
		map
	}

	/// One past the last unit in use, or held.
	pub fn end(&self) -> u64 {
		self.end
	}

	/// How many units are in use, by the state on disk or after this
	/// transaction, and those kept for the root records and the map. (Not
	/// those that are only held.)
	pub fn used(&self) -> u64 {
		let words = self.end.div_ceil(WORD) as usize;
		let words = self.on_disk[..words].iter().zip(&self.after);
		words.map(|(a, b)| u64::from((a | b).count_ones())).sum()
	}

	/// How many regions the units in use, or held, are in.
	pub fn regions(&self) -> u64 {
		self.end.div_ceil(REGION)
	}

	/// How many regions the map has room for before it grows.
	pub fn room(&self) -> u64 {
		self.capacity() / REGION
	}

	/// Whether this transaction changed the page of `region`.
	pub fn is_changed(&self, region: u64) -> bool {
		let words = words_of(region);
		self.on_disk[words.clone()] != self.after[words]
	}

	/// The page of `region`, as it is after this transaction.
	pub fn page(&self, region: u64) -> [u8; MAP_PAGE] {
		let mut page = [0; MAP_PAGE];
		for (out, word) in page.chunks_mut(8).zip(&self.after[words_of(region)]) {
			out.copy_from_slice(&word.to_le_bytes());
		}
		page
	}

	/// The area of `region`: `Main` if nothing is in use there.
	pub fn area(&self, region: u64) -> Area {
		self.areas[region as usize].unwrap_or(Area::Main)
	}

	/// Puts in the page of `region`, read from disk, and its area. False if there's no such
	/// region, or it can't be its page. `finish_loading` goes after the last.
	pub fn load(&mut self, region: u64, page: &[u8; MAP_PAGE], area: Area) -> bool {
		if region >= self.room() {
			return false;
		}
		let (words, _) = page.as_chunks::<8>();
		for (i, word) in words_of(region).zip(words) {
			let word = u64::from_le_bytes(*word);
			(self.on_disk[i], self.after[i], self.taken[i]) = (word, word, word);
		}
		self.areas[region as usize] = Some(area);
		self.note_change(region * REGION, REGION);
		let kept = (region * REGION, first_of(region));
		self.end = self.end.max((region + 1) * REGION);
		first(kept.0, kept.1, |i| !self.after[i]) == kept.1
	}

	/// All pages are loaded.
	pub fn finish_loading(&mut self) {
		let loaded = std::mem::replace(&mut self.changed, NONE);
		self.finish(loaded);
	}

	/// Whether all of the `n` units from `start` are in use after this
	/// transaction.
	pub fn is_used(&self, start: u64, n: u64) -> bool {
		self.can_be_taken(start, n) && first(start, start + n, |i| !self.after[i]) == start + n
	}

	/// Whether the state on disk uses the same units in both maps. (One may
	/// go on after the other, for units that are only held.)
	pub fn agrees_with(&self, other: &Self) -> bool {
		let words = self.end.max(other.end).div_ceil(WORD) as usize;
		let [mine, theirs] = [self, other].map(|map| map.on_disk.get(..words));
		mine.is_some() && mine == theirs
	}

	/// Marks `n` units from `start` as in use by the state on disk. False if
	/// they aren't all free, or can't be a run.
	pub fn mark(&mut self, start: u64, n: u64) -> bool {
		if !self.can_be_taken(start, n) || self.next_used(start, start + n) < start + n {
			return false;
		}
		for bits in [&mut self.on_disk, &mut self.after, &mut self.taken] {
			set(bits, start, n, true);
		}
		self.end = self.end.max(start + n);
		true
	}

	/// Takes `n` units in a row, at most half a region, in a region of `area`,
	/// and returns the first.
	pub fn take(&mut self, area: Area, n: u64) -> u64 {
		assert!(n > 0 && n <= REGION / 2);
		let start = self.find(area, n);
		let end = start + n;
		if end > self.capacity() {
			self.grow(end);
		}
		set(&mut self.after, start, n, true);
		set(&mut self.taken, start, n, true);
		self.areas[(start / REGION) as usize] = Some(area);
		self.note_change(start, n);
		self.end = self.end.max(end);
		match self.searched[area as usize].get_mut(n as usize) {
			Some(searched) => *searched = end,
			None => self.searched_long[area as usize] = (n, end),
		}
		start
	}

	/// Whether the state on disk uses `unit`.
	pub fn is_on_disk(&self, unit: u64) -> bool {
		self.on_disk
			.get((unit / 64) as usize)
			.is_some_and(|word| word >> (unit % 64) & 1 == 1)
	}

	/// Frees `n` units from `start`: if the state on disk uses them, once
	/// this transaction commits and nobody reads them. False if they aren't all in use, or some
	/// are freed already.
	pub fn free(&mut self, start: u64, n: u64) -> bool {
		if !self.is_used(start, n) {
			return false;
		}
		set(&mut self.after, start, n, false);
		self.note_change(start, n);
		// What this transaction took itself can be taken again now.
		set(&mut self.taken, start, n, false);
		for i in (start / WORD) as usize..(start + n).div_ceil(WORD) as usize {
			self.taken[i] |= self.on_disk[i];
		}
		true
	}

	/// The transaction committed: the state after it is the one on disk. What
	/// it freed is held, for as long as `views` say.
	pub fn commit(&mut self, views: Views) {
		let (from, to) = self.changed;
		if from < to {
			self.on_disk[from..to].copy_from_slice(&self.after[from..to]);
			self.held = (self.held.0.min(from), self.held.1.max(to));
		}
		self.changed = NONE;
		if !self.let_go(views) {
			self.finish((from, to));
		}
	}

	/// Lets go of what's held that nobody can be reading any more. Not within
	/// a transaction.
	pub fn release(&mut self, views: Views) {
		assert!(self.changed == NONE, "between transactions");
		self.let_go(views);
	}

	/// The same; false if nothing is held, or those of this round are read.
	fn let_go(&mut self, views: Views) -> bool {
		let (from, to) = self.held;
		if from >= to || views.oldest < self.round {
			return false;
		}
		self.round = views.last;
		if views.oldest == views.last {
			self.taken[from..to].copy_from_slice(&self.on_disk[from..to]);
			self.waiting[from..to].fill(0);
			self.held = NONE;
		} else {
			for i in from..to {
				self.taken[i] &= !self.waiting[i];
				self.waiting[i] = self.taken[i] & !self.on_disk[i];
			}
		}
		self.finish((from, to));
		true
	}

	/// The transaction didn't commit: it's all as it was.
	pub fn abort(&mut self) {
		let (from, to) = self.changed;
		for i in from..to {
			// What it took goes back: what's held isn't among it.
			self.taken[i] &= !(self.after[i] & !self.on_disk[i]);
			self.after[i] = self.on_disk[i];
		}
		self.changed = NONE;
		self.finish((from, to));
	}

	/// Gets ready for the next transaction, once units in the words `freed`
	/// can be taken again.
	fn finish(&mut self, freed: (usize, usize)) {
		let (from, to) = freed;
		if from < to {
			for region in from as u64 * WORD / REGION..(to as u64 * WORD).div_ceil(REGION) {
				let units = (first_of(region), (region + 1) * REGION);
				if last(&self.taken, units.0, units.1).is_none() {
					self.areas[region as usize] = None;
				}
			}
		}
		self.searched = [[FIRST; LENGTHS]; AREAS];
		self.searched_long = [(LENGTHS as u64, FIRST); AREAS];
		// Free units at the end aren't counted, so the file doesn't grow past
		// them, nor are the places for pages of the map with nothing after.
		while self.end > FIRST {
			let region = (self.end - 1) / REGION;
			let from = first_of(region);
			if let Some(last) = last(&self.taken, from, self.end) {
				self.end = last + 1;
				return;
			}
			self.end = region * REGION;
		}
		self.end = FIRST;
	}

	/// The first of `n` free units in a row in `area`: the first there are, or
	/// those after the end.
	fn find(&self, area: Area, n: u64) -> u64 {
		let long = self.searched_long[area as usize];
		let mut at = match self.searched[area as usize].get(n as usize) {
			Some(at) => *at,
			None if n >= long.0 => long.1,
			None => FIRST,
		};
		loop {
			let start = self.next_free(area, at);
			if self.end - start < n {
				break;
			}
			at = self.next_used(start, start + n);
			if at == start + n {
				return start;
			}
		}
		let region = self.end / REGION;
		let start = self.end.max(first_of(region));
		if start + n <= (region + 1) * REGION && self.is_for(region, area) {
			start
		} else {
			first_of(region + 1)
		}
	}

	/// Whether `area` can take units in `region`: it's its own, or nobody's.
	/// (Regions the map has no room for yet are nobody's.)
	fn is_for(&self, region: u64, area: Area) -> bool {
		let of = self.areas.get(region as usize).copied().flatten();
		of.is_none_or(|of| of == area)
	}

	/// The first unit from `from` that `area` can take, or the end if none
	/// before it is.
	fn next_free(&self, area: Area, from: u64) -> u64 {
		let mut at = from;
		while at < self.end {
			at = first(at, self.end, |i| !self.taken[i]);
			let region = at / REGION;
			if at >= self.end || self.is_for(region, area) {
				break;
			}
			at = (region + 1) * REGION;
		}
		at.min(self.end)
	}

	/// The first unit from `from` that can't be taken, or `to` if none before
	/// it is.
	fn next_used(&self, from: u64, to: u64) -> u64 {
		first(from, to, |i| self.taken[i])
	}

	/// How many units the map has room for: whole regions.
	fn capacity(&self) -> u64 {
		self.after.len() as u64 * WORD
	}

	/// Makes room for `units` units and `GROWTH` more, in memory that's really
	/// there (see `touch`).
	fn grow(&mut self, units: u64) {
		let had = self.room();
		let regions = (units + GROWTH).div_ceil(REGION);
		let words = (regions * REGION / WORD) as usize;
		let kept = [&mut self.on_disk, &mut self.after, &mut self.taken];
		let all = kept.into_iter().map(|bits| (bits, true));
		for (bits, kept) in all.chain([(&mut self.waiting, false)]) {
			let mut larger = Vec::with_capacity(words);
			touch::vec(&mut larger, u64::MAX);
			larger.extend_from_slice(bits);
			larger.resize(words, 0);
			for region in had..regions {
				let start = region * REGION;
				set(&mut larger, start, first_of(region) - start, kept);
			}
			*bits = larger;
		}
		self.areas.resize(regions as usize, None);
	}

	/// Whether `n` units from `start` could be a run that `take` returned.
	fn can_be_taken(&self, start: u64, n: u64) -> bool {
		let Some(end) = start.checked_add(n) else {
			return false;
		};
		let region = start / REGION;
		n > 0 && end <= self.capacity() && start >= first_of(region) && end <= (region + 1) * REGION
	}

	fn note_change(&mut self, start: u64, n: u64) {
		self.changed.0 = self.changed.0.min((start / WORD) as usize);
		self.changed.1 = self.changed.1.max((start + n).div_ceil(WORD) as usize);
	}
}

/// The words with the bits of `region`.
fn words_of(region: u64) -> std::ops::Range<usize> {
	let words = (REGION / WORD) as usize;
	let start = region as usize * words;
	start..start + words
}

/// Sets `n` bits from `start` to `value`.
fn set(words: &mut [u64], start: u64, n: u64, value: bool) {
	let end = start + n;
	let mut at = start;
	while at < end {
		let bit = at % WORD;
		let count = (WORD - bit).min(end - at);
		let bits = (u64::MAX >> (WORD - count)) << bit;
		let word = &mut words[(at / WORD) as usize];
		*word = if value { *word | bits } else { *word & !bits };
		at += count;
	}
}

/// The first bit from `from` that's 1 in the words `word` gives by number, or
/// `to` if none before it is.
fn first(from: u64, to: u64, word: impl Fn(usize) -> u64) -> u64 {
	let mut at = from;
	while at < to {
		// The bits before `at` shifted out.
		let found = word((at / WORD) as usize) >> (at % WORD);
		if found != 0 {
			return to.min(at + u64::from(found.trailing_zeros()));
		}
		at += WORD - at % WORD;
	}
	to
}

/// The last bit before `to`, but not before `from`, that's 1.
fn last(words: &[u64], from: u64, to: u64) -> Option<u64> {
	let mut to = to;
	while to > from {
		let start = (to - 1) / WORD * WORD;
		// The bits from `to` on shifted out.
		let found = words[(start / WORD) as usize] << (WORD - (to - start));
		if found != 0 {
			let at = to - 1 - u64::from(found.leading_zeros());
			return (at >= from).then_some(at);
		}
		to = start;
	}
	None
}

#[cfg(test)]
mod tests {
	use super::Area::{Index, Main};
	use super::*;
	use crate::test_support::{FuzzRng, allocations_during};

	/// Nobody reads.
	const NOBODY: Views = Views { oldest: 0, last: 0 };

	/// In the tests a region is 128 units, and a page of the map takes one,
	/// as does a page of the list, in every fourth region: units 20 to 127
	/// can be given out, then 130 to 255, and so on, and 516 to 639.
	#[test]
	fn units_are_taken_and_given_back() {
		assert_eq!(
			(REGION, FIRST, first_of(1), first_of(4)),
			(128, 20, 130, 516)
		);
		let mut map = SpaceMap::new(0);
		assert_eq!((map.used(), map.end(), map.regions()), (20, 20, 1));
		// One after another, across words.
		assert_eq!(map.take(Main, 60), 20);
		assert_eq!(map.take(Main, 3), 80);
		map.commit(NOBODY);
		assert_eq!((map.used(), map.end()), (83, 83));

		// Freed units stay in use until the commit. What doesn't fit in a
		// region goes to the next.
		assert!(map.free(20, 60));
		assert_eq!(map.take(Main, 60), 130);
		assert_eq!((map.is_changed(0), map.is_changed(1)), (true, true));
		map.commit(NOBODY);
		assert_eq!((map.used(), map.end(), map.regions()), (85, 190, 2));
		assert_eq!((map.is_changed(0), map.is_changed(1)), (false, false));
		assert_eq!(map.take(Main, 60), 20);
		assert_eq!((map.is_changed(0), map.is_changed(1)), (true, false));
		map.commit(NOBODY);

		// Not committed: as if nothing had happened.
		assert!(map.free(80, 3));
		assert_eq!(map.take(Main, 64), 190);
		map.abort();
		assert_eq!((map.used(), map.end()), (145, 190));

		// Freed at the end: the end moves back, over an empty region too.
		assert!(map.free(130, 60));
		map.commit(NOBODY);
		assert_eq!((map.used(), map.end(), map.regions()), (83, 83, 1));

		// Taken and freed in one transaction: never in use.
		let start = map.take(Main, 5);
		assert!(map.free(start, 5));
		map.commit(NOBODY);
		assert_eq!((map.used(), map.end()), (83, 83));

		// A region filled to its last unit.
		assert_eq!((map.take(Main, 45), map.take(Main, 1)), (83, 130));
	}

	#[test]
	fn what_makes_no_sense_is_refused() {
		let mut map = SpaceMap::new(0);
		let far = map.capacity();
		assert!(!map.free(0, 16), "the root records");
		assert!(!map.free(16, 1), "a page of the map");
		assert!(!map.free(128, 1), "a page of the map");
		assert!(!map.free(20, 1), "not in use");
		assert!(!map.free(far - 1, 2), "in part past the map");
		assert!(!map.free(far + 5, 2), "past the map");
		assert!(!map.free(u64::MAX, 2), "past any number");
		assert!(!map.mark(0, 1), "the root records");
		assert!(!map.mark(129, 2), "a page of the map");
		assert!(!map.mark(20, 0), "nothing");
		assert!(!map.mark(120, 20), "in two regions");
		assert!(!map.mark(far - 1, 2), "in part past the map");
		assert!(!map.mark(far + 5, 2), "past the map");
		assert!(!map.mark(u64::MAX, 2), "past any number");
		assert!(map.mark(30, 10));
		assert!(!map.mark(39, 1), "in use");
		assert!(!map.mark(25, 6), "in part in use");
		assert!(map.free(30, 5));
		assert!(!map.free(34, 2), "in part freed already");
		assert!(!map.free(39, 2), "in part not in use");
		// Pages of the map without the places for pages of the map.
		assert!(!map.load(1, &[0; MAP_PAGE], Main));
		assert!(!map.load(1, &[0xFE; MAP_PAGE], Main));
		assert!(!map.load(far / REGION, &[0xFF; MAP_PAGE], Main));
		assert!(map.load(1, &[0xFF; MAP_PAGE], Main));
	}

	/// Searching for a long run skips a shorter one, which is still found
	/// when it's what is looked for.
	#[test]
	fn a_long_search_does_not_hide_a_shorter_run() {
		let mut map = SpaceMap::new(0);
		// A run of 64 and one of 65, both free, with others between.
		assert_eq!((map.take(Main, 64), map.take(Main, 1)), (20, 84));
		assert_eq!((map.take(Main, 43), map.take(Main, 64)), (85, 130));
		assert_eq!(map.take(Main, 1), 194);
		map.commit(NOBODY);
		assert!(map.free(20, 64) && map.free(130, 64));
		map.commit(NOBODY);
		map.searched_long[0] = (65, 300);
		assert_eq!(map.take(Main, 64), 20);
		assert_eq!(map.take(Main, 64), 130);
	}

	/// Each area keeps to its own regions. An empty one is for whoever takes it
	/// first.
	#[test]
	fn areas_do_not_share_regions() {
		let mut map = SpaceMap::new(0);
		assert_eq!((map.take(Main, 5), map.take(Index, 5)), (20, 130));
		assert_eq!((map.take(Main, 5), map.take(Index, 5)), (25, 135));
		// What doesn't fit goes past the other's.
		assert_eq!((map.take(Main, 60), map.take(Main, 60)), (30, 258));
		assert_eq!((map.area(0), map.area(1)), (Main, Index));
		map.commit(NOBODY);
		// Emptied: the index's until that's committed.
		assert!(map.free(130, 5) && map.free(135, 5));
		assert_eq!(map.take(Main, 60), 318);
		assert_eq!(map.take(Index, 3), 140);
		map.abort();
		assert!(map.free(130, 5) && map.free(135, 5));
		map.commit(NOBODY);
		// Aborted: nobody's again.
		assert_eq!(map.take(Index, 50), 130);
		map.abort();
		assert_eq!(map.take(Main, 50), 130);
		assert_eq!(map.take(Index, 50), 386);
	}

	/// What a commit frees is held while a version before it is read, and no
	/// longer.
	#[test]
	fn what_is_still_read_is_not_given_out() {
		let views = |oldest, last| Views { oldest, last };
		let mut map = SpaceMap::new(0);
		assert_eq!((map.take(Main, 60), map.take(Main, 3)), (20, 80));
		map.commit(views(1, 1));
		// Freed by commit 2, while 1 is read: neither it nor an abort lets go.
		assert!(map.free(20, 60));
		map.commit(views(1, 2));
		assert_eq!(map.take(Main, 60), 130);
		map.abort();
		map.release(views(1, 2));
		assert_eq!(map.take(Main, 60), 130);
		map.abort();
		// It isn't in use, and the map on disk doesn't have it.
		assert_eq!((map.used(), map.end()), (23, 83));
		assert_eq!(map.page(0)[3..8], [0; 5]);
		map.release(views(2, 2));
		assert_eq!(map.take(Main, 60), 20);
		map.abort();

		// At the end, or a whole region: the end moves back when it's let go,
		// and only then is the region anyone's.
		assert_eq!(map.take(Index, 9), 130);
		map.commit(views(3, 3));
		assert!(map.free(80, 3) && map.free(130, 9));
		map.commit(views(3, 4));
		assert_eq!((map.used(), map.end(), map.regions()), (22, 139, 2));
		assert_eq!((map.area(1), map.take(Main, 60)), (Index, 20));
		assert_eq!(map.take(Main, 60), 258);
		map.abort();
		map.release(views(4, 4));
		assert_eq!((map.used(), map.end(), map.regions()), (20, 20, 1));
	}

	/// Somebody always reads the version before the last. What's freed is given
	/// out again all the same, two commits later.
	#[test]
	fn what_is_freed_is_not_held_for_later_readers() {
		let views = |oldest, last| Views { oldest, last };
		let mut map = SpaceMap::new(0);
		let mut start = map.take(Main, 20);
		map.commit(views(1, 1));
		let mut starts = Vec::new();
		for last in 2..20 {
			assert!(map.free(start, 20));
			start = map.take(Main, 20);
			map.commit(views(last - 1, last));
			starts.push(start);
		}
		assert_eq!(starts[..5], [40, 60, 20, 40, 60]);
		assert_eq!(starts[15..], starts[..3]);
	}

	/// Four bits a unit, for the file and `GROWTH` more. After that, more
	/// memory once for each `GROWTH`.
	#[test]
	fn the_map_grows_with_the_file() {
		let mut map = SpaceMap::new(0);
		let bitmaps = [&map.on_disk, &map.after, &map.taken, &map.waiting];
		let bytes = bitmaps.map(|bits| bits.capacity() as u64 * 8);
		assert_eq!(bytes, [GROWTH / 8; 4]);
		// Two to a region.
		let take = |map: &mut SpaceMap, regions: u64| {
			for _ in 0..regions * 2 {
				map.take(Main, 50);
			}
		};
		let regions = GROWTH / REGION;
		let grew = allocations_during(|| {
			take(&mut map, regions);
			map.commit(NOBODY);
		});
		assert_eq!((grew, map.regions()), (0, regions));
		// Four times that, one bitmap after the other each time, and the areas.
		let grew = allocations_during(|| take(&mut map, 4 * regions));
		assert!((16..=23).contains(&grew), "{grew}");
		// Nothing was lost, and an abort still works.
		// (And the places for pages of the list, in every `LIST_REGIONS`th.)
		let used = |regions: u64| HEADER + regions * 102 + regions.div_ceil(LIST_REGIONS) * 2;
		assert_eq!(map.used(), used(5 * regions));
		map.abort();
		assert_eq!(map.used(), used(regions));
	}

	#[test]
	fn the_map_agrees_with_a_simple_one() {
		compare_with_a_simple_one(6);
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_store_map_agrees_with_a_simple_one() {
		compare_with_a_simple_one(400);
	}

	/// Compared with a plain list of units, whatever is done, and with itself
	/// saved and loaded.
	fn compare_with_a_simple_one(seeds: u64) {
		/// Whether the state on disk uses it, and the one after.
		type Unit = (bool, bool);
		const FREE: Unit = (false, false);
		const USED: Unit = (true, true);
		let kept = |unit: usize| (unit as u64) < first_of(unit as u64 / REGION);
		for seed in 0..seeds {
			let mut rng = FuzzRng::new(seed);
			let mut map = SpaceMap::new(0);
			// The last commit, and those whose versions are read. Then which
			// commit freed each unit, if one did; and whether it may be held
			// (or nobody's reading it, but it hasn't been let go of).
			let mut last = 0;
			let mut read: Vec<u64> = Vec::new();
			let mut freed_by = vec![0; 8000];
			let mut held = vec![false; 8000];
			let mut units: Vec<Unit> = (0..8000)
				.map(|i| if kept(i) { USED } else { FREE })
				.collect();
			// Free now, and since the transaction started.
			let mut open: Vec<bool> = units.iter().map(|u| *u == FREE).collect();
			let mut runs: Vec<(u64, u64)> = Vec::new();
			let mut before = runs.clone();
			// Each region's area, as `SpaceMap::areas`.
			let mut areas = vec![None; 8000 / REGION as usize + 1];
			for _ in 0..400 {
				match rng.below(10) {
					0..5 => {
						let longest = REGION as usize / 2;
						let n = match rng.below(16) {
							0 => longest,
							1 => 1 + rng.below(longest),
							_ => 1 + rng.below(9),
						};
						let area = if rng.one_in(3) { Index } else { Main };
						let first = open.windows(n).enumerate().position(|(i, w)| {
							let of = areas[i / REGION as usize];
							of.is_none_or(|of| of == area) && w.iter().all(|o| *o)
						});
						let start = map.take(area, n as u64) as usize;
						// The first room there is, or some this transaction
						// made before that.
						assert!(start <= first.unwrap(), "seed {seed}");
						assert!(units[start..start + n].iter().all(|u| *u == FREE));
						let freed = freed_by[start..start + n].iter().max().unwrap();
						assert!(read.iter().all(|read| read >= freed), "seed {seed}");
						let of = &mut areas[start / REGION as usize];
						assert!(of.is_none_or(|of| of == area), "seed {seed}");
						*of = Some(area);
						units[start..start + n].fill((false, true));
						open[start..start + n].fill(false);
						runs.push((start as u64, n as u64));
					}
					5..9 if !runs.is_empty() => {
						let (start, n) = runs.swap_remove(rng.below(runs.len()));
						assert!(map.free(start, n));
						assert!(!map.free(start, n));
						for u in &mut units[start as usize..(start + n) as usize] {
							u.1 = false;
						}
					}
					_ => {
						if rng.one_in(4) {
							map.abort();
							units.iter_mut().for_each(|u| u.1 = u.0);
							runs = before.clone();
						} else {
							last += 1;
							let oldest = read.iter().copied().min().unwrap_or(last);
							for (i, unit) in units.iter_mut().enumerate() {
								if unit.0 && !unit.1 {
									(freed_by[i], held[i]) = (last, true);
								}
								unit.0 = unit.1;
							}
							map.commit(Views { oldest, last });
							before = runs.clone();
						}
						// Some begin to read, and some are done, in some of the
						// rounds.
						if seed % 3 > 0 && rng.one_in(3) {
							read.push(last);
						}
						read.retain(|_| !rng.one_in(1 + 2 * (seed as usize % 3)));
						let oldest = read.iter().copied().min().unwrap_or(last);
						if rng.one_in(2) {
							map.release(Views { oldest, last });
							if oldest == last {
								held.fill(false);
							}
						}
						if seed.is_multiple_of(3) {
							held.fill(false);
						}
						let units_held = units.iter().zip(&held);
						let units_open = units_held.map(|(u, held)| *u == FREE && !held);
						open = units_open.collect();
						let any_held = held.contains(&true);
						for (region, of) in areas.iter_mut().enumerate() {
							let start = region * REGION as usize;
							let mut its = start..(start + REGION as usize).min(units.len());
							if its.all(|i| units[i] == FREE || kept(i)) {
								// (One with units held is still its area's.)
								*of = map.areas[region].filter(|_| any_held);
							}
						}
						let used = (0..units.len()).rfind(|i| units[*i] != FREE && !kept(*i));
						let end = used.map_or(FIRST, |i| i as u64 + 1);
						assert!(map.end() == end || (any_held && map.end() > end));

						let mut loaded = SpaceMap::new(0);
						for region in 0..map.regions() {
							assert!(loaded.load(region, &map.page(region), map.area(region)));
						}
						loaded.finish_loading();
						assert!(loaded.agrees_with(&map) && map.agrees_with(&loaded));
						// (Up to the end, places for pages of the map are too.)
						assert!(loaded.used() == map.used() || any_held);
						let regions = map.regions() as usize;
						if !any_held {
							assert_eq!(loaded.areas[..regions], map.areas[..regions]);
						}
						assert_eq!(map.areas[..regions], areas[..regions]);
					}
				}
				let used = units[..map.end() as usize].iter().filter(|u| **u != FREE);
				assert_eq!(map.used(), used.count() as u64);
			}
		}
	}
}
