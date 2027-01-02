//! Using memory at startup, so it's not first used later.
//!
//! Allocating memory only reserves it: the OS finds real memory for each page
//! when it's first written. Everything we need is allocated at startup, but
//! without this, the memory the node really uses would grow as, say, the
//! address book fills, and a machine without enough of it would show that
//! days later. So the big allocations are written once, all over, when made.
//! (Asking for zeroed memory isn't enough: the OS knows new pages are zero,
//! so nobody writes them.)

use std::collections::{HashMap, VecDeque};
use std::hash::Hash;
use std::hint::black_box;

/// Writes `value` to all of `vec`'s room; leaves it empty.
///
/// Not if it's large and this is one of the crate's own tests: they open
/// thousands of stores and nodes, some at every write there's a power cut at,
/// and spent more time on writing their rooms than on anything else. No test
/// could tell. (The programs that `tests/` runs do write them.)
pub fn vec<T: Clone>(vec: &mut Vec<T>, value: T) {
	if cfg!(test) && vec.capacity() * size_of::<T>() > 1 << 14 {
		return vec.clear();
	}
	fill(vec, value);
	// So the compiler can't leave out writes nothing reads.
	black_box(vec.as_mut_slice());
	vec.clear();
}

/// Room for `len` of them, written once all over with `value`, and empty.
pub fn room<T: Clone>(len: usize, value: T) -> Vec<T> {
	let mut room = Vec::with_capacity(len);
	vec(&mut room, value);
	room
}

/// The same, to take from either end.
pub fn deque<T: Clone>(len: usize, value: T) -> VecDeque<T> {
	// (It's the same room: nothing is copied.)
	VecDeque::from(room(len, value))
}

/// `len` bytes of zeros, written once so they're there (but in the crate's
/// own tests, as for [`vec`]).
pub fn zeros(len: usize) -> Vec<u8> {
	match cfg!(test) {
		true => vec![0; len],
		false => full(len, 0),
	}
}

/// `len` times `value`, written once so they're there (but if they're very large in the
/// crate's own tests, as for [`vec`]).
pub fn full<T: Clone>(len: usize, value: T) -> Vec<T> {
	let size = len * size_of::<T>();
	if size == 0 || cfg!(test) && size > 1 << 20 {
		return vec![value; len];
	}
	let mut all = Vec::with_capacity(len);
	fill(&mut all, value);
	// (It may have been given more room than it asked for.)
	all.truncate(len);
	black_box(all.as_mut_slice());
	all
}

/// Fills all of `vec`'s room with `value`. By doubling: a few large copies,
/// which are quick even in the unoptimized builds the tests use, where
/// `resize` goes one by one.
fn fill<T: Clone>(vec: &mut Vec<T>, value: T) {
	vec.clear();
	let room = vec.capacity();
	if room > 0 {
		vec.push(value);
		while vec.len() < room {
			let more = vec.len().min(room - vec.len());
			vec.extend_from_within(..more);
		}
	}
}

/// Puts `entries` different entries in `map`, no more than it has room for,
/// and leaves it empty. The hash spreads them out: a page holds dozens at
/// the least, so with the map half full none is missed.
pub fn map<K: Hash + Eq, V>(
	map: &mut HashMap<K, V>,
	entries: usize,
	entry: impl Fn(u32) -> (K, V),
) {
	map.clear();
	map.extend((0..entries.min(map.capacity()) as u32).map(entry));
	black_box(&mut *map);
	map.clear();
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::allocations_during;

	#[test]
	fn rooms_are_empty_and_have_what_was_asked_for() {
		let mut room = room(5, 7u32);
		let mut deque = deque(9, [1u8; 3]);
		assert!(room.is_empty() && deque.is_empty());
		let used = allocations_during(|| {
			(0..5).for_each(|n| room.push(n));
			(0..9).for_each(|n| deque.push_back([n; 3]));
			deque.pop_front();
			deque.push_front([9; 3]);
		});
		assert_eq!((used, room.len(), deque.len()), (0, 5, 9));
	}

	#[test]
	fn everything_is_left_empty_with_the_same_room() {
		let mut v: Vec<u64> = Vec::with_capacity(1000);
		let mut m: HashMap<u32, u8> = HashMap::with_capacity(1000);
		let room = (v.capacity(), m.capacity());
		let n = allocations_during(|| {
			vec(&mut v, 7);
			map(&mut m, 500, |i| (i, 1));
			// More than fits: only as many as do.
			map(&mut m, 1 << 20, |i| (i, 1));
		});
		assert_eq!(n, 0);
		assert!(v.is_empty() && m.is_empty());
		assert_eq!((v.capacity(), m.capacity()), room);
	}

	#[test]
	fn a_full_one_is_as_long_as_asked_for() {
		for len in [0, 1, 7, 1000, (1 << 20) + 1] {
			let all = full(len, 7u8);
			assert!(all.len() == len && all.iter().all(|&n| n == 7), "{len}");
		}
		assert_eq!(full(5, ()).len(), 5);
	}

	#[test]
	fn all_the_room_is_filled() {
		for room in [0, 1, 2, 3, 7, 8, 1000, 1023, 1025] {
			let mut v: Vec<u16> = Vec::with_capacity(room);
			// Something there before, which is replaced.
			v.push(9);
			let room = v.capacity();
			let n = allocations_during(|| fill(&mut v, 7));
			assert_eq!(n, 0);
			assert_eq!(v.capacity(), room);
			assert!(v.len() == room && v.iter().all(|&x| x == 7), "{room}");
		}
	}
}
