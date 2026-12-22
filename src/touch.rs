//! Using memory at startup, so it's not first used later.
//!
//! Allocating memory only reserves it: the OS finds real memory for each page
//! when it's first written. Everything we need is allocated at startup, but
//! without this, the memory the node really uses would grow as, say, the
//! address book fills, and a machine without enough of it would show that
//! days later. So the big allocations are written once, all over, when made.
//! (Asking for zeroed memory isn't enough: the OS knows new pages are zero,
//! so nobody writes them.)

use std::collections::HashMap;
use std::hash::Hash;
use std::hint::black_box;

/// Writes `value` to all of `vec`'s room; leaves it empty.
pub fn vec<T: Clone>(vec: &mut Vec<T>, value: T) {
	vec.clear();
	vec.resize(vec.capacity(), value);
	// So the compiler can't leave out writes nothing reads.
	black_box(vec.as_mut_slice());
	vec.clear();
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
}
