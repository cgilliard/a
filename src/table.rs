//! A map of a fixed size, made once and never grown: open addressing, the
//! next slot tried after a taken one, and a removal moving back what comes
//! after it, so nothing is left behind to search past. At most half its
//! slots are ever used, so a search ends soon.
//!
//! Keys are hashed with a key of the process's own (std's SipHash, keyed
//! at random when the table is made), so whoever picks the keys, as a peer
//! picks transactions and the outputs they spend, can't make them crowd
//! together.

use crate::touch;
use std::hash::{BuildHasher, Hash, RandomState};

pub struct Table<K, V> {
	/// Which slots are used, a bit each, and what's in them. (A list each: as one of
	/// `Option<(K, V)>`, a number of 8 bytes and one of 4 would take 24.)
	used: Vec<u64>,
	keys: Vec<K>,
	values: Vec<V>,
	mask: usize,
	len: usize,
	most: usize,
	hasher: RandomState,
}

impl<K: Copy + Eq + Hash, V: Copy> Table<K, V> {
	/// Room for `most` keys, written once with `filler`, which could be any.
	pub fn new(most: usize, filler: (K, V)) -> Self {
		let size = (most.max(1) * 2).next_power_of_two();
		Self {
			used: touch::full(size.div_ceil(64), 0),
			keys: touch::full(size, filler.0),
			values: touch::full(size, filler.1),
			mask: size - 1,
			len: 0,
			most,
			hasher: RandomState::new(),
		}
	}

	fn home(&self, key: &K) -> usize {
		self.hasher.hash_one(key) as usize & self.mask
	}

	fn is_used(&self, at: usize) -> bool {
		self.used[at / 64] >> (at % 64) & 1 == 1
	}

	/// Where `key` is, or else the empty slot where it would go.
	fn find(&self, key: &K) -> Result<usize, usize> {
		let mut at = self.home(key);
		while self.is_used(at) {
			if self.keys[at] == *key {
				return Ok(at);
			}
			at = (at + 1) & self.mask;
		}
		Err(at)
	}

	pub fn get(&self, key: &K) -> Option<V> {
		self.find(key).ok().map(|at| self.values[at])
	}

	pub fn contains(&self, key: &K) -> bool {
		self.find(key).is_ok()
	}

	/// Puts `value` at `key`, in place of what was there. False, and nothing
	/// done, if `key` is new and there's no room for it.
	pub fn insert(&mut self, key: K, value: V) -> bool {
		let at = match self.find(&key) {
			Ok(at) => at,
			Err(_) if self.len == self.most => return false,
			Err(at) => {
				self.used[at / 64] |= 1 << (at % 64);
				self.keys[at] = key;
				self.len += 1;
				at
			}
		};
		self.values[at] = value;
		true
	}

	pub fn remove(&mut self, key: &K) -> Option<V> {
		let mut hole = self.find(key).ok()?;
		let value = self.values[hole];
		self.len -= 1;
		// What follows moves back into the hole if the hole is between
		// where it belongs and where it is: then it's still found.
		let mut at = hole;
		loop {
			at = (at + 1) & self.mask;
			if !self.is_used(at) {
				self.used[hole / 64] &= !(1 << (hole % 64));
				return Some(value);
			}
			let home = self.home(&self.keys[at]);
			if at.wrapping_sub(home) & self.mask >= at.wrapping_sub(hole) & self.mask {
				self.keys[hole] = self.keys[at];
				self.values[hole] = self.values[at];
				hole = at;
			}
		}
	}

	pub fn len(&self) -> usize {
		self.len
	}

	pub fn is_empty(&self) -> bool {
		self.len == 0
	}

	/// Room for twice as many keys. Allocates.
	pub fn grow(&mut self) {
		let mut larger = Self::new(2 * self.most, (self.keys[0], self.values[0]));
		for (key, value) in self.iter() {
			larger.insert(*key, *value);
		}
		*self = larger;
	}

	/// Each key there is, with what's there, in no order.
	pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
		let all = self.keys.iter().zip(&self.values).enumerate();
		all.filter(|(at, _)| self.is_used(*at))
			.map(|(_, there)| there)
	}

	pub fn is_full(&self) -> bool {
		self.len == self.most
	}

	pub fn clear(&mut self) {
		self.used.fill(0);
		self.len = 0;
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::{FuzzRng, allocations_during, fuzz};
	use std::collections::HashMap;

	#[test]
	fn what_is_put_is_found() {
		let mut table = Table::new(3, (0, ' '));
		assert!(table.is_empty() && table.get(&5).is_none());
		assert!(table.insert(5, 'a') && table.insert(9, 'b') && table.insert(5, 'c'));
		assert_eq!(
			(table.get(&5), table.get(&9), table.len()),
			(Some('c'), Some('b'), 2)
		);
		assert!(table.insert(1, 'd') && table.is_full());
		assert!(!table.insert(2, 'e') && !table.contains(&2));
		assert!(table.insert(1, 'f'), "a key there is changed when full");
		let mut there: Vec<_> = table.iter().map(|(key, value)| (*key, *value)).collect();
		there.sort_unstable();
		assert_eq!(there, [(1, 'f'), (5, 'c'), (9, 'b')]);
		assert_eq!(table.remove(&9), Some('b'));
		assert_eq!(
			(table.remove(&9), table.get(&9), table.len()),
			(None, None, 2)
		);
		assert!(table.insert(2, 'e'));
		table.clear();
		assert!(table.is_empty() && table.get(&5).is_none());
	}

	#[test]
	fn a_full_one_may_be_made_larger() {
		let mut table = Table::new(3, (0, 0));
		assert!((0..3).all(|key| table.insert(key, 10 * key)) && !table.insert(3, 30));
		table.grow();
		assert!((3..6).all(|key| table.insert(key, 10 * key)) && table.is_full());
		assert!((0..6).all(|key| table.get(&key) == Some(10 * key)) && table.len() == 6);
	}

	#[test]
	fn nothing_allocates() {
		let mut table = Table::new(1000, (0, 0));
		let allocated = allocations_during(|| {
			for key in 0..1000u64 {
				assert!(table.insert(key * 7919, key));
			}
			for key in 0..500 {
				assert_eq!(table.remove(&(key * 7919)), Some(key));
			}
		});
		assert_eq!(allocated, 0);
	}

	/// Against a `HashMap`, with keys from a few, so that they crowd and
	/// removals move many back.
	#[test]
	#[ignore = "fuzz: slow, has its own CI job"]
	#[cfg(not(coverage))]
	fn fuzz_table() {
		fuzz("table", crowded);
	}

	#[test]
	fn crowded_keys() {
		for seed in 0..20 {
			crowded(seed);
		}
	}

	fn crowded(seed: u64) {
		{
			let mut rng = FuzzRng::new(seed);
			let most = 1 + rng.below(64);
			let keys = 1 + rng.below(4 * most) as u64;
			let mut table = Table::new(most, (0, 0));
			let mut model = HashMap::new();
			for _ in 0..2000 {
				let key = rng.below(keys as usize) as u64;
				if rng.below(3) == 0 {
					assert_eq!(table.remove(&key), model.remove(&key));
				} else {
					let room = model.len() < most || model.contains_key(&key);
					assert_eq!(table.insert(key, rng.next()), room);
					if room {
						model.insert(key, table.get(&key).unwrap());
					}
				}
				assert_eq!(table.len(), model.len());
			}
			for key in 0..keys {
				assert_eq!(table.get(&key), model.get(&key).copied());
			}
		}
	}
}
