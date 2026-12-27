//! The state as it was at a sync point, for serving it to a node that syncs
//! (see "State download" in `docs/protocol.md`).
//!
//! `state.dat` has only the state now, so for each sync point it serves, a
//! node keeps a past: what's changed since. With it, the state at the point
//! is known, and so are the hashes of its parts.
//!
//! - **Spent:** the outputs that were there at the point and are spent
//!   since, on the chain we're on, until the next past's point, by
//!   position. So a spend is kept once, by the latest past before its block.
//!   The outputs at the point are those there now below its next position,
//!   and those spent in this past and the later ones: a position is never
//!   used twice. Undoing a block takes what it spent out again.
//! - **Hashes:** the hash at the point of each part of the heights in
//!   `LEVELS` that a block after it changed, from the hash before the first
//!   that did. Any other part's hash is what it is now. These are of the
//!   point, so undoing a block leaves them.
//!
//! Both are trees as the state is (see `state_tree`), the hashes as if they
//! were outputs (`hash_output`), at places of their own (`key`). Undoing the
//! block at the point drops its past.
//!
//! ```text
//! a past in the root record (zeros if there's none):
//!    0..8    its height: how many blocks the state had at it (never 0)
//!    8..40   its block's header's id
//!   40..48   the next position at it
//!   48..97   the root of the spent outputs
//!   97..146  the root of the hashes
//! ```

use crate::domain::Hash;
use crate::state_tree::{HEIGHT, OUTPUT, Output, Root};

/// How far apart sync points are, in blocks: a day. Part of the protocol, so
/// that every node serves the same ones.
pub const SYNC_EVERY: u64 = 144;

/// The heights of the parts of the tree that are sent (see `state_unit`),
/// below the whole tree, six apart: a part of any of them, or the whole
/// tree, is a piece of the state if it has few enough outputs, and if not, a
/// list of the hashes of its parts of the next height down. So these are the
/// hashes a past keeps.
pub const LEVELS: [u32; 5] = [11, 17, 23, 29, 35];

/// How many pasts are kept: the one served and the next.
pub const PASTS: usize = 2;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Past {
	pub height: u64,
	pub tip: Hash,
	pub next: u64,
	pub spent: Root,
	pub hashes: Root,
}

impl Past {
	pub const SIZE: usize = 8 + 32 + 8 + 2 * Root::SIZE;

	/// A past at a point the state is at: nothing's changed since.
	pub fn at(height: u64, tip: Hash, next: u64) -> Self {
		assert!(height > 0);
		Self {
			height,
			tip,
			next,
			spent: Root::default(),
			hashes: Root::default(),
		}
	}

	pub fn to_bytes(past: Option<&Self>) -> [u8; Self::SIZE] {
		let mut bytes = [0; Self::SIZE];
		if let Some(past) = past {
			bytes[..8].copy_from_slice(&past.height.to_le_bytes());
			bytes[8..40].copy_from_slice(&past.tip);
			bytes[40..48].copy_from_slice(&past.next.to_le_bytes());
			bytes[48..97].copy_from_slice(&past.spent.to_bytes());
			bytes[97..].copy_from_slice(&past.hashes.to_bytes());
		}
		bytes
	}

	pub fn from_bytes(bytes: &[u8; Self::SIZE]) -> Option<Self> {
		let height = u64::from_le_bytes(bytes[..8].try_into().unwrap());
		(height > 0).then(|| Self {
			height,
			tip: bytes[8..40].try_into().unwrap(),
			next: u64::from_le_bytes(bytes[40..48].try_into().unwrap()),
			spent: Root::from_bytes(bytes[48..97].try_into().unwrap()),
			hashes: Root::from_bytes(bytes[97..].try_into().unwrap()),
		})
	}
}

/// Where the hash of the `index`th part of `level` (one of `LEVELS`) is in a
/// past's tree of hashes: those of each level after those of the one below.
pub fn key(level: usize, index: u64) -> u64 {
	let below: u64 = LEVELS[..level]
		.iter()
		.map(|height| 1 << (HEIGHT - height))
		.sum();
	assert!(index < 1 << (HEIGHT - LEVELS[level]));
	below + index
}

/// A hash, kept as if it were an output.
pub fn hash_output(hash: &Hash) -> Output {
	let mut output = [0; OUTPUT];
	output[..32].copy_from_slice(hash);
	output
}

/// The hash kept as `output` (by `hash_output`).
pub fn kept_hash(output: &Output) -> Hash {
	output[..32].try_into().unwrap()
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn a_past_is_kept_as_it_is() {
		assert_eq!(Past::from_bytes(&Past::to_bytes(None)), None);
		let first = Past::at(1, [1; 32], 0);
		assert_eq!(Past::from_bytes(&Past::to_bytes(Some(&first))), Some(first));
		let mut past = Past::at(288, [7; 32], 1 << 40);
		assert_eq!(Past::from_bytes(&Past::to_bytes(Some(&past))), Some(past));
		past.spent = Root::from_bytes(&[3; Root::SIZE]);
		past.hashes = Root::from_bytes(&[4; Root::SIZE]);
		assert_eq!(Past::from_bytes(&Past::to_bytes(Some(&past))), Some(past));
	}

	#[test]
	fn a_hash_is_kept_as_an_output() {
		let hash = core::array::from_fn(|i| i as u8 + 1);
		let output = hash_output(&hash);
		assert_eq!(kept_hash(&output), hash);
		assert_eq!(output[32..], [0; OUTPUT - 32]);
	}

	#[test]
	#[should_panic]
	fn there_is_no_past_at_the_start() {
		Past::at(0, [0; 32], 0);
	}

	#[test]
	fn each_hash_has_a_place_of_its_own() {
		let lowest = 1 << 30;
		assert_eq!(key(0, 0), 0);
		assert_eq!(key(0, lowest - 1), lowest - 1);
		assert_eq!(key(1, 0), lowest);
		assert_eq!(key(1, (1 << 24) - 1), lowest + (1 << 24) - 1);
		assert_eq!(key(2, 0), lowest + (1 << 24));
		let below_top = lowest + (1 << 24) + (1 << 18) + (1 << 12);
		assert_eq!(key(4, 0), below_top);
		assert_eq!(key(4, 63), below_top + 63);
		assert!(key(4, 63) < 1 << HEIGHT);
	}

	#[test]
	#[should_panic]
	fn a_part_past_the_tree_has_no_place() {
		key(0, 1 << 30);
	}

	#[test]
	fn sync_points_are_a_day_apart() {
		let spacing = crate::genesis::genesis().schedule.spacing;
		assert_eq!(SYNC_EVERY * spacing, 24 * 3600);
	}
}
