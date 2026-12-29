//! How far a chain has come: what a block's proof states of it, before the
//! block and after (the reference's, but for names).
//!
//! Four things: the height of the last block; the position the next output
//! takes; the state's root after it; and the id of the header before the
//! last block's own, which is the last header whose work the proof shows.
//! A header's statement is the hash of how far the chain has come with its
//! block in ([`crate::header`]). A block's proof begins from the hash its
//! header before states, and opens that header, so what each block's proof
//! begins from is what the block before ended with.
//!
//! # Part way through a block
//!
//! A block more than one proof holds is proven in parts, each of a run of
//! its items in their order. What one part ends with and the next begins
//! from is how far the block has come ([`Within`]): what it has spent and
//! made, the roots of the state's trees, and the id of the header before the
//! block's. Its hash is in a domain of its own, so no proof takes one for the
//! hash of a reach: a chain's proof that ends part way through a block states
//! what no header does.
//!
//! The first part's transactions are whole, and what comes after is done from
//! lists ([`crate::part`]). So there's nothing of the logic's to go on with,
//! but where a list has ended part way through a transaction that the block
//! has: then how far that list's run had come, which the next part has to go
//! on from.

use crate::domain::{self, Domain, Hash};

/// How far a chain has come.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Reach {
	pub height: u32,
	/// The position the next output takes.
	pub next: u64,
	/// The state's root.
	pub state: Hash,
	/// The id of the header before the last block's.
	pub tip: Hash,
}

/// How many words a reach is.
pub const WORDS: usize = 19;

impl Reach {
	/// Its hash: what a header states.
	pub fn hash(&self) -> Hash {
		let (height, next) = (self.height.to_le_bytes(), self.next.to_le_bytes());
		domain::hash(Domain::Reach, &[&height, &next, &self.state, &self.tip])
	}

	/// Its words, as hashed: the height, the next position (two words, the
	/// lower first), the state's root and the tip.
	pub fn words(&self) -> [u32; WORDS] {
		let mut words = [0; WORDS];
		words[0] = self.height;
		words[1..3].copy_from_slice(&[self.next as u32, (self.next >> 32) as u32]);
		for (at, hash) in [(3, &self.state), (11, &self.tip)] {
			let (fours, _) = hash.as_chunks::<4>();
			for (word, four) in words[at..at + 8].iter_mut().zip(fours) {
				*word = u32::from_le_bytes(*four);
			}
		}
		words
	}
}

/// The state a header names: of the root of the tree of outputs, and the
/// names' part, of the roots of the names and of the blocks' slots
/// ([`crate::names::digest`]).
pub fn state_of(outputs: &Hash, names: &Hash, slots: &Hash) -> Hash {
	let named = crate::names::digest(names, slots);
	domain::hash(Domain::State, &[outputs, &named])
}

/// The roots of the state's trees, as a block has changed them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Trees {
	pub outputs: Hash,
	pub names: Hash,
	pub slots: Hash,
}

impl Trees {
	/// Of the roots `outputs`, `names` and `slots`.
	pub fn of(outputs: &Hash, names: &Hash, slots: &Hash) -> Self {
		Self {
			outputs: *outputs,
			names: *names,
			slots: *slots,
		}
	}

	/// The state they're of.
	pub fn state(&self) -> Hash {
		state_of(&self.outputs, &self.names, &self.slots)
	}
}

/// How far a block has come, part way through it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Within {
	/// The first position of the block's outputs, its height, and how many
	/// reveals it has had.
	pub first: u64,
	pub height: u32,
	pub reveals: u32,
	/// The position the next output takes.
	pub next: u64,
	/// What has been spent, with the new coins; and what made.
	pub spent: u128,
	pub made: u128,
	/// The state's trees after the changes so far.
	pub trees: Trees,
	/// The id of the header before the block's.
	pub tip: Hash,
	/// Where the last list ended part way through a transaction that the block
	/// has, how far that list's run had come ([`crate::ahead::Ahead::hash`]).
	/// Otherwise nothing.
	pub open: Hash,
}

/// How many words that is, as hashed.
pub const WITHIN: usize = 56;

/// Where each thing is among those words: four of them to a part, so that
/// each part is words a row has side by side.
pub mod within {
	/// The first position (two words, the lower first), the height, and how
	/// many reveals.
	pub const FIRST: usize = 0;
	pub const HEIGHT: usize = 2;
	pub const REVEALS: usize = 3;
	/// The next position, two words, and two of nothing.
	pub const NEXT: usize = 4;
	pub const SPENT: usize = 8;
	pub const MADE: usize = 12;
	pub const OUTPUTS: usize = 16;
	pub const TIP: usize = 24;
	pub const NAMES: usize = 32;
	pub const SLOTS: usize = 40;
	pub const OPEN: usize = 48;
}

impl Within {
	/// Its words, as hashed.
	pub fn words(&self) -> [u32; WITHIN] {
		let mut words = [0; WITHIN];
		let two = |of: u64| [of as u32, (of >> 32) as u32];
		let four = |of: u128| -> [u32; 4] { std::array::from_fn(|at| (of >> (32 * at)) as u32) };
		words[within::FIRST..][..2].copy_from_slice(&two(self.first));
		words[within::HEIGHT] = self.height;
		words[within::REVEALS] = self.reveals;
		words[within::NEXT..][..2].copy_from_slice(&two(self.next));
		words[within::SPENT..][..4].copy_from_slice(&four(self.spent));
		words[within::MADE..][..4].copy_from_slice(&four(self.made));
		for (at, hash) in [
			(within::OUTPUTS, &self.trees.outputs),
			(within::TIP, &self.tip),
			(within::NAMES, &self.trees.names),
			(within::SLOTS, &self.trees.slots),
			(within::OPEN, &self.open),
		] {
			let (fours, _) = hash.as_chunks::<4>();
			for (word, four) in words[at..at + 8].iter_mut().zip(fours) {
				*word = u32::from_le_bytes(*four);
			}
		}
		words
	}

	/// Its hash: what a proof of some of a block ends with, and the proof of
	/// the next of it begins from.
	pub fn hash(&self) -> Hash {
		let mut bytes = [0u8; 4 * WITHIN];
		for (four, word) in bytes.as_chunks_mut::<4>().0.iter_mut().zip(self.words()) {
			*four = word.to_le_bytes();
		}
		domain::hash(Domain::Within, &[&bytes])
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn its_hash_is_of_its_words() {
		let reach = Reach {
			height: 0x0102_0304,
			next: 0x0506_0708_090a_0b0c,
			state: [3; 32],
			tip: std::array::from_fn(|at| at as u8),
		};
		let words = reach.words();
		let bytes: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
		assert_eq!(bytes.len(), 76);
		assert_eq!(reach.hash(), domain::hash(Domain::Reach, &[&bytes]));
		assert_eq!(&words[..3], &[0x0102_0304, 0x090a_0b0c, 0x0506_0708]);
		// Each part is in it.
		let others = [
			Reach { height: 9, ..reach },
			Reach { next: 9, ..reach },
			Reach {
				state: [9; 32],
				..reach
			},
			Reach {
				tip: [9; 32],
				..reach
			},
		];
		for other in others {
			assert_ne!(other.hash(), reach.hash());
		}
	}

	#[test]
	fn how_far_a_block_has_come() {
		// Its hash is of its words, in a domain of its own: each thing is in
		// it, and none of it is a reach's.
		let within = Within {
			first: (1 << 33) + 5,
			height: 3,
			reveals: 2,
			next: (3 << 32) + 7,
			spent: 11 | 12 << 96,
			made: 13 | 14 << 64,
			trees: Trees::of(&[4; 32], &[6; 32], &[7; 32]),
			tip: std::array::from_fn(|at| at as u8),
			open: [8; 32],
		};
		let words = within.words();
		assert_eq!(&words[..8], &[5, 2, 3, 2, 7, 3, 0, 0]);
		assert_eq!(&words[within::SPENT..][..4], &[11, 0, 0, 12]);
		assert_eq!(&words[within::MADE..][..4], &[13, 0, 14, 0]);
		assert_eq!(words[within::OUTPUTS..][..8], [0x0404_0404; 8]);
		assert_eq!(words[within::TIP..][..2], [0x0302_0100, 0x0706_0504]);
		assert_eq!(words[within::NAMES..][..8], [0x0606_0606; 8]);
		assert_eq!(words[within::SLOTS..][..8], [0x0707_0707; 8]);
		assert_eq!(words[within::OPEN..], [0x0808_0808; 8]);
		let bytes: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
		assert_eq!(within.hash(), domain::hash(Domain::Within, &[&bytes]));
		assert_ne!(within.hash(), domain::hash(Domain::Reach, &[&bytes]));
		let edits: [fn(&mut Within); 11] = [
			|of| of.first += 1,
			|of| of.height += 1,
			|of| of.reveals += 1,
			|of| of.next += 1,
			|of| of.spent += 1,
			|of| of.made += 1,
			|of| of.trees.outputs[9] ^= 1,
			|of| of.trees.names[9] ^= 1,
			|of| of.trees.slots[9] ^= 1,
			|of| of.tip[9] ^= 1,
			|of| of.open[9] ^= 1,
		];
		for edit in edits {
			let mut other = within;
			edit(&mut other);
			assert_ne!(other.hash(), within.hash());
		}
	}

	/// The state a header names is of all three roots.
	#[test]
	fn the_state_is_of_the_three_trees() {
		let (a, b, c) = ([1; 32], [2; 32], [3; 32]);
		let state = state_of(&a, &b, &c);
		let named = crate::names::digest(&b, &c);
		assert_eq!(state, domain::hash(Domain::State, &[&a, &named]));
		assert_eq!(Trees::of(&a, &b, &c).state(), state);
		for other in [
			state_of(&b, &b, &c),
			state_of(&a, &a, &c),
			state_of(&a, &b, &b),
		] {
			assert_ne!(other, state);
		}
	}
}
