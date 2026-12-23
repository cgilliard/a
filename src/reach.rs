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
//! from is how far the block has come ([`Within`]): the logic's registers
//! as the last item left them, the height, how many changes the state has
//! had and its root, and the id of the header before the block's. Its hash
//! is in a domain of its own, so no proof takes one for the hash of a
//! reach: a chain's proof that ends part way through a block states what no
//! header does. The reference's, but for names and the set of what's
//! signed: a signer's signature is asked for where the signer is, and what
//! comes after of theirs needs only their key, which the registers have.

use crate::domain::{self, Domain, Hash};
use crate::items::register_words;
use crate::logic::Registers;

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

/// How far a block has come, part way through it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Within {
	pub height: u32,
	/// The logic's registers, as the last item left them, and the number of
	/// the item after it.
	pub number: u32,
	pub registers: Registers,
	/// How many changes the state has had in the block, and its root after
	/// them.
	pub changes: u32,
	pub state: Hash,
	/// The id of the header before the block's.
	pub tip: Hash,
}

/// How many words that is, as hashed.
pub const WITHIN: usize = 64;

/// Where each thing is among those words: four of them to a part, so that
/// each part is words a row has side by side.
pub mod within {
	pub const REGISTERS: usize = 0;
	pub const HEIGHT: usize = 40;
	pub const CHANGES: usize = 44;
	pub const STATE: usize = 48;
	pub const TIP: usize = 56;
}

impl Within {
	/// Its words, as hashed: the registers as the logic's lists have them
	/// ([`crate::items`]); the height; how many changes; the state's root;
	/// the tip. Each of the second and the third alone in its four words.
	pub fn words(&self) -> [u32; WITHIN] {
		let mut words = [0; WITHIN];
		let registers = register_words(self.number, &self.registers);
		words[within::REGISTERS..][..registers.len()].copy_from_slice(&registers);
		words[within::HEIGHT] = self.height;
		words[within::CHANGES] = self.changes;
		for (at, hash) in [(within::STATE, &self.state), (within::TIP, &self.tip)] {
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
		let registers = Registers::begin(3, 1 << 33).unwrap();
		let within = Within {
			height: 3,
			number: 7,
			registers,
			changes: 9,
			state: [4; 32],
			tip: std::array::from_fn(|at| at as u8),
		};
		let words = within.words();
		assert_eq!(&words[..38], &register_words(7, &registers));
		assert_eq!(
			words[38..].iter().filter(|word| **word != 0).count(),
			2 + 8 + 8
		);
		assert_eq!((words[within::HEIGHT], words[within::CHANGES]), (3, 9));
		assert_eq!(
			&words[within::TIP..within::TIP + 2],
			&[0x0302_0100, 0x0706_0504]
		);
		let bytes: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
		assert_eq!(within.hash(), domain::hash(Domain::Within, &[&bytes]));
		assert_ne!(within.hash(), domain::hash(Domain::Reach, &[&bytes]));
		let mut spent = registers;
		spent.spent += 1;
		let others = [
			Within {
				height: 4,
				..within
			},
			Within {
				number: 8,
				..within
			},
			Within {
				registers: spent,
				..within
			},
			Within {
				changes: 8,
				..within
			},
			Within {
				state: [5; 32],
				..within
			},
			Within {
				tip: [5; 32],
				..within
			},
		];
		for other in others {
			assert_ne!(other.hash(), within.hash());
		}
	}
}
