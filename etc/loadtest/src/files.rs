//! Files and stamps for a log, and the leaves that blocks have for them: with what whoever
//! has them answers for each part, as the node's own code has it.

use crate::stage::Dice;
use std::collections::VecDeque;
use std::fs;
use tabminer::aux_file::{self, Part, Why};
use tabminer::aux_follow;
use tabminer::aux_tree::{self, ANSWER_BYTES, Answer, HASHES, LEAF_BYTES, Leaf, Position};
use tabminer::domain::Hash;
use tabminer::stamp::BRANCH;
use tabminer::state_unit;

use crate::chain::{TempDir, said};

/// The most files a block has: one at each place where nodes fetch them by default.
pub const MOST: usize = 15;
/// How long each is: as long as nodes take there, as its leaf counts too.
pub const BYTES: usize = aux_follow::MAX as usize - LEAF_BYTES;
/// The most stamps a block has: as many as nodes take, of whose bytes the hashes above
/// them at (4, 15) are some.
pub const STAMPS: usize = (aux_follow::MAX as usize - HASHES * 32) / LEAF_BYTES;

/// A file, as whoever has it gives it.
pub struct Shared {
	pub hash: Hash,
	/// What there is to ask for, in the order a node does, and the answers.
	pub parts: Vec<(Part, Vec<u8>)>,
}

/// Makes files, in a directory of its own.
pub struct Files {
	dir: TempDir,
}

impl Files {
	pub fn new() -> Result<Self, String> {
		let dir = TempDir::new()?;
		Ok(Self { dir })
	}

	/// A file of `len` bytes, all of them by `dice`.
	pub fn make(&self, dice: &mut Dice, len: usize) -> Result<Shared, String> {
		let bytes: Vec<u8> = (0..len.div_ceil(8))
			.flat_map(|_| dice.roll().to_le_bytes())
			.take(len)
			.collect();
		let source = self.dir.0.join("source");
		fs::write(&source, bytes).map_err(said)?;
		let mut files = aux_file::Files::open(&self.dir.0).map_err(said)?;
		let (hash, _) = aux_file::import(files.dir(), &source).map_err(said)?;
		files.adopt(&hash, Why::Added, 0).map_err(said)?;
		let mut reader = files.reader();
		let mut out = vec![0; state_unit::MOST];
		let mut parts = Vec::new();
		// (The first ask doesn't say how long it is, as who asks doesn't know.)
		let mut asked = vec![Part::ROOT];
		while let Some(part) = (!asked.is_empty()).then(|| asked.remove(0)) {
			let answer = reader.answer(&hash, part, &mut out).map_err(said)?;
			let answer = answer.ok_or("a part that the file hasn't")?;
			parts.push((part, out[..answer].to_vec()));
			let whole = if part == Part::ROOT {
				Part::root(len as u64)
			} else {
				part
			};
			if !whole.is_section() {
				asked.extend(whole.below());
			}
		}
		files.release(&hash, Why::Added);
		Ok(Shared { hash, parts })
	}
}

/// What a block commits to: its leaves, and the files that some of them name.
pub struct Named {
	pub leaves: Vec<Leaf>,
	pub files: Vec<Shared>,
}

impl Named {
	/// `files`, each named at a place of its own from (4, 0) on, and `stamps`, under
	/// (4, 15): as the node's miner has them, all as deep as it takes, one beside the other.
	pub fn new(files: Vec<Shared>, stamps: &[Hash]) -> Self {
		let levels = stamps.len().next_power_of_two().ilog2() as u8;
		let file = |(index, file): (u32, &Shared)| (BRANCH.depth, index, file.hash);
		let stamp = |(index, stamp): (u32, &Hash)| {
			let index = (BRANCH.index << levels) | index;
			(BRANCH.depth + levels, index, *stamp)
		};
		let leaf = |(depth, index, value)| Leaf {
			at: Position::new(depth, index).expect("one of 15, or under the last"),
			value,
		};
		let all = (0..).zip(&files).map(file);
		let all = all.chain((0..).zip(stamps).map(stamp));
		let mut leaves: Vec<Leaf> = all.map(leaf).collect();
		aux_tree::sort(&mut leaves);
		Self { leaves, files }
	}

	/// What the block's header has of them.
	pub fn root(&self) -> Hash {
		aux_tree::root(&self.leaves)
	}

	/// What there is to ask for of the leaves, in the order a node does, and the answers.
	pub fn parts(&self) -> Vec<(Position, Vec<u8>)> {
		let (mut parts, mut asked) = (Vec::new(), VecDeque::from([Position::ROOT]));
		while let Some(at) = asked.pop_front() {
			let answer = Answer::of(&self.leaves, at);
			asked.extend(answer.below(at).map(|(below, _)| below));
			let mut bytes = vec![0; ANSWER_BYTES];
			let len = answer.write(&mut bytes);
			bytes.truncate(len);
			parts.push((at, bytes));
		}
		parts
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use std::collections::HashMap;

	#[test]
	fn a_file_has_all_its_parts() {
		let files = Files::new().unwrap();
		let mut dice = Dice::new(1);
		let long = files.make(&mut dice, BYTES).unwrap();
		// (The first is what the others are checked by.)
		assert_eq!(long.parts[0].0, Part::ROOT);
		let sections = || long.parts.iter().skip(1);
		assert!(sections().all(|(part, _)| part.is_section()));
		assert_eq!(sections().count(), BYTES.div_ceil(aux_file::SECTION_BYTES));
		let bytes: usize = sections().map(|(_, answer)| answer.len()).sum();
		assert_eq!(bytes, BYTES);
		let whole: Vec<u8> = sections()
			.flat_map(|(_, answer)| answer.iter().copied())
			.collect();
		assert_eq!(tabminer::blake3::hash(&whole), long.hash);
		let short = files.make(&mut dice, 10).unwrap();
		assert_eq!(short.parts.len(), 1);
		let named = Named::new(vec![long, short], &[]);
		assert_eq!(named.leaves[1].at, Position::new(4, 1).unwrap());
		assert_eq!(named.parts().len(), 1);
		assert_eq!(Named::new(Vec::new(), &[]).root(), [0; 32]);
	}

	#[test]
	fn the_most_stamps_are_as_many_bytes_as_nodes_take() {
		let mut dice = Dice::new(1);
		let stamps: Vec<Hash> = (0..STAMPS).map(|_| dice.bytes()).collect();
		let named = Named::new(Vec::new(), &stamps);
		assert!(aux_tree::is_tree(&named.leaves));
		assert!(named.leaves.iter().all(|leaf| BRANCH.contains(leaf.at)));
		// Two of hashes, and the lists.
		let parts = named.parts();
		let lists = STAMPS.div_ceil(aux_tree::LIST);
		assert_eq!(parts.len(), 2 + lists);
		let of_leaves = STAMPS * LEAF_BYTES;
		let bytes = of_leaves + HASHES * 32;
		let most = aux_follow::MAX as usize;
		assert!(bytes <= most && bytes + LEAF_BYTES > most);
		// Each is what whoever asks can check.
		let mut expected = HashMap::from([(Position::ROOT, named.root())]);
		for (at, bytes) in &parts {
			let answer = Answer::read(bytes).unwrap();
			assert!(answer.check(*at, &expected[at]));
			expected.extend(answer.below(*at));
		}
	}
}
