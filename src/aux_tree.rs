//! The tree a header's `aux` is the root of: by a convention of the nodes,
//! and no rule of the chain (see `docs/aux-leaves.md`).
//!
//! # The tree
//!
//! A leaf is a position and a 32-byte value. A position is a depth, at most
//! [`MAX_DEPTH`], and an index below `2^depth`: the path from the root, one
//! bit a level, the first the highest of the index. A tree's positions are
//! prefix-free: no leaf lies on another's path, so leaves sit at any depths.
//! A branch with no leaf is worth zero at every level: a node whose two
//! children are zero is zero, not their hash. So `aux` is zero for no
//! leaves, as every header before this had it.
//!
//! A leaf is hashed under [`Domain::AuxLeaf`], a node under
//! [`Domain::AuxNode`]: leaves sit at mixed depths, and an inner node's hash
//! must never pass for a leaf's.
//!
//! # Answers
//!
//! A subtree is fetched from the top down, each answer checked against the
//! hash its asker already holds ([`Answer::check`]): the header's `aux` at
//! the root. An answer for a position is its leaves, if it has at most
//! [`LIST`]; else the hashes of the [`HASHES`] subtrees [`STEP`] levels down,
//! and the leaves above them, at most 8 ([`SHORT`]). So the positions asked
//! for are those of depths a multiple of [`STEP`]; an answer is a piece the
//! block downloader takes whole ([`crate::fetch`]); and the fullest block's
//! stamps are some 18 of them, three round trips deep.
//!
//! # Proofs
//!
//! That a value is a block's is shown by its position and the hashes beside
//! its path, from the leaf up ([`verify`]): checked against the header's
//! `aux`, with nothing fetched.

use crate::domain::{Domain, Hash, hash};
use crate::touch;

/// How deep a leaf can be: an index is 4 bytes.
pub const MAX_DEPTH: u8 = 32;
/// How many levels an answer of hashes goes down.
pub const STEP: u8 = 4;
/// How many hashes that is.
pub const HASHES: usize = 1 << STEP;
/// The most leaves an answer lists.
pub const LIST: usize = 2048;
/// The most leaves above an answer's hashes: all at the level above them.
pub const SHORT: usize = HASHES / 2;
/// A leaf's bytes: its depth, its index (little-endian) and its value.
pub const LEAF_BYTES: usize = 1 + 4 + 32;
/// An answer's bytes before its hashes and leaves: its form, and its count
/// of leaves.
const ANSWER_HEAD: usize = 1 + 2;
/// The most bytes an answer is ([`Answer::write`]).
pub const ANSWER_BYTES: usize = ANSWER_HEAD + LIST * LEAF_BYTES;

const _: () = assert!(ANSWER_HEAD + HASHES * 32 + SHORT * LEAF_BYTES <= ANSWER_BYTES);
const _: () = assert!(ANSWER_BYTES <= crate::state_unit::MOST);

/// Where a leaf or a subtree is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Position {
	pub depth: u8,
	pub index: u32,
}

impl Position {
	/// The root.
	pub const ROOT: Self = Self { depth: 0, index: 0 };

	/// The position `index` at `depth`, if there is one.
	pub fn new(depth: u8, index: u32) -> Option<Self> {
		(depth <= MAX_DEPTH && u64::from(index) < 1 << depth).then_some(Self { depth, index })
	}

	/// Where its subtree begins and ends, at the deepest level.
	fn start(self) -> u64 {
		u64::from(self.index) << (MAX_DEPTH - self.depth)
	}

	fn end(self) -> u64 {
		self.start() + (1 << (MAX_DEPTH - self.depth))
	}

	/// Whether `other` is it, or under it.
	pub fn contains(self, other: Self) -> bool {
		other.depth >= self.depth && other.start() >= self.start() && other.end() <= self.end()
	}

	/// Whether one of the two is under the other.
	pub fn overlaps(self, other: Self) -> bool {
		self.contains(other) || other.contains(self)
	}

	/// The one under it on the side `right`. Not at the deepest level.
	pub fn child(self, right: bool) -> Self {
		Self {
			depth: self.depth + 1,
			index: (self.index << 1) | u32::from(right),
		}
	}

	/// The one beside it. Not of the root.
	pub fn sibling(self) -> Self {
		Self {
			depth: self.depth,
			index: self.index ^ 1,
		}
	}

	/// The one above it at `depth`, at most its own.
	pub fn above(self, depth: u8) -> Self {
		Self {
			depth,
			index: (u64::from(self.index) >> (self.depth - depth)) as u32,
		}
	}

	/// `all`, but that the one above two beside each other is in their place: the first
	/// of `all`, as many as are left. They don't overlap.
	pub fn joined(all: &mut [Self]) -> &[Self] {
		let mut len = all.len();
		loop {
			let here = &all[..len];
			let two = here.iter().enumerate().find_map(|(k, at)| {
				let beside = (at.depth > 0).then(|| at.sibling())?;
				Some((k, here.iter().position(|other| *other == beside)?))
			});
			let Some((one, other)) = two else {
				return &all[..len];
			};
			all[one] = all[one].above(all[one].depth - 1);
			len -= 1;
			all.swap(other, len);
		}
	}

	/// Whether answers are given for it: its depth is a multiple of
	/// [`STEP`].
	pub fn is_asked(self) -> bool {
		self.depth.is_multiple_of(STEP)
	}
}

/// A leaf: its position and its value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Leaf {
	pub at: Position,
	pub value: Hash,
}

impl Leaf {
	pub const NONE: Self = Self {
		at: Position::ROOT,
		value: [0; 32],
	};

	pub fn to_bytes(&self) -> [u8; LEAF_BYTES] {
		let mut bytes = [0; LEAF_BYTES];
		bytes[0] = self.at.depth;
		bytes[1..5].copy_from_slice(&self.at.index.to_le_bytes());
		bytes[5..].copy_from_slice(&self.value);
		bytes
	}

	pub fn from_bytes(bytes: &[u8; LEAF_BYTES]) -> Option<Self> {
		let index = u32::from_le_bytes(bytes[1..5].try_into().expect("4"));
		Some(Self {
			at: Position::new(bytes[0], index)?,
			value: bytes[5..].try_into().expect("32"),
		})
	}
}

/// A leaf's hash.
pub fn leaf_hash(value: &Hash) -> Hash {
	hash(Domain::AuxLeaf, &[value])
}

/// A node's hash: zero if both under it are.
pub fn node_hash(left: &Hash, right: &Hash) -> Hash {
	match *left == [0; 32] && *right == [0; 32] {
		true => [0; 32],
		false => hash(Domain::AuxNode, &[left, right]),
	}
}

/// Whether `leaves` are in order and prefix-free: each begins after the one
/// before ends.
pub fn is_tree(leaves: &[Leaf]) -> bool {
	leaves
		.windows(2)
		.all(|two| two[0].at.end() <= two[1].at.start())
}

/// Puts `leaves` in a tree's order: by where each begins. Allocates nothing.
pub fn sort(leaves: &mut [Leaf]) {
	leaves.sort_unstable_by_key(|leaf| order(leaf.at));
}

/// Where `at` comes in a tree's order.
pub fn order(at: Position) -> (u64, u8) {
	(at.start(), at.depth)
}

/// Those of `leaves` (a tree) that are under `at`.
pub fn within(leaves: &[Leaf], at: Position) -> &[Leaf] {
	let first = leaves.partition_point(|leaf| leaf.at.start() < at.start());
	let rest = &leaves[first..];
	let count = rest.partition_point(|leaf| leaf.at.end() <= at.end());
	&rest[..count]
}

/// The bytes of the answer for `at` of `list`, those of one that's leaves alone, for a
/// position above `at`: into `out`, and how many. `None` if `list` isn't one.
pub fn narrow(list: &[u8], at: Position, out: &mut [u8]) -> Option<usize> {
	let (head, leaves) = list.split_first_chunk::<ANSWER_HEAD>()?;
	let (leaves, rest) = leaves.as_chunks::<LEAF_BYTES>();
	let count = usize::from(u16::from_le_bytes([head[1], head[2]]));
	if head[0] != 0 || count != leaves.len() || count > LIST || !rest.is_empty() {
		return None;
	}
	let mut to = ANSWER_HEAD;
	for bytes in leaves {
		if at.contains(Leaf::from_bytes(bytes)?.at) {
			out[to..to + LEAF_BYTES].copy_from_slice(bytes);
			to += LEAF_BYTES;
		}
	}
	let count = (to - ANSWER_HEAD) / LEAF_BYTES;
	out[0] = 0;
	out[1..ANSWER_HEAD].copy_from_slice(&(count as u16).to_le_bytes());
	Some(to)
}

/// The leaves in the bytes of an answer that holds: each as it's laid out.
pub fn leaves_of(answer: &[u8]) -> &[[u8; LEAF_BYTES]] {
	let hashes = match answer.first() {
		Some(1) => 32 * HASHES,
		_ => 0,
	};
	let leaves = answer.get(ANSWER_HEAD + hashes..).unwrap_or(&[]);
	leaves.as_chunks().0
}

/// The hash of the subtree at `at` of `leaves` (a tree, all under `at`).
pub fn hash_under(leaves: &[Leaf], at: Position) -> Hash {
	match leaves {
		[] => [0; 32],
		[leaf] if leaf.at == at => leaf_hash(&leaf.value),
		_ => {
			let (left, right) = (at.child(false), at.child(true));
			let split = leaves.partition_point(|leaf| leaf.at.start() < right.start());
			node_hash(
				&hash_under(&leaves[..split], left),
				&hash_under(&leaves[split..], right),
			)
		}
	}
}

/// The root of `leaves` (a tree): a header's `aux`.
pub fn root(leaves: &[Leaf]) -> Hash {
	hash_under(leaves, Position::ROOT)
}

/// An answer for a position (see the module's docs): its leaves, if it has
/// at most [`LIST`]; else the hashes [`STEP`] levels down, and the leaves
/// above them. Allocates its leaves.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Answer {
	pub hashes: Option<[Hash; HASHES]>,
	leaves: Vec<Leaf>,
}

impl Answer {
	/// None yet, with room for any ([`Answer::take`]).
	pub fn with_room() -> Self {
		Self {
			hashes: None,
			leaves: touch::room(LIST, Leaf::NONE),
		}
	}

	/// The answer for `at` of `leaves`, a tree.
	pub fn of(leaves: &[Leaf], at: Position) -> Self {
		let under = within(leaves, at);
		if under.len() <= LIST {
			return Self {
				hashes: None,
				leaves: under.to_vec(),
			};
		}
		// More than LIST under it: it's at least STEP levels from the
		// deepest.
		let mut hashes = [[0; 32]; HASHES];
		for (k, hash) in hashes.iter_mut().enumerate() {
			let slot = slot(at, k);
			let leaves = within(under, slot);
			*hash = hash_under(leaves, slot);
		}
		let short = under.iter().filter(|leaf| leaf.at.depth < at.depth + STEP);
		Self {
			hashes: Some(hashes),
			leaves: short.copied().collect(),
		}
	}

	/// Its leaves: all those under it; or those above its hashes.
	pub fn leaves(&self) -> &[Leaf] {
		&self.leaves
	}

	/// Whether it's of `at`, whose hash is `expected`: it rebuilds to it.
	pub fn check(&self, at: Position, expected: &Hash) -> bool {
		let leaves = self.leaves();
		let under = |leaf: &Leaf| at.contains(leaf.at);
		if !is_tree(leaves) || !leaves.iter().all(under) {
			return false;
		}
		let Some(hashes) = &self.hashes else {
			return hash_under(leaves, at) == *expected;
		};
		if at.depth + STEP > MAX_DEPTH || *expected == [0; 32] {
			return false;
		}
		let short = |leaf: &Leaf| leaf.at.depth > at.depth && leaf.at.depth < at.depth + STEP;
		if !leaves.iter().all(short) {
			return false;
		}
		// What's under a leaf above them is nothing.
		let covered = |k: usize| leaves.iter().any(|leaf| leaf.at.contains(slot(at, k)));
		if (0..HASHES).any(|k| covered(k) && hashes[k] != [0; 32]) {
			return false;
		}
		self.hash_at(at, at) == Some(*expected)
	}

	/// The hash of `pos`, the answer's position `at` or under it, if the
	/// answer says it: of its leaves, or no deeper than its hashes.
	pub fn hash_at(&self, at: Position, pos: Position) -> Option<Hash> {
		let leaves = self.leaves();
		let Some(hashes) = &self.hashes else {
			return Some(hash_under(within(leaves, pos), pos));
		};
		if pos.depth > at.depth + STEP {
			return None;
		}
		if let Some(leaf) = leaves.iter().find(|leaf| leaf.at == pos) {
			return Some(leaf_hash(&leaf.value));
		}
		if pos.depth == at.depth + STEP {
			let k = pos.index - (at.index << STEP);
			return Some(hashes[k as usize]);
		}
		let left = self.hash_at(at, pos.child(false))?;
		let right = self.hash_at(at, pos.child(true))?;
		Some(node_hash(&left, &right))
	}

	/// The positions of its hashes that aren't zero, with the hashes: where
	/// its asker goes down to next.
	pub fn below(&self, at: Position) -> impl Iterator<Item = (Position, Hash)> + '_ {
		let hashes = self.hashes.iter().flatten().copied().enumerate();
		hashes
			.filter(|(_, hash)| *hash != [0; 32])
			.map(move |(k, hash)| (slot(at, k), hash))
	}

	/// The bytes of one that's `leaves` leaves alone.
	pub const fn list_bytes(leaves: usize) -> usize {
		ANSWER_HEAD + leaves * LEAF_BYTES
	}

	/// How many bytes it is.
	pub fn bytes(&self) -> usize {
		Self::list_bytes(self.leaves.len()) + self.hashes.map_or(0, |_| 32 * HASHES)
	}

	/// Into `out`, its bytes: how many. `out` has room for them
	/// ([`ANSWER_BYTES`] at the most).
	pub fn write(&self, out: &mut [u8]) -> usize {
		out[0] = u8::from(self.hashes.is_some());
		out[1..ANSWER_HEAD].copy_from_slice(&(self.leaves.len() as u16).to_le_bytes());
		let mut at = ANSWER_HEAD;
		if let Some(hashes) = &self.hashes {
			for hash in hashes {
				out[at..at + 32].copy_from_slice(hash);
				at += 32;
			}
		}
		for leaf in self.leaves() {
			out[at..at + LEAF_BYTES].copy_from_slice(&leaf.to_bytes());
			at += LEAF_BYTES;
		}
		at
	}

	/// The answer `bytes` are, all of them, if they're one: as they're laid
	/// out, not yet checked against anything.
	pub fn read(bytes: &[u8]) -> Option<Self> {
		let mut answer = Self::default();
		answer.take(bytes).then_some(answer)
	}

	/// It's what `bytes` are, as [`Answer::read`] would have it, in the room it has: whether
	/// they're one. If not, it's none. Allocates nothing if it was made with room.
	pub fn take(&mut self, bytes: &[u8]) -> bool {
		let took = self.take_all(bytes).is_some();
		if !took {
			self.hashes = None;
			self.leaves.clear();
		}
		took
	}

	fn take_all(&mut self, bytes: &[u8]) -> Option<()> {
		let (&form, rest) = bytes.split_first()?;
		let (count, mut rest) = rest.split_first_chunk::<2>()?;
		let count = usize::from(u16::from_le_bytes(*count));
		let mut found = None;
		match form {
			0 if count <= LIST => {}
			1 if count <= SHORT => {
				let mut hashes = [[0; 32]; HASHES];
				for hash in &mut hashes {
					let (one, after) = rest.split_first_chunk::<32>()?;
					*hash = *one;
					rest = after;
				}
				found = Some(hashes);
			}
			_ => return None,
		}
		if rest.len() != count * LEAF_BYTES {
			return None;
		}
		let (whole, _) = rest.as_chunks::<LEAF_BYTES>();
		self.hashes = found;
		self.leaves.clear();
		for leaf in whole {
			self.leaves.push(Leaf::from_bytes(leaf)?);
		}
		Some(())
	}
}

/// The `k`th position [`STEP`] levels under `at`.
fn slot(at: Position, k: usize) -> Position {
	Position {
		depth: at.depth + STEP,
		index: (at.index << STEP) | k as u32,
	}
}

/// Whether `value` is at `at` of the tree whose root is `root`, by
/// `beside`: the hashes beside its path, from the leaf's own level up.
pub fn verify(value: &Hash, at: Position, beside: &[Hash], root: &Hash) -> bool {
	root_of(value, at, beside).is_some_and(|hash| hash == *root)
}

/// The root of the tree that has `value` at `at`, by `beside` (see
/// [`verify`]), if that's as many hashes as its path has.
pub fn root_of(value: &Hash, at: Position, beside: &[Hash]) -> Option<Hash> {
	path_of(value, at, beside, |_, _| {})
}

/// [`root_of`], telling `each` the path as it's worked out: every position
/// from the leaf's up to the root's, and the hash there.
pub fn path_of(
	value: &Hash,
	at: Position,
	beside: &[Hash],
	mut each: impl FnMut(Position, &Hash),
) -> Option<Hash> {
	if beside.len() != usize::from(at.depth) {
		return None;
	}
	let mut hash = leaf_hash(value);
	let mut pos = at;
	each(pos, &hash);
	for other in beside {
		hash = match pos.index & 1 {
			0 => node_hash(&hash, other),
			_ => node_hash(other, &hash),
		};
		pos = pos.above(pos.depth - 1);
		each(pos, &hash);
	}
	Some(hash)
}

/// The hashes beside the path of `at`, from its own level up, of `leaves`
/// (a tree): its proof ([`verify`]).
pub fn proof(leaves: &[Leaf], at: Position) -> Vec<Hash> {
	(1..=at.depth)
		.rev()
		.map(|depth| {
			let beside = at.above(depth).sibling();
			hash_under(within(leaves, beside), beside)
		})
		.collect()
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::allocations_during;

	fn at(depth: u8, index: u32) -> Position {
		Position::new(depth, index).unwrap()
	}

	fn leaf(depth: u8, index: u32, value: u8) -> Leaf {
		Leaf {
			at: at(depth, index),
			value: [value; 32],
		}
	}

	#[test]
	fn a_path_has_as_many_hashes_beside_it_as_its_deep() {
		let at = Position::new(2, 1).unwrap();
		let beside = [[1; 32], [2; 32], [3; 32]];
		let root = root_of(&[9; 32], at, &beside[..2]).unwrap();
		assert!(verify(&[9; 32], at, &beside[..2], &root));
		for len in [0, 1, 3] {
			assert_eq!(root_of(&[9; 32], at, &beside[..len]), None);
		}
	}

	#[test]
	fn two_beside_each_other_are_joined_to_the_one_above() {
		let at = |depth, index| Position::new(depth, index).unwrap();
		let slots = |without: &[u32]| {
			let slots = (0..16).filter(|k| !without.contains(k));
			let mut slots: Vec<Position> = slots.map(|k| at(4, k)).collect();
			let mut joined = Position::joined(&mut slots).to_vec();
			joined.sort_by_key(|&at| order(at));
			joined
		};
		assert_eq!(slots(&[]), [Position::ROOT]);
		assert_eq!(slots(&[15]), [at(1, 0), at(2, 2), at(3, 6), at(4, 14)]);
		assert_eq!(slots(&[3, 4]).len(), 5);
		// Beside each other, but not under one: as they were.
		assert_eq!(Position::joined(&mut [at(4, 1), at(4, 2)]).len(), 2);
		assert_eq!(Position::joined(&mut [Position::ROOT]), [Position::ROOT]);
		assert!(Position::joined(&mut []).is_empty());
	}

	#[test]
	fn positions_are_paths() {
		assert_eq!(Position::new(0, 1), None);
		assert_eq!(Position::new(33, 0), None);
		assert_eq!(Position::new(4, 16), None);
		assert!(Position::new(32, u32::MAX).is_some());
		assert!(at(4, 3).contains(at(6, 13)));
		assert!(!at(4, 3).contains(at(6, 16)));
		assert!(at(4, 3).contains(at(4, 3)));
		assert!(at(6, 13).overlaps(at(4, 3)) && !at(4, 3).overlaps(at(4, 2)));
		assert_eq!(
			(at(4, 3).child(true), at(4, 3).sibling()),
			(at(5, 7), at(4, 2))
		);
		assert_eq!(at(32, u32::MAX).above(0), Position::ROOT);
		assert!(at(8, 1).is_asked() && !at(5, 1).is_asked());
	}

	#[test]
	fn a_tree_is_its_leaves_in_order_none_on_anothers_path() {
		assert!(is_tree(&[leaf(1, 0, 1), leaf(2, 2, 2), leaf(3, 7, 3)]));
		// On another's path, either way; twice; out of order.
		assert!(!is_tree(&[leaf(1, 0, 1), leaf(2, 1, 2)]));
		assert!(!is_tree(&[leaf(2, 0, 1), leaf(1, 0, 2)]));
		assert!(!is_tree(&[leaf(2, 1, 1), leaf(2, 1, 2)]));
		assert!(!is_tree(&[leaf(2, 2, 1), leaf(2, 1, 2)]));
		let leaves = [leaf(1, 0, 1), leaf(3, 4, 2), leaf(3, 6, 3)];
		assert_eq!(within(&leaves, at(1, 1)), &leaves[1..]);
		assert_eq!(within(&leaves, at(2, 3)), &leaves[2..]);
		assert!(within(&leaves, at(4, 2)).is_empty());
	}

	#[test]
	fn the_root_is_of_leaves_and_nodes_and_zero_for_none() {
		assert_eq!(root(&[]), [0; 32]);
		let one = leaf(0, 0, 7);
		assert_eq!(root(&[one]), leaf_hash(&[7; 32]));
		// A node of nothing is nothing; of something, its hash.
		assert_eq!(node_hash(&[0; 32], &[0; 32]), [0; 32]);
		let (a, b) = (leaf(1, 1, 1), leaf(3, 0, 2));
		let expected = node_hash(
			&node_hash(&node_hash(&leaf_hash(&[2; 32]), &[0; 32]), &[0; 32]),
			&leaf_hash(&[1; 32]),
		);
		assert_eq!(root(&[b, a]), expected);
		// A leaf's hash never passes for a node's.
		let left = leaf_hash(&[1; 32]);
		let inner = node_hash(&left, &[0; 32]);
		assert_ne!(
			root(&[leaf(1, 0, 1)]),
			root(&[Leaf {
				at: at(0, 0),
				value: inner
			}])
		);
	}

	#[test]
	fn a_proof_is_the_hashes_beside_the_path() {
		let leaves = [leaf(1, 0, 1), leaf(5, 17, 2), leaf(32, u32::MAX, 3)];
		let top = root(&leaves);
		for leaf in &leaves {
			let beside = proof(&leaves, leaf.at);
			assert_eq!(beside.len(), usize::from(leaf.at.depth));
			assert!(verify(&leaf.value, leaf.at, &beside, &top));
			assert!(!verify(&[9; 32], leaf.at, &beside, &top));
			assert!(!verify(&leaf.value, leaf.at.sibling(), &beside, &top));
		}
		assert!(!verify(&[1; 32], at(1, 0), &[], &top));
	}

	fn bytes_of_most() -> Vec<u8> {
		vec![0; ANSWER_BYTES]
	}

	/// `count` leaves under (4, 3), some above the next answer's hashes.
	fn many(count: u32) -> Vec<Leaf> {
		let mut leaves = vec![leaf(1, 1, 200), leaf(6, 13, 201)];
		leaves.extend((0..count).map(|k| leaf(18, (3 << 14) | k, k as u8)));
		leaves.sort_by_key(|leaf| leaf.at.start());
		leaves
	}

	/// Read in one room, one after another, they're what each is read as by itself; and what
	/// isn't one is none.
	#[test]
	fn an_answer_is_read_in_the_room_of_the_last() {
		let leaves = many(LIST as u32 + 40);
		let mut room = Answer::with_room();
		for at in [at(0, 0), at(4, 3), at(8, 48), at(1, 1), at(0, 0)] {
			let right = Answer::of(&leaves, at);
			let mut bytes = bytes_of_most();
			let len = right.write(&mut bytes);
			assert_eq!(len, right.bytes());
			let used = allocations_during(|| {
				assert!(room.take(&bytes[..len]) && room == right);
				assert!(!room.take(&bytes[..len - 1]) && room == Answer::default());
				assert!(room.take(&bytes[..len]) && room == right);
			});
			assert_eq!(used, 0);
			assert_eq!(Answer::read(&bytes[..len]), Some(right));
		}
	}

	#[test]
	fn an_answer_is_the_leaves_or_the_hashes_below_and_rebuilds() {
		let leaves = many(LIST as u32 + 40);
		assert!(is_tree(&leaves));
		let top = root(&leaves);
		// More than a list: hashes.
		let answer = Answer::of(&leaves, Position::ROOT);
		assert!(answer.hashes.is_some());
		assert!(answer.check(Position::ROOT, &top));
		let below: Vec<(Position, Hash)> = answer.below(Position::ROOT).collect();
		assert_eq!(
			below.iter().map(|(p, _)| *p).collect::<Vec<_>>(),
			[at(4, 3)]
		);
		// Leaf (1, 1) is above the root answer's hashes: the slots under it
		// are nothing.
		assert_eq!(answer.leaves(), &[leaf(1, 1, 200)]);
		let (next, hash) = below[0];
		let deeper = Answer::of(&leaves, next);
		assert!(deeper.check(next, &hash));
		assert_eq!(deeper.leaves(), &[leaf(6, 13, 201)]);
		// Those at depth 18 are under three at depth 8, 1,024 each: lists.
		let lists: Vec<(Position, Hash)> = deeper.below(next).collect();
		let places: Vec<Position> = lists.iter().map(|(p, _)| *p).collect();
		assert_eq!(places, [at(8, 48), at(8, 49), at(8, 50)]);
		for (pos, hash) in lists {
			let list = Answer::of(&leaves, pos);
			assert!(list.hashes.is_none() && list.check(pos, &hash));
		}
		// As bytes, and back.
		let mut bytes = [0; ANSWER_BYTES];
		let len = answer.write(&mut bytes);
		assert_eq!(Answer::read(&bytes[..len]).as_ref(), Some(&answer));
		assert_eq!(Answer::read(&bytes[..len - 1]), None);
		// What isn't so is caught: a hash, a leaf, an expected hash.
		let mut wrong = answer.clone();
		wrong.hashes.as_mut().unwrap()[3][0] ^= 1;
		assert!(!wrong.check(Position::ROOT, &top));
		let mut wrong = answer.clone();
		wrong.leaves[0].value[0] ^= 1;
		assert!(!wrong.check(Position::ROOT, &top));
		assert!(!answer.check(Position::ROOT, &[1; 32]));
		// Something under a leaf above them.
		let mut wrong = answer.clone();
		wrong.hashes.as_mut().unwrap()[9] = [5; 32];
		assert!(!wrong.check(Position::ROOT, &top));
		// A list not a tree, as a peer may send: the same leaf twice, or out
		// of order. Refused, never hashed.
		let one = leaf(32, 5, 1);
		let mut bytes = vec![0, 2, 0];
		bytes.extend(one.to_bytes());
		bytes.extend(one.to_bytes());
		let twice = Answer::read(&bytes).unwrap();
		assert!(!twice.check(Position::ROOT, &root(&[one])));
		let two = [leaf(2, 1, 1), leaf(2, 0, 2)];
		let mut bytes = vec![0, 2, 0];
		bytes.extend(two[0].to_bytes());
		bytes.extend(two[1].to_bytes());
		let backwards = Answer::read(&bytes).unwrap();
		let mut sorted = two;
		sort(&mut sorted);
		assert!(!backwards.check(Position::ROOT, &root(&sorted)));
		// The most a list is, and one more: hashes.
		let row = |count: u32| (0..count).map(|k| leaf(14, k, k as u8)).collect::<Vec<_>>();
		let most = Answer::of(&row(LIST as u32), Position::ROOT);
		assert_eq!(most.write(&mut bytes_of_most()), ANSWER_BYTES);
		assert!(most.hashes.is_none());
		let more = Answer::of(&row(LIST as u32 + 1), Position::ROOT);
		assert!(more.hashes.is_some() && more.leaves().is_empty());
		let mut long = vec![0; 3 + (LIST + 1) * LEAF_BYTES];
		long[1..3].copy_from_slice(&(LIST as u16 + 1).to_le_bytes());
		assert_eq!(Answer::read(&long), None);
		// A list of nothing for something.
		let none = Answer::of(&[], Position::ROOT);
		assert!(none.check(Position::ROOT, &[0; 32]) && !none.check(Position::ROOT, &top));
	}

	#[test]
	fn an_answer_is_cut_from_a_list_above_it_as_it_would_be_made() {
		let leaves: Vec<Leaf> = (0..40).map(|k| leaf(9, 3 * k, k as u8)).collect();
		let (mut list, mut out, mut made) =
			([0; ANSWER_BYTES], [7; ANSWER_BYTES], [0; ANSWER_BYTES]);
		let len = Answer::of(&leaves, Position::ROOT).write(&mut list);
		for depth in 0..=10 {
			for index in 0..1 << depth {
				let at = at(depth, index);
				let cut = narrow(&list[..len], at, &mut out).unwrap();
				let whole = Answer::of(&leaves, at).write(&mut made);
				assert!(out[..cut] == made[..whole], "{at:?}");
			}
		}
		// What isn't a list, whole, isn't taken for one.
		let of = |bytes: &[u8]| narrow(bytes, Position::ROOT, &mut [0; ANSWER_BYTES]);
		assert!(of(&list[..len - 1]).is_none() && of(&list[..len + LEAF_BYTES]).is_none());
		assert!(of(&list[..2]).is_none());
		list[0] = 1;
		assert!(of(&list[..len]).is_none());
		(list[0], list[ANSWER_HEAD]) = (0, 255);
		assert!(of(&list[..len]).is_none());
	}

	#[test]
	fn the_hash_of_a_position_comes_from_the_answer_that_has_it() {
		let leaves = many(LIST as u32 + 40);
		let answer = Answer::of(&leaves, Position::ROOT);
		for pos in [at(1, 0), at(2, 0), at(3, 1), at(4, 3), at(4, 9)] {
			let expected = hash_under(within(&leaves, pos), pos);
			assert_eq!(answer.hash_at(Position::ROOT, pos), Some(expected));
		}
		assert_eq!(answer.hash_at(Position::ROOT, at(5, 6)), None);
		let list = Answer::of(&leaves, at(18, 3 << 14));
		let pos = at(18, 3 << 14);
		assert_eq!(list.hash_at(pos, pos), Some(leaf_hash(&[0; 32])));
	}
}
