//! Trees of hashes over a word (Merkle's): a word is committed to by one
//! hash, and any few of its entries are then shown to be its entries.
//!
//! The entries of a word are taken some at a time, each lot a leaf: as many
//! to a leaf as are always looked at together, so showing one shows them
//! all. A leaf's hash is the hash of its entries in the leaf domain; a
//! node's is the hash of the two hashes under it in the node domain
//! ([`crate::domain`]). So no node can be passed off as a leaf, nor a leaf
//! as a node. There's a power of two of leaves, and the hash at the top is
//! the root: giving it commits to every entry.
//!
//! # Showing leaves
//!
//! A leaf is shown to be under a root by the hashes beside its way up, one
//! at each level, the lowest first: with each, the hash above is made, and
//! the last made must be the root. Several leaves are shown together
//! ([`Tree::open`]), and then a hash that can be made from what's already
//! shown isn't given: where two ways up meet, or two leaves are side by
//! side, each is what the other wants. What's given is in the order the
//! verifier comes to want it ([`verify`]): level by level from the leaves,
//! and along a level from the first.
//!
//! # What it costs a circuit
//!
//! A node is two hashes, one block: one use of BLAKE3's compression
//! function. A leaf is at most a chunk ([`LEAF_MOST`] entries), a chain of
//! that function with no tree of its own, one use for each four entries.
//!
//! # Memory
//!
//! A [`Tree`] is the prover's, with every level: twice as many hashes as
//! leaves. It takes its room once and is built again over each word. The
//! verifier keeps no tree: what it's given is hashed where it lies. Nothing
//! here allocates but [`Tree::with_room`]. Building a tree is divided among
//! the prover's threads ([`crate::par`]).

use crate::domain::{Domain, Hash, hash};
use crate::field::F;
use crate::par;

/// The most entries a leaf has: as many as, by their bytes, are one BLAKE3
/// chunk.
pub const LEAF_MOST: usize = 1024 / F::BYTES;

/// How few hashes a part of the work on threads is made for: a hash costs
/// some tens of products.
const HASHES: usize = 256;

/// The most hashes a path of up to `leaves` leaves of a tree `height` levels
/// high may be ([`Tree::open`]), however they fall. At each level, one for
/// each known there with nothing known beside it: twice as many as are known
/// at the level above, but those known at its own. So of the levels between
/// the leaves and the root, as many as may be known at each, with the root's
/// two, and but the leaves. That's most of as many leaves as may be, up to
/// half of them: of more, more are beside each other.
pub fn most_path(height: usize, leaves: usize) -> usize {
	if height == 0 || leaves == 0 {
		return 0;
	}
	let n = leaves.min(1 << (height - 1));
	2 + (1..height).map(|k| n.min(1 << k)).sum::<usize>() - n
}

/// The hash of the leaf whose entries are `entries`.
pub fn leaf(entries: &[F]) -> Hash {
	assert!(entries.len() <= LEAF_MOST, "no leaf of that length");
	let mut bytes = [0; LEAF_MOST * F::BYTES];
	for (to, entry) in bytes
		.as_chunks_mut::<{ F::BYTES }>()
		.0
		.iter_mut()
		.zip(entries)
	{
		*to = entry.to_bytes();
	}
	hash(Domain::Leaf, &[&bytes[..entries.len() * F::BYTES]])
}

/// The hash of the node over `left` and `right`.
pub fn node(left: &Hash, right: &Hash) -> Hash {
	hash(Domain::MerkleNode, &[left, right])
}

/// One level up, in place: `level[..len]` are a level's hashes with their
/// places, rising, and become the level above's, whose number is returned.
/// `given` has what can't be made from the level itself: for each hash, in
/// order, the one beside it, unless that's the next in the level. `None` if
/// `given` runs out.
fn up(
	level: &mut [(usize, Hash)],
	len: usize,
	given: &mut impl Iterator<Item = Hash>,
) -> Option<usize> {
	// Each hash above takes the place of the first under it: never past
	// what's still to be read.
	let (mut read, mut written) = (0, 0);
	while read < len {
		let (place, hash) = level[read];
		read += 1;
		let over = if place % 2 == 1 {
			// It's on the right, and what's on its left wasn't here, or this
			// would have been taken with it.
			node(&given.next()?, &hash)
		} else if read < len && level[read].0 == place + 1 {
			read += 1;
			node(&hash, &level[read - 1].1)
		} else {
			node(&hash, &given.next()?)
		};
		level[written] = (place / 2, over);
		written += 1;
	}
	Some(written)
}

/// Whether the leaves `leaves` are of the tree of `2^height` leaves with
/// root `root`, by the hashes `given`. Each leaf is its place and its hash;
/// the places must rise, none twice. `given` must be what [`Tree::open`]
/// gives for those places and no more: a hash too many is refused as one
/// too few is. Nothing given here makes it fail other than by saying no.
///
/// `leaves` is worked in, and left as it may be.
pub fn verify(root: &Hash, height: usize, leaves: &mut [(usize, Hash)], given: &[Hash]) -> bool {
	let rising = leaves.windows(2).all(|two| two[0].0 < two[1].0);
	let within = height < usize::BITS as usize
		&& leaves
			.last()
			.is_some_and(|&(place, _)| place >> height == 0);
	if !rising || !within {
		return false;
	}
	let mut given = given.iter().copied();
	let mut len = leaves.len();
	for _ in 0..height {
		match up(leaves, len, &mut given) {
			Some(above) => len = above,
			None => return false,
		}
	}
	// The places rose, so those above them did, each by one at most: and at
	// the top there's one place.
	given.next().is_none() && leaves[0].1 == *root
}

/// Into `out`, each leaf's own way up, of the leaves `leaves` of a tree of
/// `2^height` leaves: the hashes beside it, the lowest first, `height` to a
/// leaf, the leaves in order. Worked out from the hashes `given`, which
/// show the leaves together and leave out what their ways share
/// ([`Tree::open`]): for whoever has such a showing and wants each leaf's
/// own. The places must rise, none twice. `level` is room for as many as
/// there are leaves. `None` if `given` runs out: whether the leaves are of
/// any tree isn't looked at ([`verify`]).
pub fn ways(
	height: usize,
	leaves: &[(usize, Hash)],
	given: &[Hash],
	level: &mut Vec<Way>,
	out: &mut [Hash],
) -> Option<()> {
	assert!(out.len() == leaves.len() * height, "room for other ways");
	// The hashes of a level, each with the leaves under it: some that lie
	// together among the leaves.
	level.clear();
	let under = leaves.iter().enumerate();
	level.extend(under.map(|(at, &(place, hash))| (place, hash, at, at + 1)));
	let mut given = given.iter().copied();
	let mut beside = |from: usize, to: usize, depth: usize, hash: Hash| {
		for leaf in from..to {
			out[leaf * height + depth] = hash;
		}
	};
	for depth in 0..height {
		let (mut read, mut written) = (0, 0);
		while read < level.len() {
			let (place, hash, from, to) = level[read];
			read += 1;
			let next = level.get(read).copied();
			let (over, end) = match next {
				// Two that are side by side are each beside the other's way.
				Some((other, sibling, first, last)) if place % 2 == 0 && other == place + 1 => {
					read += 1;
					beside(from, to, depth, sibling);
					beside(first, last, depth, hash);
					(node(&hash, &sibling), last)
				}
				_ => {
					let sibling = given.next()?;
					beside(from, to, depth, sibling);
					match place % 2 {
						0 => (node(&hash, &sibling), to),
						_ => (node(&sibling, &hash), to),
					}
				}
			};
			level[written] = (place / 2, over, from, end);
			written += 1;
		}
		level.truncate(written);
	}
	Some(())
}

/// A hash of a level of a tree, as [`ways`] climbs: its place, the hash,
/// and the leaves under it, from the first to before the last.
pub type Way = (usize, Hash, usize, usize);

/// The tree over a word: every hash of it, as its maker keeps it.
pub struct Tree {
	/// The hashes of the leaves, then those of the nodes over them, and so
	/// on up to the root, which is alone at the end.
	hashes: Vec<Hash>,
	height: usize,
}

impl Tree {
	/// Room for a tree of up to `2^most_height` leaves. Allocates: made
	/// once. It's a tree of one leaf, of a word of zeros, until built.
	pub fn with_room(most_height: usize) -> Self {
		assert!(most_height < usize::BITS as usize - 1, "too tall a tree");
		let mut hashes = Vec::with_capacity((2 << most_height) - 1);
		hashes.push(leaf(&[F::ZERO]));
		Self { hashes, height: 0 }
	}

	/// Builds the tree over `word`, `leaf_len` entries to a leaf.
	pub fn build(&mut self, word: &[F], leaf_len: usize) {
		assert!(
			(1..=LEAF_MOST).contains(&leaf_len),
			"no leaf of that length"
		);
		assert!(
			word.len().is_multiple_of(leaf_len),
			"a word that is not whole leaves"
		);
		self.begin(word.len() / leaf_len);
		self.leaves(0, word, leaf_len);
		self.finish();
	}

	/// Begins a tree of `leaves` leaves, to be built a part at a time: each
	/// leaf ([`Tree::leaves`]), and then what's over them ([`Tree::finish`]).
	pub fn begin(&mut self, leaves: usize) {
		assert!(leaves.is_power_of_two(), "leaves that make no tree");
		assert!(
			2 * leaves - 1 <= self.hashes.capacity(),
			"too big a tree for its room"
		);
		// In its room: it doesn't grow.
		self.hashes.clear();
		self.hashes.resize(2 * leaves - 1, [0; 32]);
		self.height = leaves.trailing_zeros() as usize;
	}

	/// The leaves from leaf `first` on, of the entries `part`, `leaf_len` to
	/// a leaf: of a tree begun.
	pub fn leaves(&mut self, first: usize, part: &[F], leaf_len: usize) {
		assert!(
			(1..=LEAF_MOST).contains(&leaf_len),
			"no leaf of that length"
		);
		assert!(
			part.len().is_multiple_of(leaf_len),
			"a word that is not whole leaves"
		);
		let count = part.len() / leaf_len;
		assert!(first + count <= 1 << self.height, "leaves the tree has not");
		par::fill(&mut self.hashes[first..first + count], HASHES, |at| {
			leaf(&part[leaf_len * at..leaf_len * (at + 1)])
		});
	}

	/// What's over the leaves, of a tree begun and given every leaf.
	pub fn finish(&mut self) {
		// A level at a time, each divided among the threads.
		let leaves = 1 << self.height;
		let (mut begins, mut len) = (0, leaves);
		while len > 1 {
			let (done, above) = self.hashes.split_at_mut(begins + len);
			let under = &done[begins..];
			par::fill(&mut above[..len / 2], HASHES, |at| {
				node(&under[2 * at], &under[2 * at + 1])
			});
			(begins, len) = (begins + len, len / 2);
		}
	}

	/// How many levels of nodes are over the leaves: there are `2^height`
	/// leaves.
	pub fn height(&self) -> usize {
		self.height
	}

	/// The root: what's given to commit to the word.
	pub fn root(&self) -> Hash {
		self.hashes[self.hashes.len() - 1]
	}

	/// The hashes of level `level`, the leaves' being 0.
	fn level(&self, level: usize) -> &[Hash] {
		let leaves = 1 << self.height;
		let start = 2 * leaves - ((2 * leaves) >> level);
		&self.hashes[start..start + (leaves >> level)]
	}

	/// Appends to `out` what shows the leaves at `places` to be of this tree,
	/// to whoever has their entries and the root ([`verify`]). The places
	/// must rise, none twice. `scratch` has room for as many places. At most
	/// `height` hashes a place are appended, so with that much room `out`
	/// doesn't grow.
	pub fn open(&self, places: &[usize], scratch: &mut [usize], out: &mut Vec<Hash>) {
		assert!(
			places.windows(2).all(|two| two[0] < two[1]),
			"places that do not rise"
		);
		let &last = places.last().expect("no leaf to show");
		assert!(last >> self.height == 0, "a leaf that the tree has not");
		let level = &mut scratch[..places.len()];
		level.copy_from_slice(places);
		let mut len = level.len();
		for at in 0..self.height {
			let hashes = self.level(at);
			// What's wanted at this level is what's beside each place with
			// nothing beside it among the places. The places above take the
			// places of the first under them, as in `up`.
			let (mut read, mut written) = (0, 0);
			while read < len {
				let place = level[read];
				read += 1;
				if place.is_multiple_of(2) && read < len && level[read] == place + 1 {
					read += 1;
				} else {
					out.push(hashes[place ^ 1]);
				}
				level[written] = place / 2;
				written += 1;
			}
			len = written;
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::blake3;
	use crate::field::some_elements;
	use crate::test_support::allocations_during;

	#[test]
	fn the_most_a_path_may_be() {
		// Of every set of leaves of trees up to four levels high: no path
		// of up to so many leaves is longer, and one of them is as long.
		for height in 0..=4usize {
			let mut tree = Tree::with_room(height);
			tree.build(&some_elements(height as u64, 1 << height), 1);
			let mut most = vec![0; (1 << height) + 1];
			let (mut scratch, mut path) = (vec![0; 1 << height], Vec::new());
			for set in 1..1u32 << (1 << height) {
				let places: Vec<usize> =
					(0..1 << height).filter(|&at| set >> at & 1 == 1).collect();
				path.clear();
				tree.open(&places, &mut scratch, &mut path);
				let n = places.len();
				most[n] = most[n].max(path.len());
			}
			for leaves in 1..=1 << height {
				let longest = most[1..=leaves].iter().max().unwrap();
				assert_eq!(most_path(height, leaves), *longest, "{height} {leaves}");
			}
			assert_eq!(most_path(height, 0), 0);
		}
		// As many as a tree has: the most of half of them.
		assert_eq!(most_path(4, 1000), most_path(4, 8));
		assert_eq!(most_path(22, 155), 2271);
	}

	#[test]
	fn each_leafs_own_way() {
		// From a showing of some leaves together, each one's own way up: the
		// hashes beside it, which climbed alone come to the root.
		let word = some_elements(3, 4 << 5);
		let mut tree = Tree::with_room(5);
		tree.build(&word, 4);
		let leaf = |place: usize| leaf(&word[4 * place..4 * place + 4]);
		for places in [
			vec![0],
			vec![6, 7],
			vec![1, 2, 3, 30],
			vec![0, 9, 10, 31],
			(0..32).collect(),
		] {
			let mut given = Vec::new();
			tree.open(&places, &mut vec![0; places.len()], &mut given);
			let leaves: Vec<(usize, Hash)> = places.iter().map(|&p| (p, leaf(p))).collect();
			let mut level = Vec::with_capacity(places.len());
			let mut out = vec![[0; 32]; 5 * places.len()];
			let n = allocations_during(|| {
				assert!(ways(5, &leaves, &given, &mut level, &mut out).is_some());
			});
			assert_eq!(n, 0);
			for (at, &(place, hash)) in leaves.iter().enumerate() {
				let way = &out[5 * at..5 * at + 5];
				let mut top = hash;
				for (depth, sibling) in way.iter().enumerate() {
					top = match place >> depth & 1 {
						0 => node(&top, sibling),
						_ => node(sibling, &top),
					};
				}
				assert_eq!(top, tree.root(), "{places:?} at {place}");
				// The way is what it is shown by alone.
				let mut alone = Vec::new();
				tree.open(&[place], &mut [0], &mut alone);
				assert_eq!(way, &alone[..]);
			}
			// With too few hashes given, nothing.
			if let Some((_, fewer)) = given.split_last() {
				assert!(ways(5, &leaves, fewer, &mut level, &mut out).is_none());
			}
		}
		// A tree of one leaf: no way at all.
		assert!(ways(0, &[(0, [1; 32])], &[], &mut Vec::new(), &mut []).is_some());
	}

	#[test]
	#[should_panic(expected = "room for other ways")]
	fn room_for_other_ways() {
		let _ = ways(2, &[(0, [1; 32])], &[], &mut Vec::new(), &mut []);
	}

	/// The root of the tree over the leaves with hashes `leaves`, by halves:
	/// the node over the roots of the two halves.
	fn root_of(leaves: &[Hash]) -> Hash {
		match leaves.len() {
			1 => leaves[0],
			len => {
				let (left, right) = leaves.split_at(len / 2);
				node(&root_of(left), &root_of(right))
			}
		}
	}

	fn built(word: &[F], leaf_len: usize) -> Tree {
		let mut tree = Tree::with_room((word.len() / leaf_len).trailing_zeros() as usize);
		tree.build(word, leaf_len);
		tree
	}

	/// A word of `2^height` leaves of `leaf_len` entries, its tree, and its
	/// leaves' hashes.
	fn tree_of(height: usize, leaf_len: usize) -> (Vec<F>, Tree, Vec<Hash>) {
		let word = some_elements((height * 8 + leaf_len) as u64, leaf_len << height);
		let leaves = word.chunks(leaf_len).map(leaf).collect();
		let tree = built(&word, leaf_len);
		(word, tree, leaves)
	}

	fn open(tree: &Tree, places: &[usize]) -> Vec<Hash> {
		let mut out = Vec::new();
		tree.open(places, &mut vec![0; places.len()], &mut out);
		out
	}

	fn check(root: &Hash, height: usize, leaves: &[(usize, Hash)], given: &[Hash]) -> bool {
		verify(root, height, &mut leaves.to_vec(), given)
	}

	/// The leaves of `leaves` at the places that are the bits of `which`.
	fn chosen(leaves: &[Hash], which: usize) -> Vec<(usize, Hash)> {
		let places = (0..leaves.len()).filter(|place| which >> place & 1 == 1);
		places.map(|place| (place, leaves[place])).collect()
	}

	fn key(domain: u8) -> [u8; 32] {
		let mut key = [0; 32];
		key[0] = domain;
		key
	}

	#[test]
	fn on_threads_it_is_the_same() {
		// Enough leaves to be divided among the threads, and every level
		// held to one made by hand.
		crate::par::tests::started();
		let word = crate::field::some_elements(90, 1 << 13);
		let mut tree = Tree::with_room(12);
		tree.build(&word, 2);
		let mut level: Vec<Hash> = word.chunks(2).map(leaf).collect();
		for height in 0..12 {
			assert!(tree.level(height) == &level[..], "level {height}");
			level = level.chunks(2).map(|two| node(&two[0], &two[1])).collect();
		}
		assert_eq!(level, [tree.root()]);
		assert_eq!(tree.root(), tree.level(12)[0]);
	}

	#[test]
	fn leaf_and_node_hashes() {
		// A leaf is the hash of its entries' bytes in the leaf domain (12); a
		// node, of two hashes in the node domain (13).
		let entries = some_elements(1, 4);
		let bytes: Vec<u8> = entries.iter().flat_map(|e| e.to_bytes()).collect();
		let of_leaf = blake3::keyed_hash(&key(12), &bytes);
		assert_eq!(leaf(&entries), of_leaf);
		let (left, right) = ([1u8; 32], [2u8; 32]);
		assert_eq!(
			node(&left, &right),
			blake3::keyed_hash(&key(13), &[left, right].concat())
		);
		assert_ne!(node(&left, &right), node(&right, &left));
		// Four entries are as many bytes as two hashes: the same bytes are
		// one thing as a leaf and another as a node.
		let (left, right) = (
			bytes[..32].try_into().unwrap(),
			bytes[32..].try_into().unwrap(),
		);
		assert_ne!(node(&left, &right), of_leaf);
		// The most a leaf has is one chunk, and the most is a leaf.
		assert_eq!(LEAF_MOST * F::BYTES, 1024);
		let most = some_elements(2, LEAF_MOST);
		let bytes: Vec<u8> = most.iter().flat_map(|e| e.to_bytes()).collect();
		assert_eq!(leaf(&most), blake3::keyed_hash(&key(12), &bytes));
	}

	#[test]
	#[should_panic(expected = "no leaf of that length")]
	fn a_leaf_too_long() {
		leaf(&[F::ONE; LEAF_MOST + 1]);
	}

	#[test]
	fn roots() {
		for (height, leaf_len) in [
			(0, 1),
			(0, 16),
			(1, 2),
			(3, 1),
			(4, 4),
			(5, 16),
			(2, LEAF_MOST),
		] {
			let (_, tree, leaves) = tree_of(height, leaf_len);
			assert_eq!(tree.height(), height);
			assert_eq!(tree.root(), root_of(&leaves), "height {height}");
		}
		// Of one leaf, the root is the leaf, and nothing more shows it.
		let (_, alone, leaves) = tree_of(0, 4);
		assert_eq!(alone.root(), leaves[0]);
		assert!(open(&alone, &[0]).is_empty());
		assert!(check(&alone.root(), 0, &[(0, leaves[0])], &[]));
	}

	#[test]
	fn a_tree_is_built_again_in_its_room() {
		// Smaller, then as big as it has room for: each as if new.
		let mut tree = Tree::with_room(4);
		assert_eq!((tree.height(), tree.root()), (0, leaf(&[F::ZERO])));
		let room = tree.hashes.capacity();
		for (height, leaf_len) in [(4, 2), (1, 3), (4, 1), (0, 5)] {
			let word = some_elements(height as u64, leaf_len << height);
			let n = allocations_during(|| tree.build(&word, leaf_len));
			assert_eq!(n, 0);
			let leaves: Vec<Hash> = word.chunks(leaf_len).map(leaf).collect();
			assert_eq!((tree.height(), tree.root()), (height, root_of(&leaves)));
			assert_eq!(tree.hashes.capacity(), room);
		}
	}

	#[test]
	#[should_panic(expected = "too big a tree for its room")]
	fn a_tree_too_big_for_its_room() {
		Tree::with_room(2).build(&[F::ONE; 8], 1);
	}

	#[test]
	#[should_panic(expected = "too tall a tree")]
	fn too_tall_a_tree() {
		Tree::with_room(usize::BITS as usize - 1);
	}

	#[test]
	fn one_leaf_is_shown_by_a_hash_a_level() {
		// The ones beside its way up.
		for height in 1..6 {
			let (_, tree, leaves) = tree_of(height, 2);
			let root = tree.root();
			for place in 0..leaves.len() {
				let given = open(&tree, &[place]);
				assert_eq!(given.len(), height);
				assert_eq!(given[0], leaves[place ^ 1]);
				assert!(check(&root, height, &[(place, leaves[place])], &given));
				// It isn't shown to be at another place, nor another leaf at
				// its place.
				let other = (place + 1) % leaves.len();
				assert!(!check(&root, height, &[(other, leaves[place])], &given));
				assert!(!check(&root, height, &[(place, leaves[other])], &given));
			}
		}
	}

	#[test]
	fn any_leaves_are_shown_together() {
		// Every choice of leaves of a tree of eight.
		let (_, tree, leaves) = tree_of(3, 4);
		let root = tree.root();
		for which in 1..1usize << 8 {
			let shown = chosen(&leaves, which);
			let places: Vec<usize> = shown.iter().map(|&(place, _)| place).collect();
			let given = open(&tree, &places);
			assert!(check(&root, 3, &shown, &given), "{which:b}");
			// Never more than each by itself would want, and fewer wherever
			// two meet.
			assert!(given.len() <= 3 * shown.len() - (shown.len() - 1));
			// And no hash given can be another.
			for at in 0..given.len() {
				let mut altered = given.clone();
				altered[at][0] ^= 1;
				assert!(!check(&root, 3, &shown, &altered), "{which:b} {at}");
			}
		}
		// All of them want nothing; two side by side want one hash fewer at
		// the bottom and the same way up after.
		let all = chosen(&leaves, (1 << 8) - 1);
		assert!(open(&tree, &[0, 1, 2, 3, 4, 5, 6, 7]).is_empty());
		assert!(check(&root, 3, &all, &[]));
		assert_eq!(open(&tree, &[2, 3]), open(&tree, &[2])[1..]);

		// And some choices of a taller one's leaves.
		let (_, tree, leaves) = tree_of(6, 2);
		let root = tree.root();
		for seed in 0..40usize {
			let which = (seed + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
			let shown = chosen(&leaves, which);
			let places: Vec<usize> = shown.iter().map(|&(place, _)| place).collect();
			assert!(check(&root, 6, &shown, &open(&tree, &places)), "{which:b}");
		}
	}

	#[test]
	fn what_is_given_is_in_the_order_wanted() {
		// Level by level, and along each.
		let (_, tree, leaves) = tree_of(3, 1);
		let over = |a: usize| node(&leaves[a], &leaves[a + 1]);
		let top = |a: usize| node(&over(a), &over(a + 2));
		assert_eq!(open(&tree, &[5]), [leaves[4], over(6), top(0)]);
		assert_eq!(
			open(&tree, &[0, 5]),
			[leaves[1], leaves[4], over(2), over(6)]
		);
		assert_eq!(
			open(&tree, &[1, 2, 7]),
			[leaves[0], leaves[3], leaves[6], over(4)]
		);
	}

	#[test]
	fn what_is_refused() {
		let (_, tree, leaves) = tree_of(3, 4);
		let root = tree.root();
		let shown = chosen(&leaves, 0b0010_0110);
		let given = open(&tree, &[1, 2, 5]);
		assert!(check(&root, 3, &shown, &given));
		// A hash too few, or too many.
		assert!(!check(&root, 3, &shown, &given[..given.len() - 1]));
		assert!(!check(&root, 3, &shown, &[&given[..], &[[0; 32]]].concat()));
		assert!(!check(&root, 3, &shown, &[]));
		// Another root, another leaf, or a tree of another height.
		assert!(!check(&[0; 32], 3, &shown, &given));
		let mut altered = shown.clone();
		altered[1].1[5] ^= 0x10;
		assert!(!check(&root, 3, &altered, &given));
		assert!(!check(&root, 2, &shown, &given));
		assert!(!check(&root, 4, &shown, &given));
		// No leaves; places that don't rise, are there twice, or that the
		// tree hasn't.
		assert!(!check(&root, 3, &[], &[]));
		assert!(!check(&root, 3, &[], &given));
		assert!(!check(&root, 3, &[shown[1], shown[0], shown[2]], &given));
		assert!(!check(
			&root,
			3,
			&[shown[0], shown[0], shown[1], shown[2]],
			&given
		));
		assert!(!check(
			&root,
			3,
			&[shown[0], shown[1], (8, shown[2].1)],
			&given
		));
		// And a height no tree has.
		assert!(!check(&root, 64, &shown, &given));
		assert!(!check(&root, usize::MAX, &shown, &given));
	}

	#[test]
	fn a_place_twice_cannot_slip_in_a_false_leaf() {
		// The real leaf at a place, then a false one at the same place,
		// each with the real way up: the false one's way would come out at
		// the top beside the root, and only the root is compared.
		let (_, tree, leaves) = tree_of(3, 1);
		let own = open(&tree, &[1]);
		let given: Vec<Hash> = own.iter().flat_map(|&hash| [hash, hash]).collect();
		let shown = [(1, leaves[1]), (1, [7; 32])];
		assert!(!check(&tree.root(), 3, &shown, &given));
	}

	#[test]
	fn changing_an_entry_changes_the_root() {
		// And what showed its leaf shows it no more.
		let (word, tree, leaves) = tree_of(3, 4);
		for at in [0, 5, 17, 31] {
			let mut altered = word.clone();
			altered[at] += F::ONE;
			let other = built(&altered, 4);
			assert_ne!(other.root(), tree.root());
			let place = at / 4;
			let hash = leaf(&altered[4 * place..4 * place + 4]);
			assert_ne!(hash, leaves[place]);
			assert!(!check(
				&tree.root(),
				3,
				&[(place, hash)],
				&open(&tree, &[place])
			));
			assert!(check(
				&other.root(),
				3,
				&[(place, hash)],
				&open(&other, &[place])
			));
		}
		// And cutting it into other leaves makes another tree.
		assert_ne!(built(&word, 2).root(), tree.root());
	}

	#[test]
	fn nothing_allocates() {
		let (_, tree, leaves) = tree_of(6, 2);
		let places = [1, 2, 9, 40, 41, 63];
		let mut shown: Vec<(usize, Hash)> = places.iter().map(|&p| (p, leaves[p])).collect();
		let (mut scratch, mut out) = ([0; 6], Vec::with_capacity(6 * 6));
		let mut ok = false;
		let n = allocations_during(|| {
			tree.open(&places, &mut scratch, &mut out);
			ok = verify(&tree.root(), 6, &mut shown, &out);
		});
		assert_eq!(n, 0);
		assert!(ok);
	}

	#[test]
	#[should_panic(expected = "no leaf of that length")]
	fn no_entries_to_a_leaf() {
		Tree::with_room(2).build(&[F::ONE; 4], 0);
	}

	#[test]
	#[should_panic(expected = "no leaf of that length")]
	fn too_many_entries_to_a_leaf() {
		Tree::with_room(2).build(&[F::ONE; 2 * (LEAF_MOST + 1)], LEAF_MOST + 1);
	}

	#[test]
	#[should_panic(expected = "a word that is not whole leaves")]
	fn a_word_not_whole_leaves() {
		built(&[F::ONE; 7], 2);
	}

	#[test]
	#[should_panic(expected = "leaves that make no tree")]
	fn leaves_that_make_no_tree() {
		built(&[F::ONE; 6], 2);
	}

	#[test]
	#[should_panic(expected = "leaves that make no tree")]
	fn no_word() {
		Tree::with_room(2).build(&[], 2);
	}

	#[test]
	#[should_panic(expected = "places that do not rise")]
	fn opening_a_leaf_twice() {
		open(&tree_of(2, 1).1, &[1, 1]);
	}

	#[test]
	#[should_panic(expected = "no leaf to show")]
	fn opening_no_leaf() {
		open(&tree_of(2, 1).1, &[]);
	}

	#[test]
	#[should_panic(expected = "a leaf that the tree has not")]
	fn opening_a_leaf_past_the_end() {
		open(&tree_of(2, 1).1, &[4]);
	}
}
