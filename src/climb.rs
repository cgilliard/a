//! Climbs of trees, as a table: from a leaf, with the hash beside it at each
//! level, to the root ([`crate::sphincs`], our parameter set). FORS climbs
//! its ten trees of fourteen levels so, and each XMSS layer its tree of
//! eleven. It's done for whoever asks ([`crate::ask`]), and asks in its
//! turn: every hash is the compression table's to make
//! ([`crate::compression`]).
//!
//! # A row
//!
//! A level: the node from below and the one beside it, which of the two
//! comes first being the bit of the leaf's place the level is at; and the
//! node above them, which the row asks for, as one keyed hash of the two
//! under the public seed and the label of where it is (the layer, type and
//! key pair, the tree, the height and the node's place at that height).
//!
//! # A climb
//!
//! Its rows lie one after another, from the leaf up. The first says it's
//! the first, and the last that it's the last: both are the prover's to
//! say, as how many climbs there are, and how long each, is no part of any
//! program. So the table has no program, and does climbs of any height in
//! trees of any type. What holds it together is what each row is held to by
//! the row before:
//!
//! - a row that isn't the first has, from below, what the row before was
//!   given; the same seed, label, leaf and place as it; a height one more;
//!   and what's left of the place, the row before's moved down a bit. The
//!   row before must itself be in use, and not a climb's last;
//! - the first has, from below, the leaf, with all of the place left, at
//!   the height one.
//!
//! The last row receives the list that says the climb: the label, how many
//! levels, the seed, the leaf, the place, the root. It's true of whatever
//! rows led to it. A climb cut short says fewer levels, and one that goes
//! on past a root more: neither is the list whoever asked sent.
//!
//! # A row that's not in use
//!
//! It says it's not, and then nothing it holds is asked for or said.
//!
//! # Memory
//!
//! The circuit is made once, as the node starts. The rows a proof needs are
//! gathered into room taken once ([`Climbs::with_room`]), and made into the
//! caller's memory, divided among the prover's threads ([`crate::par`]):
//! each row needs only its own words and those the row before is given.
//! After setup, nothing allocates.

use crate::ask::{self, CLIMB, COMPRESSION};
use crate::blake3::{CHUNK_END, CHUNK_START, KEYED_HASH, ROOT};
use crate::circuit::{Circuit, Concrete, Ctx, Source, Sum, Symbolic};
use crate::compression::{Call, Compressions};
use crate::field::F;
use crate::par;

/// The flags of a hash of one block that's all there is.
const ALONE: u32 = KEYED_HASH | CHUNK_START | CHUNK_END | ROOT;
/// The most levels a climb has: a place is a word.
pub const MOST: usize = 31;

/// Where the words are that the prover gives, all at the start of a row in
/// this order: of them, what the row after reads.
mod at {
	/// Masks, each all ones or nothing: whether the row is in use, is a
	/// climb's first, is its last, and whether the node from below is the
	/// second of the two.
	pub const ON: usize = 0;
	pub const FIRST: usize = 1;
	pub const LAST: usize = 2;
	pub const SIDE: usize = 3;
	pub const MASKS: usize = 4;
	/// The public seed, four words; and the label of the row's hash, as
	/// BLAKE3 reads it: the first two words of the climb's, the height, and
	/// the node's place at that height.
	pub const SEED: usize = 4;
	pub const BASE: usize = 8;
	pub const TREE: usize = 9;
	pub const HEIGHT: usize = 10;
	pub const UP: usize = 11;
	/// The leaf, four words; its place; and what's left of the place.
	pub const LEAF: usize = 12;
	pub const PLACE: usize = 16;
	pub const LEFT: usize = 17;
	/// The node from below and the one beside it, four words each; the
	/// two as they're hashed; and what's given.
	pub const NODE: usize = 18;
	pub const BESIDE: usize = 22;
	pub const BLOCK: usize = 26;
	pub const GIVEN: usize = 34;
	pub const FREE: usize = 42;
}

/// What a row computes, as it is run: the first word of what it asks for,
/// and of the list it receives, each of whose words are one after another.
struct Row<V> {
	head: V,
	said: V,
}

/// A row, written once.
fn row<C: Ctx>(c: &mut C) -> Row<C::V> {
	let free: [C::V; at::FREE] = std::array::from_fn(|_| c.free());
	let w = |at: usize| free[at].clone();
	let (on, first, last, side) = (w(at::ON), w(at::FIRST), w(at::LAST), w(at::SIDE));
	let (base, tree, height, up) = (w(at::BASE), w(at::TREE), w(at::HEIGHT), w(at::UP));
	let (place, left) = (w(at::PLACE), w(at::LEFT));
	let words = |from: usize, count: usize| &free[from..from + count];
	let (seed, leaf, node) = (words(at::SEED, 4), words(at::LEAF, 4), words(at::NODE, 4));
	let (beside, block, given) = (
		words(at::BESIDE, 4),
		words(at::BLOCK, 8),
		words(at::GIVEN, 8),
	);

	let before = |c: &mut C, at: usize| c.of(Source::Before, at);
	let (ones, one) = (c.constant(!0), c.constant(1));
	let not = |c: &mut C, mask: &C::V| c.xor(mask, &ones);
	// That `word` is `to_be` where `mask` is set.
	let held = |c: &mut C, word: &C::V, to_be: &C::V, mask: &C::V| {
		let differs = c.xor(word, to_be);
		c.disjoint(&differs, mask);
	};
	let same = |c: &mut C, word: &C::V, at: usize, mask: &C::V| {
		let was = c.of(Source::Before, at);
		held(c, word, &was, mask);
	};

	// Each mask is one bit in every place. A row not in use is none of the
	// things a row may be, and asks for nothing.
	for mask in &free[..at::MASKS] {
		let turned = c.rotr(mask, 1);
		let uneven = c.xor(mask, &turned);
		c.zero(&uneven);
	}
	let off = not(c, &on);
	let asked = [&first, &last, &side, &base, &tree, &height, &up];
	for word in asked.into_iter().chain(seed).chain(block).chain(given) {
		c.disjoint(word, &off);
	}
	// A row in use that isn't a climb's first goes on from the row before:
	// which is in use, and isn't a climb's last.
	let goes = c.xor(&on, &first);
	let before_on = before(c, at::ON);
	let before_off = not(c, &before_on);
	c.disjoint(&goes, &before_off);
	let before_last = before(c, at::LAST);
	c.disjoint(&goes, &before_last);

	// The same seed, label, leaf and place all through a climb.
	let whole = (at::SEED..at::SEED + 4).chain(at::LEAF..at::LEAF + 4);
	for at in whole.chain([at::BASE, at::TREE, at::PLACE]) {
		same(c, &free[at], at, &goes);
	}
	// The height: one at first, and one more each row.
	held(c, &height, &one, &first);
	let was = before(c, at::HEIGHT);
	let next = c.add(&was, &one);
	held(c, &height, &next, &goes);
	// What's left of the place: all of it at first, and then what the row
	// before had above its lowest bit. That bit is the side; the rest is the
	// node's place at this height.
	held(c, &left, &place, &first);
	let was = before(c, at::UP);
	held(c, &left, &was, &goes);
	let turned = c.rotr(&left, 1);
	let (low, high) = (c.constant(!0 >> 1), c.constant(1 << 31));
	held(c, &up, &turned, &low);
	c.disjoint(&up, &high);
	held(c, &side, &left, &one);
	// The node from below: the leaf at first, and then what the row before
	// was given.
	for (word, own) in node.iter().enumerate() {
		held(c, own, &leaf[word], &first);
		same(c, own, at::GIVEN + word, &goes);
	}
	// The two hashed, in their order.
	let not_side = c.xor(&on, &side);
	for word in 0..4 {
		held(c, &block[word], &node[word], &not_side);
		held(c, &block[word], &beside[word], &side);
		held(c, &block[4 + word], &beside[word], &not_side);
		held(c, &block[4 + word], &node[word], &side);
	}

	// What's asked: the kind, 32 bytes and the flags, or nothing.
	let masked = |c: &mut C, mask: &C::V, value: u32| {
		let value = c.constant(value);
		c.and(mask, &value)
	};
	let head = masked(c, &on, COMPRESSION);
	masked(c, &on, 32);
	masked(c, &on, ALONE);
	// And what the last row says: each word of it, or nothing.
	let said = masked(c, &last, CLIMB);
	let parts = [&base, &tree, &height].into_iter().chain(seed).chain(leaf);
	for word in parts.chain([&place]).chain(&given[..4]) {
		c.and(&last, word);
	}
	Row { head, said }
}

/// The table's circuit. Allocates: made once.
pub fn circuit() -> Circuit {
	let mut symbolic = Symbolic::new();
	let made = row(&mut symbolic);
	let four = |word: usize| Sum::of(Source::Row, word, 4);
	let head = Sum::of(Source::Row, symbolic.place(&made.head), 3);
	let cv = [four(at::SEED), four(at::BASE)];
	let nothing = Sum::constant(F::ZERO);
	let block = [
		four(at::BLOCK),
		four(at::BLOCK + 4),
		nothing.clone(),
		nothing,
	];
	let given = [four(at::GIVEN), four(at::GIVEN + 4)];
	symbolic.send(ask::compression(head, cv, block, given));
	let said = symbolic.place(&made.said);
	let place = Sum::of(Source::Row, said + 12, 1);
	symbolic.receive(ask::climb(
		four(said),
		four(said + 4),
		four(said + 8),
		place,
		four(said + 13),
	));
	symbolic.finish(0, 0)
}

/// Sixteen bytes as four words, the lowest byte of each first.
fn words(bytes: &[u8; 16]) -> [u32; 4] {
	std::array::from_fn(|at| u32::from_le_bytes(std::array::from_fn(|i| bytes[4 * at + i])))
}

/// What a climb is of: the public seed, the first two words of the label
/// each hash is at ([`crate::sphincs`]: the layer, type and key pair, then
/// the tree), the leaf, and its place.
#[derive(Clone, Copy, Debug)]
pub struct Of<'a> {
	pub seed: &'a [u8; 16],
	pub label: [u32; 2],
	pub leaf: &'a [u8; 16],
	pub place: u32,
}

/// The list that says a climb of `of`, of `levels`, to `root`, as it is on
/// the bus.
pub fn said(of: Of, levels: usize, root: &[u8; 16]) -> [F; 5] {
	let element = |words: &[u32]| {
		let whole = words.iter().rev();
		F(whole.fold(0, |whole, word| whole << 32 | u128::from(*word)))
	};
	let [base, tree] = of.label;
	[
		element(&[CLIMB, base, tree, levels as u32]),
		element(&words(of.seed)),
		element(&words(of.leaf)),
		element(&[of.place]),
		element(&words(root)),
	]
}

/// The climbs of a proof, as they're gathered: each is a row of the table
/// for each level.
#[derive(Clone, Debug)]
pub struct Climbs {
	/// For each row, the words of it the prover gives.
	rows: Vec<[u32; at::FREE]>,
	/// The fewest rows the table is to have, as a power of two.
	least: usize,
}

impl Climbs {
	/// Room for `levels` levels, of all the climbs. Allocates: made once.
	pub fn with_room(levels: usize) -> Self {
		Self {
			rows: Vec::with_capacity(levels),
			least: 0,
		}
	}

	/// None, and no fewest rows: the room is kept.
	pub fn clear(&mut self) {
		self.rows.clear();
		self.least = 0;
	}

	/// How many rows are in use.
	pub fn len(&self) -> usize {
		self.rows.len()
	}

	/// Whether none is.
	pub fn is_empty(&self) -> bool {
		self.rows.is_empty()
	}

	/// One more climb: of `of`, up `path`, the node beside the way at each
	/// level. The compressions it asks for are put with `asked`, and the
	/// root is given.
	pub fn push(&mut self, of: Of, path: &[[u8; 16]], asked: &mut Compressions) -> [u8; 16] {
		assert!(
			(1..=MOST).contains(&path.len()),
			"a climb of no levels, or more than a place has"
		);
		assert!(
			self.rows.len() + path.len() <= self.rows.capacity(),
			"more levels than there's room for"
		);
		let (seed, leaf) = (words(of.seed), words(of.leaf));
		let mut node = leaf;
		for (at, beside) in path.iter().enumerate() {
			let (left, beside) = (of.place >> at, words(beside));
			let (side, up, height) = (left & 1 == 1, left >> 1, at as u32 + 1);
			let (low, high) = if side { (beside, node) } else { (node, beside) };
			let mut block = [0; 16];
			block[..4].copy_from_slice(&low);
			block[4..8].copy_from_slice(&high);
			let [base, tree] = of.label;
			let cv = [seed[0], seed[1], seed[2], seed[3], base, tree, height, up];
			let given = asked.push(Call {
				cv,
				block,
				len: 32,
				flags: ALONE,
				counter: 0,
			});
			let mask = |set: bool| if set { !0 } else { 0 };
			let mut free = [0; at::FREE];
			let masks = [true, at == 0, at + 1 == path.len(), side];
			for (own, set) in free.iter_mut().zip(masks) {
				*own = mask(set);
			}
			free[at::SEED..][..8].copy_from_slice(&cv);
			free[at::LEAF..][..4].copy_from_slice(&leaf);
			free[at::PLACE] = of.place;
			free[at::LEFT] = left;
			free[at::NODE..][..4].copy_from_slice(&node);
			free[at::BESIDE..][..4].copy_from_slice(&beside);
			free[at::BLOCK..][..8].copy_from_slice(&block[..8]);
			free[at::GIVEN..][..8].copy_from_slice(&given);
			self.rows.push(free);
			node = [given[0], given[1], given[2], given[3]];
		}
		let mut root = [0; 16];
		for (four, word) in root.as_chunks_mut::<4>().0.iter_mut().zip(node) {
			*four = word.to_le_bytes();
		}
		root
	}

	/// Has the table be of `2^log_rows` rows at the least.
	pub fn at_least(&mut self, log_rows: usize) {
		self.least = log_rows;
	}

	/// How many rows the table has, as a power of two: with rows that aren't
	/// in use to fill it out.
	pub fn log_rows(&self) -> usize {
		let needed = self.rows.len().next_power_of_two().trailing_zeros() as usize;
		needed.max(self.least)
	}

	/// Into `out`, the rows of the table, of the circuit `circuit` is
	/// ([`circuit`]): of `2^log_rows` rows.
	pub fn rows(&self, circuit: &Circuit, out: &mut [u32]) {
		let cols = 1usize << circuit.log_cols;
		let count = 1usize << self.log_rows();
		assert!(out.len() == cols * count, "rows of another number");
		let idle = [0; at::FREE];
		par::chunks(out, cols, cols << 4, |from, part| {
			for (at, place) in part.chunks_exact_mut(cols).enumerate() {
				let at = from / cols + at;
				let free = self.rows.get(at).unwrap_or(&idle);
				// The row before the first is the last.
				let before = self.rows.get((at + count - 1) % count).unwrap_or(&idle);
				let mut concrete = Concrete::new(place, free, before, &[], &[]);
				row(&mut concrete);
				concrete.finish();
			}
		});
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::argument::{Proof, Prover, Stated, Verifier};
	use crate::circuit::{Table, balanced};
	use crate::commit::Params;
	use crate::compression;
	use crate::sphincs;
	use crate::test_support::{FuzzRng, allocations_during};
	use crate::transcript::Transcript;
	use std::sync::OnceLock;

	/// The circuits, made once for all the tests.
	fn shared() -> &'static Circuit {
		static CIRCUIT: OnceLock<Circuit> = OnceLock::new();
		CIRCUIT.get_or_init(circuit)
	}

	fn hashing() -> &'static Circuit {
		static CIRCUIT: OnceLock<Circuit> = OnceLock::new();
		CIRCUIT.get_or_init(compression::circuit)
	}

	fn table<'a>(circuit: &'a Circuit, words: &'a [u32]) -> Table<'a> {
		Table {
			circuit,
			words,
			program: &[],
			public: &[],
		}
	}

	/// A climb of a signature: in a FORS tree or an XMSS one, of no pattern.
	struct Way {
		seed: [u8; 16],
		at: (u32, u64, u32),
		fors: bool,
		place: u32,
		leaf: [u8; 16],
		path: Vec<[u8; 16]>,
	}

	impl Way {
		fn new(seed: u64, fors: bool) -> Self {
			let mut rng = FuzzRng::new(seed);
			let mut bytes = || -> [u8; 16] { std::array::from_fn(|_| rng.next() as u8) };
			let (seed, leaf) = (bytes(), bytes());
			let levels = if fors { 14 } else { 11 };
			let path = (0..levels).map(|_| bytes()).collect();
			let mut rng = FuzzRng::new(seed[0].into());
			let place = match fors {
				true => (rng.below(10) << 14 | rng.below(1 << 14)) as u32,
				false => rng.below(1 << 11) as u32,
			};
			let layer = if fors { 0 } else { rng.below(3) as u32 };
			let at = (layer, rng.below(1 << 22) as u64, rng.below(1 << 11) as u32);
			Self {
				seed,
				at,
				fors,
				place,
				leaf,
				path,
			}
		}

		/// The root, as signatures are verified, and the label's words.
		fn verified(&self) -> ([u8; 16], [u32; 2]) {
			let path = self.path.as_flattened();
			let leaf = (self.place, &self.leaf);
			sphincs::climb_of(&self.seed, self.at, self.fors, leaf, path)
		}

		fn of(&self) -> Of<'_> {
			Of {
				seed: &self.seed,
				label: self.verified().1,
				leaf: &self.leaf,
				place: self.place,
			}
		}

		fn said(&self) -> Vec<F> {
			said(self.of(), self.path.len(), &self.verified().0).to_vec()
		}
	}

	/// Climbs of each sort.
	fn ways(from: u64) -> Vec<Way> {
		(from..from + 6)
			.map(|seed| Way::new(seed, seed % 2 == 0))
			.collect()
	}

	fn gathered(all: &[Way]) -> (Climbs, Compressions) {
		let levels = all.iter().map(|way| way.path.len()).sum();
		let mut climbs = Climbs::with_room(levels);
		let mut asked = Compressions::with_room(levels);
		for way in all {
			climbs.push(way.of(), &way.path, &mut asked);
		}
		(climbs, asked)
	}

	fn rows_of(climbs: &Climbs) -> Vec<u32> {
		let mut words = vec![0; (1 << shared().log_cols) << climbs.log_rows()];
		climbs.rows(shared(), &mut words);
		words
	}

	fn hashed(asked: &Compressions) -> Vec<u32> {
		let mut words = vec![0; (1 << hashing().log_cols) << asked.log_rows()];
		asked.rows(hashing(), &mut words);
		words
	}

	/// A table that asks for climbs: each row a climb's list, and nothing
	/// said of its words.
	fn asker() -> Circuit {
		let mut symbolic = Symbolic::new();
		let first = symbolic.free();
		for _ in 1..17 {
			symbolic.free();
		}
		let at = symbolic.place(&first);
		let four = |from: usize| Sum::of(Source::Row, at + from, 4);
		let place = Sum::of(Source::Row, at + 12, 1);
		symbolic.send(ask::climb(four(0), four(4), four(8), place, four(13)));
		symbolic.finish(0, 0)
	}

	fn asking(circuit: &Circuit, all: &[Way]) -> Vec<u32> {
		let cols = 1usize << circuit.log_cols;
		let mut words = vec![0u32; cols * all.len().next_power_of_two()];
		for (way, row) in all.iter().zip(words.chunks_exact_mut(cols)) {
			let (root, [base, tree]) = way.verified();
			let mut own = vec![CLIMB, base, tree, way.path.len() as u32];
			own.extend(super::words(&way.seed));
			own.extend(super::words(&way.leaf));
			own.push(way.place);
			own.extend(super::words(&root));
			row[..17].copy_from_slice(&own);
		}
		words
	}

	/// The lists row `row` sends and receives, all zeros or not.
	fn lists(table: &Table, row: usize) -> Vec<Vec<F>> {
		let word = table.at(row);
		let circuit = table.circuit;
		let all = circuit.sends.iter().chain(&circuit.receives);
		all.map(|list| list.iter().map(|sum| sum.value(&word)).collect())
			.collect()
	}

	/// The rows `rows` of `free` made again into `words`.
	fn remade(free: &[[u32; at::FREE]], words: &mut [u32], rows: &[usize]) {
		let cols = 1usize << shared().log_cols;
		let count = words.len() / cols;
		let idle = [0; at::FREE];
		for &at in rows {
			let own = free.get(at).unwrap_or(&idle);
			let was = free.get((at + count - 1) % count).unwrap_or(&idle);
			let mut concrete = Concrete::new(&mut words[cols * at..][..cols], own, was, &[], &[]);
			row(&mut concrete);
			concrete.finish();
		}
	}

	#[test]
	fn the_circuit() {
		let circuit = shared();
		assert_eq!((circuit.log_cols, circuit.program_cols), (6, 0));
		assert_eq!(circuit.constraints.len(), 96);
		assert!(circuit.muls.is_empty() && circuit.public_sends.is_empty());
		assert_eq!((circuit.sends.len(), circuit.sends[0].len()), (1, 9));
		assert_eq!((circuit.receives.len(), circuit.receives[0].len()), (1, 5));
	}

	#[test]
	fn a_root_is_the_one_signatures_are_verified_with() {
		// In FORS trees and XMSS ones, at their highest places and others:
		// a compression a level.
		let mut all = ways(1);
		all[0].place = 10 << 14 | ((1 << 14) - 1);
		all[1].place = (1 << 11) - 1;
		all[2].place = 0;
		for way in &all {
			let mut climbs = Climbs::with_room(way.path.len());
			let mut asked = Compressions::with_room(way.path.len());
			let root = climbs.push(way.of(), &way.path, &mut asked);
			assert_eq!(root, way.verified().0);
			assert_eq!(
				(asked.len(), climbs.len()),
				(way.path.len(), way.path.len())
			);
			assert!(!climbs.is_empty());
		}
		// The labels are of what they say.
		let [fors, xmss] = [true, false].map(|fors| Way::new(3, fors));
		let (layer, tree, key_pair) = fors.at;
		assert_eq!(
			fors.verified().1,
			[layer | 3 << 8 | key_pair << 16, tree as u32]
		);
		let (layer, tree, _) = xmss.at;
		assert_eq!(xmss.verified().1, [layer | 2 << 8, tree as u32]);
	}

	#[test]
	fn the_rows_hold() {
		// What they ask is what was asked, and what they say is each climb.
		let all = ways(10);
		let (climbs, asked) = gathered(&all);
		let words = rows_of(&climbs);
		let table = table(shared(), &words);
		assert_eq!(table.broken(), None);
		let (sent, received) = table.traffic();
		let calls: Vec<Vec<F>> = asked
			.calls()
			.iter()
			.map(|call| call.said().to_vec())
			.collect();
		assert_eq!(sent, calls);
		assert_eq!(received, all.iter().map(Way::said).collect::<Vec<_>>());
	}

	#[test]
	fn asked_and_asking() {
		// With whoever asks for the climbs and the table that hashes: what's
		// sent is what's received. Not with a root other than it is, nor a
		// climb of another height, nor a hash said to give what it doesn't.
		let all = ways(20);
		let (climbs, asked) = gathered(&all);
		let (asker, words, done) = (asker(), rows_of(&climbs), hashed(&asked));
		let asking = asking(&asker, &all);
		let tables = |asking: &[u32], done: &[u32]| {
			balanced(&[
				table(&asker, asking),
				table(shared(), &words),
				table(hashing(), done),
			])
		};
		assert!(tables(&asking, &done));
		for word in [3, 12, 16] {
			let mut wrong = asking.clone();
			wrong[word] ^= 1;
			assert!(!tables(&wrong, &done), "word {word}");
		}
		let mut calls = asked.calls().to_vec();
		calls[5].block[1] ^= 1;
		let mut other = Compressions::with_room(calls.len());
		for call in calls {
			other.push(call);
		}
		assert!(!tables(&asking, &hashed(&other)));
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_proven_with_whoever_asks() {
		let all = ways(30);
		let (climbs, asked) = gathered(&all);
		let (asker, words, done) = (asker(), rows_of(&climbs), hashed(&asked));
		let asking = asking(&asker, &all);
		let template = Params {
			variables: 0,
			log_rate: 1,
			arity: 2,
			last: 1,
			join: None,
			queries: 4,
			query_bits: 0,
			round_bits: 0,
		};
		let proven = |done: &[u32]| {
			let tables = [
				table(&asker, &asking),
				table(shared(), &words),
				table(hashing(), done),
			];
			let stated = tables.each_ref().map(Stated::of);
			let mut proof = Proof::shaped(&template, &stated);
			let mut transcript = Transcript::new(b"climbs");
			Prover::new(&template, &stated).prove(&tables, None, &mut transcript, &mut proof);
			let mut transcript = Transcript::new(b"climbs");
			Verifier::new(&template, &stated).verify(&stated, None, &proof, &mut transcript)
		};
		assert!(proven(&done));
		let mut wrong = done.clone();
		let cols = 1 << hashing().log_cols;
		let given = hashing().receives[0][7].elements[0].word;
		wrong[cols * (asked.len() - 1) + given] ^= 1;
		assert!(!proven(&wrong));
	}

	#[test]
	fn nothing_of_a_row_can_be_changed() {
		// A bit of any word the prover gives, at any row of a climb of each
		// sort, changed, and the row and the one after made again: one of
		// them doesn't hold, or what one of them asks or says isn't what it
		// was.
		let all = ways(40);
		let (climbs, _) = gathered(&all);
		let words = rows_of(&climbs);
		let mut rng = FuzzRng::new(41);
		for row in 0..climbs.len() {
			let before = lists(&table(shared(), &words), row);
			let after = lists(&table(shared(), &words), row + 1);
			for word in 0..at::FREE {
				let mut free = climbs.rows.clone();
				free[row][word] ^= 1 << rng.below(32);
				let mut changed = words.clone();
				remade(&free, &mut changed, &[row, row + 1]);
				let changed = table(shared(), &changed);
				let held = changed.broken_at(row).is_none() && changed.broken_at(row + 1).is_none();
				let same = lists(&changed, row) == before && lists(&changed, row + 1) == after;
				assert!(!(held && same), "row {row}, word {word}");
			}
		}
	}

	#[test]
	fn each_place_is_the_one_below_moved_down() {
		// The node's place at each height is what's left of the leaf's moved
		// down a bit: none of its bits is another.
		let all = [Way::new(45, true)];
		let (climbs, _) = gathered(&all);
		let words = rows_of(&climbs);
		for row in 0..climbs.len() {
			for bit in 0..32 {
				let mut free = climbs.rows.clone();
				free[row][at::UP] ^= 1 << bit;
				let mut changed = words.clone();
				remade(&free, &mut changed, &[row]);
				assert!(
					table(shared(), &changed).broken_at(row).is_some(),
					"{row} {bit}"
				);
			}
		}
	}

	#[test]
	fn a_climb_cut_short_or_gone_on_isnt_one() {
		// A row the last where it isn't: it says another height, and the
		// rest of the climb, going on from a last row, doesn't hold.
		let all = [Way::new(50, false)];
		let (climbs, _) = gathered(&all);
		let words = rows_of(&climbs);
		let mut free = climbs.rows.clone();
		free[5][at::LAST] = !0;
		let mut changed = words.clone();
		remade(&free, &mut changed, &[5, 6]);
		let changed = table(shared(), &changed);
		let said = changed.traffic().1;
		assert!(said.iter().any(|list| list[0].0 >> 96 == 6));
		assert!(changed.broken_at(6).is_some());
		// And a row after the last, as if it went on.
		let mut free = climbs.rows.clone();
		let mut more = free[10];
		more[at::FIRST] = 0;
		free.push(more);
		let mut changed = words.clone();
		remade(&free, &mut changed, &[11]);
		assert!(table(shared(), &changed).broken_at(11).is_some());
	}

	#[test]
	fn a_row_not_in_use_says_nothing() {
		let (mut climbs, _) = gathered(&[Way::new(60, true)]);
		let words = rows_of(&climbs);
		let table = table(shared(), &words);
		assert_eq!(table.rows(), 16);
		assert!(lists(&table, 14).iter().flatten().all(|e| *e == F::ZERO));
		assert!(lists(&table, 15).iter().flatten().all(|e| *e == F::ZERO));
		climbs.at_least(6);
		assert_eq!(climbs.log_rows(), 6);
	}

	#[test]
	fn on_threads_the_rows_are_made() {
		// Rows enough to be divided among the threads: each as made one after
		// another.
		crate::par::tests::started();
		let all: Vec<Way> = (0..12).flat_map(|at| ways(100 + 6 * at)).collect();
		let (climbs, _) = gathered(&all);
		let words = rows_of(&climbs);
		let mut alone = vec![0; words.len()];
		let rows: Vec<usize> = (0..1 << climbs.log_rows()).collect();
		remade(&climbs.rows, &mut alone, &rows);
		assert!(words == alone);
		assert_eq!(table(shared(), &words).broken(), None);
	}

	#[test]
	fn nothing_allocates() {
		let way = Way::new(70, true);
		let mut climbs = Climbs::with_room(14);
		let mut asked = Compressions::with_room(14);
		let mut words = vec![0; (1 << shared().log_cols) << 4];
		let of = way.of();
		let n = allocations_during(|| {
			climbs.push(of, &way.path, &mut asked);
			climbs.rows(shared(), &mut words);
			climbs.clear();
			asked.clear();
		});
		assert_eq!(n, 0);
		assert!(climbs.is_empty() && asked.is_empty());
		assert_eq!(table(shared(), &words).traffic().1.len(), 1);
	}

	#[test]
	#[should_panic(expected = "a climb of no levels, or more than a place has")]
	fn a_climb_of_no_levels() {
		let mut way = Way::new(1, true);
		way.path.clear();
		gathered(&[way]);
	}

	#[test]
	#[should_panic(expected = "more levels than there's room for")]
	fn more_than_there_is_room_for() {
		let way = Way::new(1, true);
		let mut asked = Compressions::with_room(14);
		Climbs::with_room(13).push(way.of(), &way.path, &mut asked);
	}

	#[test]
	#[should_panic(expected = "rows of another number")]
	fn rows_of_another_number() {
		let (climbs, _) = gathered(&[Way::new(1, true)]);
		climbs.rows(shared(), &mut [0; 64]);
	}
}
