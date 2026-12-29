//! Changes of a tree, as a table: each takes the leaf an item says was at a
//! place, and the one it says is put there ([`crate::logic::Change`]), up
//! the tree to the root before and the root after. It's done for whoever
//! asks ([`crate::ask`]), and asks in its turn: every hash is the
//! compression table's to make ([`crate::compression`]).
//!
//! # The trees
//!
//! The same table for two of the state's trees ([`Tree`]), a circuit each:
//! the names' ([`crate::names`]), of 127 levels, which reveals and updates
//! change; and the blocks' slots, of 16, which commits, reveals and each
//! block change. Each has its own kind of change and its own thread, and
//! hashes its nodes in its own domain. A block changes few of either, and may
//! change one place more than once, so they're made one after another. The
//! outputs, which it changes by the thousand, are changed together
//! ([`crate::shared`]).
//!
//! # A row
//!
//! A level of the tree: from below, the node of the way up from the leaf
//! that was there and the node of the way up from the leaf that's put; the
//! node beside, the same for both; and the two nodes above, which the row
//! asks for. Which of the two under a node comes first is the bit of the
//! position the level is at. As both ways have the same nodes beside them,
//! the root after is of the tree the root before is of, but for that one
//! leaf.
//!
//! # A change
//!
//! Its rows, as many as the tree has levels, lie one after another, from the leaves up. The first says
//! it's the first, and the last that it's the last. What holds them
//! together is what each row is held to by the row before:
//!
//! - a row that isn't the first has, from below, what the row before was
//!   given; the same position; a height one more; and what's left of the
//!   position, the row before's moved down a bit. The row before must
//!   itself be in use, and not a change's last;
//! - a row after one in use that isn't a change's last goes on from it: so
//!   a change that's begun is finished;
//! - the first has all of the position left, at the height one;
//! - the last is at the tree's height, with nothing left of the position: so
//!   it's a place of the tree, and one place is never two.
//!
//! The first row receives the list that says the change: the position, the
//! leaf before and the leaf after, from the item that asks it.
//! The last receives the tree's root before it, with its number, and
//! sends the root after it with the next number. Whoever begins the block's
//! changes sends the root it begins with, numbered nothing, and whoever
//! ends them receives the root it ends with, numbered as many as there were.
//! So the changes are a thread: each in it once, in whatever order they're
//! made, as they're numbered. A leaf taken away is there in the tree as the
//! change before left it, and one put finds its place empty.
//!
//! # A row that's not in use
//!
//! It says it's not, and then it's nothing: what it would ask for or say is
//! nothing too.
//!
//! # Memory
//!
//! The circuit is made once, as the node starts. The rows a proof needs are
//! gathered into room taken once ([`Changes::with_room`]), and made into the
//! caller's memory, divided among the prover's threads ([`crate::par`]):
//! each row needs only its own words and those the row before is given.
//! After setup, nothing allocates.

use crate::ask::{self, COMPRESSION, NAME_CHANGE, SLOT_CHANGE};
use crate::blake3::{CHUNK_END, CHUNK_START, KEYED_HASH, ROOT};
use crate::circuit::{Circuit, Concrete, Ctx, Source, Sum, Symbolic};
use crate::compression::{Call, Compressions};
use crate::domain::{Domain, Hash};
use crate::field::F;
use crate::name;
use crate::par;
use crate::slots::SLOTS_HEIGHT;

/// The flags of a hash of one block that's all there is.
const ALONE: u32 = KEYED_HASH | CHUNK_START | CHUNK_END | ROOT;

/// One of the state's trees, as the table has it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tree {
	/// Its levels: a row each, of a change.
	pub levels: usize,
	/// The domain its nodes are hashed in.
	pub node: Domain,
	/// The kind of what asks a change of it, and of its thread.
	pub change: u32,
	pub thread: u32,
}

/// The names' and the blocks' slots'.
pub const NAMES: Tree = Tree {
	levels: name::HEIGHT as usize,
	node: Domain::NamesNode,
	change: NAME_CHANGE,
	thread: ask::NAMES,
};
pub const SLOTS: Tree = Tree {
	levels: SLOTS_HEIGHT as usize,
	node: Domain::SlotsNode,
	change: SLOT_CHANGE,
	thread: ask::SLOTS,
};

/// Where the words are that the prover gives, all at the start of a row in
/// this order: of them, what the row after reads.
mod at {
	/// Masks, each all ones or nothing: whether the row is in use, is a
	/// change's first, is its last, and whether the nodes from below are
	/// the second of the two.
	pub const ON: usize = 0;
	pub const FIRST: usize = 1;
	pub const LAST: usize = 2;
	pub const SIDE: usize = 3;
	pub const MASKS: usize = 4;
	/// The height; and the change's number in the thread, at its last row.
	pub const HEIGHT: usize = 4;
	pub const NUMBER: usize = 5;
	/// The place, what's left of it and what's left above this level: four
	/// words each, the lowest first.
	pub const PLACE: usize = 6;
	pub const LEFT: usize = 10;
	pub const UP: usize = 14;
	/// The nodes from below, of the leaf before and of the leaf after, eight
	/// words each; the node beside them; and what each way's hash is given.
	pub const NODES: usize = 18;
	pub const BESIDE: usize = 34;
	pub const GIVEN: usize = 42;
	pub const FREE: usize = 58;
}

/// What a row computes, as it is run: the first of the words that turn each
/// way's two nodes into the block hashed; and the first word of what it asks
/// for, of the change it receives, and of the roots it receives and sends.
/// Each one's words are one after another.
struct Row<V> {
	turns: V,
	head: V,
	asked: V,
	before: V,
	after: V,
}

/// A row of a change of `tree`, written once.
fn row<C: Ctx>(c: &mut C, tree: &Tree) -> Row<C::V> {
	let free: [C::V; at::FREE] = std::array::from_fn(|_| c.free());
	let w = |at: usize| free[at].clone();
	let (on, first, last, side) = (w(at::ON), w(at::FIRST), w(at::LAST), w(at::SIDE));
	let (height, number) = (w(at::HEIGHT), w(at::NUMBER));
	let words = |from: usize, count: usize| &free[from..from + count];
	let (place, left, up) = (words(at::PLACE, 4), words(at::LEFT, 4), words(at::UP, 4));
	let nodes = [words(at::NODES, 8), words(at::NODES + 8, 8)];
	let beside = words(at::BESIDE, 8);
	let given = [words(at::GIVEN, 8), words(at::GIVEN + 8, 8)];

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

	// Each mask is one bit in every place. A row not in use is nothing.
	for mask in &free[..at::MASKS] {
		let turned = c.rotr(mask, 1);
		let uneven = c.xor(mask, &turned);
		c.zero(&uneven);
	}
	let off = not(c, &on);
	for word in &free[1..] {
		c.disjoint(word, &off);
	}
	// A row in use that isn't a change's first goes on from the row before:
	// which is in use, and isn't a change's last. And a row after one in use
	// that isn't a last goes on from it.
	let goes = c.xor(&on, &first);
	let before_on = before(c, at::ON);
	let before_off = not(c, &before_on);
	c.disjoint(&goes, &before_off);
	let before_last = before(c, at::LAST);
	c.disjoint(&goes, &before_last);
	let unfinished = c.xor(&before_on, &before_last);
	let stops = not(c, &goes);
	c.disjoint(&unfinished, &stops);

	// The same position all through a change.
	for (word, own) in place.iter().enumerate() {
		same(c, own, at::PLACE + word, &goes);
	}
	// The height: one at first, one more each row, and the tree's at the
	// last.
	held(c, &height, &one, &first);
	let was = before(c, at::HEIGHT);
	let next = c.add(&was, &one);
	held(c, &height, &next, &goes);
	let levels = c.constant(tree.levels as u32);
	held(c, &height, &levels, &last);
	// What's left of the position: all of it at first, and then what the row
	// before had above its lowest bit, which is the side. Nothing is left
	// above the last.
	for (word, own) in left.iter().enumerate() {
		held(c, own, &place[word], &first);
		same(c, own, at::UP + word, &goes);
	}
	let turned: [C::V; 4] = std::array::from_fn(|word| c.rotr(&left[word], 1));
	let (low, high) = (c.constant(!0 >> 1), c.constant(1 << 31));
	for word in 0..4 {
		held(c, &up[word], &turned[word], &low);
		match turned.get(word + 1) {
			Some(above) => held(c, &up[word], above, &high),
			None => c.disjoint(&up[word], &high),
		}
	}
	held(c, &side, &left[0], &one);
	for word in up {
		c.disjoint(word, &last);
	}
	// The nodes from below: the leaves at first, which are said, and then
	// what the row before was given.
	for (way, own) in nodes.iter().enumerate() {
		for (word, node) in own.iter().enumerate() {
			same(c, node, at::GIVEN + 8 * way + word, &goes);
		}
	}
	// The two hashed, in their order, with the same node beside both: what
	// turns them is the two added, where the one from below is the second.
	// The block is the node from below and the one beside, each with that
	// added.
	let turns: [[C::V; 8]; 2] = std::array::from_fn(|way| {
		std::array::from_fn(|word| {
			let both = c.xor(&nodes[way][word], &beside[word]);
			c.and(&side, &both)
		})
	});
	// The number is the last row's.
	let not_last = not(c, &last);
	c.disjoint(&number, &not_last);
	let next = c.add(&number, &one);

	// What's asked: the kind, 64 bytes and the flags, and the key's word; or
	// nothing.
	let masked = |c: &mut C, mask: &C::V, value: u32| {
		let value = c.constant(value);
		c.and(mask, &value)
	};
	let head = masked(c, &on, COMPRESSION);
	masked(c, &on, 64);
	masked(c, &on, ALONE);
	masked(c, &on, tree.node as u32);
	// What the first row receives: the change.
	let asked = masked(c, &first, tree.change);
	for word in place.iter().chain(nodes[0]).chain(nodes[1]) {
		c.and(&first, word);
	}
	// What the last receives, and sends: the roots, numbered.
	let received = masked(c, &last, tree.thread);
	c.and(&last, &number);
	for word in given[0] {
		c.and(&last, word);
	}
	let sent = masked(c, &last, tree.thread);
	c.and(&last, &next);
	for word in given[1] {
		c.and(&last, word);
	}
	Row {
		turns: turns[0][0].clone(),
		head,
		asked,
		before: received,
		after: sent,
	}
}

/// The table's circuit, for `tree`. Allocates: made once.
pub fn circuit(tree: &Tree) -> Circuit {
	let mut symbolic = Symbolic::new();
	let made = row(&mut symbolic, tree);
	let words = |word: usize, count: usize| Sum::of(Source::Row, word, count);
	let four = |word: usize| words(word, 4);
	let (turns, head) = (symbolic.place(&made.turns), symbolic.place(&made.head));
	for way in 0..2 {
		let (node, turn, given) = (at::NODES + 8 * way, turns + 8 * way, at::GIVEN + 8 * way);
		let turned = |from: usize, half: usize| four(from + half).plus(&four(turn + half));
		symbolic.send(ask::compression(
			words(head, 3),
			[words(head + 3, 1), Sum::constant(F::ZERO)],
			[
				turned(node, 0),
				turned(node, 4),
				turned(at::BESIDE, 0),
				turned(at::BESIDE, 4),
			],
			[four(given), four(given + 4)],
		));
	}
	let asked = symbolic.place(&made.asked);
	symbolic.receive(ask::change(
		words(asked, 4),
		words(asked + 4, 1),
		[four(asked + 5), four(asked + 9)],
		[four(asked + 13), four(asked + 17)],
	));
	let before = symbolic.place(&made.before);
	symbolic.receive(ask::state(
		words(before, 2),
		[four(before + 2), four(before + 6)],
	));
	let after = symbolic.place(&made.after);
	symbolic.send(ask::state(
		words(after, 2),
		[four(after + 2), four(after + 6)],
	));
	symbolic.finish(0, 0)
}

/// A hash as eight words, the lowest byte of each first.
fn words(hash: &Hash) -> [u32; 8] {
	std::array::from_fn(|at| u32::from_le_bytes(std::array::from_fn(|i| hash[4 * at + i])))
}

/// Eight words as a hash.
fn hash(words: &[u32; 8]) -> Hash {
	let mut hash = [0; 32];
	for (four, word) in hash.as_chunks_mut::<4>().0.iter_mut().zip(words) {
		*four = word.to_le_bytes();
	}
	hash
}

fn element(words: &[u32]) -> F {
	let whole = words.iter().rev();
	F(whole.fold(0, |whole, word| whole << 32 | u128::from(*word)))
}

/// A place as four words, the lowest first.
fn place_words(place: u128) -> [u32; 4] {
	std::array::from_fn(|word| (place >> (32 * word)) as u32)
}

/// The list that says a change of `tree` at `place`, from `before` to
/// `after`, as it's asked for on the bus.
pub fn asked_of(tree: &Tree, place: u128, before: &Hash, after: &Hash) -> [F; 6] {
	let (before, after, place) = (words(before), words(after), place_words(place));
	[
		element(&[tree.change, place[0], place[1], place[2]]),
		element(&place[3..]),
		element(&before[..4]),
		element(&before[4..]),
		element(&after[..4]),
		element(&after[4..]),
	]
}

/// The list that says `tree`'s root is `root` after `number` changes, as it
/// is on the bus.
pub fn thread(tree: &Tree, number: u32, root: &Hash) -> [F; 3] {
	let root = words(root);
	[
		element(&[tree.thread, number]),
		element(&root[..4]),
		element(&root[4..]),
	]
}

/// The changes of a proof, as they're gathered: each is a row of the table
/// for each level.
#[derive(Clone, Debug)]
pub struct Changes {
	/// The tree they're of.
	tree: Tree,
	/// For each row, the words of it the prover gives.
	rows: Vec<[u32; at::FREE]>,
	/// The fewest rows the table is to have, as a power of two.
	least: usize,
}

impl Changes {
	/// Room for `changes` changes of `tree`. Allocates: made once.
	pub fn with_room(tree: Tree, changes: usize) -> Self {
		Self {
			tree,
			rows: Vec::with_capacity(changes * tree.levels),
			least: 0,
		}
	}

	/// None, and no fewest rows: the room is kept.
	pub fn clear(&mut self) {
		self.rows.clear();
		self.least = 0;
	}

	/// The levels of a change of its tree.
	pub fn levels(&self) -> usize {
		self.tree.levels
	}

	/// How many rows are in use.
	pub fn len(&self) -> usize {
		self.rows.len()
	}

	/// Whether none is.
	pub fn is_empty(&self) -> bool {
		self.rows.is_empty()
	}

	/// How many changes they are of: the number of the next in the thread.
	pub fn count(&self) -> u32 {
		(self.rows.len() / self.tree.levels) as u32
	}

	/// One more change, the `number`th of the thread: at `place`, the leaf
	/// `leaves[0]` becoming `leaves[1]`, with `path` the nodes beside its way
	/// up, as many as the tree has levels, from the lowest. The compressions it
	/// asks for are put with `asked`. The roots before and after are given.
	pub fn push(
		&mut self,
		place: u128,
		leaves: [Hash; 2],
		number: u32,
		path: &[Hash],
		asked: &mut Compressions,
	) -> [Hash; 2] {
		let levels = self.tree.levels;
		assert!(
			place >> levels == 0 && path.len() == levels,
			"a position past the tree's places"
		);
		assert!(
			self.rows.len() + levels <= self.rows.capacity(),
			"more changes than there's room for"
		);
		let key = [self.tree.node as u32, 0, 0, 0, 0, 0, 0, 0];
		let mut nodes = leaves.each_ref().map(words);
		for (at, beside) in path.iter().enumerate() {
			let left = place >> at;
			let (side, last, beside) = (left & 1 == 1, at + 1 == levels, words(beside));
			let mask = |set: bool| if set { !0 } else { 0 };
			let mut free = [0; at::FREE];
			for (own, set) in free.iter_mut().zip([true, at == 0, last, side]) {
				*own = mask(set);
			}
			free[at::HEIGHT] = at as u32 + 1;
			free[at::NUMBER] = if last { number } else { 0 };
			free[at::PLACE..][..4].copy_from_slice(&place_words(place));
			free[at::LEFT..][..4].copy_from_slice(&place_words(left));
			free[at::UP..][..4].copy_from_slice(&place_words(left >> 1));
			free[at::BESIDE..][..8].copy_from_slice(&beside);
			for (way, node) in nodes.iter_mut().enumerate() {
				let (low, high) = if side {
					(beside, *node)
				} else {
					(*node, beside)
				};
				let mut block = [0; 16];
				block[..8].copy_from_slice(&low);
				block[8..].copy_from_slice(&high);
				let given = asked.push(Call {
					cv: key,
					block,
					len: 64,
					flags: ALONE,
					counter: 0,
				});
				free[at::NODES + 8 * way..][..8].copy_from_slice(node);
				free[at::GIVEN + 8 * way..][..8].copy_from_slice(&given);
				*node = given;
			}
			self.rows.push(free);
		}
		nodes.map(|node| hash(&node))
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
				row(&mut concrete, &self.tree);
				concrete.finish();
			}
		});
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::argument::{Proof, Prover, Stated, Verifier};
	use crate::ask::CHANGE;
	use crate::circuit::{Table, balanced};
	use crate::commit::Params;
	use crate::compression;
	use crate::domain;
	use crate::logic::{Change, EMPTY};
	use crate::shared::LEVELS;
	use crate::state_tree::Output;
	use crate::state_tree::tests::{Model, hash_of, output};
	use crate::test_support::{FuzzRng, allocations_during};
	use crate::transcript::Transcript;
	use std::collections::BTreeMap;
	use std::sync::OnceLock;

	/// A tree as high as the outputs', whose nodes are hashed as theirs: so
	/// that a model of the state gives its roots and its paths.
	const OUTPUTS: Tree = Tree {
		levels: LEVELS,
		node: Domain::StateNode,
		change: CHANGE,
		thread: STATE,
	};
	const STATE: u32 = 1 << 6;

	/// The list that says `change`, as whoever asks for it has it.
	fn asked(change: &Change) -> [F; 6] {
		let place = change.position.into();
		asked_of(&OUTPUTS, place, &change.before, &change.after)
	}

	/// The list that says the root is `root` after `number` changes.
	fn state(number: u32, root: &Hash) -> [F; 3] {
		thread(&OUTPUTS, number, root)
	}

	/// `change` pushed, the `number`th.
	fn push(
		changes: &mut Changes,
		change: &Change,
		number: u32,
		path: &[Hash; LEVELS],
		asked: &mut Compressions,
	) -> [Hash; 2] {
		let leaves = [change.before, change.after];
		changes.push(change.position.into(), leaves, number, path, asked)
	}

	fn shared() -> &'static Circuit {
		static CIRCUIT: OnceLock<Circuit> = OnceLock::new();
		CIRCUIT.get_or_init(|| circuit(&OUTPUTS))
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

	fn leaf(output: &Output) -> Hash {
		domain::hash(Domain::Output, &[output])
	}

	/// The hash of the part of `model`'s tree at `base`, of `height`.
	fn node(model: &Model, base: u64, height: usize, empty: &[Hash; LEVELS + 1]) -> Hash {
		if model.range(base..base + (1 << height)).next().is_none() {
			return empty[height];
		}
		if height == 0 {
			return leaf(&model[&base]);
		}
		let half = 1 << (height - 1);
		let low = node(model, base, height - 1, empty);
		let high = node(model, base + half, height - 1, empty);
		domain::hash(Domain::StateNode, &[&low, &high])
	}

	/// The nodes beside the way up from `position`.
	fn path(model: &Model, position: u64) -> [Hash; LEVELS] {
		let mut empty = [EMPTY; LEVELS + 1];
		for height in 1..=LEVELS {
			let below = empty[height - 1];
			empty[height] = domain::hash(Domain::StateNode, &[&below, &below]);
		}
		std::array::from_fn(|at| node(model, ((position >> at) ^ 1) << at, at, &empty))
	}

	/// What's there to begin with.
	fn model() -> Model {
		[3, 64, 1 << 40 | 5, (1 << 41) - 1]
			.into_iter()
			.map(|position| (position, output(position)))
			.collect()
	}

	/// Takes away the output at `position`, or puts one there.
	fn change(model: &mut Model, position: u64) -> Change {
		match model.remove(&position) {
			Some(there) => Change {
				position,
				before: leaf(&there),
				after: EMPTY,
			},
			None => {
				let put = output(position + 1000);
				model.insert(position, put);
				Change {
					position,
					before: EMPTY,
					after: leaf(&put),
				}
			}
		}
	}

	/// The changes at `positions`, made in that order: each with its path,
	/// and the roots each comes between.
	struct Made {
		changes: Vec<(Change, [Hash; LEVELS])>,
		roots: Vec<Hash>,
	}

	fn made(positions: &[u64]) -> Made {
		let mut model = model();
		let mut made = Made {
			changes: Vec::new(),
			roots: vec![hash_of(&model)],
		};
		for &position in positions {
			let path = path(&model, position);
			made.changes.push((change(&mut model, position), path));
			made.roots.push(hash_of(&model));
		}
		made
	}

	/// Some of each sort: taken away and put, at the lowest and the highest
	/// places, where the tree is empty and where it isn't.
	const POSITIONS: [u64; 5] = [3, 100, (1 << 41) - 1, 0, 1 << 40 | 4];

	fn gathered(made: &Made) -> (Changes, Compressions) {
		let count = made.changes.len();
		let mut changes = Changes::with_room(OUTPUTS, count);
		let mut asked = Compressions::with_room(count * 2 * LEVELS);
		for (number, (change, path)) in made.changes.iter().enumerate() {
			push(&mut changes, change, number as u32, path, &mut asked);
		}
		(changes, asked)
	}

	fn rows_of(changes: &Changes) -> Vec<u32> {
		let mut words = vec![0; (1 << shared().log_cols) << changes.log_rows()];
		changes.rows(shared(), &mut words);
		words
	}

	fn hashed(asked: &Compressions) -> Vec<u32> {
		let mut words = vec![0; (1 << hashing().log_cols) << asked.log_rows()];
		asked.rows(hashing(), &mut words);
		words
	}

	/// A table that asks for changes and begins and ends the thread: each
	/// row a change's list, and the first the root sent and the root
	/// received; nothing said of its words.
	fn asker() -> Circuit {
		let mut symbolic = Symbolic::new();
		let first = symbolic.free();
		for _ in 1..39 {
			symbolic.free();
		}
		let at = symbolic.place(&first);
		let words = |from: usize, count: usize| Sum::of(Source::Row, at + from, count);
		let four = |from: usize| words(from, 4);
		symbolic.send(ask::change(
			words(0, 3),
			Sum::constant(F::ZERO),
			[four(3), four(7)],
			[four(11), four(15)],
		));
		symbolic.send(ask::state(words(19, 2), [four(21), four(25)]));
		symbolic.receive(ask::state(words(29, 2), [four(31), four(35)]));
		symbolic.finish(0, 0)
	}

	/// Its rows, for `changes`, from the root `from` to the root `to` after
	/// `count` changes.
	fn asking(
		circuit: &Circuit,
		changes: &[Change],
		(from, to): (&Hash, &Hash),
		count: u32,
	) -> Vec<u32> {
		let cols = 1usize << circuit.log_cols;
		let mut words = vec![0u32; cols * changes.len().next_power_of_two()];
		for (change, row) in changes.iter().zip(words.chunks_exact_mut(cols)) {
			let mut own = vec![
				CHANGE,
				change.position as u32,
				(change.position >> 32) as u32,
			];
			own.extend(super::words(&change.before));
			own.extend(super::words(&change.after));
			row[..19].copy_from_slice(&own);
		}
		let mut ends = vec![STATE, 0];
		ends.extend(super::words(from));
		ends.extend([STATE, count]);
		ends.extend(super::words(to));
		words[19..39].copy_from_slice(&ends);
		words
	}

	/// The lists row `row` sends and receives, all zeros or not.
	fn lists(table: &Table, row: usize) -> Vec<Vec<F>> {
		let word = table.at(row);
		let circuit = table.circuit;
		let all = circuit.sends.iter().chain(&circuit.receives);
		all.map(|list| list.iter().map(|sum| sum.value(word)).collect())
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
			row(&mut concrete, &OUTPUTS);
			concrete.finish();
		}
	}

	/// The root of a tree of `tree`'s with the leaves `leaves`, and the
	/// nodes beside the way up from `place`.
	fn root_and_path(tree: &Tree, leaves: &BTreeMap<u128, Hash>, place: u128) -> (Hash, Vec<Hash>) {
		let mut empty = vec![EMPTY];
		for height in 1..=tree.levels {
			let below = empty[height - 1];
			empty.push(domain::hash(tree.node, &[&below, &below]));
		}
		fn node(
			tree: &Tree,
			leaves: &BTreeMap<u128, Hash>,
			base: u128,
			height: usize,
			empty: &[Hash],
		) -> Hash {
			let end = base + (1u128 << height);
			if leaves.range(base..end).next().is_none() {
				return empty[height];
			}
			if height == 0 {
				return leaves[&base];
			}
			let half = 1u128 << (height - 1);
			let low = node(tree, leaves, base, height - 1, empty);
			let high = node(tree, leaves, base + half, height - 1, empty);
			domain::hash(tree.node, &[&low, &high])
		}
		let path = (0..tree.levels)
			.map(|at| node(tree, leaves, ((place >> at) ^ 1) << at, at, &empty))
			.collect();
		(node(tree, leaves, 0, tree.levels, &empty), path)
	}

	/// The trees of names and of slots, as the outputs': each change from
	/// the root before to the root after, its own kind and thread, rows that
	/// hold, and with whoever asks, what's sent is what's received.
	#[test]
	fn the_trees_of_names_and_slots() {
		use crate::names::NamesTree;
		use crate::slots::SlotsTree;
		assert_eq!(
			root_and_path(&NAMES, &BTreeMap::new(), 0).0,
			NamesTree::new().empty(name::HEIGHT)
		);
		assert_eq!(
			root_and_path(&SLOTS, &BTreeMap::new(), 0).0,
			SlotsTree::new().empty(SLOTS_HEIGHT)
		);
		for (tree, places) in [
			(NAMES, [5u128, u128::MAX >> 1, 1 << 100 | 3, 5]),
			(SLOTS, [0, 65_535, 17, 65_535]),
		] {
			let circuit = circuit(&tree);
			let mut leaves = BTreeMap::new();
			let mut changes = Changes::with_room(tree, places.len());
			let mut asked = Compressions::with_room(places.len() * 2 * tree.levels);
			let mut lists = Vec::new();
			let first = root_and_path(&tree, &leaves, 0).0;
			let mut root = first;
			for (number, place) in places.into_iter().enumerate() {
				let (before, path) = root_and_path(&tree, &leaves, place);
				assert_eq!(before, root);
				let was = leaves.get(&place).copied().unwrap_or(EMPTY);
				let now = [number as u8 + 1; 32];
				leaves.insert(place, now);
				let ends = changes.push(place, [was, now], number as u32, &path, &mut asked);
				root = root_and_path(&tree, &leaves, place).0;
				assert_eq!(ends, [before, root]);
				lists.push(asked_of(&tree, place, &was, &now).to_vec());
				lists.push(thread(&tree, number as u32, &before).to_vec());
			}
			assert_eq!(changes.len(), places.len() * tree.levels);
			let mut words = vec![0; (1 << circuit.log_cols) << changes.log_rows()];
			changes.rows(&circuit, &mut words);
			let table = table(&circuit, &words);
			assert_eq!(table.broken(), None);
			assert_eq!(table.traffic().1, lists);
			// Its last sends the root the changes leave.
			let sent = table.traffic().0;
			let count = places.len() as u32;
			assert_eq!(sent.last().unwrap(), &thread(&tree, count, &root).to_vec());
		}
		// A place past the tree's.
		let mut changes = Changes::with_room(SLOTS, 1);
		let mut asked = Compressions::with_room(2 * SLOTS.levels);
		let path = [EMPTY; SLOTS_HEIGHT as usize];
		let past = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
			changes.push(1 << SLOTS_HEIGHT, [EMPTY; 2], 0, &path, &mut asked)
		}));
		assert!(past.is_err());
	}

	#[test]
	fn the_circuit() {
		let circuit = shared();
		assert_eq!((circuit.log_cols, circuit.program_cols), (7, 0));
		assert_eq!(circuit.constraints.len(), 172);
		assert!(circuit.muls.is_empty() && circuit.public_sends.is_empty());
		let lens = |lists: &[Vec<Sum>]| lists.iter().map(Vec::len).collect::<Vec<_>>();
		assert_eq!(lens(&circuit.sends), [9, 9, 3]);
		assert_eq!(lens(&circuit.receives), [6, 3]);
	}

	#[test]
	fn the_roots_are_the_state_trees() {
		// Each change goes from the root of the state before it to the root
		// after: two compressions a level.
		let made = made(&POSITIONS);
		for (at, (change, path)) in made.changes.iter().enumerate() {
			let mut changes = Changes::with_room(OUTPUTS, 1);
			let mut asked = Compressions::with_room(2 * LEVELS);
			let roots = push(&mut changes, change, 0, path, &mut asked);
			assert_eq!(roots, [made.roots[at], made.roots[at + 1]], "{at}");
			assert_eq!((asked.len(), changes.len()), (2 * LEVELS, LEVELS));
			assert!(!changes.is_empty());
		}
	}

	#[test]
	fn the_rows_hold() {
		// What they ask is what was asked, and what they say is each change
		// and the roots it comes between.
		let made = made(&POSITIONS);
		let (changes, asked) = gathered(&made);
		let words = rows_of(&changes);
		let table = table(shared(), &words);
		assert_eq!(table.broken(), None);
		let (sent, received) = table.traffic();
		let mut expected: Vec<Vec<F>> = asked
			.calls()
			.iter()
			.map(|call| call.said().to_vec())
			.collect();
		for (number, root) in made.roots.iter().enumerate().skip(1) {
			// After the two compressions of each level of the change.
			let at = 2 * LEVELS * number + number - 1;
			expected.insert(at, state(number as u32, root).to_vec());
		}
		assert_eq!(sent, expected);
		let mut expected = Vec::new();
		for (number, (change, _)) in made.changes.iter().enumerate() {
			expected.push(self::asked(change).to_vec());
			expected.push(state(number as u32, &made.roots[number]).to_vec());
		}
		assert_eq!(received, expected);
	}

	#[test]
	fn asked_and_asking() {
		// With whoever asks for the changes and begins and ends the thread,
		// and the table that hashes: what's sent is what's received. And not
		// with a change other than it is, a root other than the last, a
		// change left out, or a hash said to give what it doesn't.
		let made = made(&POSITIONS);
		let (changes, asked) = gathered(&made);
		let (asker, words, done) = (asker(), rows_of(&changes), hashed(&asked));
		let own: Vec<Change> = made.changes.iter().map(|(change, _)| *change).collect();
		let ends = (&made.roots[0], &made.roots[5]);
		let asking = asking(&asker, &own, ends, 5);
		let tables = |asking: &[u32], words: &[u32], done: &[u32]| {
			balanced(&[
				table(&asker, asking),
				table(shared(), words),
				table(hashing(), done),
			])
		};
		assert!(tables(&asking, &words, &done));
		for word in [1, 2, 3, 18, 21, 30, 38] {
			let mut wrong = asking.clone();
			wrong[word] ^= 1;
			assert!(!tables(&wrong, &words, &done), "word {word}");
		}
		let fewer = super::tests::asking(&asker, &own[..4], (&made.roots[0], &made.roots[4]), 4);
		assert!(!tables(&fewer, &words, &done));
		let mut calls = asked.calls().to_vec();
		calls[50].block[1] ^= 1;
		let mut other = Compressions::with_room(calls.len());
		for call in calls {
			other.push(call);
		}
		assert!(!tables(&asking, &words, &hashed(&other)));
	}

	#[test]
	fn in_any_order() {
		// The same changes made in another order: roots between them of
		// other states, and the same at the ends.
		let mut order = POSITIONS;
		order.reverse();
		let made = made(&order);
		let first = self::made(&POSITIONS);
		assert_eq!(
			(made.roots[0], made.roots[5]),
			(first.roots[0], first.roots[5])
		);
		assert_ne!(made.roots[1..5], first.roots[1..5]);
		let (changes, asked) = gathered(&made);
		let asker = asker();
		let own: Vec<Change> = first.changes.iter().map(|(change, _)| *change).collect();
		let asking = asking(&asker, &own, (&first.roots[0], &first.roots[5]), 5);
		assert!(balanced(&[
			table(&asker, &asking),
			table(shared(), &rows_of(&changes)),
			table(hashing(), &hashed(&asked)),
		]));
	}

	#[test]
	fn nothing_is_spent_that_isnt_there_or_twice() {
		// A leaf taken away where there's none, or that's other than what's
		// there, or taken twice; and one put where there's one: none comes to
		// the root the change before left.
		let mut model = model();
		let taken = |position: u64, of: u64| Change {
			position,
			before: leaf(&output(of)),
			after: EMPTY,
		};
		let put = Change {
			position: 64,
			before: EMPTY,
			after: leaf(&output(9)),
		};
		let mut wrong = Vec::new();
		for change in [taken(7, 7), taken(3, 4), put] {
			wrong.push((change, path(&model, change.position), hash_of(&model)));
		}
		// The second of two that take the same leaf.
		let spent = change(&mut model, 3);
		wrong.push((spent, path(&model, 3), hash_of(&model)));
		for (change, beside, root) in &wrong {
			let mut changes = Changes::with_room(OUTPUTS, 1);
			let mut asked = Compressions::with_room(2 * LEVELS);
			let [before, _] = push(&mut changes, change, 0, beside, &mut asked);
			assert_ne!(before, *root, "{change:?}");
		}
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_proven_with_whoever_asks() {
		let made = made(&POSITIONS[..2]);
		let (changes, asked) = gathered(&made);
		let (asker, words, done) = (asker(), rows_of(&changes), hashed(&asked));
		let own: Vec<Change> = made.changes.iter().map(|(change, _)| *change).collect();
		let asking = asking(&asker, &own, (&made.roots[0], &made.roots[2]), 2);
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
			let mut transcript = Transcript::new(b"changes");
			Prover::new(&template, &stated).prove(&tables, None, &mut transcript, &mut proof);
			let mut transcript = Transcript::new(b"changes");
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
		// A bit of any word the prover gives, at rows of each sort, changed,
		// and the row and the one after made again: one of them doesn't hold,
		// or what one of them asks or says isn't what it was.
		let made = made(&[1 << 40 | 5, 2]);
		let (changes, _) = gathered(&made);
		let words = rows_of(&changes);
		let mut rng = FuzzRng::new(41);
		for row in [0, 1, 2, 20, 31, 32, 33, 39, 40, 41, 42, 81, 82] {
			let before = lists(&table(shared(), &words), row);
			let after = lists(&table(shared(), &words), row + 1);
			for word in 0..at::FREE {
				let mut free = changes.rows.clone();
				if free.len() <= row {
					free.resize(row + 1, [0; at::FREE]);
				}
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
		// What's left above each level is what's left of the position moved
		// down a bit: none of its bits is another, in either word.
		let made = made(&[(1 << 41) - 1]);
		let (changes, _) = gathered(&made);
		let words = rows_of(&changes);
		for row in 0..LEVELS {
			for (word, bit) in (0..2).flat_map(|word| (0..32).map(move |bit| (word, bit))) {
				let mut free = changes.rows.clone();
				free[row][at::UP + word] ^= 1 << bit;
				let mut changed = words.clone();
				remade(&free, &mut changed, &[row]);
				assert!(
					table(shared(), &changed).broken_at(row).is_some(),
					"{row} {word} {bit}"
				);
			}
		}
	}

	#[test]
	fn a_change_cut_short_or_gone_on_isnt_one() {
		let made = made(&[3]);
		let (changes, _) = gathered(&made);
		let words = rows_of(&changes);
		// A row the last where it isn't: not at the tree's height.
		let mut free = changes.rows.clone();
		free[5][at::LAST] = !0;
		free[5][at::NUMBER] = 0;
		let mut changed = words.clone();
		remade(&free, &mut changed, &[5]);
		assert!(table(shared(), &changed).broken_at(5).is_some());
		// One that stops, the rest of it not in use.
		let mut free = changes.rows.clone();
		free.truncate(20);
		let mut changed = words.clone();
		remade(&free, &mut changed, &[20]);
		assert!(table(shared(), &changed).broken_at(20).is_some());
		// And a row after the last, as if it went on.
		let mut free = changes.rows.clone();
		let mut more = free[30];
		more[at::FIRST] = 0;
		free.push(more);
		let mut changed = words.clone();
		remade(&free, &mut changed, &[LEVELS]);
		assert!(table(shared(), &changed).broken_at(LEVELS).is_some());
	}

	#[test]
	fn a_row_not_in_use_says_nothing() {
		let (mut changes, _) = gathered(&made(&[3]));
		let words = rows_of(&changes);
		let table = table(shared(), &words);
		assert_eq!(table.rows(), 64);
		for row in LEVELS..64 {
			assert!(lists(&table, row).iter().flatten().all(|e| *e == F::ZERO));
		}
		changes.at_least(7);
		assert_eq!(changes.log_rows(), 7);
	}

	#[test]
	fn on_threads_the_rows_are_made() {
		// Rows enough to be divided among the threads: each as made one after
		// another.
		crate::par::tests::started();
		let positions: Vec<u64> = (0..12).map(|at| at * 1000 + 7).collect();
		let (changes, _) = gathered(&made(&positions));
		let words = rows_of(&changes);
		let mut alone = vec![0; words.len()];
		let rows: Vec<usize> = (0..1 << changes.log_rows()).collect();
		remade(&changes.rows, &mut alone, &rows);
		assert!(words == alone);
		assert_eq!(table(shared(), &words).broken(), None);
	}

	#[test]
	fn nothing_allocates() {
		let made = made(&[3]);
		let (change, path) = &made.changes[0];
		let mut changes = Changes::with_room(OUTPUTS, 1);
		let mut asked = Compressions::with_room(2 * LEVELS);
		let mut words = vec![0; (1 << shared().log_cols) << 6];
		let n = allocations_during(|| {
			push(&mut changes, change, 0, path, &mut asked);
			changes.rows(shared(), &mut words);
			changes.clear();
			asked.clear();
		});
		assert_eq!(n, 0);
		assert!(changes.is_empty() && asked.is_empty());
		assert_eq!(table(shared(), &words).traffic().1.len(), 2);
	}

	#[test]
	#[should_panic(expected = "a position past the tree's places")]
	fn a_position_past_the_tree() {
		let change = Change {
			position: 1 << LEVELS,
			before: EMPTY,
			after: [1; 32],
		};
		let mut asked = Compressions::with_room(2 * LEVELS);
		let mut changes = Changes::with_room(OUTPUTS, 1);
		push(&mut changes, &change, 0, &[EMPTY; LEVELS], &mut asked);
	}

	#[test]
	#[should_panic(expected = "more changes than there's room for")]
	fn more_than_there_is_room_for() {
		let made = made(&[3, 4]);
		let mut changes = Changes::with_room(OUTPUTS, 1);
		let mut asked = Compressions::with_room(4 * LEVELS);
		for (change, path) in &made.changes {
			push(&mut changes, change, 0, path, &mut asked);
		}
	}

	#[test]
	#[should_panic(expected = "rows of another number")]
	fn rows_of_another_number() {
		let (changes, _) = gathered(&made(&[3]));
		changes.rows(shared(), &mut [0; 128]);
	}
}
