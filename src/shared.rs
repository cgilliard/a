//! Changes of the tree of outputs, as a table: all that a proof's items take
//! away and put ([`crate::logic::Change`]), up the tree together to the root
//! before and the root after. It's done for whoever asks ([`crate::ask`]),
//! and asks in its turn: every hash is the compression table's to make
//! ([`crate::compression`]).
//!
//! # A row
//!
//! A node of the tree that changes, whichever of the outputs below it do: so
//! what the ways up of many have in common is there once. It has the two
//! nodes under it, each as it was and as it is, and asks for the two hashes.
//! Of the two under it, one or both change, which the row says. One that
//! doesn't is the same before and after.
//!
//! The row receives, for each of the two that changes, the list that says so:
//! the place, how high it is, and what's there before and after. The row
//! sends the same of itself. At the lowest level, what's received is what an
//! input or output asks. At the top, what's sent is the root's change, and
//! whoever begins the block's changes and ends them receives it
//! ([`crate::block`], [`crate::part`]).
//!
//! # Why it holds
//!
//! Every list sent is received once. What an item asks for is received by a
//! row over it, whose own is received by the row over that, up to the root,
//! of which one change is received. So each change asked for is under the
//! root, and nothing changes that wasn't asked for: a node said to change is
//! one that a row, or an item, sent. A node beside is the same before and
//! after. The hashes hold the nodes to the root before and to the root after,
//! so a leaf taken away was there, and one put finds its place empty. The
//! same place asked for twice is two lists, which take two rows over it, and
//! so on to two of the root.
//!
//! Rows are in no order, and none looks at another.
//!
//! # From higher up
//!
//! The lowest levels from a coin may have been climbed before, by a proof that
//! says what node they come to ([`crate::coin_climb`]). Then what's asked is the
//! change of that node, as high as it is, and the rows go on from there. It's as
//! good only while the node is what it was, and nothing else under it changes
//! with it: otherwise the coin's own change is asked, and its way up is the
//! rows' like any other's ([`Shared::climbed`]).
//!
//! # A row that's still
//!
//! It says a node is what it was, with no hash: true of any node. Where a
//! proof's items change no output, the root's is one.
//!
//! # A row that's not in use
//!
//! It says it's not, and then it's nothing: what it would ask for or say is
//! nothing too.
//!
//! # Memory
//!
//! The circuit is made once, as the node starts. The changes are gathered,
//! and the rows made of them, into room taken once ([`Shared::with_room`]).
//! After setup, nothing allocates.

use crate::ask::{self, CHANGE, COMPRESSION};
use crate::blake3::{CHUNK_END, CHUNK_START, KEYED_HASH, ROOT};
use crate::block::words_of;
use crate::circuit::{Circuit, Concrete, Ctx, Source, Sum, Symbolic};
use crate::compression::{Call, Compressions};
use crate::domain::{self, Domain, Hash};
use crate::field::F;
use crate::list::Climbed;
use crate::logic::{Change, EMPTY};
use crate::par;
use crate::state_tree::HEIGHT;

/// The flags of a hash of one block that's all there is.
const ALONE: u32 = KEYED_HASH | CHUNK_START | CHUNK_END | ROOT;

/// The levels of the tree: how high its root is.
pub const LEVELS: usize = HEIGHT as usize;

/// Where the words the prover gives are, in a row.
mod at {
	/// Masks, each all ones or nothing: whether the row is in use, whether
	/// the first of the two nodes under it changes, whether the second does,
	/// and whether the row is still.
	pub const ON: usize = 0;
	pub const CHANGED: usize = 1;
	pub const STILL: usize = 3;
	pub const MASKS: usize = 4;
	/// Which node it is of its level, from the first (two words, the lower
	/// first); and how high.
	pub const PLACE: usize = 4;
	pub const HEIGHT: usize = 6;
	/// The two nodes under it, as they were and as they are, eight words
	/// each; and the node itself, before and after.
	pub const BEFORE: usize = 7;
	pub const AFTER: usize = 23;
	pub const GIVEN: usize = 39;
	pub const FREE: usize = 55;
}

/// What of a row its lists are of, where more than the words the prover gives.
struct Row<V> {
	/// The compressions' head, and the key's word after it.
	head: V,
	/// The node before and after, as the compressions give it: nothing, of a
	/// row that asks none.
	given: V,
	/// What the row receives of each node under it, and sends of itself.
	under: [V; 2],
	own: V,
}

/// The row: its constraints.
fn row<C: Ctx>(c: &mut C) -> Row<C::V> {
	let free: [C::V; at::FREE] = std::array::from_fn(|_| c.free());
	let (ones, one) = (c.constant(!0), c.constant(1));
	let (on, still) = (&free[at::ON], &free[at::STILL]);
	let words = |from: usize, count: usize| &free[from..from + count];

	// Each mask is one bit in every place. A row not in use is nothing.
	for mask in &free[..at::MASKS] {
		let turned = c.rotr(mask, 1);
		let uneven = c.xor(mask, &turned);
		c.zero(&uneven);
	}
	let off = c.xor(on, &ones);
	for word in &free[1..] {
		c.disjoint(word, &off);
	}
	// A node under it that doesn't change is the same before and after. In a
	// row that's still neither does, and nor does the row's own.
	for half in 0..2 {
		let changed = &free[at::CHANGED + half];
		c.disjoint(changed, still);
		let same = c.xor(changed, &ones);
		let nodes = [at::BEFORE + 8 * half, at::AFTER + 8 * half].map(|from| words(from, 8));
		for (before, after) in nodes[0].iter().zip(nodes[1]) {
			let differs = c.xor(before, after);
			c.disjoint(&differs, &same);
		}
	}
	for (before, after) in words(at::GIVEN, 8).iter().zip(words(at::GIVEN + 8, 8)) {
		let differs = c.xor(before, after);
		c.disjoint(&differs, still);
	}

	// What's asked: the kind, 64 bytes and the flags, and the key's word; or
	// nothing.
	let asks = c.xor(on, still);
	let masked = |c: &mut C, mask: &C::V, value: u32| {
		let value = c.constant(value);
		c.and(mask, &value)
	};
	let head = masked(c, &asks, COMPRESSION);
	masked(c, &asks, 64);
	masked(c, &asks, ALONE);
	masked(c, &asks, Domain::StateNode as u32);
	// And what's given for it: in a row that's still the node is as it was,
	// with nothing asked.
	let given = c.and(&asks, &free[at::GIVEN]);
	for word in words(at::GIVEN + 1, 15) {
		c.and(&asks, word);
	}

	// What's received of each node under it that changes: twice the place, or
	// one more, a level lower. (The place's highest bit is lost, and that's of
	// no matter: from the root down each place is of the tree.)
	let below = c.add(&free[at::HEIGHT], &ones);
	let place = [c.up(&free[at::PLACE]), c.up(&free[at::PLACE + 1])];
	// The lower word turned up a bit, but for that bit's going round: the bit
	// that goes into the higher.
	let turned = c.rotr(&free[at::PLACE], 31);
	let over = c.xor(&turned, &place[0]);
	let high = c.xor(&place[1], &over);
	let under = [0, 1].map(|half| {
		let changed = &free[at::CHANGED + half];
		let low = match half {
			0 => place[0].clone(),
			_ => c.xor(&place[0], &one),
		};
		let first = masked(c, changed, CHANGE);
		for word in [&low, &high, &below] {
			c.and(changed, word);
		}
		for from in [at::BEFORE + 8 * half, at::AFTER + 8 * half] {
			for word in words(from, 8) {
				c.and(changed, word);
			}
		}
		first
	});
	// What's sent of the node itself: nothing, of a row that's nothing.
	let own = masked(c, on, CHANGE);
	for word in words(at::PLACE, 3) {
		c.and(on, word);
	}
	Row {
		head,
		given,
		under,
		own,
	}
}

/// The circuit of a row: two compressions and its own change it sends, and
/// two changes it receives.
pub fn circuit() -> Circuit {
	let mut symbolic = Symbolic::new();
	let made = row(&mut symbolic);
	let words = |word: usize, count: usize| Sum::of(Source::Row, word, count);
	let four = |word: usize| words(word, 4);
	let nothing = || Sum::constant(F::ZERO);
	let head = symbolic.place(&made.head);
	let given = symbolic.place(&made.given);
	for (way, block) in [at::BEFORE, at::AFTER].into_iter().enumerate() {
		let given = given + 8 * way;
		symbolic.send(ask::compression(
			words(head, 3),
			[words(head + 3, 1), nothing()],
			[
				four(block),
				four(block + 4),
				four(block + 8),
				four(block + 12),
			],
			[four(given), four(given + 4)],
		));
	}
	for under in &made.under {
		let at = symbolic.place(under);
		symbolic.receive(ask::change(
			four(at),
			nothing(),
			[four(at + 4), four(at + 8)],
			[four(at + 12), four(at + 16)],
		));
	}
	let own = symbolic.place(&made.own);
	symbolic.send(ask::change(
		four(own),
		nothing(),
		[four(at::GIVEN), four(at::GIVEN + 4)],
		[four(at::GIVEN + 8), four(at::GIVEN + 12)],
	));
	symbolic.finish(0, 0)
}

/// The words of the list's head that says a node: the kind, its place (two
/// words) and how high it is. Of a leaf, it's what an item asks.
pub const fn head(place: u64, height: usize) -> [u32; 4] {
	[CHANGE, place as u32, (place >> 32) as u32, height as u32]
}

/// The most rows that `spent` outputs taken away and `made` put side by side
/// may take, wherever they are.
pub const fn most(spent: usize, made: usize) -> usize {
	let (mut rows, mut level) = (0, 1);
	while level <= LEVELS {
		let nodes = 1u64 << (LEVELS - level);
		// So many side by side are under one node more than they'd fill, if
		// they begin at a node's last.
		let run = match made {
			0 => 0,
			_ => ((made as u64 - 1).div_ceil(1 << level)) + 1,
		};
		let all = spent as u64 + run;
		rows += if all < nodes { all } else { nodes } as usize;
		level += 1;
	}
	// The root's own, still, if there are none.
	if rows == 0 { 1 } else { rows }
}

/// A node that changes, as the rows over it are made: how high it is, and which
/// of its level; what it was and is; and one of the changes under it.
#[derive(Clone, Copy, Debug)]
struct Changed {
	height: usize,
	place: u64,
	nodes: [Hash; 2],
	under: usize,
}

/// A change as it's given: its position, and the nodes beside its way up; and
/// the node that its lowest levels come to, if they were climbed and it's made
/// from there.
#[derive(Clone, Debug)]
struct Way {
	position: u64,
	path: [Hash; LEVELS],
	climbed: Option<Climbed>,
}

/// The changes of a proof, as they're gathered; and the rows made of them.
#[derive(Clone, Debug)]
pub struct Shared {
	ways: Vec<Way>,
	/// The nodes that change, of the level the rows have come to: the changes
	/// themselves, at first.
	level: Vec<Changed>,
	/// For each row, the words of it the prover gives.
	rows: Vec<[u32; at::FREE]>,
	/// The fewest rows the table is to have, as a power of two.
	least: usize,
}

impl Shared {
	/// Room for `changes` changes, that take `rows` rows ([`most`]).
	/// Allocates: made once.
	pub fn with_room(changes: usize, rows: usize) -> Self {
		Self {
			ways: Vec::with_capacity(changes),
			level: Vec::with_capacity(changes),
			rows: Vec::with_capacity(rows),
			least: 0,
		}
	}

	/// None, and no fewest rows: the room is kept.
	pub fn clear(&mut self) {
		self.ways.clear();
		self.level.clear();
		self.rows.clear();
		self.least = 0;
	}

	/// How many changes there are.
	pub fn len(&self) -> usize {
		self.ways.len()
	}

	/// Whether there are none.
	pub fn is_empty(&self) -> bool {
		self.ways.is_empty()
	}

	/// One more change, with `path` the nodes beside its way up at each level,
	/// from the lowest, as the state is when it's made: after those before it.
	pub fn push(&mut self, change: &Change, path: &[Hash; LEVELS]) {
		assert!(change.position >> LEVELS == 0, "a position past the tree's");
		assert!(
			self.ways.len() < self.ways.capacity(),
			"more changes than there's room for"
		);
		self.level.push(Changed {
			height: 0,
			place: change.position,
			nodes: [change.before, change.after],
			under: self.ways.len(),
		});
		self.ways.push(Way {
			position: change.position,
			path: *path,
			climbed: None,
		});
	}

	/// The lowest levels of the last change were climbed, to `climbed`: so it's
	/// made from there, if the state still has that node, and if nothing else
	/// that's changed is under it ([`Shared::is_climbed`]).
	pub fn climbed(&mut self, climbed: &Climbed) {
		let (way, last) = self
			.ways
			.last_mut()
			.zip(self.level.last())
			.expect("a change");
		let levels = climbed.levels as usize;
		let is_so = levels <= LEVELS && {
			let nodes = last.nodes.map(|node| {
				let below = way.path[..levels].iter().enumerate();
				below.fold(node, |node, (level, beside)| {
					let (low, high) = match way.position >> level & 1 {
						0 => (&node, beside),
						_ => (beside, &node),
					};
					domain::hash(Domain::StateNode, &[low, high])
				})
			});
			nodes == climbed.nodes
		};
		way.climbed = is_so.then_some(*climbed);
	}

	/// Whether the change numbered `at`, in the order they were given, is made
	/// from the node that its lowest levels come to: once the rows are made.
	pub fn is_climbed(&self, at: usize) -> bool {
		self.ways[at].climbed.is_some()
	}

	/// Sorts the changes by their positions, and has each begin where it's made
	/// from: the node it was climbed to, if no other is under that.
	fn begin(&mut self) {
		self.level.sort_unstable_by_key(|changed| changed.place);
		let twice = (self.level.windows(2)).any(|two| two[0].place == two[1].place);
		assert!(!twice, "a place changed twice");
		for (at, changed) in self.level.iter().enumerate() {
			let climbed = &mut self.ways[changed.under].climbed;
			let Some(Climbed { levels, .. }) = *climbed else {
				continue;
			};
			// (If any is, one next to it is.)
			let next = [at.wrapping_sub(1), at + 1].map(|at| self.level.get(at));
			let mut others = next.into_iter().flatten();
			if others.any(|other| (other.place ^ changed.place) >> levels == 0) {
				*climbed = None;
			}
		}
		for changed in &mut self.level {
			if let Some(Climbed { levels, nodes }) = self.ways[changed.under].climbed {
				(changed.height, changed.nodes) = (levels as usize, nodes);
				changed.place >>= levels;
			}
		}
	}

	/// The rows, of all the changes there are, and the compressions they ask
	/// for put with `asked`: the root they were made from, and the one they
	/// leave. With no changes it's `root`, still.
	pub fn close(&mut self, root: &Hash, asked: &mut Compressions) -> [Hash; 2] {
		self.rows.clear();
		if self.level.is_empty() {
			let mut free = [0; at::FREE];
			free[at::ON] = !0;
			free[at::STILL] = !0;
			free[at::HEIGHT] = LEVELS as u32;
			for way in 0..2 {
				free[at::GIVEN + 8 * way..][..8].copy_from_slice(&words_of(root));
			}
			self.push_row(free);
			return [*root; 2];
		}
		self.begin();
		for height in 1..=LEVELS {
			let (mut from, mut above) = (0, 0);
			while from < self.level.len() {
				let first = self.level[from];
				if first.height >= height {
					// (It begins further up: with nothing else under it.)
					self.level[above] = first;
					(from, above) = (from + 1, above + 1);
					continue;
				}
				let place = first.place >> 1;
				let second = self.level.get(from + 1);
				let second = second.filter(|next| next.height < height && next.place >> 1 == place);
				let pair = match (first.place & 1, second) {
					(0, second) => [Some(first), second.copied()],
					_ => [None, Some(first)],
				};
				from += pair.iter().flatten().count();
				// Beside one that changes alone is the node its path has: the same
				// for every change under it, as none changes that.
				let beside = self.ways[first.under].path[height - 1];
				let nodes = self.node(
					place,
					height,
					pair.map(|it| it.map(|it| it.nodes)),
					&beside,
					asked,
				);
				self.level[above] = Changed {
					height,
					place,
					nodes,
					under: first.under,
				};
				above += 1;
			}
			self.level.truncate(above);
		}
		self.level[0].nodes
	}

	/// The row of the node at `place` of the level `height`, of what changes
	/// under it: what the node was, and is.
	fn node(
		&mut self,
		place: u64,
		height: usize,
		under: [Option<[Hash; 2]>; 2],
		beside: &Hash,
		asked: &mut Compressions,
	) -> [Hash; 2] {
		let mut free = [0; at::FREE];
		free[at::ON] = !0;
		let [_, low, high, height] = head(place, height);
		free[at::PLACE..][..3].copy_from_slice(&[low, high, height]);
		for (half, changed) in under.iter().enumerate() {
			free[at::CHANGED + half] = if changed.is_some() { !0 } else { 0 };
			let nodes = changed.unwrap_or([*beside; 2]);
			for (from, node) in [at::BEFORE, at::AFTER].into_iter().zip(&nodes) {
				free[from + 8 * half..][..8].copy_from_slice(&words_of(node));
			}
		}
		let mut nodes = [EMPTY; 2];
		for (way, from) in [at::BEFORE, at::AFTER].into_iter().enumerate() {
			let mut block = [0; 16];
			block.copy_from_slice(&free[from..from + 16]);
			let given = asked.push(Call {
				cv: [Domain::StateNode as u32, 0, 0, 0, 0, 0, 0, 0],
				block,
				len: 64,
				flags: ALONE,
				counter: 0,
			});
			free[at::GIVEN + 8 * way..][..8].copy_from_slice(&given);
			for (four, word) in nodes[way].as_chunks_mut::<4>().0.iter_mut().zip(given) {
				*four = word.to_le_bytes();
			}
		}
		self.push_row(free);
		nodes
	}

	fn push_row(&mut self, free: [u32; at::FREE]) {
		assert!(
			self.rows.len() < self.rows.capacity(),
			"more rows than there's room for"
		);
		self.rows.push(free);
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
		assert!(
			out.len() == cols << self.log_rows(),
			"rows of another number"
		);
		let idle = [0; at::FREE];
		par::chunks(out, cols, cols << 4, |from, part| {
			for (at, place) in part.chunks_exact_mut(cols).enumerate() {
				let free = self.rows.get(from / cols + at).unwrap_or(&idle);
				let mut concrete = Concrete::new(place, free, &[], &[], &[]);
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
	use crate::domain;
	use crate::state_tree::Output;
	use crate::state_tree::tests::{Model, hash_of, output};
	use crate::test_support::{FuzzRng, allocations_during};
	use crate::transcript::Transcript;
	use std::sync::OnceLock;

	fn own() -> &'static Circuit {
		static CIRCUIT: OnceLock<Circuit> = OnceLock::new();
		CIRCUIT.get_or_init(circuit)
	}

	fn hashing() -> &'static Circuit {
		static CIRCUIT: OnceLock<Circuit> = OnceLock::new();
		CIRCUIT.get_or_init(compression::circuit)
	}

	/// A table that asks for changes and has the root's: each row a list it
	/// sends, and in the first the one it receives; nothing said of its words.
	fn asker() -> &'static Circuit {
		static CIRCUIT: OnceLock<Circuit> = OnceLock::new();
		CIRCUIT.get_or_init(|| {
			let mut symbolic = Symbolic::new();
			let first = symbolic.free();
			for _ in 1..40 {
				symbolic.free();
			}
			let at = symbolic.place(&first);
			let list = |from: usize| {
				let four = |word: usize| Sum::of(Source::Row, at + from + word, 4);
				let nothing = Sum::constant(F::ZERO);
				let (before, after) = ([four(4), four(8)], [four(12), four(16)]);
				ask::change(four(0), nothing, before, after)
			};
			symbolic.send(list(0));
			symbolic.receive(list(20));
			symbolic.finish(0, 0)
		})
	}

	fn table<'a>(circuit: &'a Circuit, words: &'a [u32]) -> Table<'a> {
		Table {
			circuit,
			words,
			program: &[],
			public: &[],
		}
	}

	/// The words of the list that says `nodes` at `place`, `height` high.
	fn said(place: u64, height: usize, nodes: &[Hash; 2]) -> [u32; 20] {
		let mut words = [0; 20];
		words[..4].copy_from_slice(&head(place, height));
		words[4..12].copy_from_slice(&words_of(&nodes[0]));
		words[12..].copy_from_slice(&words_of(&nodes[1]));
		words
	}

	/// The asker's rows: for `changes`, and the root's change `roots`.
	fn asking(changes: &[Change], roots: &[Hash; 2]) -> Vec<u32> {
		let nodes = |change: &Change| (change.position, 0, [change.before, change.after]);
		asking_for(&changes.iter().map(nodes).collect::<Vec<_>>(), roots)
	}

	/// The same, for the changes of nodes as high as they're said to be.
	fn asking_for(nodes: &[(u64, usize, [Hash; 2])], roots: &[Hash; 2]) -> Vec<u32> {
		let cols = 1usize << asker().log_cols;
		let mut words = vec![0; cols * nodes.len().next_power_of_two()];
		for ((place, height, nodes), row) in nodes.iter().zip(words.chunks_exact_mut(cols)) {
			row[..20].copy_from_slice(&said(*place, *height, nodes));
		}
		words[20..40].copy_from_slice(&said(0, LEVELS, roots));
		words
	}

	/// The hash of the part of `model`'s tree at `base`, of `height`.
	fn node(model: &Model, base: u64, height: usize, empty: &[Hash; LEVELS + 1]) -> Hash {
		if model.range(base..base + (1 << height)).next().is_none() {
			return empty[height];
		}
		if height == 0 {
			return domain::hash(Domain::Output, &[&model[&base]]);
		}
		let half = 1 << (height - 1);
		let low = node(model, base, height - 1, empty);
		let high = node(model, base + half, height - 1, empty);
		domain::hash(Domain::StateNode, &[&low, &high])
	}

	fn empty() -> [Hash; LEVELS + 1] {
		let mut empty = [EMPTY; LEVELS + 1];
		for height in 1..=LEVELS {
			let below = empty[height - 1];
			empty[height] = domain::hash(Domain::StateNode, &[&below, &below]);
		}
		empty
	}

	/// The nodes beside the way up from `position`.
	fn path(model: &Model, position: u64) -> [Hash; LEVELS] {
		let empty = empty();
		std::array::from_fn(|at| node(model, ((position >> at) ^ 1) << at, at, &empty))
	}

	/// The first position new outputs take.
	const FIRST: u64 = (1 << 33) + 5;

	fn model() -> Model {
		let there = [
			3,
			4,
			5,
			900,
			1 << 20,
			(1 << 20) + 1,
			1 << 32,
			FIRST - 7,
			FIRST - 1,
		];
		there.into_iter().map(|at| (at, output(at))).collect()
	}

	/// The output at `position` taken away, or one put there.
	fn change(model: &mut Model, position: u64) -> Change {
		let leaf = |output: &Output| domain::hash(Domain::Output, &[output]);
		let there = model.remove(&position);
		if there.is_none() {
			model.insert(position, output(position + 1000));
		}
		Change {
			position,
			before: there.map_or(EMPTY, |there| leaf(&there)),
			after: model.get(&position).map_or(EMPTY, leaf),
		}
	}

	/// Changes made to `model()`: the changes, the rows of them, what they
	/// ask, and the roots before and after.
	struct Made {
		changes: Vec<Change>,
		shared: Shared,
		asked: Compressions,
		roots: [Hash; 2],
	}

	fn made(positions: &[u64]) -> Made {
		let mut model = model();
		let before = hash_of(&model);
		let rows = positions.len().max(1) * LEVELS;
		let mut shared = Shared::with_room(positions.len(), rows);
		let mut asked = Compressions::with_room(2 * rows);
		let mut changes = Vec::new();
		for &position in positions {
			let path = path(&model, position);
			let change = change(&mut model, position);
			shared.push(&change, &path);
			changes.push(change);
		}
		assert_eq!(
			(shared.len(), shared.is_empty()),
			(positions.len(), positions.is_empty())
		);
		let roots = shared.close(&before, &mut asked);
		assert_eq!(roots, [before, hash_of(&model)]);
		Made {
			changes,
			shared,
			asked,
			roots,
		}
	}

	/// Some of each sort: outputs under one node and far apart, at the lowest
	/// places and the highest, spent and made, in no order.
	const POSITIONS: [u64; 11] = [
		900,
		3,
		FIRST,
		FIRST + 1,
		(1 << 20) + 1,
		FIRST + 2,
		FIRST - 1,
		1 << 32,
		FIRST + 3,
		5,
		(1 << 41) - 1,
	];

	fn rows_of(shared: &Shared) -> Vec<u32> {
		let mut words = vec![0; (1 << own().log_cols) << shared.log_rows()];
		shared.rows(own(), &mut words);
		words
	}

	fn hashed(asked: &Compressions) -> Vec<u32> {
		let mut words = vec![0; (1 << hashing().log_cols) << asked.log_rows()];
		asked.rows(hashing(), &mut words);
		words
	}

	/// Whether the rows hold, and with the hashes asked and `changes` asked
	/// for, from the first of `roots` to the second, what's sent is what's
	/// received.
	fn holds(shared: &Shared, asked: &Compressions, changes: &[Change], roots: &[Hash; 2]) -> bool {
		holds_for(shared, asked, asking(changes, roots))
	}

	fn holds_for(shared: &Shared, asked: &Compressions, asks: Vec<u32>) -> bool {
		let (words, done) = (rows_of(shared), hashed(asked));
		let tables = [
			table(own(), &words),
			table(hashing(), &done),
			table(asker(), &asks),
		];
		tables[0].broken().is_none() && balanced(&tables)
	}

	#[test]
	fn the_circuit() {
		let circuit = own();
		assert_eq!((circuit.log_cols, circuit.program_cols), (7, 0));
		assert_eq!(circuit.constraints.len(), 149);
		assert!(circuit.muls.is_empty() && circuit.public_sends.is_empty());
		let lens = |lists: &[Vec<Sum>]| lists.iter().map(Vec::len).collect::<Vec<_>>();
		assert_eq!(lens(&circuit.sends), [9, 9, 6]);
		assert_eq!(lens(&circuit.receives), [6, 6]);
	}

	#[test]
	fn all_changes_together() {
		// From the state's root before them to the one after, whatever order
		// they came in: a row for each node that any of them changes, and two
		// hashes for each row.
		let made = made(&POSITIONS);
		let nodes: std::collections::BTreeSet<(usize, u64)> = (1..=LEVELS)
			.flat_map(|height| POSITIONS.map(|at| (height, at >> height)))
			.collect();
		assert_eq!(made.shared.rows.len(), nodes.len());
		assert_eq!(made.asked.len(), 2 * nodes.len());
		assert!(nodes.len() < POSITIONS.len() * LEVELS / 2);
		assert!(holds(&made.shared, &made.asked, &made.changes, &made.roots));
		let mut order = POSITIONS;
		order.reverse();
		let other = self::made(&order);
		assert_eq!(other.roots, made.roots);
		assert!(holds(
			&other.shared,
			&other.asked,
			&made.changes,
			&made.roots
		));
		// One alone has all of a way of its own.
		let one = self::made(&[7]);
		assert_eq!(one.shared.rows.len(), LEVELS);
		assert!(holds(&one.shared, &one.asked, &one.changes, &one.roots));
	}

	/// What the lowest `levels` from the output at `position` come to, as
	/// `model` has it.
	fn climbed(model: &Model, position: u64, levels: usize) -> Climbed {
		let empty = empty();
		let base = position >> levels << levels;
		let mut without = model.clone();
		assert!(without.remove(&position).is_some());
		Climbed {
			levels: levels as u32,
			nodes: [model, &without].map(|of| node(of, base, levels, &empty)),
		}
	}

	/// Changes made to `state`, each at a position, and climbed ahead so many
	/// levels as `known` had it: no levels, of one that wasn't. Which of them are
	/// made from there, and how many rows they all take.
	fn made_from(known: &Model, state: &Model, changes: &[(u64, usize)]) -> (Vec<bool>, usize) {
		let mut model = state.clone();
		let mut shared = Shared::with_room(changes.len(), changes.len() * LEVELS);
		let mut asked = Compressions::with_room(2 * changes.len() * LEVELS);
		let mut all = Vec::new();
		for &(position, levels) in changes {
			let path = path(&model, position);
			let change = change(&mut model, position);
			shared.push(&change, &path);
			let climbed = (levels > 0).then(|| climbed(known, position, levels));
			if let Some(climbed) = &climbed {
				shared.climbed(climbed);
			}
			all.push((change, climbed));
		}
		let roots = shared.close(&EMPTY, &mut asked);
		assert_eq!(roots, [hash_of(state), hash_of(&model)]);
		let which: Vec<bool> = (0..changes.len()).map(|at| shared.is_climbed(at)).collect();
		// What asks says of each the node that it's made from, and no other.
		let asks = |which: &[bool]| {
			let all = all.iter().zip(which);
			let nodes = all.map(|((change, climbed), from)| match climbed {
				Some(climbed) if *from => {
					let levels = climbed.levels as usize;
					(change.position >> levels, levels, climbed.nodes)
				}
				_ => (change.position, 0, [change.before, change.after]),
			});
			asking_for(&nodes.collect::<Vec<_>>(), &roots)
		};
		assert!(holds_for(&shared, &asked, asks(&which)));
		for at in (0..which.len()).filter(|at| changes[*at].1 > 0) {
			let mut other = which.clone();
			other[at] ^= true;
			assert!(!holds_for(&shared, &asked, asks(&other)));
		}
		(which, shared.rows.len())
	}

	#[test]
	fn a_change_is_made_from_what_was_climbed() {
		// From the node its lowest levels come to: so many rows fewer. One made
		// elsewhere and one that wasn't climbed are as they are.
		let model = model();
		for levels in [1, 7, LEVELS - 1, LEVELS] {
			let one = made_from(&model, &model, &[(900, levels)]);
			assert_eq!(one, (vec![true], LEVELS - levels));
		}
		// (Of those two the ways up join at the level 20.)
		let two = [(900, 5), (1 << 20, 0), (FIRST - 7, 32)];
		let rows = (LEVELS - 5) + 20 + (LEVELS - 32);
		let shared = (LEVELS - 21) + (LEVELS - 34);
		let (which, all) = made_from(&model, &model, &two);
		assert_eq!(which, [true, false, true]);
		assert!(all < rows + shared, "{all}");
	}

	#[test]
	fn a_climb_is_no_use_if_whats_under_it_changes() {
		let model = model();
		let from = |state: &Model, changes: &[(u64, usize)]| made_from(&model, state, changes).0;
		// If another block took the coin's neighbour, or put one there, since: as
		// high as it's under. (3, 4 and 5 are there.)
		for (other, height) in [(4, 3), (5, 3), (2, 1), (1, 2), (9, 4)] {
			let mut since = model.clone();
			change(&mut since, other);
			assert_eq!(from(&since, &[(3, height)]), [false], "{other}");
			if height > 1 {
				assert_eq!(from(&since, &[(3, height - 1)]), [true], "{other}");
			}
		}
		// Or if this one does, before or after: whether or not that was climbed.
		assert_eq!(from(&model, &[(3, 3), (4, 0)]), [false, false]);
		assert_eq!(from(&model, &[(4, 0), (3, 3)]), [false, false]);
		assert_eq!(from(&model, &[(3, 3), (4, 3)]), [false, false]);
		assert_eq!(
			from(&model, &[(5, 1), (3, 2), (4, 1)]),
			[false, true, false]
		);
		assert_eq!(from(&model, &[(3, 2), (4, 2)]), [true, true]);
		// Of one within another's, the inner is.
		assert_eq!(from(&model, &[(3, 2), (4, 3)]), [true, false]);
		// Where outputs are put: the last there was, climbed past the first.
		assert_eq!(from(&model, &[(FIRST - 1, 1), (FIRST, 0)]), [false, false]);
		let two = [
			(FIRST - 1, 4),
			(FIRST - 7, 3),
			(FIRST + 9, 0),
			(FIRST + 90, 0),
		];
		assert_eq!(from(&model, &two), [false, true, false, false]);
	}

	#[test]
	fn any_climbs_come_to_the_same() {
		// Outputs near one another, spent and made, some from where they were
		// climbed to so many levels, and another block or none since: the roots
		// are the same (as each of these is held to), and what's made from there
		// is what nothing else changed under.
		let mut rng = FuzzRng::new(72);
		let mut used = [0; 2];
		for round in 0..200 {
			let near = 1 << (3 + round % 5);
			let known: Model = (0..12)
				.map(|_| rng.next() % near)
				.map(|at| (at, output(at)))
				.collect();
			let mut state = known.clone();
			let since: Vec<u64> = (0..round % 3).map(|_| rng.next() % near).collect();
			for at in &since {
				change(&mut state, *at);
			}
			let mut places: Vec<u64> = (0..5).map(|_| rng.next() % near).collect();
			let mut seen = Vec::new();
			places.retain(|at| {
				let new = !seen.contains(at);
				seen.push(*at);
				new
			});
			let changes: Vec<(u64, usize)> = (places.iter())
				.map(|at| {
					let there = known.contains_key(at) && state.contains_key(at);
					let levels = 1 + rng.below(if round % 2 == 0 { 3 } else { 9 });
					(*at, if there { levels } else { 0 })
				})
				.collect();
			let (which, _) = made_from(&known, &state, &changes);
			for (at, (place, levels)) in changes.iter().enumerate() {
				let base = place >> levels << levels;
				let under = |model: &Model| -> Vec<u64> {
					let range = model.range(base..base + (1 << levels));
					range.map(|(at, _)| *at).collect()
				};
				let mut others = changes.iter().filter(|(other, _)| other != place);
				let free = *levels > 0
					&& under(&known) == under(&state)
					&& !others.any(|(other, _)| other >> levels == place >> levels);
				// (One taken and put again is another output: of another hash.)
				if since.is_empty() || !free {
					assert_eq!(which[at], free, "{changes:?} {since:?}");
				}
				used[usize::from(which[at])] += usize::from(*levels > 0);
			}
		}
		assert!(used[0] > 50 && used[1] > 50, "{used:?}");
	}

	#[test]
	fn no_changes_leave_the_root() {
		let made = made(&[]);
		assert_eq!((made.shared.rows.len(), made.asked.len()), (1, 0));
		assert_eq!(made.roots[0], made.roots[1]);
		// (With nothing hashed, a hash of nothing stands in: the table has
		// one row at the least.)
		assert!(holds(&made.shared, &made.asked, &[], &made.roots));
		let other = [made.roots[0], [1; 32]];
		assert!(!holds(&made.shared, &made.asked, &[], &other));
	}

	#[test]
	fn nothing_is_spent_twice_or_unasked() {
		// With one change asked for twice, one not asked for, one of another
		// place or leaf, or a root other than it comes to: what's sent isn't
		// what's received.
		let made = made(&POSITIONS);
		let refused = |changes: &[Change], roots: &[Hash; 2]| {
			assert!(!holds(&made.shared, &made.asked, changes, roots));
		};
		let mut twice = made.changes.clone();
		twice.push(twice[1]);
		refused(&twice, &made.roots);
		refused(&made.changes[1..], &made.roots);
		let edits: [fn(&mut Change); 4] = [
			|change| change.position ^= 1,
			|change| change.position ^= 1 << 40,
			|change| change.before[31] ^= 1,
			|change| change.after[0] ^= 1,
		];
		for edit in edits {
			let mut other = made.changes.clone();
			edit(&mut other[0]);
			refused(&other, &made.roots);
		}
		for way in 0..2 {
			let mut roots = made.roots;
			roots[way][5] ^= 1;
			refused(&made.changes, &roots);
		}
		// Its rows twice over, for one asked for twice: then the root changes
		// twice, and only one change of it is received.
		let mut double = made.shared.clone();
		double.rows = [&made.shared.rows[..], &made.shared.rows[..]].concat();
		let mut asked = Compressions::with_room(2 * made.asked.len());
		for call in made.asked.calls().iter().chain(made.asked.calls()) {
			asked.push(*call);
		}
		let changes = [&made.changes[..], &made.changes[..]].concat();
		assert!(!holds(&double, &asked, &changes, &made.roots));
	}

	#[test]
	fn a_leaf_is_there_and_a_place_is_empty() {
		// A leaf taken from where there's none, or that's other than what's
		// there; and one put where there's one: none is of the root there is.
		let model = model();
		let leaf = |of: u64| domain::hash(Domain::Output, &[&output(of)]);
		let changes = [
			(7, leaf(7), EMPTY),
			(3, leaf(4), EMPTY),
			(900, EMPTY, leaf(9)),
		];
		for (position, before, after) in changes {
			let change = Change {
				position,
				before,
				after,
			};
			let mut shared = Shared::with_room(1, LEVELS);
			shared.push(&change, &path(&model, position));
			let mut asked = Compressions::with_room(2 * LEVELS);
			let [before, _] = shared.close(&EMPTY, &mut asked);
			assert_ne!(before, hash_of(&model), "{change:?}");
		}
	}

	/// The words of a row's lists.
	fn lists(free: &[u32; at::FREE]) -> (bool, Vec<Vec<F>>) {
		let mut words = vec![0; 1 << own().log_cols];
		let mut concrete = Concrete::new(&mut words, free, &[], &[], &[]);
		row(&mut concrete);
		concrete.finish();
		let table = table(own(), &words);
		let (sent, received) = table.traffic();
		(table.broken().is_none(), [sent, received].concat())
	}

	#[test]
	fn a_row_that_breaks_a_rule_doesnt_hold() {
		let made = made(&POSITIONS);
		let rows = &made.shared.rows;
		let with = |row: &[u32; at::FREE], change: &dyn Fn(&mut [u32; at::FREE])| {
			let mut other = *row;
			change(&mut other);
			lists(&other)
		};
		let one = rows.iter().find(|row| row[at::CHANGED] == 0).unwrap();
		let both = (rows.iter()).find(|row| row[at::CHANGED] & row[at::CHANGED + 1] != 0);
		assert!(lists(one).0 && lists(both.unwrap()).0);
		// A mask that isn't one bit in every place.
		for mask in 0..at::MASKS {
			assert!(!with(one, &|row| row[mask] ^= 1 << 7).0, "mask {mask}");
		}
		// The node that doesn't change, changed: before or after.
		for word in 0..8 {
			assert!(!with(one, &|row| row[at::BEFORE + word] ^= 1).0);
			assert!(!with(one, &|row| row[at::AFTER + word] ^= 1 << 31).0);
		}
		// A row not in use that's anything.
		let idle = [0; at::FREE];
		assert_eq!(lists(&idle), (true, Vec::new()));
		for word in 1..at::FREE {
			assert!(!with(&idle, &|row| row[word] = !0).0, "word {word}");
		}
		// One that's still, and changes: under it, or itself.
		let mut still = idle;
		still[at::ON] = !0;
		still[at::STILL] = !0;
		let (holds, said) = lists(&still);
		assert!(holds && said.len() == 1);
		for word in 0..16 {
			assert!(!with(&still, &|row| row[at::GIVEN + word] ^= 4).0);
		}
		assert!(!with(&still, &|row| row[at::CHANGED + 1] = !0).0);
		// Any word of a row in use, changed: it doesn't hold, or what it says
		// is other.
		let mut rng = FuzzRng::new(43);
		for row in [one, both.unwrap(), &still] {
			let (_, said) = lists(row);
			for word in 0..at::FREE {
				let bit = 1 << (rng.next() % 32);
				let (holds, other) = with(row, &|row| row[word] ^= bit);
				assert!(!holds || other != said, "word {word}");
			}
		}
	}

	#[test]
	fn where_a_node_is() {
		// The places under a node, and the heights, over words' ends: as the
		// tree has them.
		for (place, height) in [
			(0, 1),
			(1 << 30, 2),
			(1 << 31, 3),
			((1 << 40) - 1, 1),
			(5 << 30, 7),
		] {
			let mut free = [0; at::FREE];
			free[at::ON] = !0;
			free[at::CHANGED] = !0;
			free[at::CHANGED + 1] = !0;
			free[at::PLACE..][..3].copy_from_slice(&head(place, height)[1..]);
			let (holds, said) = lists(&free);
			assert!(holds);
			let heads: Vec<F> = said
				.iter()
				.filter(|list| list.len() == 6)
				.map(|list| list[0])
				.collect();
			let element = |words: [u32; 4]| {
				F(words
					.iter()
					.rev()
					.fold(0, |all, word| all << 32 | u128::from(*word)))
			};
			let expected = [
				(place, height),
				(2 * place, height - 1),
				(2 * place + 1, height - 1),
			];
			assert_eq!(
				heads,
				expected.map(|(place, height)| element(head(place, height)))
			);
		}
	}

	#[test]
	fn the_most_rows() {
		// No changes take more than are counted for so many: tried where
		// they're worst, and in places drawn.
		assert_eq!((most(0, 0), most(1, 0), most(0, 1)), (1, LEVELS, LEVELS));
		let rows = |places: &[u64]| -> usize {
			let mut nodes: Vec<(usize, u64)> = (1..=LEVELS)
				.flat_map(|height| places.iter().map(move |at| (height, at >> height)))
				.collect();
			nodes.sort_unstable();
			nodes.dedup();
			nodes.len()
		};
		let mut rng = FuzzRng::new(44);
		for (spent, made) in [
			(16, 32),
			(32, 64),
			(0, 256),
			(256, 1),
			(24, 28),
			(1, 0),
			(0, 3),
		] {
			let bound = most(spent, made);
			let mut worst = 0;
			for round in 0..50 {
				let first = match round {
					// A run that begins at the last place under many nodes.
					0 => (1 << 40) - 1,
					_ => (1 << 40) + rng.next() % (1 << 30),
				};
				let apart = |at: u64| (at << 32) + rng.next() % (1 << 32);
				let mut places: Vec<u64> = (0..spent as u64).map(apart).collect();
				places.extend((0..made as u64).map(|at| first + at));
				worst = worst.max(rows(&places));
			}
			assert!(worst <= bound, "{spent} and {made}: {worst} of {bound}");
			// And it isn't far over.
			assert!(
				bound < worst + worst / 4 + 2,
				"{spent} and {made}: {worst} of {bound}"
			);
		}
	}

	#[test]
	fn nothing_allocates() {
		let model = model();
		let mut later = model.clone();
		let changes: Vec<_> = [3, 5, FIRST, FIRST + 1]
			.map(|at| (path(&later, at), change(&mut later, at)))
			.into();
		let above = climbed(&model, 900, 6);
		let rows = most(2, 2);
		let mut shared = Shared::with_room(4, rows);
		let mut asked = Compressions::with_room(2 * rows);
		let mut words = vec![0; (1 << own().log_cols) * rows.next_power_of_two()];
		let root = hash_of(&model);
		for _ in 0..2 {
			let n = allocations_during(|| {
				shared.clear();
				asked.clear();
				for (path, change) in &changes {
					shared.push(change, path);
				}
				shared.climbed(&above);
				shared.close(&root, &mut asked);
				shared.at_least(rows.next_power_of_two().trailing_zeros() as usize);
				shared.rows(own(), &mut words);
			});
			assert_eq!(n, 0);
		}
		// A table of more rows than it needs, the rest idle.
		assert_eq!(table(own(), &words).broken(), None);
	}

	#[test]
	#[should_panic(expected = "a place changed twice")]
	fn a_place_changed_twice() {
		let mut shared = Shared::with_room(2, 2 * LEVELS);
		let change = Change {
			position: 9,
			before: [1; 32],
			after: EMPTY,
		};
		shared.push(&change, &[EMPTY; LEVELS]);
		shared.push(&change, &[EMPTY; LEVELS]);
		shared.close(&EMPTY, &mut Compressions::with_room(4 * LEVELS));
	}

	#[test]
	#[should_panic(expected = "more changes than there's room for")]
	fn more_than_theres_room_for() {
		let mut model = model();
		let mut shared = Shared::with_room(1, LEVELS);
		for at in [3, 4] {
			let path = path(&model, at);
			shared.push(&change(&mut model, at), &path);
		}
	}

	#[test]
	#[should_panic(expected = "a position past the tree's")]
	fn a_position_past_the_trees() {
		let change = Change {
			position: 1 << 41,
			before: EMPTY,
			after: EMPTY,
		};
		Shared::with_room(1, LEVELS).push(&change, &[EMPTY; LEVELS]);
	}

	#[test]
	#[should_panic(expected = "rows of another number")]
	fn rows_of_another_number() {
		made(&[3]).shared.rows(own(), &mut [0; 128]);
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_proven_with_whoever_asks() {
		let made = made(&[3, 5, FIRST]);
		let asks = asking(&made.changes, &made.roots);
		let (words, done) = (rows_of(&made.shared), hashed(&made.asked));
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
		let proven = |asks: &[u32]| {
			let tables = [
				table(own(), &words),
				table(hashing(), &done),
				table(asker(), asks),
			];
			let stated: Vec<Stated> = tables.iter().map(Stated::of).collect();
			let mut proof = Proof::shaped(&template, &stated);
			let mut prover = Prover::with_room(&template, &[&stated]);
			prover.prove(&tables, None, &mut Transcript::new(b"shared"), &mut proof);
			let mut verifier = Verifier::new(&template, &stated);
			verifier.verify(&stated, None, &proof, &mut Transcript::new(b"shared"))
		};
		assert!(proven(&asks));
		let mut other = asks.clone();
		other[1] ^= 1;
		assert!(!proven(&other));
	}
}
