//! The lowest levels of the way up from a coin that's spent, climbed before the
//! block is known, as a table (`docs/proof.md`, "Proving transactions before
//! the block is known").
//!
//! What a block changes of the state's tree is mostly near its top: close to a
//! given coin it's seldom touched. So a leaf ahead ([`crate::ahead`]) may climb
//! the first levels from a coin it spends, and list the node it comes to, as it
//! is and as it is without the coin ([`crate::list::Climbed`]). Whoever does
//! the list to the state goes on from that node, if it's still there; and from
//! the coin itself if not ([`crate::doing`]).
//!
//! # A row
//!
//! A level: the two nodes hashed, in their order, with the coin and without it,
//! and the node above them of each. Which of the two is the way up from the
//! coin is the bit of its position the level is at; the other is beside it, and
//! the same with the coin and without. Both hashes are asked of the compression
//! table ([`crate::compression`]).
//!
//! # A climb
//!
//! Its rows lie one after another, from the coin up. The first says it's the
//! first, and the last that it's the last: both are the prover's to say, as how
//! many levels to climb is. What holds them together is what each row is held to
//! by the row before:
//!
//! - a row that isn't the first has, on the way up, what the row before was
//!   given; the same number and half as it; a height one more; and what's left
//!   of the position, the row before's moved down a bit. The row before must
//!   itself be in use, and not a climb's last;
//! - a row after one in use that isn't a climb's last goes on from it: so a climb
//!   that's begun is finished;
//! - the first has the coin on the way up, and nothing where it's gone, with all
//!   of the position left, at the height one.
//!
//! # What it puts on the list
//!
//! An item that spends a coin puts it on the list ([`crate::items`]). To have it
//! climbed from, it says the same to this table instead, with the number its
//! block has on the list: the first row receives that, and puts the coin on the
//! list, and the last puts the node, in the block after. A node before and after
//! is two hashes, which with the kind don't fit in a block: so the first half of
//! the one before is with the coin. Every row carries it, and the number, from
//! the first to the last, which is what makes the two blocks one climb's: a
//! number is on the list once.
//!
//! # A row that's not in use
//!
//! It says it's not, and then it's nothing: what it would ask for or say is
//! nothing too.
//!
//! # Memory
//!
//! The circuit is made once, as the node starts. The rows a proof needs are
//! gathered into room taken once ([`Climbs::with_room`]), and made into the
//! caller's memory, divided among the prover's threads ([`crate::par`]): each
//! row needs only its own words and those the row before is given. After setup,
//! nothing allocates.

use crate::ask::{COIN_CLIMB, COMPRESSION, ENTRY};
use crate::blake3::{CHUNK_END, CHUNK_START, KEYED_HASH, ROOT};
use crate::block::words_of;
use crate::bus::{Bus, Gathered, Silent};
use crate::circuit::{Circuit, Concrete, Ctx, Source, Symbolic};
use crate::compression::{Call, Compressions};
use crate::domain::{Domain, Hash};
use crate::items::{bytes_of, gated, held};
use crate::list::{Climbed, kind};
use crate::par;

/// The flags of a hash of one block that's all there is.
const ALONE: u32 = KEYED_HASH | CHUNK_START | CHUNK_END | ROOT;

/// Where the words are that the prover gives, all at the start of a row in
/// this order: of them, what the row after reads.
mod at {
	/// Masks, each all ones or nothing: whether the row is in use, is a
	/// climb's first, is its last, and whether the way up is by the second of
	/// the two nodes hashed.
	pub const ON: usize = 0;
	pub const FIRST: usize = 1;
	pub const LAST: usize = 2;
	pub const SIDE: usize = 3;
	pub const MASKS: usize = 4;
	/// The height of the node above.
	pub const HEIGHT: usize = 4;
	/// The number on the list of the coin's block, and the first half of the
	/// node that the climb comes to: the same all through it.
	pub const NUMBER: usize = 5;
	pub const HALF: usize = 6;
	/// What's left of the position, and what's left above this level: two
	/// words each, the lower first.
	pub const LEFT: usize = 10;
	pub const UP: usize = 12;
	/// The two nodes hashed with the coin, and without it, sixteen words
	/// each; and what each hash is given.
	pub const NODES: usize = 14;
	pub const GIVEN: usize = 46;
	/// The coin, in a climb's first row.
	pub const COIN: usize = 62;
	pub const FREE: usize = 70;
}

/// A row: its constraints and its lists.
fn row<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
	let free: [C::V; at::FREE] = std::array::from_fn(|_| c.free());
	let words = |from: usize, count: usize| &free[from..from + count];
	let four = |from: usize| Some(words(from, 4));
	let [on, first, last, side] = [at::ON, at::FIRST, at::LAST, at::SIDE].map(|at| &free[at]);
	let height = &free[at::HEIGHT];
	let (one, ones) = (c.constant(1), c.constant(!0));

	// Each mask is one bit in every place. A row not in use is nothing.
	for mask in words(0, at::MASKS) {
		let turned = c.rotr(mask, 1);
		let uneven = c.xor(mask, &turned);
		c.zero(&uneven);
	}
	let off = c.xor(on, &ones);
	for word in &free[1..] {
		c.disjoint(word, &off);
	}
	// A row in use that isn't a climb's first goes on from the row before:
	// which is in use, and isn't a climb's last. And a row after one in use that
	// isn't a last goes on from it.
	let goes = c.xor(on, first);
	let before_on = c.of(Source::Before, at::ON);
	let before_off = c.xor(&before_on, &ones);
	c.disjoint(&goes, &before_off);
	let before_last = c.of(Source::Before, at::LAST);
	c.disjoint(&goes, &before_last);
	let unfinished = c.xor(&before_on, &before_last);
	let stops = c.xor(&goes, &ones);
	c.disjoint(&unfinished, &stops);

	// The same number and half all through a climb; and the height, one at first
	// and one more each row.
	for (word, own) in words(at::NUMBER, 5).iter().enumerate() {
		let was = c.of(Source::Before, at::NUMBER + word);
		held(c, own, &was, &goes);
	}
	held(c, height, &one, first);
	let was = c.of(Source::Before, at::HEIGHT);
	let next = c.add(&was, &one);
	held(c, height, &next, &goes);
	// What's left of the position: what the row before had above its lowest bit,
	// which is the side.
	for word in 0..2 {
		let was = c.of(Source::Before, at::UP + word);
		held(c, &free[at::LEFT + word], &was, &goes);
	}
	let (low, high) = (c.constant(!0 >> 1), c.constant(1 << 31));
	let [below, above] = [at::LEFT, at::LEFT + 1].map(|at| c.rotr(&free[at], 1));
	held(c, &free[at::UP], &below, &low);
	held(c, &free[at::UP], &above, &high);
	held(c, &free[at::UP + 1], &above, &low);
	c.disjoint(&free[at::UP + 1], &high);
	held(c, side, &free[at::LEFT], &one);

	// Which of the two nodes is on the way up, in a climb's first row and in one
	// that goes on: the first of them, or the second.
	let by_second = [first, &goes].map(|mask| c.and(mask, side));
	let by_first = [c.xor(first, &by_second[0]), c.xor(&goes, &by_second[1])];
	let ways = [(at::NODES, &by_first), (at::NODES + 8, &by_second)];
	let second = c.xor(on, side);
	for word in 0..8 {
		for (node, [begins, goes]) in ways {
			let [with, without] = [&free[node + word], &free[node + 16 + word]];
			// The coin at first, and nothing where it's gone; and then what the row
			// before was given.
			held(c, &free[at::COIN + word], with, begins);
			c.disjoint(without, begins);
			for (own, given) in [(with, at::GIVEN), (without, at::GIVEN + 8)] {
				let was = c.of(Source::Before, given + word);
				held(c, own, &was, goes);
			}
		}
		// The other is the same of both.
		for (node, beside) in [(at::NODES, side), (at::NODES + 8, &second)] {
			let differs = c.xor(&free[node + word], &free[node + 16 + word]);
			c.disjoint(&differs, beside);
		}
	}

	// The two hashes.
	let head = [COMPRESSION, 64, ALONE].map(|value| gated(c, on, value));
	let key = [gated(c, on, Domain::StateNode as u32)];
	for (nodes, given) in [(at::NODES, at::GIVEN), (at::NODES + 16, at::GIVEN + 8)] {
		bus.send(&[
			Some(&head),
			Some(&key),
			None,
			four(nodes),
			four(nodes + 4),
			four(nodes + 8),
			four(nodes + 12),
			four(given),
			four(given + 4),
		]);
	}

	// The first receives the coin, as the item that spends it says it; and puts it
	// on the list, with the half.
	let not_first = c.xor(first, &ones);
	for word in words(at::COIN, 8) {
		c.disjoint(word, &not_first);
	}
	let number = &free[at::NUMBER];
	let asked = [gated(c, first, COIN_CLIMB), c.and(first, number)];
	let puts = [gated(c, first, ENTRY), c.and(first, number)];
	let spent = [
		gated(c, first, kind::SPENT),
		c.and(first, &free[at::LEFT]),
		c.and(first, &free[at::LEFT + 1]),
	];
	let half: [C::V; 4] = std::array::from_fn(|word| c.and(first, &free[at::HALF + word]));
	let coin = [four(at::COIN), four(at::COIN + 4)];
	bus.receive(&[Some(&asked), Some(&spent), coin[0], coin[1], None]);
	bus.send(&[Some(&puts), Some(&spent), coin[0], coin[1], Some(&half)]);

	// The last puts the node it comes to, whose first half is the one carried.
	for word in 0..4 {
		held(c, &free[at::GIVEN + word], &free[at::HALF + word], last);
	}
	let next = c.add(number, &one);
	let puts = [gated(c, last, ENTRY), c.and(last, &next)];
	let climbed = [
		gated(c, last, kind::CLIMBED),
		c.and(last, &free[at::UP]),
		c.and(last, &free[at::UP + 1]),
		c.and(last, height),
	];
	let rest: [C::V; 12] = std::array::from_fn(|word| c.and(last, &free[at::GIVEN + 4 + word]));
	bus.send(&[
		Some(&puts),
		Some(&climbed),
		Some(&rest[..4]),
		Some(&rest[4..8]),
		Some(&rest[8..]),
	]);
}

/// The circuit of a row. Allocates: made once.
pub fn circuit() -> Circuit {
	let mut symbolic = Symbolic::new();
	let mut bus = Gathered::default();
	row(&mut symbolic, &mut bus);
	bus.put(&mut symbolic);
	symbolic.finish(0, 0)
}

/// The climbs of a proof, as they're gathered.
#[derive(Clone, Debug)]
pub struct Climbs {
	/// For each row, the words of it the prover gives.
	rows: Vec<[u32; at::FREE]>,
	/// The fewest rows the table is to have, as a power of two.
	least: usize,
}

impl Climbs {
	/// Room for climbs of `levels` in all. Allocates: made once.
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

	/// One more climb, from the coin `coin` at `position`, whose block has the
	/// number `number` on the list: as many levels as `path` has nodes, those
	/// beside its way up from the lowest. The compressions it asks for are put
	/// with `asked`. What it comes to, for the list.
	pub fn push(
		&mut self,
		number: u32,
		(position, coin): (u64, &Hash),
		path: &[Hash],
		asked: &mut Compressions,
	) -> Climbed {
		assert!(!path.is_empty(), "a climb of no levels");
		assert!(
			self.rows.len() + path.len() <= self.rows.capacity(),
			"longer climbs than there's room for"
		);
		let begun = self.rows.len();
		let two = |of: u64| [of as u32, (of >> 32) as u32];
		let mut nodes = [words_of(coin), [0; 8]];
		for (at, beside) in path.iter().enumerate() {
			let left = position >> at;
			let (side, beside) = (left & 1 == 1, words_of(beside));
			let mask = |set: bool| if set { !0 } else { 0 };
			let mut free = [0; at::FREE];
			let masks = [true, at == 0, at + 1 == path.len(), side];
			free[..at::MASKS].copy_from_slice(&masks.map(mask));
			(free[at::HEIGHT], free[at::NUMBER]) = (at as u32 + 1, number);
			free[at::LEFT..][..2].copy_from_slice(&two(left));
			free[at::UP..][..2].copy_from_slice(&two(left >> 1));
			if at == 0 {
				free[at::COIN..][..8].copy_from_slice(&nodes[0]);
			}
			for (way, node) in nodes.iter_mut().enumerate() {
				let mut block = [0; 16];
				let (own, other) = if side { (8, 0) } else { (0, 8) };
				block[own..][..8].copy_from_slice(node);
				block[other..][..8].copy_from_slice(&beside);
				*node = asked.push(Call {
					cv: [Domain::StateNode as u32, 0, 0, 0, 0, 0, 0, 0],
					block,
					len: 64,
					flags: ALONE,
					counter: 0,
				});
				free[at::NODES + 16 * way..][..16].copy_from_slice(&block);
				free[at::GIVEN + 8 * way..][..8].copy_from_slice(node);
			}
			self.rows.push(free);
		}
		for row in &mut self.rows[begun..] {
			row[at::HALF..][..4].copy_from_slice(&nodes[0][..4]);
		}
		Climbed {
			levels: path.len() as u32,
			nodes: nodes.each_ref().map(bytes_of),
		}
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
				let own = self.rows.get(at).unwrap_or(&idle);
				// The row before the first is the last.
				let before = self.rows.get((at + count - 1) % count).unwrap_or(&idle);
				let mut concrete = Concrete::new(place, own, before, &[], &[]);
				row(&mut concrete, &mut Silent);
				concrete.finish();
			}
		});
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::circuit::Table;
	use crate::compression;
	use crate::domain;
	use crate::field::F;
	use crate::list::{Block, Entry};
	use crate::logic::EMPTY;
	use crate::test_support::{FuzzRng, allocations_during};
	use std::sync::OnceLock;

	/// The table's circuit, and the hashing's.
	fn circuits() -> &'static [Circuit; 2] {
		static MADE: OnceLock<[Circuit; 2]> = OnceLock::new();
		MADE.get_or_init(|| [circuit(), compression::circuit()])
	}

	fn table<'a>(circuit: &'a Circuit, words: &'a [u32]) -> Table<'a> {
		Table {
			circuit,
			words,
			program: &[],
			public: &[],
		}
	}

	/// A coin to climb from: the number of its block, where it is, and what's
	/// beside its way up.
	#[derive(Clone)]
	struct Coin {
		number: u32,
		position: u64,
		coin: Hash,
		path: Vec<Hash>,
	}

	fn coin(number: u32, position: u64, levels: usize) -> Coin {
		let mut rng = FuzzRng::new(position ^ u64::from(number) << 41);
		let mut hash = || std::array::from_fn(|_| rng.next() as u8);
		Coin {
			number,
			position,
			coin: hash(),
			path: (0..levels).map(|_| hash()).collect(),
		}
	}

	/// Coins at places of both sorts at each level, climbed from by one level, by
	/// all, and by some.
	fn coins() -> [Coin; 5] {
		[
			coin(7, 0b1101, 3),
			coin(9, 1 << 40 | 1 << 32 | 6, 1),
			coin(11, (1 << 41) - 1, 41),
			coin(40, 5 << 31 | 1, 33),
			coin(u32::MAX - 1, 0, 2),
		]
	}

	impl Coin {
		/// The node that its levels come to: with the coin, and without it.
		fn nodes(&self) -> [Hash; 2] {
			[self.coin, EMPTY].map(|node| {
				let levels = self.path.iter().enumerate();
				levels.fold(node, |node, (level, beside)| {
					let pair = match self.position >> level & 1 {
						0 => [&node[..], beside],
						_ => [&beside[..], &node],
					};
					domain::hash(Domain::StateNode, &pair)
				})
			})
		}

		/// As it's on the list, climbed from.
		fn blocks(&self) -> [Block; 2] {
			let entry = Entry::Spent {
				position: self.position,
				coin: self.coin,
				climbed: Some(Climbed {
					levels: self.path.len() as u32,
					nodes: self.nodes(),
				}),
			};
			entry.blocks().0
		}
	}

	fn climbed(coins: &[Coin]) -> (Climbs, Compressions) {
		let mut climbs = Climbs::with_room(128);
		let mut asked = Compressions::with_room(256);
		for coin in coins {
			let of = (coin.position, &coin.coin);
			let came = climbs.push(coin.number, of, &coin.path, &mut asked);
			assert_eq!(came.levels as usize, coin.path.len());
			assert_eq!(came.nodes, coin.nodes());
		}
		(climbs, asked)
	}

	fn element(words: &[u32]) -> F {
		let words = words.iter().rev();
		F(words.fold(0, |all, word| all << 32 | u128::from(*word)))
	}

	/// The list that says the block `block`, of the number `number`.
	fn said(kind: u32, number: u32, block: &Block) -> Vec<F> {
		let parts = block.as_chunks::<4>().0.iter().map(|part| element(part));
		std::iter::once(element(&[kind, number]))
			.chain(parts)
			.collect()
	}

	type Lists = Vec<Vec<F>>;

	/// What the rows send and receive, if they hold: what they ask of the
	/// hashing, and the rest.
	fn says(climbs: &Climbs) -> Option<[Lists; 3]> {
		let own = &circuits()[0];
		let mut words = vec![0; (1 << own.log_cols) << climbs.log_rows()];
		climbs.rows(own, &mut words);
		let table = table(own, &words);
		if table.broken().is_some() {
			return None;
		}
		let (sent, received) = table.traffic();
		let hash = |list: &Vec<F>| list[0].0 as u32 == COMPRESSION;
		let (hashes, puts) = sent.into_iter().partition(hash);
		let sorted = |mut lists: Lists| {
			lists.sort_by_key(|list| list.iter().map(|e| e.0).collect::<Vec<_>>());
			lists
		};
		Some([hashes, puts, received].map(sorted))
	}

	#[test]
	fn the_circuit() {
		let circuit = &circuits()[0];
		assert_eq!((circuit.log_cols, circuit.program_cols), (7, 0));
		assert!(circuit.muls.is_empty() && circuit.public_sends.is_empty());
		let lens = |lists: &[Vec<crate::circuit::Sum>]| -> Vec<usize> {
			lists.iter().map(Vec::len).collect()
		};
		assert_eq!(lens(&circuit.sends), [9, 9, 5, 5]);
		assert_eq!(lens(&circuit.receives), [5]);
	}

	#[test]
	fn a_climb_is_put_on_the_list() {
		// Of each coin it's asked for, its block and the one after: the node with
		// it, and without. And its hashes are the hashing's.
		let coins = coins();
		let (mut climbs, asked) = climbed(&coins);
		let levels: usize = coins.iter().map(|coin| coin.path.len()).sum();
		assert_eq!((climbs.len(), asked.len()), (levels, 2 * levels));
		assert!(!climbs.is_empty());
		let mut hashed = vec![0; (1 << circuits()[1].log_cols) << asked.log_rows()];
		asked.rows(&circuits()[1], &mut hashed);
		let (_, given) = table(&circuits()[1], &hashed).traffic();
		let mut puts = Vec::new();
		let mut wanted = Vec::new();
		for coin in &coins {
			let [first, second] = coin.blocks();
			puts.push(said(ENTRY, coin.number, &first));
			puts.push(said(ENTRY, coin.number.wrapping_add(1), &second));
			// (As the item says it, which knows of no climb.)
			let mut spent = first;
			spent[12..].fill(0);
			wanted.push(said(COIN_CLIMB, coin.number, &spent));
		}
		let key = |list: &Vec<F>| list.iter().map(|e| e.0).collect::<Vec<_>>();
		puts.sort_by_key(key);
		wanted.sort_by_key(key);
		for log_rows in [0, 8] {
			climbs.at_least(log_rows);
			let [hashes, sent, received] = says(&climbs).unwrap();
			assert!(hashes.len() == asked.len() && hashes.iter().all(|list| given.contains(list)));
			assert_eq!((&sent, &received), (&puts, &wanted));
		}
		// None at all says nothing.
		climbs.clear();
		assert!(climbs.is_empty() && climbs.log_rows() == 0);
		assert_eq!(says(&climbs), Some(Default::default()));
	}

	#[test]
	fn nothing_of_a_row_can_be_changed() {
		// A bit of any word the prover gives, changed: the rows don't hold, or
		// what they say isn't what it was.
		let (climbs, _) = climbed(&coins()[..2]);
		let before = says(&climbs).unwrap();
		let mut rng = FuzzRng::new(71);
		for row in 0..climbs.len() {
			for word in 0..at::FREE {
				for _ in 0..3 {
					let mut changed = climbs.clone();
					changed.rows[row][word] ^= 1 << rng.below(32);
					let said = says(&changed);
					assert!(said.is_none_or(|said| said != before), "{row}: word {word}");
				}
			}
		}
	}

	#[test]
	fn a_climb_is_whole() {
		// With any row of it left out, or there twice; begun again or ended within
		// it; or its rows in another order.
		let (all, _) = climbed(&[coin(7, 0b1101, 4), coin(9, 6, 2)]);
		let holds = |edit: &dyn Fn(&mut Vec<[u32; at::FREE]>)| {
			let mut other = all.clone();
			edit(&mut other.rows);
			says(&other).is_some()
		};
		assert!(holds(&|_| {}));
		for row in 0..6 {
			assert!(!holds(&|rows| {
				rows.remove(row);
			}));
			assert!(!holds(&|rows| rows.insert(row, rows[row])));
			assert!(!holds(&|rows| rows[row] = [0; at::FREE]));
			for mask in [at::FIRST, at::LAST] {
				assert!(!holds(&|rows| rows[row][mask] ^= !0), "{row}: {mask}");
			}
			assert!(!holds(&|rows| rows.swap(row, (row + 1) % 6)));
		}
		// Alone, but not at the table's end: the row after has to go on.
		assert!(!holds(&|rows| rows.truncate(3)));
		assert!(holds(&|rows| rows.truncate(4)));
		// A table of nothing but rows that go on, round from its last to its first.
		let (whole, _) = climbed(&[coin(7, 0, 4)]);
		let mut round = whole.clone();
		for row in &mut round.rows {
			(row[at::FIRST], row[at::LAST]) = (0, 0);
			row[at::COIN..][..8].fill(0);
		}
		assert!(says(&whole).is_some() && says(&round).is_none());
	}

	type Row = [u32; at::FREE];

	/// A climb's rows as a prover could make them who keeps no rule: of each, what
	/// it says is left of the position and what's left above, and which side is the
	/// way up. What it's given for a hash is anything, so that a row's own rules are
	/// all there is to hold it: with the same first half at every level, so that any
	/// may be the last.
	fn made_up(steps: &[(u64, u64, bool)]) -> Vec<Row> {
		let mut way = [[0xc01; 8], [0; 8]];
		let mut rows = Vec::new();
		for (at, (left, up, side)) in steps.iter().enumerate() {
			let mut row = [0; at::FREE];
			let masks = [true, at == 0, at + 1 == steps.len(), *side];
			row[..at::MASKS].copy_from_slice(&masks.map(|on| if on { !0 } else { 0 }));
			(row[at::HEIGHT], row[at::NUMBER]) = (at as u32 + 1, 7);
			row[at::HALF..][..4].fill(0xa1f);
			for (at, of) in [(at::LEFT, left), (at::UP, up)] {
				row[at..][..2].copy_from_slice(&[*of as u32, (of >> 32) as u32]);
			}
			if at == 0 {
				row[at::COIN..][..8].copy_from_slice(&way[0]);
			}
			let (own, other) = if *side { (8, 0) } else { (0, 8) };
			let given = [[0xa1f; 8], [0xb00 + at as u32; 8]];
			for of in 0..2 {
				row[at::NODES + 16 * of + own..][..8].copy_from_slice(&way[of]);
				row[at::NODES + 16 * of + other..][..8].fill(0xe51 + at as u32);
				row[at::GIVEN + 8 * of..][..8].copy_from_slice(&given[of]);
			}
			way = given;
			rows.push(row);
		}
		rows
	}

	fn holds(rows: &[Row]) -> bool {
		let mut climbs = Climbs::with_room(rows.len());
		climbs.rows.extend_from_slice(rows);
		says(&climbs).is_some()
	}

	#[test]
	fn a_climb_that_breaks_a_rule_doesnt_hold() {
		const POSITION: u64 = 0b101 << 38 | 0b1101 << 30 | 0b10110;
		let step = |left: u64| (left, left >> 1, left & 1 == 1);
		let steps = [step(POSITION), step(POSITION >> 1), step(POSITION >> 2)];
		let climb = made_up(&steps);
		assert!(holds(&climb));
		let refused = |why: &str, edit: &dyn Fn(&mut Vec<Row>)| {
			let mut rows = climb.clone();
			edit(&mut rows);
			assert!(!holds(&rows), "{why}");
		};
		// Each of these keeps every rule but one.
		refused("ended, and gone on from", &|rows| rows[1][at::LAST] = !0);
		refused("of another height", &|rows| {
			rows.iter_mut().for_each(|row| row[at::HEIGHT] += 4);
		});
		refused("a height passed over", &|rows| {
			rows[1..].iter_mut().for_each(|row| row[at::HEIGHT] += 1);
		});
		for word in at::NUMBER..at::HALF + 4 {
			refused("another's", &|rows| rows[0][word] ^= 1);
		}
		for word in 0..8 {
			refused("another coin", &|rows| rows[0][at::COIN + word] ^= 1);
			refused("a coin on the way", &|rows| rows[1][at::COIN + word] = 1);
			// (The way up is by the first of the two at first, and then by the second.)
			refused("not gone", &|rows| rows[0][at::NODES + 16 + word] = 1);
			for (row, beside) in [(0, 8), (1, 0)] {
				refused("beside, two nodes", &|rows| {
					rows[row][at::NODES + 16 + beside + word] ^= 1;
				});
				refused("beside, two nodes", &|rows| {
					rows[row][at::NODES + beside + word] ^= 1;
				});
			}
			for given in [0, 8] {
				refused("from another node", &|rows| {
					rows[1][at::NODES + 2 * given + 8 + word] ^= 1;
				});
			}
		}
		for word in 0..4 {
			refused("half of another", &|rows| rows[2][at::GIVEN + word] ^= 1);
		}
		// One that goes on from a row that's not in use, which says it's from
		// nothing.
		let mut from_none = made_up(&[(0, 0, false)]);
		from_none[0][at::NUMBER..at::HALF + 4].fill(0);
		from_none[0][at::GIVEN..][..4].fill(0);
		from_none.insert(0, [0; at::FREE]);
		assert!(holds(&from_none));
		from_none[1][at::FIRST] = 0;
		from_none[1][at::COIN..][..8].fill(0);
		from_none[1][at::NODES..][..8].fill(0);
		assert!(!holds(&from_none));
		// What's left of the position is all of it but the lowest bit: with any
		// other bit in it, from there on, the climb would be to another's node. In
		// either word, in the bit that goes from one to the other, and past the
		// highest there is.
		for bit in [0, 3, 30, 31, 32, 40, 62, 63] {
			let up = POSITION >> 1 ^ 1 << bit;
			let steps = [(POSITION, up, false), step(up), step(up >> 1)];
			assert!(!holds(&made_up(&steps)), "bit {bit}");
			// Nor is it other in the next row than this one says.
			let steps = [step(POSITION), step(up), step(up >> 1)];
			assert!(!holds(&made_up(&steps)), "bit {bit}");
		}
		// The side is the lowest bit's.
		for at in 0..3 {
			let mut steps = steps;
			steps[at].2 ^= true;
			assert!(!holds(&made_up(&steps)), "row {at}");
		}
	}

	#[test]
	fn two_climbs_to_one_node_dont_change_places() {
		// Two coins under one node, whose climbs are to the same one, with them
		// both: each without its own. If the one's first rows could go on with the
		// other's last, or the one's number be the other's, a coin would be spent
		// and the other taken away.
		let coins = [0b000, 0b100].map(|position| coin(7, position, 4));
		let [mut one, mut other] = coins;
		(other.number, other.path[3]) = (9, one.path[3]);
		let half = |of: &Coin| {
			let below = Coin {
				path: of.path[..2].to_vec(),
				..of.clone()
			};
			below.nodes()[0]
		};
		(one.path[2], other.path[2]) = (half(&other), half(&one));
		let [nodes, others] = [one.nodes(), other.nodes()];
		assert!(nodes[0] == others[0] && nodes[1] != others[1]);
		let (climbs, _) = climbed(&[one, other]);
		assert!(says(&climbs).is_some());
		let same = [
			at::NUMBER,
			at::HALF,
			at::HALF + 1,
			at::HALF + 2,
			at::HALF + 3,
		];
		for row in 1..4 {
			for forged in [false, true] {
				let mut spliced = climbs.clone();
				for at in row..4 {
					spliced.rows.swap(at, 4 + at);
				}
				if forged {
					// As if it had been the one's all along.
					for at in row..4 {
						for word in same {
							spliced.rows[at][word] = climbs.rows[0][word];
							spliced.rows[4 + at][word] = climbs.rows[4][word];
						}
					}
				}
				assert!(says(&spliced).is_none(), "from {row}, {forged}");
			}
		}
	}

	#[test]
	fn a_row_is_in_use_or_it_isnt() {
		let (climbs, _) = climbed(&coins()[..1]);
		let with = |row: [u32; at::FREE]| {
			let mut other = climbs.clone();
			other.rows.push(row);
			says(&other)
		};
		let nothing = [0; at::FREE];
		assert_eq!(with(nothing), says(&climbs));
		for word in 1..at::FREE {
			let mut idle = nothing;
			idle[word] = 1 << (word % 32);
			assert_eq!(with(idle), None, "word {word}");
			idle[word] = !0;
			assert_eq!(with(idle), None, "word {word}");
		}
		// In use in some of the mask's bits alone, with words of no other bits.
		for bits in [1, 1 << 31, 0xffff, !1, ENTRY, COIN_CLIMB, !COMPRESSION] {
			let mut partly = climbs.clone();
			for row in &mut partly.rows {
				*row = row.map(|word| word & bits);
			}
			assert_eq!(says(&partly), None, "{bits:x}");
		}
	}

	#[test]
	fn nothing_allocates() {
		let coins = coins();
		let mut climbs = Climbs::with_room(128);
		let mut asked = Compressions::with_room(256);
		let own = &circuits()[0];
		let mut words = vec![0; (1 << own.log_cols) << 8];
		crate::par::tests::started();
		let during = allocations_during(|| {
			for _ in 0..2 {
				climbs.clear();
				asked.clear();
				for coin in &coins {
					let of = (coin.position, &coin.coin);
					climbs.push(coin.number, of, &coin.path, &mut asked);
				}
				climbs.at_least(8);
				climbs.rows(own, &mut words);
			}
		});
		assert_eq!(during, 0);
	}

	#[test]
	#[should_panic(expected = "longer climbs than there's room for")]
	fn more_than_there_is_room_for() {
		let coin = coin(7, 5, 3);
		let of = (coin.position, &coin.coin);
		Climbs::with_room(2).push(7, of, &coin.path, &mut Compressions::with_room(8));
	}

	#[test]
	#[should_panic(expected = "a climb of no levels")]
	fn a_climb_of_no_levels() {
		Climbs::with_room(2).push(7, (5, &EMPTY), &[], &mut Compressions::with_room(8));
	}
}
