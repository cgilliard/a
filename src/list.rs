//! The list: what some transactions do, in their order, for whoever knows
//! the block to do to the state (`docs/proof.md`, "Proving transactions
//! before the block is known").
//!
//! A proof of transactions made before their block is known ([`crate::ahead`])
//! can't change the state: it doesn't know what the state will be. So what its
//! items would change they put on a list, an [`Entry`] each, and the proof
//! states the list's hash. A proof that knows the block takes the same list,
//! of the same hash, and does what it says.
//!
//! # A block of the list
//!
//! An entry is one or two blocks of sixteen words ([`Entry::blocks`]). The
//! first word of each is its kind ([`kind`]), then three words of the kind's
//! own, and three parts of four:
//!
//! ```text
//! SPENT      the position (2 words), 0 | the coin's hash (8) | of a climb (4)
//!   CLIMBED  the node's place (2), height | the rest of the node, and it after
//! MADE       0                         | the coin's hash (8) | 0
//! END        0                         | spent (4), made (4) | 0
//! UPDATED    0                         | the name's place (4), its record (8)
//!   WAS      0                         | the record there was (8) | 0
//! REVEALED   the commitment's height, 0 | the name's place (4), its record (8)
//!   WAS      0                         | the commitment (8) | 0
//! COMMITTED  0                         | the commitment (8) | 0
//! SHOWN      0                         | the secret (8) | 0
//! AGED       a height, the first position of its block (2) | 0
//! ```
//!
//! A coin made has no position: it takes the next there is, when the block's
//! known.
//!
//! A coin spent may have a second block, if its lowest levels were climbed ahead
//! ([`crate::coin_climb`]): the node of the state's tree that so many levels come
//! to, as it was then with the coin, and as it is without. They're two hashes,
//! which don't fit in a block with the kind: the first four words are in the
//! coin's own block. Whoever does the list may change that node for the other,
//! or take the coin from its position: which comes to the same.
//!
//! What `AGED` says, that the block at a height began at a position,
//! is for whoever has the blocks' slots to look at: what's spent under a
//! policy was held to it already. `END` is a transaction's, and comes after
//! all else of it: so the entries between two are one transaction's, to be
//! done together or left out together.
//!
//! # Its hash
//!
//! Each block is taken into the hash so far, which is the compression's
//! chaining value: one compression a block. It begins from a key of its own,
//! and every one has BLAKE3's flag of a parent, with nothing else hashed that
//! has both it and a chaining value that isn't a key. So a list's hash is of
//! nothing else, and nothing else's is of a list.
//!
//! # The table
//!
//! A row takes one block into the hash. The rows are a thread ([`LIST`]):
//! each receives how many blocks there were and their hash, and sends one
//! more and the hash with its own. Its block it receives from whoever says
//! that it's the one of that number ([`ENTRY`]): so the list has just the
//! blocks that are said, each once, in the order of their numbers. The table
//! doesn't look at what a block says.
//!
//! # Memory
//!
//! The circuit is made once, as the node starts; the rows are gathered into
//! room taken once ([`List::with_room`]), and made into the caller's memory.
//! After setup, nothing allocates.

use crate::ask::{COMPRESSION, ENTRY, LIST};
use crate::blake3::{KEYED_HASH, PARENT};
use crate::block::words_of;
use crate::bus::{Bus, Gathered, Silent};
use crate::circuit::{Circuit, Concrete, Ctx, Symbolic};
use crate::compression::{Call, Compressions};
use crate::domain::{Domain, Hash};
use crate::field::F;
use crate::par;

/// A block of the list, in words.
pub type Block = [u32; BLOCK];
pub const BLOCK: usize = 16;

/// The kinds of block: a bit each, so that a row can tell them apart.
pub mod kind {
	pub const SPENT: u32 = 1 << 0;
	pub const MADE: u32 = 1 << 1;
	pub const END: u32 = 1 << 2;
	pub const UPDATED: u32 = 1 << 3;
	pub const REVEALED: u32 = 1 << 4;
	/// The second block of either.
	pub const WAS: u32 = 1 << 5;
	pub const COMMITTED: u32 = 1 << 6;
	pub const SHOWN: u32 = 1 << 7;
	pub const AGED: u32 = 1 << 8;
	/// The second block of a coin spent, if its lowest levels were climbed.
	pub const CLIMBED: u32 = 1 << 9;
}

/// The node that a climb from a coin comes to ([`crate::coin_climb`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Climbed {
	/// How many levels it is up: one at least.
	pub levels: u32,
	/// The node with the coin, and without it.
	pub nodes: [Hash; 2],
}

/// What one item does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Entry {
	/// The coin at `position`, whose hash is `coin`, is spent: with the node
	/// that its lowest levels come to, if they were climbed.
	Spent {
		position: u64,
		coin: Hash,
		climbed: Option<Climbed>,
	},
	/// A coin is made: at the next position.
	Made { coin: Hash },
	/// A transaction's end: what it spent in all, and made.
	End { spent: u128, made: u128 },
	/// The record at `place` is `record`, where it was `was`.
	Updated {
		place: u128,
		was: Hash,
		record: Hash,
	},
	/// The commitment of the block at `height` is revealed, and `record` put
	/// at `place`, where there's none.
	Revealed {
		height: u32,
		commitment: Hash,
		place: u128,
		record: Hash,
	},
	/// A commitment to a name, for the block's slot.
	Committed { commitment: Hash },
	/// A secret shown, likewise.
	Shown { secret: Hash },
	/// The outputs of the block at `height` are said to begin at `first`.
	Aged { height: u32, first: u64 },
}

/// The most blocks an entry is.
pub const BLOCKS: usize = 2;

impl Entry {
	/// Its blocks, and how many of them it is.
	pub fn blocks(&self) -> ([Block; BLOCKS], usize) {
		let nothing = [0; BLOCK];
		let hash = |kind: u32, at: usize, hash: &Hash| {
			let mut block = nothing;
			block[0] = kind;
			block[at..at + 8].copy_from_slice(&words_of(hash));
			block
		};
		let four = |of: u128| -> [u32; 4] { std::array::from_fn(|at| (of >> (32 * at)) as u32) };
		let two = |of: u64| [of as u32, (of >> 32) as u32];
		let mut second = nothing;
		let mut count = 1;
		let first = match self {
			Self::Spent {
				position,
				coin,
				climbed,
			} => {
				let mut block = hash(kind::SPENT, 4, coin);
				block[1..3].copy_from_slice(&two(*position));
				if let Some(Climbed { levels, nodes }) = climbed {
					let [with, without] = nodes.each_ref().map(words_of);
					block[12..].copy_from_slice(&with[..4]);
					(second[0], second[3], count) = (kind::CLIMBED, *levels, 2);
					second[1..3].copy_from_slice(&two(position >> levels));
					second[4..8].copy_from_slice(&with[4..]);
					second[8..].copy_from_slice(&without);
				}
				block
			}
			Self::Made { coin } => hash(kind::MADE, 4, coin),
			Self::End { spent, made } => {
				let mut block = nothing;
				block[0] = kind::END;
				block[4..8].copy_from_slice(&four(*spent));
				block[8..12].copy_from_slice(&four(*made));
				block
			}
			Self::Updated { place, was, record } => {
				let mut block = hash(kind::UPDATED, 8, record);
				block[4..8].copy_from_slice(&four(*place));
				(second, count) = (hash(kind::WAS, 4, was), 2);
				block
			}
			Self::Revealed {
				height,
				commitment,
				place,
				record,
			} => {
				let mut block = hash(kind::REVEALED, 8, record);
				block[1] = *height;
				block[4..8].copy_from_slice(&four(*place));
				(second, count) = (hash(kind::WAS, 4, commitment), 2);
				block
			}
			Self::Committed { commitment } => hash(kind::COMMITTED, 4, commitment),
			Self::Shown { secret } => hash(kind::SHOWN, 4, secret),
			Self::Aged { height, first } => {
				let mut block = nothing;
				block[..2].copy_from_slice(&[kind::AGED, *height]);
				block[2..4].copy_from_slice(&two(*first));
				block
			}
		};
		([first, second], count)
	}
}

/// The flags of a block's compression.
const FLAGS: u32 = KEYED_HASH | PARENT;

/// The hash of a list with nothing on it: the key they all begin from.
pub const EMPTY: Hash = {
	let mut key = [0; 32];
	key[0] = Domain::List as u8;
	key
};
const _: () = assert!((Domain::List as u32) < 256);

/// The compression that takes `block` into a list of the hash `list`.
fn call(list: &Hash, block: &Block) -> Call {
	Call {
		cv: words_of(list),
		block: *block,
		len: 64,
		flags: FLAGS,
		counter: 0,
	}
}

/// The hash of a list of the hash `list`, with `entry` after what it has.
pub fn with(list: &Hash, entry: &Entry) -> Hash {
	let (blocks, count) = entry.blocks();
	blocks[..count].iter().fold(*list, |list, block| {
		let given = call(&list, block).given();
		std::array::from_fn(|at| given[at / 4].to_le_bytes()[at % 4])
	})
}

/// Where the words the prover gives are, in a row.
mod at {
	/// A mask: whether the row is in use.
	pub const ON: usize = 0;
	/// How many blocks there were, and their hash.
	pub const COUNT: usize = 1;
	pub const BEFORE: usize = 2;
	/// The row's own block, and the hash with it.
	pub const BLOCK: usize = 10;
	pub const AFTER: usize = 26;
	pub const FREE: usize = 34;
}

/// The row: its constraints and its lists.
fn row<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
	let free: [C::V; at::FREE] = std::array::from_fn(|_| c.free());
	let (one, ones) = (c.constant(1), c.constant(!0));
	let on = &free[at::ON];
	// The mask is one bit in every place. A row not in use is nothing.
	let turned = c.rotr(on, 1);
	let uneven = c.xor(on, &turned);
	c.zero(&uneven);
	let off = c.xor(on, &ones);
	for word in &free[1..] {
		c.disjoint(word, &off);
	}
	let head = [COMPRESSION, 64, FLAGS].map(|value| {
		let value = c.constant(value);
		c.and(on, &value)
	});
	let count = &free[at::COUNT];
	let next = c.add(count, &one);
	let heads = [(LIST, count), (ENTRY, count), (LIST, &next)].map(|(kind, count)| {
		let kind = c.constant(kind);
		[c.and(on, &kind), c.and(on, count)]
	});
	let four = |at: usize| Some(&free[at..at + 4]);
	let block = [0, 4, 8, 12].map(|part| four(at::BLOCK + part));
	let [before, after] = [at::BEFORE, at::AFTER].map(|at| [four(at), four(at + 4)]);
	bus.receive(&[Some(&heads[0]), before[0], before[1]]);
	bus.receive(&[Some(&heads[1]), block[0], block[1], block[2], block[3]]);
	bus.send(&[Some(&heads[2]), after[0], after[1]]);
	bus.send(&[
		Some(&head),
		before[0],
		before[1],
		block[0],
		block[1],
		block[2],
		block[3],
		after[0],
		after[1],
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

fn element(words: &[u32]) -> F {
	let whole = words.iter().rev();
	F(whole.fold(0, |whole, word| whole << 32 | u128::from(*word)))
}

/// The list that says a list of `count` blocks has the hash `list`, as it is on
/// the bus: for whatever begins one, and ends it.
pub fn said(count: u32, list: &Hash) -> [F; 3] {
	let words = words_of(list);
	[
		element(&[LIST, count]),
		element(&words[..4]),
		element(&words[4..]),
	]
}

/// A list as it's gathered: a proof's part of it.
#[derive(Clone, Debug)]
pub struct List {
	/// Its hash so far, and how many blocks it has.
	hash: Hash,
	count: u32,
	/// For each block of the proof's, the words of its row that the prover
	/// gives.
	rows: Vec<[u32; at::FREE]>,
	/// The fewest rows the table is to have, as a power of two.
	least: usize,
}

impl List {
	/// Room for `blocks` blocks. Allocates: made once.
	pub fn with_room(blocks: usize) -> Self {
		Self {
			hash: EMPTY,
			count: 0,
			rows: Vec::with_capacity(blocks),
			least: 0,
		}
	}

	/// To go on from a list of `count` blocks and the hash `hash`: none of its
	/// rows are had, and no fewest rows. The room is kept.
	pub fn clear_from(&mut self, count: u32, hash: &Hash) {
		(self.hash, self.count) = (*hash, count);
		self.rows.clear();
		self.least = 0;
	}

	/// Its hash so far.
	pub fn hash(&self) -> &Hash {
		&self.hash
	}

	/// How many blocks it has.
	pub fn count(&self) -> u32 {
		self.count
	}

	/// How many rows are in use.
	pub fn len(&self) -> usize {
		self.rows.len()
	}

	/// Whether none are.
	pub fn is_empty(&self) -> bool {
		self.rows.is_empty()
	}

	/// The blocks of the proof's own, in order: for tests.
	#[cfg(test)]
	pub(crate) fn blocks(&self) -> impl Iterator<Item = Block> {
		let rows = self.rows.iter();
		rows.map(|row| std::array::from_fn(|at| row[at::BLOCK + at]))
	}

	/// Puts `entry` after what it has: its hashes asked of `asked`.
	pub fn push(&mut self, entry: &Entry, asked: &mut Compressions) {
		let (blocks, count) = entry.blocks();
		for block in &blocks[..count] {
			assert!(
				self.rows.len() < self.rows.capacity(),
				"a longer list than there's room for"
			);
			let after = asked.push(call(&self.hash, block));
			let mut free = [0; at::FREE];
			(free[at::ON], free[at::COUNT]) = (!0, self.count);
			free[at::BEFORE..][..8].copy_from_slice(&words_of(&self.hash));
			free[at::BLOCK..][..BLOCK].copy_from_slice(block);
			free[at::AFTER..][..8].copy_from_slice(&after);
			self.rows.push(free);
			self.hash = std::array::from_fn(|at| after[at / 4].to_le_bytes()[at % 4]);
			self.count = self.count.wrapping_add(1);
		}
	}

	/// Has the table be of `2^log_rows` rows at the least.
	pub fn at_least(&mut self, log_rows: usize) {
		self.least = log_rows;
	}

	/// How many rows the table has, as a power of two: with rows that aren't in
	/// use to fill it out.
	pub fn log_rows(&self) -> usize {
		let needed = self.rows.len().next_power_of_two().trailing_zeros() as usize;
		needed.max(self.least)
	}

	/// Into `out`, the table's rows, of the circuit `circuit` is ([`circuit`]):
	/// of `2^log_rows` rows.
	pub fn rows(&self, circuit: &Circuit, out: &mut [u32]) {
		let cols = 1usize << circuit.log_cols;
		let count = 1usize << self.log_rows();
		assert!(out.len() == cols * count, "rows of another number");
		let idle = [0; at::FREE];
		par::chunks(out, cols, cols << 5, |from, part| {
			for (at, place) in part.chunks_exact_mut(cols).enumerate() {
				let own = self.rows.get(from / cols + at).unwrap_or(&idle);
				let mut concrete = Concrete::new(place, own, &[], &[], &[]);
				row(&mut concrete, &mut Silent);
				concrete.finish();
			}
		});
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::ask::{ENTRY, LIST};
	use crate::circuit::{Source, Sum, Table, balanced};
	use crate::compression;
	use crate::test_support::{FuzzRng, allocations_during};
	use std::sync::OnceLock;

	/// The table's circuit, the hashing's, and that of a table that asks.
	fn circuits() -> &'static [Circuit; 3] {
		static MADE: OnceLock<[Circuit; 3]> = OnceLock::new();
		MADE.get_or_init(|| [circuit(), compression::circuit(), asker()])
	}

	/// A table whose rows each say a block of the list, and whose first begins
	/// the list and ends it.
	fn asker() -> Circuit {
		let mut symbolic = Symbolic::new();
		let first = symbolic.free();
		for _ in 1..38 {
			symbolic.free();
		}
		let first = symbolic.place(&first);
		let of = |at: usize, count: usize| Sum::of(Source::Row, first + at, count);
		let block = (0..4).map(|part| of(2 + 4 * part, 4));
		symbolic.send(std::iter::once(of(0, 2)).chain(block).collect());
		symbolic.send(vec![of(18, 2), of(20, 4), of(24, 4)]);
		symbolic.receive(vec![of(28, 2), of(30, 4), of(34, 4)]);
		symbolic.finish(0, 0)
	}

	/// Its rows: `blocks`, each with its number; and the list's count and hash
	/// before them and after.
	fn asking(blocks: &[(u32, Block)], ends: [(u32, &Hash); 2]) -> Vec<u32> {
		let cols = 1usize << circuits()[2].log_cols;
		let mut words = vec![0; cols * blocks.len().max(1).next_power_of_two()];
		for ((number, block), row) in blocks.iter().zip(words.chunks_exact_mut(cols)) {
			row[..2].copy_from_slice(&[ENTRY, *number]);
			row[2..18].copy_from_slice(block);
		}
		for ((count, hash), at) in ends.into_iter().zip([18, 28]) {
			words[at..at + 2].copy_from_slice(&[LIST, count]);
			words[at + 2..at + 10].copy_from_slice(&words_of(hash));
		}
		words
	}

	/// One of each kind, no two hashes the same.
	fn entries() -> [Entry; 9] {
		[
			Entry::Spent {
				position: 0x0102_0304_0506,
				coin: [0x11; 32],
				climbed: None,
			},
			Entry::Made { coin: [0x22; 32] },
			Entry::Aged {
				height: 77,
				first: 0x0708_090a_0b0c,
			},
			Entry::Shown { secret: [0x33; 32] },
			Entry::Updated {
				place: 0x0f0e_0d0c_0b0a_0908_0706_0504_0302_0100,
				was: [0x44; 32],
				record: [0x55; 32],
			},
			Entry::Revealed {
				height: 99,
				commitment: [0x66; 32],
				place: 5 << 96 | 6 << 64 | 7 << 32 | 8,
				record: [0x77; 32],
			},
			Entry::Committed {
				commitment: [0x88; 32],
			},
			Entry::End {
				spent: 1 << 96 | 2 << 64 | 3 << 32 | 4,
				made: 5 << 96 | 6,
			},
			Entry::Spent {
				position: 0x0102_0304_0506,
				coin: [0x99; 32],
				climbed: Some(Climbed {
					levels: 4,
					nodes: [std::array::from_fn(|at| at as u8), [0xaa; 32]],
				}),
			},
		]
	}

	/// The blocks of `entries`, numbered from `first`.
	fn numbered(first: u32, entries: &[Entry]) -> Vec<(u32, Block)> {
		let blocks = entries.iter().flat_map(|entry| {
			let (blocks, count) = entry.blocks();
			blocks.into_iter().take(count)
		});
		(first..).zip(blocks).collect()
	}

	/// `entries` gathered after a list of `came`.
	fn gathered(came: (u32, Hash), entries: &[Entry]) -> (List, Compressions) {
		let mut list = List::with_room(16);
		let mut asked = Compressions::with_room(16);
		list.clear_from(came.0, &came.1);
		for entry in entries {
			list.push(entry, &mut asked);
		}
		(list, asked)
	}

	fn table<'a>(circuit: &'a Circuit, words: &'a [u32]) -> Table<'a> {
		Table {
			circuit,
			words,
			program: &[],
			public: &[],
		}
	}

	/// Whether the list's rows hold, and with `blocks` said and the list from
	/// one of `ends` to the other, what's sent is what's received.
	fn holds(
		list: &List,
		asked: &Compressions,
		blocks: &[(u32, Block)],
		ends: [(u32, &Hash); 2],
	) -> bool {
		let [own, hashing, asker] = circuits();
		let mut words = vec![0; (1 << own.log_cols) << list.log_rows()];
		list.rows(own, &mut words);
		let mut hashed = vec![0; (1 << hashing.log_cols) << asked.log_rows()];
		asked.rows(hashing, &mut hashed);
		let asking = asking(blocks, ends);
		let tables = [
			table(own, &words),
			table(hashing, &hashed),
			table(asker, &asking),
		];
		tables[0].broken().is_none() && balanced(&tables)
	}

	#[test]
	fn the_circuit() {
		let circuit = &circuits()[0];
		assert_eq!((circuit.log_cols, circuit.program_cols), (6, 0));
		assert!(circuit.muls.is_empty() && circuit.public_sends.is_empty());
		let lens = |lists: &[Vec<Sum>]| lists.iter().map(Vec::len).collect::<Vec<_>>();
		assert_eq!(lens(&circuit.sends), [3, 9]);
		assert_eq!(lens(&circuit.receives), [3, 5]);
	}

	#[test]
	fn what_a_block_says() {
		let blocks: Vec<Block> = numbered(0, &entries()).iter().map(|(_, b)| *b).collect();
		let of = |byte: u32| [byte * 0x0101_0101; 8];
		let block = |head: [u32; 4], rest: [&[u32]; 2]| -> Block {
			let words = [&head[..], rest[0], rest[1]].concat();
			std::array::from_fn(|at| words.get(at).copied().unwrap_or(0))
		};
		let expected = [
			block([kind::SPENT, 0x0304_0506, 0x0102, 0], [&of(0x11), &[]]),
			block([kind::MADE, 0, 0, 0], [&of(0x22), &[]]),
			block([kind::AGED, 77, 0x090a_0b0c, 0x0708], [&[], &[]]),
			block([kind::SHOWN, 0, 0, 0], [&of(0x33), &[]]),
			block(
				[kind::UPDATED, 0, 0, 0],
				[
					&[0x0302_0100, 0x0706_0504, 0x0b0a_0908, 0x0f0e_0d0c],
					&of(0x55),
				],
			),
			block([kind::WAS, 0, 0, 0], [&of(0x44), &[]]),
			block([kind::REVEALED, 99, 0, 0], [&[8, 7, 6, 5], &of(0x77)]),
			block([kind::WAS, 0, 0, 0], [&of(0x66), &[]]),
			block([kind::COMMITTED, 0, 0, 0], [&of(0x88), &[]]),
			block([kind::END, 0, 0, 0], [&[4, 3, 2, 1], &[6, 0, 0, 5]]),
			// (The node is another number than the coin, so many levels up.)
			block(
				[kind::SPENT, 0x0304_0506, 0x0102, 0],
				[
					&of(0x99),
					&[0x0302_0100, 0x0706_0504, 0x0b0a_0908, 0x0f0e_0d0c],
				],
			),
			block(
				[kind::CLIMBED, 0x2030_4050, 0x0010, 4],
				[
					&[0x1312_1110, 0x1716_1514, 0x1b1a_1918, 0x1f1e_1d1c],
					&of(0xaa),
				],
			),
		];
		assert_eq!(blocks, expected);
		// No block says two things: each kind is a bit of its own.
		let kinds = [
			kind::SPENT,
			kind::MADE,
			kind::END,
			kind::UPDATED,
			kind::REVEALED,
			kind::WAS,
			kind::COMMITTED,
			kind::SHOWN,
			kind::AGED,
			kind::CLIMBED,
		];
		let all = kinds.iter().fold(0u32, |all, kind| {
			assert!(kind.is_power_of_two() && all & kind == 0);
			all | kind
		});
		assert_eq!(all.count_ones() as usize, kinds.len());
	}

	#[test]
	fn its_hash_is_of_its_entries_in_order() {
		let whole = entries()
			.iter()
			.fold(EMPTY, |list, entry| with(&list, entry));
		let (list, asked) = gathered((0, EMPTY), &entries());
		assert_eq!((list.hash(), list.count()), (&whole, 12));
		assert_eq!((list.len(), asked.len()), (12, 12));
		assert!(!list.is_empty());
		// Each entry is in it, and where it is.
		for at in 0..entries().len() {
			let mut other = entries().to_vec();
			let entry = other.remove(at);
			let of =
				|entries: &[Entry]| entries.iter().fold(EMPTY, |list, entry| with(&list, entry));
			assert_ne!(of(&other), whole, "without {at}");
			other.insert((at + 1) % (other.len() + 1), entry);
			assert_ne!(of(&other), whole, "{at} elsewhere");
		}
		// It's no domain's hash: of its key and first block neither.
		let (blocks, _) = entries()[1].blocks();
		let bytes: Vec<u8> = blocks[0]
			.iter()
			.flat_map(|word| word.to_le_bytes())
			.collect();
		let first = with(&EMPTY, &entries()[1]);
		assert_ne!(first, crate::domain::hash(Domain::List, &[&bytes]));
	}

	#[test]
	fn a_list_goes_on_in_its_table() {
		// From nothing, and from what another proof left, whose count goes on.
		let before = entries()[2..5]
			.iter()
			.fold(EMPTY, |list, entry| with(&list, entry));
		for came in [(0, EMPTY), (4, before)] {
			let (list, asked) = gathered(came, &entries());
			let blocks = numbered(came.0, &entries());
			let ends = [(came.0, &came.1), (list.count(), list.hash())];
			assert!(holds(&list, &asked, &blocks, ends));
		}
		// One of nothing leaves it as it is.
		let (list, asked) = gathered((4, before), &[]);
		assert!(holds(&list, &asked, &[], [(4, &before), (4, &before)]));
	}

	#[test]
	fn its_just_what_is_said_in_order() {
		// Not with a block left out of what's said, one more, two in each
		// other's place, or any word of one another; nor from or to another hash
		// or count than it has.
		let (list, asked) = gathered((3, [9; 32]), &entries());
		let blocks = numbered(3, &entries());
		let (began, ended) = ([9; 32], *list.hash());
		let ends = [(3, &began), (15, &ended)];
		assert!(holds(&list, &asked, &blocks, ends));
		let refused = |blocks: &[(u32, Block)], ends: [(u32, &Hash); 2]| {
			assert!(!holds(&list, &asked, blocks, ends));
		};
		refused(&blocks[1..], ends);
		refused(&[&blocks[..], &blocks[..1]].concat(), ends);
		let mut other = blocks.clone();
		(other[0].1, other[1].1) = (blocks[1].1, blocks[0].1);
		refused(&other, ends);
		for word in 0..BLOCK {
			let mut other = blocks.clone();
			other[4].1[word] ^= 1 << word;
			refused(&other, ends);
		}
		refused(&blocks, [(2, &began), (15, &ended)]);
		refused(&blocks, [(3, &began), (14, &ended)]);
		refused(&blocks, [(3, &[8; 32]), (15, &ended)]);
		refused(&blocks, [(3, &began), (15, &began)]);
	}

	#[test]
	fn nothing_of_a_row_can_be_changed() {
		// A bit of any word the prover gives, changed: the row doesn't hold, or
		// what it says isn't what it was.
		let (list, _) = gathered((3, [9; 32]), &entries()[..1]);
		let own = &circuits()[0];
		let made = |free: &[u32; at::FREE]| {
			let mut words = vec![0; 1 << own.log_cols];
			let mut concrete = Concrete::new(&mut words, free, &[], &[], &[]);
			row(&mut concrete, &mut Silent);
			concrete.finish();
			words
		};
		let free = list.rows[0];
		let words = made(&free);
		let before = table(own, &words);
		assert!(before.broken().is_none());
		let mut rng = FuzzRng::new(61);
		for word in 0..at::FREE {
			for _ in 0..4 {
				let mut changed = free;
				changed[word] ^= 1 << rng.below(32);
				let words = made(&changed);
				let changed = table(own, &words);
				let held = changed.broken().is_none();
				assert!(
					!held || changed.traffic() != before.traffic(),
					"word {word}"
				);
			}
		}
		// One in use in some of the mask's bits alone, with words of no other bits:
		// it would say what it likes, and ask for no hash of it.
		for bits in [1, 1 << 31, 0xffff, !COMPRESSION, LIST | ENTRY] {
			let partly = free.map(|word| word & bits);
			assert_eq!(partly[at::ON], bits);
			assert!(table(own, &made(&partly)).broken().is_some(), "{bits:x}");
		}
		// Nor does one not in use say anything.
		for word in 1..at::FREE {
			let mut idle = [0; at::FREE];
			idle[word] = 1;
			assert!(table(own, &made(&idle)).broken().is_some(), "word {word}");
		}
		let words = made(&[0; at::FREE]);
		assert!(table(own, &words).broken().is_none());
	}

	#[test]
	fn nothing_allocates() {
		let mut list = List::with_room(16);
		let mut asked = Compressions::with_room(16);
		let own = &circuits()[0];
		let mut words = vec![0; (1 << own.log_cols) << 4];
		crate::par::tests::started();
		let during = allocations_during(|| {
			list.clear_from(0, &EMPTY);
			for entry in entries() {
				list.push(&entry, &mut asked);
			}
			list.at_least(4);
			list.rows(own, &mut words);
			std::hint::black_box(said(list.count(), list.hash()));
		});
		assert_eq!(during, 0);
	}

	#[test]
	#[should_panic(expected = "a longer list than there's room for")]
	fn more_than_there_is_room_for() {
		let mut list = List::with_room(1);
		let mut asked = Compressions::with_room(4);
		list.push(&entries()[4], &mut asked);
	}
}
