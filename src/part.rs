//! The row a part of a block's proof begins with, in place of the root
//! ([`crate::block`]): for a block too large for one proof, each proof after
//! the first. As the reference has it, but for names and the set of what's
//! signed.
//!
//! From how far the block had come ([`Within`]), which the prover gives and
//! the first hash is of:
//!
//! - **the logic** goes on from the registers the items before left: the
//!   row sends them as the first of the logic's thread ([`crate::items`]),
//!   and receives the last.
//! - **the state** goes on from the root it had after so many changes: the
//!   row begins the state's thread there ([`crate::change`]), and receives
//!   where it ends.
//!
//! Where the part ends is the prover's to say, as the root's is: if the
//! block ends here, it's whole, as much is made as spent and given, and the
//! second hash stated is of how far the chain has come, its next position
//! the logic's and its tip the header's the block had. If not, it's of how
//! far the block has come.
//!
//! [`ASKS`] compressions, asked of the hashing table. The row allocates
//! nothing.

use crate::ask::{COMPRESSION, LOGIC, REACH};
use crate::block::{
	self, ALONE_64, FIRST_64, HEADS, LAST_12, LAST_64, Laid, MIDDLE_64, PUBLIC, THREADS, compress,
	fix, mask, reg, registers, said, same, same_if, state_of, trees_hashed, within, within_hashed,
	words_of,
};
use crate::bus::{Bus, Gathered, Part, Silent};
use crate::circuit::{Circuit, Concrete, Ctx, Source, Sum, Symbolic};
use crate::compression::{Call, Compressions};
use crate::domain::{Domain, Hash};
use crate::field::F;
use crate::logic::Registers;
use crate::reach::{self, Trees, WITHIN, Within};

/// The heads of the compressions the row asks for, of the root's.
const OWN_HEADS: [usize; 5] = [FIRST_64, MIDDLE_64, LAST_64, LAST_12, ALONE_64];

/// The domains the row hashes in.
const KEYS: [Domain; 4] = [
	Domain::Within,
	Domain::Reach,
	Domain::NamesState,
	Domain::State,
];

/// How many compressions the row asks for.
pub const ASKS: usize = 14;

/// Where the words of the row are: all of them the prover's to give.
pub mod at {
	use crate::reach::WORDS;

	/// How far the block had come; the chaining values between, and the
	/// hash.
	pub const CAME: usize = 0;
	pub const BEGIN_CVS: usize = CAME + crate::reach::WITHIN;
	pub const BEGIN: usize = BEGIN_CVS + 32;
	/// The logic's kind, and its last registers ([`crate::items::said`]).
	pub const LOGIC_KIND: usize = BEGIN + 8;
	pub const LAST: usize = LOGIC_KIND + 1;
	/// The threads of the trees: each one's kind and how many changes it
	/// begins after, and its kind and how many it ends after; how many of
	/// each, together; and the roots they end with, one after another.
	pub const BEGINS: usize = LAST + crate::items::REGISTERS;
	pub const ENDS: usize = BEGINS + 6;
	pub const COUNTS: usize = ENDS + 6;
	pub const TREES: usize = COUNTS + 3;
	/// The names' part of the state they're of.
	pub const NAMED: usize = TREES + 24;
	/// How far the chain has come, if the block ends here; its hash, and its
	/// first block's.
	pub const AFTER: usize = NAMED + 8;
	pub const END_HALF: usize = AFTER + WORDS;
	pub const END: usize = END_HALF + 8;
	/// Whether the block ends here: all ones, or nothing. How far the block
	/// has come, hashed. The second hash stated.
	pub const CLOSES: usize = END + 8;
	pub const WITHIN_CVS: usize = CLOSES + 1;
	pub const WITHIN: usize = WITHIN_CVS + 32;
	pub const SAID: usize = WITHIN + 8;
	/// The kind of what the row asks of itself.
	pub const REACH_KIND: usize = SAID + 8;
	/// The compressions' heads, three words each, and the keys' first words.
	pub const HEADS: usize = REACH_KIND + 1;
	pub const KEYS: usize = HEADS + 3 * super::OWN_HEADS.len();
	pub const FREE: usize = KEYS + super::KEYS.len();
}

/// The words of what's fixed in the row: the kinds of its lists, and the
/// heads and keys of its hashes.
fn fixed() -> impl Iterator<Item = (usize, u32)> {
	let heads = OWN_HEADS.iter().enumerate().flat_map(|(at, head)| {
		let (len, flags) = HEADS[*head];
		[COMPRESSION, len, flags]
			.into_iter()
			.enumerate()
			.map(move |(word, value)| (at::HEADS + 3 * at + word, value))
	});
	let keys = KEYS
		.iter()
		.enumerate()
		.map(|(at, domain)| (at::KEYS + at, *domain as u32));
	let threads = THREADS
		.into_iter()
		.enumerate()
		.flat_map(|(tree, kind)| [(at::BEGINS + 2 * tree, kind), (at::ENDS + 2 * tree, kind)]);
	let kinds = [(at::LOGIC_KIND, LOGIC), (at::REACH_KIND, REACH)];
	kinds.into_iter().chain(threads).chain(heads).chain(keys)
}

/// Where the row has how far the block had come, and has.
const CAME: Laid = Laid {
	registers: at::CAME + reach::within::REGISTERS,
	counts: at::CAME + reach::within::COUNTS,
	state: at::CAME + reach::within::STATE,
	tip: at::CAME + reach::within::TIP,
	names: at::CAME + reach::within::NAMES,
	cvs: at::BEGIN_CVS,
	hash: at::BEGIN,
};
const AFTER: Laid = Laid {
	registers: at::LAST,
	counts: at::COUNTS,
	state: at::TREES,
	tip: CAME.tip,
	names: at::TREES + 8,
	cvs: at::WITHIN_CVS,
	hash: at::WITHIN,
};

/// The row: its constraints and its lists.
fn row<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
	let w: [C::V; at::FREE] = std::array::from_fn(|_| c.free());
	for (at, value) in fixed() {
		fix(c, &w, at, value);
	}
	let words = |at: usize, count: usize| -> &[C::V] { &w[at..at + count] };
	let head = |which: usize| words(at::HEADS + 3 * which, 3);
	let key = |which: usize| -> [Part<C::V>; 2] { [Some(words(at::KEYS + which, 1)), None] };
	let halves = |at: usize| -> [Part<C::V>; 2] { [Some(words(at, 4)), Some(words(at + 4, 4))] };
	let fours = |at: usize| -> [Part<C::V>; 4] {
		std::array::from_fn(|four| Some(words(at + 4 * four, 4)))
	};
	let heads = (head(0), head(1), head(2));
	// How far the block had come, hashed.
	within(bus, &w, CAME, (key(0), heads.0, heads.1, heads.2));
	// The logic: from the registers the items before left, to the last.
	bus.send(&registers(&w, at::LOGIC_KIND, CAME.registers));
	bus.receive(&registers(&w, at::LOGIC_KIND, at::LAST));
	// The trees: from the roots after the changes before, to the last. The
	// roots of the outputs and of the names aren't side by side in what the
	// block had come to, so the outputs' thread is begun on its own.
	for tree in 0..3 {
		let count = CAME.counts + tree;
		same(c, words(at::BEGINS + 2 * tree + 1, 1), words(count, 1));
	}
	let ends = (at::ENDS, at::COUNTS, at::TREES);
	threads_from(c, bus, &w, ends);
	let laid = (at::TREES, at::NAMED, at::AFTER + 3);
	state_of(bus, &w, laid, ([key(2), key(3)], head(4)));
	// Where the block ends, if it does here: whole, and as much made as
	// spent and given.
	let closes = &w[at::CLOSES];
	mask(c, closes);
	same_if(
		c,
		closes,
		words(at::LAST + reg::BODY, 8),
		words(at::LAST + reg::ID, 8),
	);
	same_if(
		c,
		closes,
		words(at::LAST + reg::MADE, 4),
		words(at::LAST + reg::SPENT, 4),
	);
	// How far the chain has come then: the height the block is of, the
	// position the logic left, the state, the tip.
	same(
		c,
		words(at::AFTER, 1),
		words(CAME.registers + reg::HEIGHT, 1),
	);
	same(c, words(at::AFTER + 1, 2), words(at::LAST + reg::NEXT, 2));
	same(c, words(at::AFTER + 11, 8), words(CAME.tip, 8));
	compress(
		bus,
		heads.0,
		key(1),
		fours(at::AFTER),
		words(at::END_HALF, 8),
	);
	let rest = [Some(words(at::AFTER + 16, 3)), None, None, None];
	compress(bus, head(3), halves(at::END_HALF), rest, words(at::END, 8));
	// Or how far the block has come: and which of the two is stated.
	within(bus, &w, AFTER, (key(0), heads.0, heads.1, heads.2));
	said(c, &w, (at::END, at::WITHIN, at::SAID), closes);
	let [begin_low, begin_high] = halves(at::BEGIN);
	let [said_low, said_high] = halves(at::SAID);
	bus.receive(&[
		Some(words(at::REACH_KIND, 1)),
		begin_low,
		begin_high,
		said_low,
		said_high,
	]);
}

/// The trees' threads, begun where the block had come to, and ended as
/// [`block::threads`] ends them.
fn threads_from<C: Ctx, B: Bus<C::V>>(
	c: &mut C,
	bus: &mut B,
	w: &[C::V],
	ends: (usize, usize, usize),
) {
	let words = |at: usize, count: usize| &w[at..at + count];
	let roots = [CAME.state, CAME.names, CAME.names + 8];
	for (tree, root) in roots.into_iter().enumerate() {
		let head = Some(words(at::BEGINS + 2 * tree, 2));
		bus.send(&[head, Some(words(root, 4)), Some(words(root + 4, 4))]);
	}
	let (ends, counts, after) = ends;
	for tree in 0..3 {
		let root = after + 8 * tree;
		let head = Some(words(ends + 2 * tree, 2));
		bus.receive(&[head, Some(words(root, 4)), Some(words(root + 4, 4))]);
		same(c, words(ends + 2 * tree + 1, 1), words(counts + tree, 1));
	}
}

/// The circuit of the row.
pub fn circuit() -> Circuit {
	let mut symbolic = Symbolic::new();
	let mut gathered = Gathered::default();
	row(&mut symbolic, &mut gathered);
	gathered.put(&mut symbolic);
	let public = (0..4).map(|at| Sum::of(Source::Public, 4 * at, 4));
	let list = std::iter::once(Sum::constant(F(REACH.into()))).chain(public);
	symbolic.send_public(list.collect());
	symbolic.finish(0, PUBLIC)
}

/// What a part's row is given.
pub struct Given<'a> {
	/// How far the block had come.
	pub came: &'a Within,
	/// The logic's last registers, and their number.
	pub last: (u32, &'a Registers),
	/// The trees after the changes.
	pub changed: &'a Trees,
	/// Whether the block ends here.
	pub closes: bool,
}

/// The part's row, made: the words the prover gives, and the two hashes
/// stated.
#[derive(Clone, Copy, Debug)]
pub struct Row {
	pub free: [u32; at::FREE],
	pub public: [u32; PUBLIC],
}

impl Default for Row {
	fn default() -> Self {
		Self {
			free: [0; at::FREE],
			public: [0; PUBLIC],
		}
	}
}

/// How far the block has come with the part, of what its row is `given`.
pub fn within_after(given: &Given) -> Within {
	Within {
		number: given.last.0,
		registers: *given.last.1,
		trees: *given.changed,
		..*given.came
	}
}

/// The part's row, of what it's `given`: its hashes asked of `asked`.
/// However wrong what it's given, a row is made: it then doesn't hold.
pub fn part(given: &Given, asked: &mut Compressions) -> Row {
	let mut w = [0; at::FREE];
	for (at, value) in fixed() {
		w[at] = value;
	}
	let mut hashed = |w: &mut [u32; at::FREE],
	                  cv: [u32; 8],
	                  block: [u32; 16],
	                  (len, flags): (u32, u32),
	                  at: usize| {
		let given = asked.push(Call {
			cv,
			block,
			len,
			flags,
			counter: 0,
		});
		w[at..at + 8].copy_from_slice(&given);
		given
	};
	// How far the block had come.
	let came = given.came.words();
	w[at::CAME..at::CAME + WITHIN].copy_from_slice(&came);
	let begin = within_hashed(&mut w, given.came, CAME, &mut hashed);
	// The logic and the trees.
	let (number, last) = given.last;
	w[at::LAST..at::LAST + crate::items::REGISTERS]
		.copy_from_slice(&crate::items::register_words(number, last));
	let came = &given.came.trees;
	for (tree, count) in [came.changes, came.named, came.slotted]
		.into_iter()
		.enumerate()
	{
		w[at::BEGINS + 2 * tree + 1] = count;
	}
	let (_, counts) = block::tree_words(given.changed);
	w[at::COUNTS..at::COUNTS + 3].copy_from_slice(&counts);
	for (tree, count) in counts.into_iter().enumerate() {
		w[at::ENDS + 2 * tree + 1] = count;
	}
	let state = trees_hashed(&mut w, given.changed, (at::TREES, at::NAMED), &mut hashed);
	// How far the chain has come, if the block ends here.
	let mut after = [0; reach::WORDS];
	after[0] = given.came.height();
	after[1..3].copy_from_slice(&w[at::LAST + reg::NEXT..at::LAST + reg::NEXT + 2]);
	after[3..11].copy_from_slice(&state);
	after[11..].copy_from_slice(&words_of(&given.came.tip));
	w[at::AFTER..at::AFTER + reach::WORDS].copy_from_slice(&after);
	let mut key = [0; 8];
	key[0] = Domain::Reach as u32;
	let mut first = [0; 16];
	first.copy_from_slice(&after[..16]);
	let half = hashed(&mut w, key, first, HEADS[FIRST_64], at::END_HALF);
	let mut rest = [0; 16];
	rest[..3].copy_from_slice(&after[16..]);
	let end = hashed(&mut w, half, rest, HEADS[LAST_12], at::END);
	// Or how far the block has come.
	let within = within_hashed(&mut w, &within_after(given), AFTER, &mut hashed);
	let said = if given.closes { end } else { within };
	w[at::CLOSES] = if given.closes { !0 } else { 0 };
	w[at::SAID..at::SAID + 8].copy_from_slice(&said);
	let mut public = [0; PUBLIC];
	public[..8].copy_from_slice(&begin);
	public[8..].copy_from_slice(&said);
	Row { free: w, public }
}

/// Into `out`, the part's table, of the circuit `circuit` is: one row.
pub fn rows(row: &Row, circuit: &Circuit, out: &mut [u32]) {
	assert!(out.len() == 1 << circuit.log_cols, "rows of another number");
	let mut concrete = Concrete::new(out, &row.free, &[], &[], &row.public);
	self::row(&mut concrete, &mut Silent);
	concrete.finish();
}

/// The words a part states, of the hashes of how far the block had come,
/// and how far the block or the chain has come.
pub fn stated(before: &Hash, after: &Hash) -> [u32; PUBLIC] {
	block::stated(before, after)
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::block::tests::{LOGIC_PARTS, TREE_PARTS, layout};
	use crate::circuit::{Table, balanced};
	use crate::coins::new_coins;
	use crate::compression;
	use crate::network::DEV;
	use crate::reach::Reach;
	use crate::test_support::allocations_during;
	use crate::transaction::{Draft, Signed, Transaction, output};
	use std::sync::OnceLock;

	fn circuits() -> &'static [Circuit; 3] {
		static MADE: OnceLock<[Circuit; 3]> = OnceLock::new();
		MADE.get_or_init(|| [circuit(), compression::circuit(), others()])
	}

	const OTHERS: usize = 2 * 43 + 6 * 10;

	/// A table that stands for the rest of a part's: its one row receives
	/// the logic's first registers and sends its last, and receives each
	/// tree's first root and sends its last.
	fn others() -> Circuit {
		let mut symbolic = Symbolic::new();
		let first = symbolic.free();
		for _ in 1..OTHERS {
			symbolic.free();
		}
		let mut at = symbolic.place(&first);
		symbolic.receive(layout(&mut at, &LOGIC_PARTS));
		symbolic.send(layout(&mut at, &LOGIC_PARTS));
		for _ in 0..3 {
			symbolic.receive(layout(&mut at, &TREE_PARTS));
			symbolic.send(layout(&mut at, &TREE_PARTS));
		}
		symbolic.finish(0, 0)
	}

	/// A part of a block, of a reward alone: from how far the block had
	/// come, to the registers `last` (of the number it has), and the trees
	/// `changed`.
	struct Of {
		came: Within,
		last: (u32, Registers),
		changed: Trees,
	}

	impl Of {
		fn given(&self, closes: bool) -> Given<'_> {
			Given {
				came: &self.came,
				last: (self.last.0, &self.last.1),
				changed: &self.changed,
				closes,
			}
		}

		/// Its row's other table's row.
		fn other(&self) -> Vec<u32> {
			let came = &self.came;
			let mut words = vec![LOGIC];
			words.extend(crate::items::register_words(came.number, &came.registers));
			words.push(LOGIC);
			words.extend(crate::items::register_words(self.last.0, &self.last.1));
			for (tree, kind) in THREADS.into_iter().enumerate() {
				let (roots, counts) = block::tree_words(&came.trees);
				words.extend([kind, counts[tree]]);
				words.extend(&roots[8 * tree..8 * tree + 8]);
				let (roots, counts) = block::tree_words(&self.changed);
				words.extend([kind, counts[tree]]);
				words.extend(&roots[8 * tree..8 * tree + 8]);
			}
			words.resize(1 << circuits()[2].log_cols, 0);
			words
		}

		/// How far the chain has come, if the block ends with the part.
		fn reach(&self) -> Reach {
			Reach {
				height: self.came.height(),
				next: self.last.1.next,
				state: self.changed.state(),
				tip: self.came.tip,
			}
		}
	}

	const A: [u8; 32] = *b"one key, its halves not the same";

	/// The registers of a block of height 15 as it begins, after the head
	/// of its reward, and after its reward.
	fn registers() -> [Registers; 3] {
		let begin = Registers::begin(15, (1 << 32) + 3).unwrap();
		let units = new_coins(15).unwrap();
		let reward = Draft::new(&[], &[output(&A, units, &[1; 4])]).unwrap();
		let reward = Signed::without_checking(Transaction::read(reward.as_bytes()).unwrap());
		let mut head = begin;
		head.head(&DEV, &reward.transaction().commitment(&DEV))
			.unwrap();
		let mut end = begin;
		end.paying(&DEV, &reward, |_| ()).unwrap();
		[begin, head, end]
	}

	/// The part of the block from after its reward's head, to the end.
	fn last() -> Of {
		let [_, head, end] = registers();
		Of {
			came: Within {
				number: 1,
				registers: head,
				trees: Trees {
					slotted: 1,
					..Trees::of(&[3; 32], &[10; 32], &[11; 32])
				},
				tip: std::array::from_fn(|at| at as u8),
			},
			last: (2, end),
			changed: Trees {
				changes: 1,
				outputs: [8; 32],
				slotted: 1,
				..Trees::of(&[3; 32], &[10; 32], &[11; 32])
			},
		}
	}

	/// The part of it from the beginning, to after the head.
	fn first() -> Of {
		let [begin, head, _] = registers();
		Of {
			came: Within {
				number: 0,
				registers: begin,
				..last().came
			},
			last: (1, head),
			changed: last().came.trees,
		}
	}

	fn made(row: &Row) -> Vec<u32> {
		let mut words = vec![0; 1 << circuits()[0].log_cols];
		rows(row, &circuits()[0], &mut words);
		words
	}

	fn hashed(asked: &Compressions) -> Vec<u32> {
		let circuit = &circuits()[1];
		let mut words = vec![0; (1 << circuit.log_cols) << asked.log_rows()];
		asked.rows(circuit, &mut words);
		words
	}

	fn table<'a>(circuit: &'a Circuit, words: &'a [u32], public: &'a [u32]) -> Table<'a> {
		Table {
			circuit,
			words,
			program: &[],
			public,
		}
	}

	/// Whether the row holds, and is balanced with the hashes asked and
	/// `other`.
	fn holds(row: &Row, asked: &Compressions, other: &[u32]) -> bool {
		let (words, done) = (made(row), hashed(asked));
		let [circuit, hashing, others] = circuits();
		let tables = [
			table(circuit, &words, &row.public),
			table(hashing, &done, &[]),
			table(others, other, &[]),
		];
		tables[0].broken().is_none() && balanced(&tables)
	}

	fn parted(of: &Of, closes: bool) -> (Row, Compressions) {
		let mut asked = Compressions::with_room(ASKS);
		let row = part(&of.given(closes), &mut asked);
		assert_eq!(asked.len(), ASKS);
		(row, asked)
	}

	#[test]
	fn the_circuit() {
		let circuit = &circuits()[0];
		assert_eq!((circuit.log_cols, circuit.constraints.len()), (9, 85));
		assert_eq!(
			(
				circuit.sends.len(),
				circuit.receives.len(),
				circuit.public_sends.len()
			),
			(18, 5, 1)
		);
		assert_eq!((circuit.public_words, circuit.program_cols), (PUBLIC, 0));
		assert!(circuit.muls.is_empty());
	}

	#[test]
	fn a_part_that_ends_the_block() {
		// It states how far the block had come, and how far the chain has:
		// its height, the logic's next position, the state's last root and
		// the tip the block had.
		let of = last();
		let (row, asked) = parted(&of, true);
		assert_eq!(row.public, stated(&of.came.hash(), &of.reach().hash()));
		assert!(holds(&row, &asked, &of.other()));
		// Stating anything else, it isn't balanced.
		for at in [0, 8, 15] {
			let mut other = row;
			other.public[at] ^= 1;
			assert!(!holds(&other, &asked, &of.other()));
		}
		// Nor with the rest of the part other than it is: the logic or the
		// state, as it begins or ends.
		let mut wrong = of.other();
		for at in [
			1,
			1 + 28,
			39 + 34,
			2 * 39 + 1,
			2 * 39 + 3,
			2 * 39 + 10 + 1,
			OTHERS - 1,
		] {
			let was = wrong[at];
			wrong[at] ^= 1;
			assert!(!holds(&row, &asked, &wrong), "word {at}");
			wrong[at] = was;
		}
		// Said not to end the block, it states how far the block has come.
		let (row, asked) = parted(&of, false);
		let given = of.given(false);
		assert_eq!(
			row.public,
			stated(&of.came.hash(), &within_after(&given).hash())
		);
		assert!(holds(&row, &asked, &of.other()));
	}

	#[test]
	fn a_part_within_a_transaction() {
		// Ending in a transaction, it states how far the block has come: the
		// registers as the head left them.
		let of = first();
		let (row, asked) = parted(&of, false);
		let after = within_after(&of.given(false));
		assert_eq!((after.number, after.registers), (1, registers()[1]));
		assert_eq!(row.public, stated(&of.came.hash(), &after.hash()));
		assert!(holds(&row, &asked, &of.other()));
		// The block doesn't end there: said to, the row doesn't hold.
		let (row, asked) = parted(&of, true);
		assert!(!holds(&row, &asked, &of.other()));
	}

	/// Whether the row of `of`, ending the block if `closes`, with `change`
	/// made to its words, holds.
	fn forced(of: &Of, closes: bool, change: impl Fn(&mut [u32; at::FREE])) -> bool {
		let (mut row, _) = parted(of, closes);
		change(&mut row.free);
		let words = made(&row);
		table(&circuits()[0], &words, &row.public)
			.broken()
			.is_none()
	}

	#[test]
	fn a_row_that_breaks_a_rule_doesnt_hold() {
		let of = last();
		assert!(forced(&of, true, |_| {}));
		assert!(forced(&of, false, |_| {}));
		// A block that isn't whole at the end, or makes other than it spent
		// and was given: if it ends there.
		for (at, closes) in [
			(at::LAST + reg::BODY + 3, true),
			(at::LAST + reg::MADE, true),
		] {
			assert!(!forced(&of, closes, |w| w[at] ^= 1), "word {at}");
			assert!(forced(&of, !closes, |w| w[at] ^= 1), "word {at}");
		}
		// A tree's thread begun after other than the changes before, or
		// ended after other than it counts; the chain after of another
		// height, next position or tip. (Its state is a hash's, which the
		// hashing's table binds.)
		for at in [
			at::BEGINS + 1,
			at::BEGINS + 3,
			at::BEGINS + 5,
			at::ENDS + 1,
			at::ENDS + 5,
			at::AFTER,
			at::AFTER + 2,
			at::AFTER + 11,
			at::AFTER + 18,
		] {
			assert!(!forced(&of, true, |w| w[at] ^= 1), "word {at}");
		}
		// Said to end the block neither or both ways; or stating other than
		// it says.
		assert!(!forced(&of, true, |w| w[at::CLOSES] = 1));
		assert!(!forced(&of, false, |w| w[at::CLOSES] = 1 << 31));
		assert!(!forced(&of, true, |w| w[at::CLOSES] = 0));
		assert!(!forced(&of, false, |w| w[at::CLOSES] = !0));
		assert!(!forced(&of, true, |w| w[at::SAID + 7] ^= 1));
		assert!(!forced(&of, false, |w| w[at::SAID] ^= 1));
		// A kind of list, a head or a key of a hash, that isn't what it is.
		for (at, _) in fixed() {
			assert!(!forced(&of, true, |w| w[at] ^= 1), "word {at}");
		}
	}

	#[test]
	fn nothing_allocates() {
		let of = last();
		let mut asked = Compressions::with_room(ASKS);
		let mut words = vec![0; 1 << circuits()[0].log_cols];
		let given = of.given(false);
		let n = allocations_during(|| {
			asked.clear();
			let row = part(&given, &mut asked);
			rows(&row, &circuits()[0], &mut words);
		});
		assert_eq!(n, 0);
	}

	#[test]
	#[should_panic(expected = "rows of another number")]
	fn rows_of_another_number() {
		let (row, _) = parted(&last(), true);
		rows(&row, &circuits()[0], &mut [0; 8]);
	}
}
