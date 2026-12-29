//! SHA-256 of the secrets that policies ask for ([`crate::policy`]), as a
//! table: a secret is 32 bytes, so its hash is one compression, of the secret
//! and what SHA-256 pads it with. It's done for whoever asks
//! ([`crate::ask`]), and asks nothing itself.
//!
//! # A row
//!
//! A round. It has the eight words the round begins with, the two that are
//! new after it, and the sixteen words of the block's schedule from its own
//! on. Each is held to the row before's: the words move along by one, and
//! the last of the sixteen is made of the others.
//!
//! # A secret
//!
//! Its rows are 64, one after another. The first receives the list that says
//! the secret, and its words are the secret's, the padding's, and those
//! SHA-256 begins with. The last receives the list that says the lock: what
//! the round leaves, and what SHA-256 began with, added. Both have the number
//! of the policy that asks, which is no other's, and which the rows of a
//! secret hand on. So whatever the prover says a secret comes to is what it
//! does.
//!
//! # The clock
//!
//! Which round a row is, is a bit at its place among 64: two words, which are
//! the row before's with the bit moved up one, and past the last back to the
//! first. Where the bit is at the first place, the row is a secret's first,
//! and then it's the only bit there is. So the row whose bit is at the last
//! place comes 63 rows after a first, with each round between.
//!
//! A round's constant is had from the clock too. The bit, turned down by each
//! number of places there is, falls on every bit of a word once; and which of
//! them are to be set, for each turn and each half of the rounds, is what's
//! constant. A constraint takes both halves at a time: as only one of the two
//! words has a bit, `(low ^ M) & (high ^ N)` is `low & N ^ high & M`, and the
//! constant `M & N`.
//!
//! # A secret nobody asks for
//!
//! The table is made of whole secrets. Those past the last asked for are of
//! zeros, and say they're for nobody: and their rows are true, and say
//! nothing.
//!
//! # Memory
//!
//! The circuit is made once, as the node starts. The rows a proof needs are
//! gathered into room taken once ([`Locks::with_room`]), and made into the
//! caller's memory, divided among the prover's threads ([`crate::par`]).
//! After setup, nothing allocates.

use crate::ask::{LOCK, SECRET};
use crate::bus::{Bus, Gathered, Silent};
use crate::circuit::{Circuit, Concrete, Ctx, Source, Symbolic};
use crate::domain::Hash;
use crate::par;
use crate::scrypt::{BEGUN, ROUNDS};

/// How many rows a secret takes, as a power of two.
pub const LOG_ROWS: usize = 6;
/// And as a number: a round each.
pub const ROWS: usize = 1 << LOG_ROWS;
const _: () = assert!(ROUNDS.len() == ROWS);

/// The words of the block after the secret's eight: a bit, zeros, and the
/// length in bits.
const PADDING: [u32; 8] = [0x8000_0000, 0, 0, 0, 0, 0, 0, 256];

/// Where the words are that the prover gives, all at the start of a row in
/// this order: of them, what the row after reads.
mod at {
	/// Masks, each all ones or nothing: whether the row is a secret's first,
	/// its last, and one of a secret that's asked for.
	pub const FIRST: usize = 0;
	pub const LAST: usize = 1;
	pub const ON: usize = 2;
	/// The number of the policy that asks.
	pub const NUMBER: usize = 3;
	/// The clock: the bit of a round of the first 32, and of the rest.
	pub const LOW: usize = 4;
	pub const HIGH: usize = 5;
	/// The schedule, from the round's own word on.
	pub const WORDS: usize = 6;
	/// The eight words the round begins with, and the two that are new after
	/// it: the first and the fifth.
	pub const STATE: usize = 22;
	pub const NEW: usize = 30;
	pub const FREE: usize = 32;
}

/// For each number of places the clock is turned down by, the bits of the
/// rounds' constants that its first word gives, and its second: the bit `j`
/// of the word turned by `r` is of the round `j + r`, round 32.
const PICKED: [[u32; 2]; 32] = {
	let mut picked = [[0; 2]; 32];
	let mut turned = 0;
	while turned < 32 {
		let mut bit = 0;
		while bit < 32 {
			let round = (bit + turned) % 32;
			picked[turned][0] |= ROUNDS[round] & (1 << bit);
			picked[turned][1] |= ROUNDS[32 + round] & (1 << bit);
			bit += 1;
		}
		turned += 1;
	}
	picked
};

/// `a` turned down by each of `by`, all XORed together.
fn turned<C: Ctx, const N: usize>(c: &mut C, a: &C::V, by: [u32; N]) -> C::V {
	let zero = c.constant(0);
	by.into_iter().fold(zero, |sum, by| {
		let turned = c.rotr(a, by);
		c.xor(&sum, &turned)
	})
}

/// What the schedule mixes a word into: turned by two numbers, and moved
/// down by a third.
fn mixed<C: Ctx>(c: &mut C, a: &C::V, by: [u32; 2], down: u32) -> C::V {
	let turned = turned(c, a, by);
	let moved = c.rotr(a, down);
	let kept = c.constant(!0 >> down);
	let moved = c.and(&moved, &kept);
	c.xor(&turned, &moved)
}

/// The constant of the round whose clock is `low` and `high`.
fn constant<C: Ctx>(c: &mut C, low: &C::V, high: &C::V) -> C::V {
	let zero = c.constant(0);
	let sum = (0..).zip(PICKED).fold(zero, |sum, (by, [first, second])| {
		let turned = [c.rotr(low, by), c.rotr(high, by)];
		let picked = [c.constant(first), c.constant(second)];
		let a = c.xor(&turned[0], &picked[1]);
		let b = c.xor(&turned[1], &picked[0]);
		let both = c.and(&a, &b);
		let always = c.constant(first & second);
		let part = c.xor(&both, &always);
		c.xor(&sum, &part)
	});
	c.checkpoint(&sum)
}

/// `word` with its bytes the other way about.
fn swapped<C: Ctx>(c: &mut C, word: &C::V) -> C::V {
	let (once, thrice) = (c.rotr(word, 8), c.rotr(word, 24));
	let differs = c.xor(&once, &thrice);
	let odd = c.constant(0xff00_ff00);
	let part = c.and(&differs, &odd);
	c.xor(&thrice, &part)
}

/// A row, written once.
fn row<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
	let free: [C::V; at::FREE] = std::array::from_fn(|_| c.free());
	let w = |at: usize| &free[at];
	let (first, last, on, number) = (w(at::FIRST), w(at::LAST), w(at::ON), w(at::NUMBER));
	let (low, high) = (w(at::LOW), w(at::HIGH));
	let words = &free[at::WORDS..][..16];
	let state = &free[at::STATE..][..8];
	let before = |c: &mut C, at: usize| c.of(Source::Before, at);
	let (ones, one, top) = (c.constant(!0), c.constant(1), c.constant(1 << 31));
	// Each mask is one bit in every place.
	for mask in [first, last, on] {
		let turned = c.rotr(mask, 1);
		let uneven = c.xor(mask, &turned);
		c.zero(&uneven);
	}
	let goes = c.xor(first, &ones);

	// The clock: the row before's, moved up a place, the highest bit of each
	// word going to the other's lowest. A first row is where the first bit is
	// set, which is all of it then; and a last, where the last is.
	let was = [before(c, at::LOW), before(c, at::HIGH)].map(|word| c.rotr(&word, 31));
	let both = c.xor(&was[0], &was[1]);
	let over = c.and(&both, &one);
	for (word, was) in [low, high].into_iter().zip(&was) {
		let moved = c.xor(was, &over);
		let differs = c.xor(word, &moved);
		c.zero(&differs);
	}
	let differs = c.xor(first, low);
	c.disjoint(&differs, &one);
	let differs = c.xor(low, &one);
	c.disjoint(&differs, first);
	c.disjoint(high, first);
	let differs = c.xor(last, high);
	c.disjoint(&differs, &top);

	// Whom a secret is for is the same through all its rows.
	for at in [at::ON, at::NUMBER] {
		let was = before(c, at);
		let differs = c.xor(&free[at], &was);
		c.disjoint(&differs, &goes);
	}

	// `word`, held to be `begins` in a first row and `was` in any other.
	let held = |c: &mut C, word: &C::V, begins: u32, was: &C::V| {
		let begins = c.constant(begins);
		let differs = c.xor(was, &begins);
		let changed = c.xor(was, word);
		c.anded(&differs, first, &changed);
	};
	// The schedule: the row before's, a word on. A first row's are the
	// secret's, which are whatever they are, and the padding.
	for (at, word) in words[..8].iter().enumerate() {
		let was = before(c, at::WORDS + at + 1);
		let differs = c.xor(word, &was);
		c.disjoint(&differs, &goes);
	}
	for at in 8..15 {
		let was = before(c, at::WORDS + at + 1);
		held(c, &words[at], PADDING[at - 8], &was);
	}
	let next = {
		let was = before(c, at::WORDS);
		let far = mixed(c, &words[0], [7, 18], 3);
		let near = mixed(c, &words[13], [17, 19], 10);
		let sum = c.add(&was, &far);
		let sum = c.add(&sum, &words[8]);
		c.add(&sum, &near)
	};
	held(c, &words[15], PADDING[7], &next);

	// The state the round begins with: what the row before leaves.
	for (at, word) in state.iter().enumerate() {
		let was = match at {
			0 => before(c, at::NEW),
			4 => before(c, at::NEW + 1),
			_ => before(c, at::STATE + at - 1),
		};
		held(c, word, BEGUN[at], &was);
	}
	// The round.
	let [a, b, d, e, f, g, h, i] = std::array::from_fn(|at| &state[at]);
	let sum = turned(c, f, [6, 11, 25]);
	let sum = c.add(i, &sum);
	let differs = c.xor(g, h);
	let picked = c.and(f, &differs);
	let choice = c.xor(&picked, h);
	let sum = c.add(&sum, &choice);
	let round = constant(c, low, high);
	let sum = c.add(&sum, &round);
	let sum = c.add(&sum, &words[0]);
	let fifth = c.add(e, &sum);
	let (ab, ad) = (c.xor(a, b), c.xor(a, d));
	let differ = c.and(&ab, &ad);
	let most = c.xor(&differ, a);
	let first_sum = c.add(&sum, &most);
	let turned = turned(c, a, [2, 13, 22]);
	let new = c.add(&first_sum, &turned);
	for (word, made) in free[at::NEW..].iter().zip([&new, &fifth]) {
		let differs = c.xor(word, made);
		c.zero(&differs);
	}

	// What's said: the secret, as its first row has it, and what its last
	// leaves, added to what SHA-256 began with. Each word is a secret's four
	// bytes, the first the highest here, and the lowest there.
	let after = [&free[at::NEW], a, b, d, &free[at::NEW + 1], f, g, h];
	let after: [C::V; 8] = std::array::from_fn(|at| {
		let begun = c.constant(BEGUN[at]);
		c.add(after[at], &begun)
	});
	for (kind, mask, said) in [(SECRET, first, &words[..8]), (LOCK, last, &after)] {
		let said_by = c.and(mask, on);
		let turned: [C::V; 8] = std::array::from_fn(|at| swapped(c, &said[at]));
		let kind = c.constant(kind);
		let head = [c.and(&said_by, &kind), c.and(&said_by, number)];
		let list = turned.map(|word| c.and(&word, &said_by));
		bus.receive(&[Some(&head), Some(&list[..4]), Some(&list[4..])]);
	}
}

/// The table's circuit. Allocates: made once.
pub fn circuit() -> Circuit {
	let mut symbolic = Symbolic::new();
	let mut bus = Gathered::default();
	row(&mut symbolic, &mut bus);
	bus.put(&mut symbolic);
	symbolic.finish(0, 0)
}

/// The rows of `secret`, asked for by the policy numbered `asked`, or by
/// nobody; and its lock. Each row's words that the prover gives.
fn rows_of(asked: Option<u32>, secret: &Hash) -> ([[u32; at::FREE]; ROWS], Hash) {
	let mut words = [0u32; ROWS + 16];
	for (word, four) in words.iter_mut().zip(secret.as_chunks::<4>().0) {
		*word = u32::from_be_bytes(*four);
	}
	words[8..16].copy_from_slice(&PADDING);
	for at in 16..words.len() {
		let (a, b) = (words[at - 15], words[at - 2]);
		let far = a.rotate_right(7) ^ a.rotate_right(18) ^ (a >> 3);
		let near = b.rotate_right(17) ^ b.rotate_right(19) ^ (b >> 10);
		let sum = words[at - 16].wrapping_add(far);
		words[at] = sum.wrapping_add(words[at - 7]).wrapping_add(near);
	}
	let mask = |set: bool| if set { !0 } else { 0 };
	let mut state = BEGUN;
	let rows = std::array::from_fn(|round| {
		let mut free = [0; at::FREE];
		free[at::FIRST] = mask(round == 0);
		free[at::LAST] = mask(round == ROWS - 1);
		free[at::ON] = mask(asked.is_some());
		free[at::NUMBER] = asked.unwrap_or(0);
		free[at::LOW + round / 32] = 1 << (round % 32);
		free[at::WORDS..][..16].copy_from_slice(&words[round..][..16]);
		free[at::STATE..][..8].copy_from_slice(&state);
		let [a, b, c, d, e, f, g, h] = state;
		let sum = (h.wrapping_add(e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25)))
			.wrapping_add((e & f) ^ (!e & g))
			.wrapping_add(ROUNDS[round])
			.wrapping_add(words[round]);
		let most = (a & b) ^ (a & c) ^ (b & c);
		let turned = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
		let new = [
			sum.wrapping_add(most).wrapping_add(turned),
			d.wrapping_add(sum),
		];
		free[at::NEW..].copy_from_slice(&new);
		state = [new[0], a, b, c, new[1], e, f, g];
		free
	});
	let mut lock = [0; 32];
	for (at, four) in lock.as_chunks_mut::<4>().0.iter_mut().enumerate() {
		*four = state[at].wrapping_add(BEGUN[at]).to_be_bytes();
	}
	(rows, lock)
}

/// The secrets of a proof, as they're gathered: each is 64 rows of the
/// table.
#[derive(Clone, Debug)]
pub struct Locks {
	/// For each row, the words of it the prover gives.
	rows: Vec<[u32; at::FREE]>,
	/// Those of a secret nobody asks for.
	idle: Box<[[u32; at::FREE]; ROWS]>,
	/// The fewest rows the table is to have, as a power of two.
	least: usize,
}

impl Locks {
	/// Room for `secrets` secrets. Allocates: made once.
	pub fn with_room(secrets: usize) -> Self {
		Self {
			rows: Vec::with_capacity(secrets * ROWS),
			idle: Box::new(rows_of(None, &[0; 32]).0),
			least: 0,
		}
	}

	/// None, and no fewest rows: the room is kept.
	pub fn clear(&mut self) {
		self.rows.clear();
		self.least = 0;
	}

	/// How many secrets there are.
	pub fn len(&self) -> usize {
		self.rows.len() / ROWS
	}

	/// Whether there's none.
	pub fn is_empty(&self) -> bool {
		self.rows.is_empty()
	}

	/// One more secret, asked for by the policy numbered `number`. Its lock.
	pub fn push(&mut self, number: u32, secret: &Hash) -> Hash {
		assert!(
			self.rows.len() + ROWS <= self.rows.capacity(),
			"more secrets than there's room for"
		);
		let (rows, lock) = rows_of(Some(number), secret);
		self.rows.extend_from_slice(&rows);
		lock
	}

	/// Has the table be of `2^log_rows` rows at the least.
	pub fn at_least(&mut self, log_rows: usize) {
		self.least = log_rows;
	}

	/// How many rows the table has, as a power of two: a whole secret's at
	/// the least, with secrets nobody asks for to fill it out.
	pub fn log_rows(&self) -> usize {
		let needed = self.rows.len().next_power_of_two().trailing_zeros() as usize;
		needed.max(self.least).max(LOG_ROWS)
	}

	/// Into `out`, the rows of the table, of the circuit `circuit` is
	/// ([`circuit`]): of `2^log_rows` rows.
	pub fn rows(&self, circuit: &Circuit, out: &mut [u32]) {
		let cols = 1usize << circuit.log_cols;
		let count = 1usize << self.log_rows();
		assert!(out.len() == cols * count, "rows of another number");
		let free = |at: usize| self.rows.get(at).unwrap_or(&self.idle[at % ROWS]);
		par::chunks(out, cols, cols << 4, |from, part| {
			for (at, place) in part.chunks_exact_mut(cols).enumerate() {
				let at = from / cols + at;
				// The row before the first is the last.
				let before = free((at + count - 1) % count);
				let mut concrete = Concrete::new(place, free(at), before, &[], &[]);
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
	use crate::field::F;
	use crate::scrypt::sha256;
	use crate::test_support::FuzzRng;
	use crate::test_support::allocations_during;
	use std::sync::OnceLock;

	fn made() -> &'static Circuit {
		static MADE: OnceLock<Circuit> = OnceLock::new();
		MADE.get_or_init(circuit)
	}

	fn table(words: &[u32]) -> Table<'_> {
		Table {
			circuit: made(),
			words,
			program: &[],
			public: &[],
		}
	}

	/// The table of `locks`.
	fn words_of(locks: &Locks) -> Vec<u32> {
		let mut words = vec![0; (1 << made().log_cols) << locks.log_rows()];
		locks.rows(made(), &mut words);
		words
	}

	/// The table of rows whose free words are `rows`, whether they're true or
	/// not.
	fn table_of(rows: &[[u32; at::FREE]]) -> Vec<u32> {
		let mut locks = Locks::with_room(rows.len() / ROWS);
		locks.rows.extend_from_slice(rows);
		words_of(&locks)
	}

	/// A list as whoever asks says it.
	fn said(kind: u32, number: u32, hash: &Hash) -> Vec<F> {
		let element = |words: &[u32]| {
			let whole = words.iter().rev();
			F(whole.fold(0, |whole, word| whole << 32 | u128::from(*word)))
		};
		let words: [u32; 8] = std::array::from_fn(|at| {
			u32::from_le_bytes(std::array::from_fn(|byte| hash[4 * at + byte]))
		});
		vec![
			element(&[kind, number]),
			element(&words[..4]),
			element(&words[4..]),
		]
	}

	#[test]
	fn the_circuit() {
		let circuit = made();
		let lists = (circuit.sends.len(), circuit.receives.len());
		assert_eq!(
			(circuit.log_cols, circuit.constraints.len(), lists),
			(7, 131, (0, 2))
		);
		assert_eq!((circuit.program_cols, circuit.muls.len()), (0, 0));
	}

	/// What someone says of a row, who may say anything: its clock, and the
	/// three masks.
	#[derive(Clone, Copy)]
	struct Said {
		clock: u64,
		first: u32,
		last: u32,
		on: u32,
	}

	/// What's to be said of the row `at`, of whole secrets that are asked for.
	fn honest(at: usize) -> Said {
		let mask = |set: bool| if set { !0 } else { 0 };
		Said {
			clock: 1 << (at % ROWS),
			first: mask(at.is_multiple_of(ROWS)),
			last: mask(at % ROWS == ROWS - 1),
			on: !0,
		}
	}

	/// Rows that go by what's said of each, `said`, and are right in all
	/// else: what they begin with where they're said to be a secret's first,
	/// what goes on from the row before, and the round, of the constant that
	/// the clock comes to. The first has to be a secret's first.
	fn follow(said: &[Said], secret: &Hash, number: u32) -> Vec<[u32; at::FREE]> {
		let begins: Vec<u32> = (secret.as_chunks::<4>().0.iter())
			.map(|four| u32::from_be_bytes(*four))
			.chain(PADDING)
			.collect();
		let mut rows: Vec<[u32; at::FREE]> = Vec::new();
		for said in said {
			let was = rows.last().copied().unwrap_or([0; at::FREE]);
			let begun = |was: u32, begins: u32| was ^ ((was ^ begins) & said.first);
			let mut row = [0; at::FREE];
			(row[at::FIRST], row[at::LAST]) = (said.first, said.last);
			(row[at::ON], row[at::NUMBER]) = (said.on, number);
			let (low, high) = (said.clock as u32, (said.clock >> 32) as u32);
			(row[at::LOW], row[at::HIGH]) = (low, high);
			for at in 0..15 {
				row[at::WORDS + at] = begun(was[at::WORDS + at + 1], begins[at]);
			}
			let (a, b) = (row[at::WORDS], row[at::WORDS + 13]);
			let next = was[at::WORDS]
				.wrapping_add(a.rotate_right(7) ^ a.rotate_right(18) ^ (a >> 3))
				.wrapping_add(row[at::WORDS + 8])
				.wrapping_add(b.rotate_right(17) ^ b.rotate_right(19) ^ (b >> 10));
			row[at::WORDS + 15] = begun(next, begins[15]);
			for at in 0..8 {
				let was = match at {
					0 => was[at::NEW],
					4 => was[at::NEW + 1],
					_ => was[at::STATE + at - 1],
				};
				row[at::STATE + at] = begun(was, BEGUN[at]);
			}
			let constant = (0..).zip(PICKED).fold(0, |sum, (by, [first, second])| {
				let (low, high) = (low.rotate_right(by), high.rotate_right(by));
				sum ^ ((low ^ second) & (high ^ first)) ^ (first & second)
			});
			let [a, b, c, d, e, f, g, h] = std::array::from_fn(|at| row[at::STATE + at]);
			let sum = h
				.wrapping_add(e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25))
				.wrapping_add((e & f) ^ (!e & g))
				.wrapping_add(constant)
				.wrapping_add(row[at::WORDS]);
			let most = (a & b) ^ (a & c) ^ (b & c);
			let turned = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
			row[at::NEW] = sum.wrapping_add(most).wrapping_add(turned);
			row[at::NEW + 1] = d.wrapping_add(sum);
			rows.push(row);
		}
		rows
	}

	/// The clock says which rows are a secret's first and last, and which
	/// round each is of. Nothing else can be said of any of it: or a lock
	/// could be come to by fewer rounds, or by more, or by no secret that's
	/// asked for.
	#[test]
	fn the_clock_and_the_masks_are_held() {
		let secret = [0x5a; 32];
		let holds = |said: &dyn Fn(usize) -> Said, secret: &Hash, number: u32, count: usize| {
			let said: Vec<Said> = (0..count).map(said).collect();
			table(&table_of(&follow(&said, secret, number)))
				.broken()
				.is_none()
		};
		// Right in all, it's what the prover makes.
		let said: Vec<Said> = (0..ROWS).map(honest).collect();
		assert!(follow(&said, &secret, 5) == rows_of(Some(5), &secret).0);
		assert!(holds(&honest, &secret, 5, 2 * ROWS));
		let refused = |what: &str, said: &dyn Fn(usize) -> Said| {
			assert!(!holds(said, &secret, 5, 2 * ROWS), "{what}");
			assert!(!holds(said, &[0; 32], 0, 2 * ROWS), "{what}, of zeros");
		};
		refused("the last round after the first", &|at| match at % ROWS {
			0 => honest(0),
			1 => honest(ROWS - 1),
			_ => Said {
				clock: 0,
				..honest(2)
			},
		});
		refused("a clock that never comes to a first row", &|at| Said {
			clock: if at == 0 { 1 } else { honest(at).clock },
			first: if at == 0 { !0 } else { 0 },
			..honest(at)
		});
		// Of two bits: so one of them comes to the last place early.
		for bits in [1 | 1 << 8, 1 | 1 << 32, 1 | 1 << 40] {
			refused("a clock of two bits", &|at| {
				let clock = u64::rotate_left(bits, (at % ROWS) as u32);
				Said {
					clock,
					first: if clock & 1 == 1 { !0 } else { 0 },
					last: if clock >> 63 == 1 { !0 } else { 0 },
					on: !0,
				}
			});
		}
		refused("a lock that isn't said where the last bit is", &|at| Said {
			last: 0,
			..honest(at)
		});
		refused("a lock that's said and no secret", &|at| Said {
			on: if at % ROWS == ROWS - 1 { !0 } else { 0 },
			..honest(at)
		});
		// Masks that are some places alone: one that says no secret is of the
		// kind it is; and a first and a last of a bit.
		refused("in use in some places", &|at| Said {
			on: !SECRET,
			..honest(at)
		});
		refused("a first in one place", &|at| Said {
			first: if at == ROWS { 1 } else { honest(at).first },
			..honest(at)
		});
		refused("a last in some places", &|at| Said {
			last: honest(at).last & (1 << 31 | LOCK),
			..honest(at)
		});
	}

	/// The table says of each secret what SHA-256 makes of it, for whoever
	/// asked; and nothing of those that fill it out.
	#[test]
	fn a_secret_comes_to_its_lock() {
		let secrets: [Hash; 5] = [
			[0; 32],
			[0xff; 32],
			*b"a secret of thirty-two bytes, no",
			std::array::from_fn(|at| at as u8),
			std::array::from_fn(|at| 0x80 >> (at % 8)),
		];
		let mut locks = Locks::with_room(5);
		let mut expected = Vec::new();
		for (number, secret) in (7..).zip(&secrets) {
			let lock = locks.push(number, secret);
			assert_eq!(lock, sha256(&[secret]));
			expected.push(said(SECRET, number, secret));
			expected.push(said(LOCK, number, &lock));
		}
		assert_eq!((locks.len(), locks.log_rows()), (5, 9));
		let words = words_of(&locks);
		let table = table(&words);
		assert_eq!(table.broken(), None);
		let (sent, received) = table.traffic();
		assert!(sent.is_empty());
		assert_eq!(received, expected);
		// None asked for: a table all the same, which says nothing.
		locks.clear();
		assert!(locks.is_empty());
		let words = words_of(&locks);
		let table = self::table(&words);
		assert_eq!((table.rows(), table.broken()), (ROWS, None));
		assert_eq!(table.traffic(), (Vec::new(), Vec::new()));
	}

	/// A bit of any word the prover gives, in any row, changed: the table
	/// doesn't hold, or it says something else, and what it says of a secret
	/// then is still what it comes to.
	#[test]
	fn nothing_can_be_changed() {
		let (rows, _) = rows_of(Some(7), &[9; 32]);
		let (others, _) = rows_of(Some(8), &[5; 32]);
		let both: Vec<_> = rows.into_iter().chain(others).collect();
		assert_eq!(table(&table_of(&both)).broken(), None);
		let mut rng = FuzzRng::new(3);
		for row in 0..ROWS {
			for word in 0..at::FREE {
				let mut changed = both.clone();
				changed[row][word] ^= 1 << rng.below(32);
				let words = table_of(&changed);
				assert!(table(&words).broken().is_some(), "row {row} word {word}");
			}
		}
	}

	/// A secret's rows can't be fewer, more, or in another order, nor go on
	/// from another's.
	#[test]
	fn a_secret_is_all_its_rounds() {
		let (rows, _) = rows_of(Some(7), &[9; 32]);
		let (others, _) = rows_of(Some(8), &[9; 32]);
		let holds = |rows: &[[u32; at::FREE]]| table(&table_of(rows)).broken().is_none();
		let both: Vec<_> = rows.into_iter().chain(others).collect();
		assert!(holds(&both));
		// Two of its rows the other way about; a round again, in place of
		// another; its last rows another's.
		let mut wrong = both.clone();
		wrong.swap(10, 11);
		assert!(!holds(&wrong));
		let mut wrong = both.clone();
		wrong[31] = wrong[30];
		assert!(!holds(&wrong));
		let mut wrong = both.clone();
		wrong[40..64].copy_from_slice(&others[40..]);
		assert!(!holds(&wrong));
		// A last row that says it isn't, or one that isn't and says it is; and
		// a first.
		for (row, mask) in [
			(63, at::LAST),
			(62, at::LAST),
			(0, at::FIRST),
			(32, at::FIRST),
		] {
			let mut wrong = both.clone();
			wrong[row][mask] ^= !0;
			assert!(!holds(&wrong), "{row}");
		}
		// Rows of no clock at all are none: they hold, all of them nothing,
		// and can't say anything.
		let nothing = vec![[0; at::FREE]; ROWS];
		assert!(holds(&nothing));
		for (row, mask) in [(5, at::LAST), (5, at::FIRST)] {
			let mut wrong = nothing.clone();
			(wrong[row][mask], wrong[row][at::ON]) = (!0, !0);
			assert!(!holds(&wrong));
		}
	}

	/// A clock with more than one bit, or a round of another's constant,
	/// doesn't hold, however the rest is made to go with it.
	#[test]
	fn a_clock_has_one_bit() {
		// Each row's clock with a second bit, the same number of rounds on:
		// it moves as a clock's does, but no first row has it.
		let (mut rows, _) = rows_of(Some(7), &[9; 32]);
		for (round, row) in rows.iter_mut().enumerate() {
			let on = (round + 20) % ROWS;
			row[at::LOW + on / 32] |= 1 << (on % 32);
		}
		let words = table_of(&rows);
		assert!(table(&words).broken().is_some());
		// The constants are SHA-256's, each at its round.
		for (round, expected) in ROUNDS.iter().enumerate() {
			let mut clock = [0u32; 2];
			clock[round / 32] = 1 << (round % 32);
			let mut place = [0; 64];
			let mut concrete = Concrete::new(&mut place, &[], &[], &[], &[]);
			assert_eq!(constant(&mut concrete, &clock[0], &clock[1]), *expected);
		}
	}

	#[test]
	fn nothing_allocates() {
		let mut locks = Locks::with_room(2);
		let mut words = vec![0; (1 << made().log_cols) << 7];
		let n = allocations_during(|| {
			locks.push(1, &[1; 32]);
			locks.at_least(7);
			locks.rows(made(), &mut words);
			locks.clear();
		});
		assert_eq!(n, 0);
	}

	#[test]
	#[should_panic(expected = "more secrets than there's room for")]
	fn more_than_there_is_room_for() {
		let mut locks = Locks::with_room(1);
		locks.push(1, &[1; 32]);
		locks.push(2, &[1; 32]);
	}
}
