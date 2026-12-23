//! The machine: a table whose every row is one operation on elements of
//! the field. It's what a verifier's arithmetic is made rows of, when a
//! proof is checked inside another ([`crate::alg`]). The reference's.
//!
//! # A row
//!
//! ```text
//! out = (a + d + k) (b + one) + c
//! ```
//!
//! `a`, `b`, `c` and `d` are values other rows made, or nothing; `k` is an
//! element the row's program holds, and `one` a bit of it. So a row is a
//! product and a sum, or one of the things those are with something left
//! out: a sum of three, a product by a constant, a value with a constant
//! added.
//!
//! # The bus
//!
//! A row doesn't find what it computes with by where that lies. Each value
//! that goes from one row to another goes on the bus ([`crate::circuit`])
//! under a number of its own, its address. The addresses are the
//! program's, so which value goes where is fixed with the circuit, and the
//! rows may be in any order.
//!
//! Each of an operation's five elements is both received at an address and
//! sent on to another, as it is. So a value goes round all that have it:
//! the row that made it sends its result to the first row that reads it,
//! which sends what it received to the second, and so on to the last,
//! which sends it back to the row that made it. Every address is used once,
//! to send and to receive: so each that reads has what was made, however
//! many read, and no row is spent on copying.
//!
//! What an operation doesn't use must be nothing, and so must a result
//! nothing reads: that's how the machine finds two values the same, by a
//! row that adds them. All such elements are on one chain, which begins at
//! an address where the table itself sends nothing ([`NOTHING`]).
//!
//! A chain that doesn't come back to where it began has to end. A row has a
//! sixth element for that, received and not sent: the last of the chain of
//! nothings ends in one, and so does whatever comes from outside the rows,
//! below. Where there are more to end than there are operations, there are
//! rows that do nothing else.
//!
//! A row that does nothing has no address: what its first five elements
//! are is its own affair, as nothing has them from it, and its sixth is
//! nothing, as nothing sends it.
//!
//! # What comes from outside
//!
//! A value may be received at an address no row of the machine sends to:
//! it's then another table's to send, in the same proof. So a verifier's
//! arithmetic has what its hashing made.
//!
//! The table's two public elements are on the bus as well, each sent once,
//! by the table itself and no row of it
//! ([`crate::circuit::Circuit::public_sends`]). A row that receives one has
//! what the proof of the rows is said to be of: that's how such a proof
//! says what the rows computed.
//!
//! # The circuit
//!
//! One multiplication and the bus: no constraint on bits, as there are no
//! bits. A row is 32 words, of which six elements of four are used, and its
//! program 16.
//!
//! # Memory
//!
//! A computation and its layout go by the operations alone, so they're
//! made once, from the shape of what's checked. The rows of each time it's
//! done are made into the caller's memory, divided among the prover's
//! threads ([`crate::par`]): nothing allocates.

use crate::circuit::{Circuit, Ctx, Source, Sum, Symbolic};
use crate::field::F;
use crate::par;
use std::collections::BTreeMap;

/// How many words a row has, as a power of two.
pub const LOG_COLS: usize = 5;
/// How many words of the program there are for a row.
pub const PROGRAM: usize = 16;
/// How many public elements the table has.
pub const PUBLIC: usize = 2;
/// The addresses from here up aren't the machine's to send to: a value
/// received at one is another table's.
pub const OUTSIDE: u32 = 1 << 31;
/// The addresses below this are the machine's own, for what goes from one
/// of its rows to another. Those from here up to [`NOTHING`] are left for
/// other tables to use among themselves.
pub const OWN: u32 = 1 << 30;
/// The address at which the table sends nothing, once: where the chain of
/// all that's to be nothing begins.
pub const NOTHING: u32 = STATED - 1;
/// The addresses of the table's public elements: this, and the one after.
pub const STATED: u32 = OUTSIDE - PUBLIC as u32;

/// How many elements of a row are on the bus: what an operation reads, its
/// result, and the one that ends a chain.
const SLOTS: usize = 6;
/// Which of them the result is, and which the one that ends a chain.
const OUT: usize = 4;
const SINK: usize = 5;

/// Where a row's elements are, each of four words: `a`, `b`, `c`, `d`, the
/// result, and the one that ends a chain.
const ROW: [usize; SLOTS] = [0, 4, 8, 12, 16, 20];

/// Where the parts of a row's program are.
mod program {
	/// The constant, an element of four words.
	pub const K: usize = 0;
	/// Each of the rest is a word.
	pub const ONE: usize = 4;
	/// The addresses the six elements are received at.
	pub const TAKES: usize = 5;
	/// The addresses the first five are sent to.
	pub const SENDS: usize = 11;
}

/// The machine's circuit.
pub fn circuit() -> Circuit {
	let mut symbolic = Symbolic::new();
	// Six elements, none of which a constraint says anything of.
	for _ in 0..4 * SLOTS {
		symbolic.free();
	}
	let element = |at: usize| Sum::of(Source::Row, ROW[at], 4);
	let word = |at| Sum::of(Source::Program, at, 1);
	// The operation.
	let k = Sum::of(Source::Program, program::K, 4);
	symbolic.mul(
		element(0).plus(&element(3)).plus(&k),
		element(1).plus(&word(program::ONE)),
		element(OUT).plus(&element(2)),
	);
	// Each element is received, and all but the last sent on.
	for at in 0..SLOTS {
		symbolic.receive(vec![word(program::TAKES + at), element(at)]);
	}
	for at in 0..SINK {
		symbolic.send(vec![word(program::SENDS + at), element(at)]);
	}
	// What the table itself sends: nothing, where the chain of nothings
	// begins, and the public elements, each at its address.
	symbolic.send_public(vec![Sum::constant(F(NOTHING.into())), Sum::default()]);
	for at in 0..PUBLIC {
		let address = Sum::constant(F(u128::from(STATED) + at as u128));
		symbolic.send_public(vec![address, Sum::of(Source::Public, 4 * at, 4)]);
	}
	symbolic.finish(PROGRAM, 4 * PUBLIC)
}

/// What a row computes with: nothing, the result of an operation before
/// it, a value another table sends, at its address, or one of the table's
/// public elements.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum Ref {
	#[default]
	None,
	Op(usize),
	Outside(u32),
	Public(usize),
}

/// One operation: `(a + d + k) (b + one) + c`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Op {
	pub a: Ref,
	pub b: Ref,
	pub c: Ref,
	pub d: Ref,
	pub k: F,
	pub one: bool,
}

impl Op {
	/// What the operation reads, in the order `a`, `b`, `c`, `d`.
	fn takes(&self) -> [Ref; 4] {
		[self.a, self.b, self.c, self.d]
	}

	/// What it comes to, when what it reads is `takes`.
	fn of(&self, [a, b, c, d]: [F; 4]) -> F {
		let one = if self.one { F::ONE } else { F::ZERO };
		(a + d + self.k) * (b + one) + c
	}
}

/// A computation: operations, each of which may read the results of those
/// before it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Assembly {
	ops: Vec<Op>,
}

/// A row, as it's laid out: the address each of its elements is received
/// at, and the address each but the last is sent to.
#[derive(Clone, Copy, Debug, Default)]
struct Laid {
	/// The operation it is, if it's one.
	op: Option<usize>,
	/// What its last element ends the chain of: nothing, if it ends none
	/// or that of nothings.
	ends: Ref,
	takes: [u32; SLOTS],
	sends: [u32; SINK],
}

/// A computation laid out as rows: which row reads what at which address,
/// and where it sends it. It goes by the operations alone and by none of
/// their values, so it's the same every time the computation is done.
#[derive(Clone, Debug)]
pub struct Layout {
	rows: Vec<Laid>,
	ops: Vec<Op>,
	/// The fewest rows the table is to have, as a power of two.
	least: usize,
}

impl Assembly {
	pub fn new() -> Self {
		Self::default()
	}

	/// How many operations there are.
	pub fn len(&self) -> usize {
		self.ops.len()
	}

	/// Whether there are none.
	pub fn is_empty(&self) -> bool {
		self.ops.is_empty()
	}

	/// Adds the operation `op`, which reads only what came before it: what's
	/// given stands for its result.
	pub fn push(&mut self, op: Op) -> Ref {
		for taken in op.takes() {
			match taken {
				Ref::Op(at) => assert!(at < self.ops.len(), "a result that isn't made yet"),
				Ref::Outside(address) => assert!(address >= OUTSIDE, "no address of outside"),
				Ref::Public(at) => assert!(at < PUBLIC, "no such public element"),
				Ref::None => {}
			}
		}
		self.ops.push(op);
		Ref::Op(self.ops.len() - 1)
	}

	/// The computation with every operation left out that nothing needs:
	/// those `needed` names are needed, and so is whatever one that's
	/// needed reads. So what's left has no result nothing reads but those
	/// named, which are to be nothing.
	pub fn pruned(&self, needed: &[usize]) -> Assembly {
		let mut keep = vec![false; self.ops.len()];
		for at in needed {
			keep[*at] = true;
		}
		for at in (0..self.ops.len()).rev() {
			if keep[at] {
				for taken in self.ops[at].takes() {
					if let Ref::Op(read) = taken {
						keep[read] = true;
					}
				}
			}
		}
		// Each that's kept, at its new place among those kept.
		let mut places = Vec::with_capacity(self.ops.len());
		let mut pruned = Assembly::new();
		for (at, op) in self.ops.iter().enumerate() {
			places.push(pruned.ops.len());
			if keep[at] {
				let moved = |taken: Ref| match taken {
					Ref::Op(read) => Ref::Op(places[read]),
					other => other,
				};
				pruned.ops.push(Op {
					a: moved(op.a),
					b: moved(op.b),
					c: moved(op.c),
					d: moved(op.d),
					..*op
				});
			}
		}
		pruned
	}

	/// The values from outside the computation reads: their addresses,
	/// each once, rising.
	pub fn outside(&self) -> Vec<u32> {
		let takes = self.ops.iter().flat_map(Op::takes);
		let mut addresses: Vec<u32> = takes
			.filter_map(|taken| match taken {
				Ref::Outside(address) => Some(address),
				_ => None,
			})
			.collect();
		addresses.sort_unstable();
		addresses.dedup();
		addresses
	}

	/// The computation as rows. A result nothing reads must be nothing:
	/// it's how two values are found the same.
	pub fn layout(&self) -> Layout {
		// The elements that have each value, in the order it goes round
		// them: the row, and which of its elements. Those that have nothing
		// are what an operation doesn't use, and a result nothing reads.
		let mut readers: BTreeMap<Ref, Vec<(usize, usize)>> = BTreeMap::new();
		readers.insert(Ref::None, Vec::new());
		for at in 0..PUBLIC {
			readers.insert(Ref::Public(at), Vec::new());
		}
		for (at, op) in self.ops.iter().enumerate() {
			for (which, taken) in op.takes().into_iter().enumerate() {
				readers.entry(taken).or_default().push((at, which));
			}
		}
		for at in 0..self.ops.len() {
			if !readers.contains_key(&Ref::Op(at)) {
				readers.entry(Ref::None).or_default().push((at, OUT));
			}
		}
		let operation = |at| Laid {
			op: Some(at),
			..Laid::default()
		};
		let mut rows: Vec<Laid> = (0..self.ops.len()).map(operation).collect();
		// Each step from an element to the next has an address of its own,
		// counted from one.
		let mut next = 1u32;
		let mut fresh = || {
			next += 1;
			assert!(next < OWN, "more values than there are addresses");
			next - 1
		};
		// How many rows end a chain: each ends one.
		let mut ended = 0;
		for (source, readers) in readers {
			// Where the value comes on to the bus.
			let mut address = match source {
				Ref::None => NOTHING,
				Ref::Public(at) => STATED + at as u32,
				Ref::Outside(address) => address,
				Ref::Op(at) => {
					rows[at].sends[OUT] = fresh();
					rows[at].sends[OUT]
				}
			};
			for (reader, which) in readers {
				rows[reader].takes[which] = address;
				address = fresh();
				rows[reader].sends[which] = address;
			}
			// A result comes back to the row that made it. Anything else
			// ends in the next row that ends nothing yet.
			if let Ref::Op(at) = source {
				rows[at].takes[OUT] = address;
				continue;
			}
			if ended == rows.len() {
				rows.push(Laid::default());
			}
			rows[ended].ends = source;
			rows[ended].takes[SINK] = address;
			ended += 1;
		}
		Layout {
			rows,
			ops: self.ops.clone(),
			least: 0,
		}
	}
}

/// Puts `element` as the four words at `at` of `words`, the lowest first.
fn put(words: &mut [u32], at: usize, element: F) {
	for (i, word) in words[at..at + 4].iter_mut().enumerate() {
		*word = (element.0 >> (32 * i)) as u32;
	}
}

impl Layout {
	/// How many rows the table has, as a power of two: with rows that do
	/// nothing to fill it out.
	pub fn log_rows(&self) -> usize {
		let needed = self.rows.len().next_power_of_two().trailing_zeros() as usize;
		needed.max(self.least)
	}

	/// Has the table be of `2^log_rows` rows at the least.
	pub fn at_least(&mut self, log_rows: usize) {
		self.least = log_rows;
	}

	/// How many rows do something: the operations, and where there are more
	/// chains to end than those, a row for each one more.
	pub fn used(&self) -> usize {
		self.rows.len()
	}

	/// How many operations there are: each has a result.
	pub fn ops(&self) -> usize {
		self.ops.len()
	}

	/// The table's program. Allocates: made once.
	pub fn program(&self) -> Vec<u32> {
		let mut words = vec![0u32; PROGRAM << self.log_rows()];
		let (rows, _) = words.as_chunks_mut::<PROGRAM>();
		for (laid, words) in self.rows.iter().zip(rows) {
			if let Some(at) = laid.op {
				let op = self.ops[at];
				put(words, program::K, op.k);
				words[program::ONE] = u32::from(op.one);
			}
			words[program::TAKES..program::TAKES + SLOTS].copy_from_slice(&laid.takes);
			words[program::SENDS..program::SENDS + SINK].copy_from_slice(&laid.sends);
		}
		words
	}

	/// What each operation comes to, into `results`, when `outside` gives
	/// each value that comes from another table, by its address, and
	/// `public` are the table's public elements.
	fn results(&self, outside: &impl Fn(u32) -> F, public: &[F; PUBLIC], results: &mut [F]) {
		for at in 0..self.ops.len() {
			let taken = self.ops[at].takes();
			let values = taken.map(|taken| value(&results[..at], outside, public, taken));
			results[at] = self.ops[at].of(values);
		}
	}

	/// Into `out`, the table's rows, when `outside` gives each value that
	/// comes from another table, by its address, and `public` are the
	/// table's public elements. `results` is room for what each operation
	/// comes to, one each ([`Layout::ops`]).
	pub fn rows(
		&self,
		outside: impl Fn(u32) -> F + Sync,
		public: [F; PUBLIC],
		results: &mut [F],
		out: &mut [u32],
	) {
		assert!(results.len() == self.ops.len(), "room for other results");
		assert!(
			out.len() == 1 << (LOG_COLS + self.log_rows()),
			"rows of another number"
		);
		self.results(&outside, &public, results);
		let results = &*results;
		let cols = 1 << LOG_COLS;
		par::chunks(out, cols, cols << 10, |from, part| {
			for (at, words) in part.chunks_exact_mut(cols).enumerate() {
				words.fill(0);
				let Some(laid) = self.rows.get(from / cols + at) else {
					continue;
				};
				let value = |taken| value(results, &outside, &public, taken);
				if let Some(op) = laid.op {
					let taken = self.ops[op].takes().map(value);
					for (taken, at) in taken.into_iter().zip(ROW) {
						put(words, at, taken);
					}
					put(words, ROW[OUT], results[op]);
				}
				put(words, ROW[SINK], value(laid.ends));
			}
		});
	}
}

/// What `taken` is, of the results so far, what's sent from outside and
/// the public elements.
fn value(results: &[F], outside: &impl Fn(u32) -> F, public: &[F; PUBLIC], taken: Ref) -> F {
	match taken {
		Ref::None => F::ZERO,
		Ref::Op(at) => results[at],
		Ref::Outside(address) => outside(address),
		Ref::Public(at) => public[at],
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::circuit::{Table, balanced};
	use crate::field::some_elements;
	use crate::test_support::allocations_during;

	/// The words of the public elements `public`.
	fn public_words(public: [F; 2]) -> Vec<u32> {
		let words = |e: F| (0..4).map(move |i| (e.0 >> (32 * i)) as u32);
		public.into_iter().flat_map(words).collect()
	}

	/// The words of the rows of `layout`.
	fn rows_of(layout: &Layout, outside: impl Fn(u32) -> F + Sync, public: [F; 2]) -> Vec<u32> {
		let mut results = vec![F::ZERO; layout.ops()];
		let mut words = vec![0; 1 << (LOG_COLS + layout.log_rows())];
		layout.rows(outside, public, &mut results, &mut words);
		words
	}

	/// A table of the machine, kept whole.
	struct Made {
		circuit: Circuit,
		words: Vec<u32>,
		program: Vec<u32>,
		public: Vec<u32>,
	}

	impl Made {
		fn new(layout: &Layout, outside: impl Fn(u32) -> F + Sync, public: [F; 2]) -> Self {
			Self {
				circuit: circuit(),
				words: rows_of(layout, outside, public),
				program: layout.program(),
				public: public_words(public),
			}
		}

		fn table(&self) -> Table<'_> {
			Table {
				circuit: &self.circuit,
				words: &self.words,
				program: &self.program,
				public: &self.public,
			}
		}

		/// Whether the rows satisfy the circuit, and what they send is what
		/// they receive.
		fn holds(&self) -> bool {
			self.table().broken().is_none() && balanced(&[self.table()])
		}
	}

	/// No value from outside: each is nothing.
	fn none(_: u32) -> F {
		F::ZERO
	}

	/// An operation that's the constant `k`.
	fn constant(k: F) -> Op {
		Op {
			k,
			one: true,
			..Op::default()
		}
	}

	/// An operation whose result is nothing if `a` and `b` are the same:
	/// it's to be read by nothing.
	fn same(a: Ref, b: Ref) -> Op {
		Op {
			a,
			d: b,
			one: true,
			..Op::default()
		}
	}

	#[test]
	fn the_circuit() {
		let circuit = circuit();
		assert_eq!(
			(circuit.log_cols, circuit.program_cols),
			(LOG_COLS, PROGRAM)
		);
		assert_eq!(circuit.public_words, 8);
		assert!(circuit.constraints.is_empty());
		assert_eq!(circuit.muls.len(), 1);
		assert_eq!((circuit.receives.len(), circuit.sends.len()), (6, 5));
		assert_eq!(circuit.public_sends.len(), 3);
	}

	#[test]
	fn it_computes() {
		// Each thing a row can be: and the last finds the whole to come to
		// what it should.
		let [x, y, z, w] = [F(0x1234), F(0x00ab_cdef), F(0x7777_0000_1111), F(5)];
		let mut assembly = Assembly::new();
		let [x_, y_, z_, w_] = [x, y, z, w].map(|k| assembly.push(constant(k)));
		// A product and a sum.
		let whole = assembly.push(Op {
			a: x_,
			d: y_,
			b: z_,
			c: w_,
			..Op::default()
		});
		// A product by a constant, with something added.
		let scaled = assembly.push(Op {
			k: F(9),
			b: whole,
			c: x_,
			..Op::default()
		});
		// A sum of three, and a constant with it.
		let summed = assembly.push(Op {
			a: scaled,
			d: y_,
			c: z_,
			k: F(3),
			one: true,
			..Op::default()
		});
		let expected = F(9) * ((x + y) * z + w) + x + y + z + F(3);
		let wanted = assembly.push(constant(expected));
		assembly.push(same(summed, wanted));
		assert_eq!(assembly.len(), 9);
		assert!(!assembly.is_empty() && Assembly::new().is_empty());

		// A row for each operation, and no other.
		let mut layout = assembly.layout();
		assert_eq!((layout.used(), layout.log_rows()), (9, 4));
		let made = Made::new(&layout, none, [F(21), F(22)]);
		assert!(made.holds());
		// It may be of more rows than it has a use for.
		layout.at_least(6);
		assert_eq!((layout.used(), layout.log_rows()), (9, 6));
		let wider = Made::new(&layout, none, [F(21), F(22)]);
		assert!(wider.holds());
		assert_eq!(wider.words.len(), 64 << LOG_COLS);
		assert_eq!(wider.words[..16 << LOG_COLS], made.words[..]);
		layout.at_least(2);
		assert_eq!(layout.log_rows(), 4);
		// A result that isn't what it's said to be: the row that finds the
		// two the same sends something nowhere.
		let mut other = assembly.clone();
		other.ops[7] = constant(expected + F::ONE);
		let made = Made::new(&other.layout(), none, [F::ZERO; 2]);
		assert_eq!(made.table().broken(), None);
		assert!(!balanced(&[made.table()]));
	}

	#[test]
	fn no_word_of_a_row_can_be_changed() {
		// No word of a row that does something can be other than it is: the
		// operation or the bus is against it.
		let mut assembly = Assembly::new();
		let [x, y] = [F(3), F(0x10_0000_0000)].map(|k| assembly.push(constant(k)));
		let product = assembly.push(Op {
			a: x,
			b: y,
			..Op::default()
		});
		let wanted = assembly.push(constant(F(3) * F(0x10_0000_0000)));
		assembly.push(same(product, wanted));
		let layout = assembly.layout();
		let public = [F(7), F(8)];
		let made = Made::new(&layout, none, public);
		assert!(made.holds());
		assert_eq!(layout.used(), 5);
		// The six elements of each row that does something: the last two
		// words of four are in no element.
		for at in (0..5 << LOG_COLS).filter(|at| at % 32 < 24) {
			let mut altered = Made::new(&layout, none, public);
			altered.words[at] ^= 1;
			assert!(!altered.holds(), "word {at}");
		}
		// A row that does nothing: its last element is nothing, and must
		// be, as nothing sends it. The rest is its own affair.
		for row in 5..8 {
			let mut altered = Made::new(&layout, none, public);
			assert!(altered.words[row << LOG_COLS..(row + 1) << LOG_COLS] == [0; 32]);
			altered.words[(row << LOG_COLS) + 20] ^= 1;
			assert!(!altered.holds(), "row {row}");
			let mut altered = Made::new(&layout, none, public);
			altered.words[row << LOG_COLS] ^= 1;
			assert!(altered.holds(), "row {row}");
		}
	}

	#[test]
	fn however_many_read_a_value() {
		// However many read a result, each has it: and there's no row but
		// the operations.
		for readers in [1usize, 2, 3, 4, 5, 6, 7, 8, 20] {
			let mut assembly = Assembly::new();
			let x = assembly.push(constant(F(11)));
			let mut sum = Ref::None;
			for _ in 0..readers {
				sum = assembly.push(Op {
					a: x,
					c: sum,
					one: true,
					..Op::default()
				});
			}
			// So many times eleven, added: nothing if they're even in number.
			let expected = if readers % 2 == 0 { F::ZERO } else { F(11) };
			let wanted = assembly.push(constant(expected));
			assembly.push(same(sum, wanted));
			let layout = assembly.layout();
			assert_eq!(layout.used(), assembly.len(), "{readers} readers");
			assert!(
				Made::new(&layout, none, [F::ZERO; 2]).holds(),
				"{readers} readers"
			);
			// The program goes by the operations and not by what they come
			// to: it's the same for other constants.
			let mut other = assembly.clone();
			other.ops[0] = constant(F(12));
			let (ours, theirs) = (layout.program(), other.layout().program());
			let differ = ours.iter().zip(&theirs).filter(|(a, b)| a != b).count();
			assert_eq!(differ, 1);
		}
	}

	#[test]
	fn what_nothing_needs_is_left_out() {
		// What nothing needs is left out, and what's left is the same
		// computation.
		let mut assembly = Assembly::new();
		let x = assembly.push(constant(F(4)));
		let unused = assembly.push(constant(F(5)));
		assembly.push(Op {
			a: unused,
			b: x,
			..Op::default()
		});
		let outside = assembly.push(Op {
			a: Ref::Outside(OUTSIDE + 3),
			b: x,
			..Op::default()
		});
		let wanted = assembly.push(constant(F(4) * F(7)));
		assembly.push(same(outside, wanted));
		assert_eq!(assembly.outside(), [OUTSIDE + 3]);
		// As it is, two results are read by nothing and are something.
		let value = |_| F(7);
		let feeder = feeder(&[(OUTSIDE + 3, F(7))]);
		let made = Made::new(&assembly.layout(), value, [F::ZERO; 2]);
		assert!(!balanced(&[made.table(), feeder.table()]));
		let pruned = assembly.pruned(&[5]);
		assert_eq!(pruned.len(), 4);
		assert_eq!(pruned.outside(), [OUTSIDE + 3]);
		// What's left reads only what's sent to it from outside.
		let made = Made::new(&pruned.layout(), value, [F::ZERO; 2]);
		assert_eq!(made.table().broken(), None);
		assert!(balanced(&[made.table(), feeder.table()]));
		assert!(Assembly::new().pruned(&[]).is_empty());
		assert!(assembly.pruned(&[]).is_empty());
	}

	#[test]
	fn one_read_twice() {
		// One operation that reads a result twice is two readers.
		let mut assembly = Assembly::new();
		let x = assembly.push(constant(F(6)));
		let squared = assembly.push(Op {
			a: x,
			b: x,
			..Op::default()
		});
		let wanted = assembly.push(constant(F(6) * F(6)));
		assembly.push(same(squared, wanted));
		assert!(Made::new(&assembly.layout(), none, [F::ZERO; 2]).holds());
	}

	/// A table whose rows send a number and an element: those of `lists`,
	/// and then nothing.
	fn feeder(lists: &[(u32, F)]) -> Made {
		let mut symbolic = Symbolic::new();
		let first = symbolic.free();
		for _ in 1..5 {
			symbolic.free();
		}
		let at = symbolic.place(&first);
		symbolic.send(vec![
			Sum::of(Source::Row, at + 4, 1),
			Sum::of(Source::Row, at, 4),
		]);
		let circuit = symbolic.finish(0, 0);
		let rows = lists.len().next_power_of_two();
		let mut words = vec![0u32; rows << circuit.log_cols];
		let (chunks, _) = words.as_chunks_mut::<8>();
		for (row, (number, element)) in chunks.iter_mut().zip(lists) {
			put(row, 0, *element);
			row[4] = *number;
		}
		Made {
			circuit,
			words,
			program: Vec::new(),
			public: Vec::new(),
		}
	}

	/// A computation on two values from outside: their product, and the
	/// first of them four times over. The product is found to be the first
	/// public element.
	fn outside() -> (Assembly, [(u32, F); 2]) {
		let values = some_elements(5, 2);
		let (first, second) = (Ref::Outside(OUTSIDE + 7), Ref::Outside(OUTSIDE + 8));
		let mut assembly = Assembly::new();
		let product = assembly.push(Op {
			a: first,
			b: second,
			..Op::default()
		});
		let mut sum = Ref::None;
		for _ in 0..4 {
			sum = assembly.push(Op {
				a: first,
				c: sum,
				one: true,
				..Op::default()
			});
		}
		// Four times a value is nothing.
		assembly.push(same(sum, Ref::None));
		assembly.push(same(product, Ref::Public(0)));
		let sent = [(OUTSIDE + 7, values[0]), (OUTSIDE + 8, values[1])];
		(assembly, sent)
	}

	fn sent_of(sent: &[(u32, F)]) -> impl Fn(u32) -> F + Sync + '_ {
		|address| sent.iter().find(|(at, _)| *at == address).expect("sent").1
	}

	#[test]
	fn what_comes_from_outside() {
		let (assembly, sent) = outside();
		let value = sent_of(&sent);
		let product = sent[0].1 * sent[1].1;
		let layout = assembly.layout();
		let made = Made::new(&layout, &value, [product, F::ZERO]);
		let feeder = feeder(&sent);
		// The machine by itself wants what nothing sends it: with the table
		// that does, all is as it should be.
		assert_eq!(made.table().broken(), None);
		assert!(!balanced(&[made.table()]));
		assert!(balanced(&[made.table(), feeder.table()]));
		// What's sent is another value: nothing the machine has is wrong in
		// itself, and the two don't balance.
		let other = [(sent[0].0, sent[0].1 + F::ONE), sent[1]];
		assert!(!balanced(&[made.table(), self::feeder(&other).table()]));
		// And the first public element is the product, and nothing else.
		// The second may be anything, as no operation reads it: but the rows
		// are of the one it is.
		let rows = rows_of(&layout, &value, [product, F(99)]);
		let stated = |public: [F; 2]| {
			let made = Made {
				circuit: circuit(),
				words: rows.clone(),
				program: layout.program(),
				public: public_words(public),
			};
			made.table().broken().is_none() && balanced(&[made.table(), feeder.table()])
		};
		assert!(stated([product, F(99)]));
		assert!(!stated([product + F::ONE, F(99)]));
		assert!(!stated([product, F(98)]));
		let wrong = Made::new(&layout, &value, [product + F::ONE, F::ZERO]);
		assert!(!balanced(&[wrong.table(), feeder.table()]));
		// With nothing from outside, what's read from there is nothing: the
		// rows are another's, and nothing that's sent balances them.
		let empty = Made::new(&layout, none, [F::ZERO; 2]);
		assert_eq!(empty.table().broken(), None);
		assert_ne!(empty.words, made.words);
		assert!(!balanced(&[empty.table(), feeder.table()]));
	}

	#[test]
	fn a_public_element_read_twice() {
		// A public element goes round all that read it, as any value does.
		let mut assembly = Assembly::new();
		let double = assembly.push(Op {
			a: Ref::Public(1),
			d: Ref::Public(1),
			one: true,
			..Op::default()
		});
		assembly.push(same(double, Ref::None));
		let wanted = assembly.push(constant(F(44)));
		assembly.push(same(wanted, Ref::Public(1)));
		let layout = assembly.layout();
		assert_eq!(layout.used(), assembly.len());
		assert!(Made::new(&layout, none, [F(3), F(44)]).holds());
		assert!(!Made::new(&layout, none, [F(3), F(45)]).holds());
	}

	#[test]
	fn more_to_end_than_operations() {
		// More chains to end than there are operations: there are rows that
		// do nothing but end one.
		let sent: Vec<(u32, F)> = (0..4)
			.map(|at| (OUTSIDE + at, F(3 + u128::from(at))))
			.collect();
		let value = sent_of(&sent);
		let read = |at| Ref::Outside(OUTSIDE + at);
		let mut assembly = Assembly::new();
		let whole = assembly.push(Op {
			a: read(0),
			b: read(1),
			c: read(2),
			d: read(3),
			..Op::default()
		});
		let wanted = assembly.push(constant((F(3) + F(6)) * F(4) + F(5)));
		assembly.push(same(whole, wanted));
		// Four values from outside, the two public elements, and the chain
		// of nothings.
		let layout = assembly.layout();
		assert_eq!((assembly.len(), layout.used()), (3, 7));
		let made = Made::new(&layout, &value, [F(1), F(2)]);
		let feeder = feeder(&sent);
		assert_eq!(made.table().broken(), None);
		assert!(balanced(&[made.table(), feeder.table()]));
		for at in (0..7 << LOG_COLS).filter(|at| at % 32 == 20) {
			let mut altered = Made::new(&layout, &value, [F(1), F(2)]);
			altered.words[at] ^= 1;
			assert!(!balanced(&[altered.table(), feeder.table()]), "word {at}");
		}
	}

	#[test]
	fn nothing_allocates() {
		let (assembly, sent) = outside();
		let value = sent_of(&sent);
		let layout = assembly.layout();
		let mut results = vec![F::ZERO; layout.ops()];
		let mut words = vec![0; 1 << (LOG_COLS + layout.log_rows())];
		let n = allocations_during(|| layout.rows(&value, [F(1), F(2)], &mut results, &mut words));
		assert_eq!(n, 0);
	}

	#[test]
	#[cfg(not(coverage))]
	fn proven() {
		// The machine's rows, and the table that sends it what it reads,
		// proven together.
		use crate::argument::{Proof, Prover, Stated, Verifier, commit_programs};
		use crate::transcript::Transcript;
		let (assembly, sent) = outside();
		let product = sent[0].1 * sent[1].1;
		let made = Made::new(&assembly.layout(), sent_of(&sent), [product, F::ZERO]);
		let feeder = feeder(&sent);
		let template = crate::commit::Params {
			variables: 0,
			log_rate: 1,
			arity: 2,
			last: 1,
			join: None,
			queries: 6,
			query_bits: 0,
			round_bits: 0,
		};
		let tables = [made.table(), feeder.table()];
		let stated = [Stated::of(&tables[0]), Stated::of(&tables[1])];
		let programs = commit_programs(&template, &tables);
		let mut proof = Proof::shaped(&template, &stated);
		let mut transcript = Transcript::new(b"machine");
		Prover::new(&template, &stated).prove(
			&tables,
			Some(&programs),
			&mut transcript,
			&mut proof,
		);
		let root = programs.root();
		let takes = |stated: &[Stated]| {
			let mut transcript = Transcript::new(b"machine");
			let mut verifier = Verifier::new(&template, stated);
			verifier.verify(stated, Some(&root), &proof, &mut transcript)
		};
		assert!(takes(&stated));
		// It's a proof of that public element and no other.
		let other = public_words([product + F::ONE, F::ZERO]);
		let wrong = Stated {
			public: &other,
			..stated[0]
		};
		assert!(!takes(&[wrong, stated[1]]));
	}

	#[test]
	#[should_panic(expected = "a result that isn't made yet")]
	fn not_made_yet() {
		Assembly::new().push(Op {
			a: Ref::Op(0),
			..Op::default()
		});
	}

	#[test]
	#[should_panic(expected = "no address of outside")]
	fn not_outside() {
		Assembly::new().push(Op {
			a: Ref::Outside(5),
			..Op::default()
		});
	}

	#[test]
	#[should_panic(expected = "no such public element")]
	fn no_such_public() {
		Assembly::new().push(Op {
			a: Ref::Public(2),
			..Op::default()
		});
	}

	#[test]
	#[should_panic(expected = "room for other results")]
	fn room_for_other_results() {
		let layout = outside().0.layout();
		layout.rows(none, [F::ZERO; 2], &mut [], &mut [0; 32 << 3]);
	}

	#[test]
	#[should_panic(expected = "rows of another number")]
	fn rows_of_another_number() {
		let layout = outside().0.layout();
		let mut results = vec![F::ZERO; layout.ops()];
		layout.rows(none, [F::ZERO; 2], &mut results, &mut [0; 8]);
	}
}
