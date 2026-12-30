//! Circuits: what a proof is a proof of. A circuit is a row, and what
//! must be true of it: the proof is that it is true of every row of a
//! table.
//!
//! A row is some words of 32 bits. A circuit says three kinds of thing
//! of them:
//!
//! - **Constraints**: `a & b = c`, bit by bit, where each of the three
//!   is words XORed together, each turned by some number of bits, and a
//!   constant ([`Expr`]). So to XOR and to turn cost nothing: they are
//!   in how a constraint is written, and there is a constraint only
//!   where two things are ANDed.
//! - **Multiplications**: `x y = z` in the field, where each of the
//!   three is a sum of elements, an element being up to four words
//!   side by side ([`Sum`]).
//! - **A bus**: lists of elements that a row sends, and lists that it
//!   receives. Over all the rows of all the tables of a proof, what is
//!   sent must be what is received, as often. It is how a value in one
//!   row is had in another, or in another table. A list that is all
//!   zeros is not counted, so a row that has nothing to say there says
//!   that.
//!
//! # Where a word is from
//!
//! A word is named by where it is and which it is ([`Source`]): the
//! row itself; the row before it, the last row being before the first;
//! the table's program, which is words fixed with the circuit, some
//! for each row, that say what each row is for; or the public values,
//! which are the same for every row and are what a proof states.
//!
//! # What costs
//!
//! Each constraint, and each word of a row, costs whoever proves. So:
//!
//! - **An addition** is one of each. For `x + y`, the row has a word
//!   `k` of the carries out of each bit. The carries in are `k` moved
//!   up one bit, `c`: and the carry out of a bit is whichever two of
//!   `x`, `y` and `c` agree on, which is `((x ^ c) & (y ^ c)) ^ c`. So
//!   the constraint is `(x ^ c) & (y ^ c) = k ^ c`, which only the true
//!   carries satisfy; and the sum is `x ^ y ^ c`, with nothing more.
//! - **A checkpoint** is one of each too. What is XORed together grows
//!   longer each time it is used, and whoever checks a proof has to
//!   read all of it: so now and then a word is kept that is to be the
//!   same as an expression, with the constraint that the two differ in
//!   no bit, and stands for it from there on.
//!
//! # Written once
//!
//! What a row computes is written once, as a function over a [`Ctx`],
//! and run two ways: over [`Symbolic`], where a value is an expression
//! and what is run leaves the constraints behind it; and over
//! [`Concrete`], where a value is a word and what is run leaves the
//! row. So the constraints and the rows that are to satisfy them
//! cannot say two different things.
//!
//! # Memory
//!
//! A circuit is made once, when the node starts, and making it
//! allocates. A row is made into its place in the table, which the
//! caller hands in: making rows, and checking them, allocates nothing.
//! What tells all a table sends and receives on the bus (`Table::traffic`,
//! `balanced`) allocates, and is for tests.

use crate::blake3::{IV, MSG_PERMUTATION};
use crate::field::F;

/// Where a word that a circuit names is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Source {
	/// The row.
	Row,
	/// The row before it: before the first, the last.
	Before,
	/// The table's program, at this row.
	Program,
	/// The public values.
	Public,
}

/// One word in an expression: which word, and how it is turned.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Term {
	pub source: Source,
	pub word: usize,
	/// Whether it is first moved up one bit, its highest bit lost: as
	/// carries are, to be carries in.
	pub shifted: bool,
	/// How many bits it is then turned down by, those that fall off the
	/// bottom coming in at the top.
	pub rot: u32,
}

/// Words XORed together, and a constant with them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Expr {
	/// The words, each once, in order.
	pub terms: Vec<Term>,
	pub constant: u32,
}

impl Expr {
	/// The word `word` of `source`, as it is.
	pub fn word(source: Source, word: usize) -> Self {
		let term = Term {
			source,
			word,
			shifted: false,
			rot: 0,
		};
		Self {
			terms: vec![term],
			constant: 0,
		}
	}

	/// The constant `constant`.
	pub fn constant(constant: u32) -> Self {
		Self {
			terms: Vec::new(),
			constant,
		}
	}

	/// This XORed with `other`. A word that is in both, turned the same
	/// way, is in neither afterwards.
	pub fn xor(&self, other: &Expr) -> Expr {
		let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
		let (mut ours, mut theirs) = (self.terms.iter().peekable(), other.terms.iter().peekable());
		loop {
			match (ours.peek(), theirs.peek()) {
				(Some(a), Some(b)) if a == b => {
					ours.next();
					theirs.next();
				}
				(Some(a), Some(b)) if a < b => terms.extend(ours.next()),
				(Some(_), Some(_)) | (None, Some(_)) => terms.extend(theirs.next()),
				(Some(_), None) => terms.extend(ours.next()),
				(None, None) => break,
			}
		}
		Expr {
			terms,
			constant: self.constant ^ other.constant,
		}
	}

	/// This turned down by `by` bits.
	pub fn rotr(&self, by: u32) -> Expr {
		let turned = |term: &Term| Term {
			rot: (term.rot + by) % 32,
			..*term
		};
		let mut terms: Vec<Term> = self.terms.iter().map(turned).collect();
		terms.sort_unstable();
		Expr {
			terms,
			constant: self.constant.rotate_right(by),
		}
	}

	/// What this is, when `word` gives each word that it names.
	#[inline]
	pub fn value(&self, word: impl Fn(Source, usize) -> u32) -> u32 {
		let of = |term: &Term| {
			let word = word(term.source, term.word);
			let word = if term.shifted { word << 1 } else { word };
			word.rotate_right(term.rot)
		};
		self.terms
			.iter()
			.fold(self.constant, |value, term| value ^ of(term))
	}
}

/// That `a & b` is `c`, in every bit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constraint {
	pub a: Expr,
	pub b: Expr,
	pub c: Expr,
}

/// An element of the field, as words side by side: `words` of them,
/// four at most, from the word `word` of `source`, the first the
/// lowest 32 bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Element {
	pub source: Source,
	pub word: usize,
	pub words: usize,
}

/// Elements added together, and a constant with them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Sum {
	pub elements: Vec<Element>,
	pub constant: F,
}

impl Sum {
	/// The element that is the `words` words from `word` of `source`.
	pub fn of(source: Source, word: usize, words: usize) -> Self {
		assert!((1..=4).contains(&words), "no element of so many words");
		let element = Element {
			source,
			word,
			words,
		};
		Self {
			elements: vec![element],
			constant: F::ZERO,
		}
	}

	/// The constant `constant`.
	pub fn constant(constant: F) -> Self {
		Self {
			elements: Vec::new(),
			constant,
		}
	}

	/// This and `other`, added.
	pub fn plus(mut self, other: &Sum) -> Self {
		self.elements.extend(&other.elements);
		self.constant += other.constant;
		self
	}

	/// What this is, when `word` gives each word that it names.
	pub fn value(&self, word: impl Fn(Source, usize) -> u32) -> F {
		let of = |element: &Element| {
			let words = (0..element.words).rev();
			let whole = words.fold(0u128, |whole, i| {
				whole << 32 | u128::from(word(element.source, element.word + i))
			});
			F(whole)
		};
		let elements = self.elements.iter();
		elements.fold(self.constant, |value, element| value + of(element))
	}
}

/// That `x y` is `z`, in the field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mul {
	pub x: Sum,
	pub y: Sum,
	pub z: Sum,
}

/// A circuit: what a row is, and all that must be true of each.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Circuit {
	/// How many words a row has, as a power of two.
	pub log_cols: usize,
	/// How many words of the program there are for each row.
	pub program_cols: usize,
	/// How many public values there are, in words.
	pub public_words: usize,
	pub constraints: Vec<Constraint>,
	pub muls: Vec<Mul>,
	/// The lists that a row sends.
	pub sends: Vec<Vec<Sum>>,
	/// The lists that a row receives.
	pub receives: Vec<Vec<Sum>>,
	/// Lists that the table itself sends, once, whatever its rows are:
	/// of its public values and of constants. It is how what a table
	/// states is had by its rows: a row receives it, as it receives
	/// anything.
	pub public_sends: Vec<Vec<Sum>>,
}

/// What a row computes with, whichever way it is run.
pub trait Ctx {
	/// A value: 32 bits.
	type V: Clone;

	/// A word of the row that nothing here says anything of: it is what
	/// whoever makes the row puts there.
	fn free(&mut self) -> Self::V;
	/// The word `word` of the row before, of the program or of the
	/// public values.
	fn of(&mut self, source: Source, word: usize) -> Self::V;
	/// The constant `value`.
	fn constant(&mut self, value: u32) -> Self::V;
	/// `a ^ b`: it costs nothing.
	fn xor(&mut self, a: &Self::V, b: &Self::V) -> Self::V;
	/// `a` turned down by `by` bits: it costs nothing.
	fn rotr(&mut self, a: &Self::V, by: u32) -> Self::V;
	/// `a & b`: a word and a constraint.
	fn and(&mut self, a: &Self::V, b: &Self::V) -> Self::V;
	/// `a + b`, what is carried out of the top lost: a word and a
	/// constraint.
	fn add(&mut self, a: &Self::V, b: &Self::V) -> Self::V {
		self.carried(a, b).0
	}
	/// `a + b`, and with it the word of what is carried out of each
	/// bit: whose highest bit is what is carried out of the top. A
	/// word and a constraint.
	fn carried(&mut self, a: &Self::V, b: &Self::V) -> (Self::V, Self::V);
	/// `a`, as a word of the row that stands for it: a word and a
	/// constraint.
	fn checkpoint(&mut self, a: &Self::V) -> Self::V;
	/// That `a` is zero: a constraint.
	fn zero(&mut self, a: &Self::V);
	/// That `a` and `b` have no bit in common: a constraint. It is how
	/// a thing is held to be nothing where a mask says so, and left
	/// free where it does not.
	fn disjoint(&mut self, a: &Self::V, b: &Self::V);
	/// That `a & b` is `c`: a constraint. It is how a word is held to be
	/// one of two things, as a mask says.
	fn anded(&mut self, a: &Self::V, b: &Self::V, c: &Self::V);
	/// `a` moved up one bit, its highest bit lost: of a word of the
	/// row as it is, and of nothing else. It costs nothing.
	fn up(&mut self, a: &Self::V) -> Self::V;
}

/// Every bit set: what a thing is ANDed with to be itself.
const ONES: u32 = !0;

/// A row run for its constraints: a value is an expression.
#[derive(Default)]
pub struct Symbolic {
	/// How many words of the row are taken.
	words: usize,
	circuit: Circuit,
}

impl Symbolic {
	pub fn new() -> Self {
		Self::default()
	}

	/// The next word of the row that is not yet taken.
	fn next(&mut self) -> Expr {
		self.words += 1;
		Expr::word(Source::Row, self.words - 1)
	}

	/// The place in the row of `a`, which must be a word of the row as
	/// it is: for what is said of words by their place, which is the
	/// multiplications and the bus.
	pub fn place(&self, a: &Expr) -> usize {
		let plain = Term {
			source: Source::Row,
			word: 0,
			shifted: false,
			rot: 0,
		};
		match a.terms[..] {
			[term] if a.constant == 0 && (Term { word: 0, ..term }) == plain => term.word,
			_ => panic!("not a word of the row"),
		}
	}

	/// That `x y` is `z`.
	pub fn mul(&mut self, x: Sum, y: Sum, z: Sum) {
		self.circuit.muls.push(Mul { x, y, z });
	}

	/// That each row sends the list `list`.
	pub fn send(&mut self, list: Vec<Sum>) {
		self.circuit.sends.push(list);
	}

	/// That each row receives the list `list`.
	pub fn receive(&mut self, list: Vec<Sum>) {
		self.circuit.receives.push(list);
	}

	/// That the table sends the list `list` once, whatever its rows
	/// are: a list of its public values and of constants.
	pub fn send_public(&mut self, list: Vec<Sum>) {
		let elements = list.iter().flat_map(|sum| &sum.elements);
		let public = elements
			.clone()
			.all(|element| element.source == Source::Public);
		assert!(public, "what the table sends is its public values");
		self.circuit.public_sends.push(list);
	}

	/// The circuit, for a table whose program has `program_cols` words
	/// for each row and which has `public_words` public values.
	pub fn finish(mut self, program_cols: usize, public_words: usize) -> Circuit {
		self.circuit.log_cols = self.words.next_power_of_two().trailing_zeros() as usize;
		self.circuit.program_cols = program_cols;
		self.circuit.public_words = public_words;
		self.circuit
	}
}

impl Ctx for Symbolic {
	type V = Expr;

	fn free(&mut self) -> Expr {
		self.next()
	}

	fn of(&mut self, source: Source, word: usize) -> Expr {
		assert!(
			source != Source::Row,
			"a word of the row is had as it is made"
		);
		Expr::word(source, word)
	}

	fn constant(&mut self, value: u32) -> Expr {
		Expr::constant(value)
	}

	fn xor(&mut self, a: &Expr, b: &Expr) -> Expr {
		a.xor(b)
	}

	fn rotr(&mut self, a: &Expr, by: u32) -> Expr {
		a.rotr(by)
	}

	fn and(&mut self, a: &Expr, b: &Expr) -> Expr {
		let c = self.next();
		self.circuit.constraints.push(Constraint {
			a: a.clone(),
			b: b.clone(),
			c: c.clone(),
		});
		c
	}

	fn carried(&mut self, a: &Expr, b: &Expr) -> (Expr, Expr) {
		// The carries out are a word, and the carries in are that word
		// moved up a bit.
		let out = self.next();
		let mut carries = out.clone();
		carries.terms[0].shifted = true;
		self.circuit.constraints.push(Constraint {
			a: a.xor(&carries),
			b: b.xor(&carries),
			c: out.xor(&carries),
		});
		(a.xor(b).xor(&carries), out)
	}

	fn checkpoint(&mut self, a: &Expr) -> Expr {
		let kept = self.next();
		self.zero(&a.xor(&kept));
		kept
	}

	fn zero(&mut self, a: &Expr) {
		self.disjoint(a, &Expr::constant(ONES));
	}

	fn disjoint(&mut self, a: &Expr, b: &Expr) {
		self.anded(a, b, &Expr::constant(0));
	}

	fn anded(&mut self, a: &Expr, b: &Expr, c: &Expr) {
		self.circuit.constraints.push(Constraint {
			a: a.clone(),
			b: b.clone(),
			c: c.clone(),
		});
	}

	fn up(&mut self, a: &Expr) -> Expr {
		let mut moved = Expr::word(Source::Row, self.place(a));
		moved.terms[0].shifted = true;
		moved
	}
}

/// A row run for its words: a value is a word.
pub struct Concrete<'a> {
	/// What the words that are free are to be, in the order that they
	/// are asked for.
	free: std::slice::Iter<'a, u32>,
	before: &'a [u32],
	program: &'a [u32],
	public: &'a [u32],
	/// Where the row is made: its place in the table.
	row: &'a mut [u32],
	/// How many of its words are made.
	made: usize,
}

impl<'a> Concrete<'a> {
	/// A row made into `row`, whose free words are `free`, in a table where
	/// the row before is `before`, this row's program `program` and the
	/// public values `public`.
	pub fn new(
		row: &'a mut [u32],
		free: &'a [u32],
		before: &'a [u32],
		program: &'a [u32],
		public: &'a [u32],
	) -> Self {
		Self {
			free: free.iter(),
			before,
			program,
			public,
			row,
			made: 0,
		}
	}

	/// The row made: what's left of it after the words made is zeros, so
	/// a row whose place held another is all of this one. Returns how many
	/// words were made.
	pub fn finish(self) -> usize {
		self.row[self.made..].fill(0);
		self.made
	}

	/// A word of the row: `value`.
	fn next(&mut self, value: u32) -> u32 {
		assert!(self.made < self.row.len(), "a row too short for its words");
		self.row[self.made] = value;
		self.made += 1;
		value
	}
}

impl Ctx for Concrete<'_> {
	type V = u32;

	fn free(&mut self) -> u32 {
		let value = *self
			.free
			.next()
			.expect("a free word that nothing is given for");
		self.next(value)
	}

	fn of(&mut self, source: Source, word: usize) -> u32 {
		match source {
			Source::Row => panic!("a word of the row is had as it is made"),
			Source::Before => self.before[word],
			Source::Program => self.program[word],
			Source::Public => self.public[word],
		}
	}

	fn constant(&mut self, value: u32) -> u32 {
		value
	}

	fn xor(&mut self, a: &u32, b: &u32) -> u32 {
		a ^ b
	}

	fn rotr(&mut self, a: &u32, by: u32) -> u32 {
		a.rotate_right(by)
	}

	fn and(&mut self, a: &u32, b: &u32) -> u32 {
		self.next(a & b)
	}

	fn carried(&mut self, a: &u32, b: &u32) -> (u32, u32) {
		let sum = a.wrapping_add(*b);
		// A bit of the sum is its two bits and the carry in: so the
		// carries in are what the sum differs from the two by. And the
		// carry out of a bit is whichever two of the three agree on.
		let carries = a ^ b ^ sum;
		let out = self.next((a & b) | ((a | b) & carries));
		(sum, out)
	}

	fn checkpoint(&mut self, a: &u32) -> u32 {
		self.next(*a)
	}

	fn zero(&mut self, _: &u32) {}

	fn disjoint(&mut self, _: &u32, _: &u32) {}

	fn anded(&mut self, _: &u32, _: &u32, _: &u32) {}

	fn up(&mut self, a: &u32) -> u32 {
		a << 1
	}
}

/// Where a table does not satisfy its circuit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Broken {
	/// The constraint `at`, in the row `row`.
	Constraint { row: usize, at: usize },
	/// The multiplication `at`, in the row `row`.
	Mul { row: usize, at: usize },
}

/// A table: a circuit, the rows that are to satisfy it, its program and
/// its public values.
#[derive(Clone, Copy)]
pub struct Table<'a> {
	pub circuit: &'a Circuit,
	/// The rows' words, a row after a row.
	pub words: &'a [u32],
	/// The program's words, a row's after a row's.
	pub program: &'a [u32],
	pub public: &'a [u32],
}

impl Table<'_> {
	/// How many rows there are. A table that is not whole rows, or that
	/// has not a program for each and the public values, is a mistake
	/// of whoever made it.
	pub fn rows(&self) -> usize {
		let rows = self.words.len() >> self.circuit.log_cols;
		assert!(
			rows > 0 && rows << self.circuit.log_cols == self.words.len(),
			"not whole rows"
		);
		assert!(
			self.program.len() == rows * self.circuit.program_cols,
			"not a program for each row"
		);
		assert!(
			self.public.len() == self.circuit.public_words,
			"not the public values"
		);
		rows
	}

	/// What gives each word that the row `row` of the `rows` can name:
	/// the row's words, the row before's and its program's, found once.
	fn words_of(&self, rows: usize, row: usize) -> impl Fn(Source, usize) -> u32 + Copy + '_ {
		let cols = 1 << self.circuit.log_cols;
		let program_cols = self.circuit.program_cols;
		let here = &self.words[row * cols..][..cols];
		let before = &self.words[(row + rows - 1) % rows * cols..][..cols];
		let program = &self.program[row * program_cols..][..program_cols];
		let public = self.public;
		move |source, word| match source {
			Source::Row => here[word],
			Source::Before => before[word],
			Source::Program => program[word],
			Source::Public => public[word],
		}
	}

	/// What gives each word that the row `row` can name.
	pub fn at(&self, row: usize) -> impl Fn(Source, usize) -> u32 + Copy + '_ {
		self.words_of(self.rows(), row)
	}

	/// The first thing that the circuit says of a row and that is not
	/// so, if there is one: of all but the bus, which is not one
	/// table's to satisfy.
	pub fn broken(&self) -> Option<Broken> {
		let rows = self.rows();
		let mut looked = (0..rows).zip(self.like_last()).filter(|(_, like)| !like);
		looked.find_map(|(row, _)| self.broken_in(rows, row))
	}

	/// Of each row, in order, whether it's sure to come out as the one before it
	/// does, as all that it can name is the same: it and its program are as the
	/// row before has them, and that's as the one before it. So it needn't be
	/// looked at again. Most rows of a table are so where it's filled out, with
	/// rows that aren't in use.
	fn like_last(&self) -> impl Iterator<Item = bool> + '_ {
		let cols = 1 << self.circuit.log_cols;
		let program_cols = self.circuit.program_cols;
		let words = move |row: usize| &self.words[row * cols..][..cols];
		let program = move |row: usize| &self.program[row * program_cols..][..program_cols];
		let mut same = 0;
		(0..self.rows()).map(move |row| {
			let is = row > 0 && words(row) == words(row - 1) && program(row) == program(row - 1);
			same = if is { same + 1 } else { 0 };
			same >= 2
		})
	}

	/// The same, of the row `row` alone: what the circuit says of it,
	/// which may be by what the row before holds.
	pub fn broken_at(&self, row: usize) -> Option<Broken> {
		self.broken_in(self.rows(), row)
	}

	fn broken_in(&self, rows: usize, row: usize) -> Option<Broken> {
		let word = self.words_of(rows, row);
		for (at, constraint) in self.circuit.constraints.iter().enumerate() {
			let (a, b, c) = (
				constraint.a.value(word),
				constraint.b.value(word),
				constraint.c.value(word),
			);
			if a & b != c {
				return Some(Broken::Constraint { row, at });
			}
		}
		for (at, mul) in self.circuit.muls.iter().enumerate() {
			if mul.x.value(word) * mul.y.value(word) != mul.z.value(word) {
				return Some(Broken::Mul { row, at });
			}
		}
		None
	}

	/// All that the table sends, and all that it receives: each list as
	/// its elements, and those that are all zeros left out. What the
	/// table itself sends is there once. Allocates: for tests.
	#[cfg(test)]
	pub fn traffic(&self) -> (Vec<Vec<F>>, Vec<Vec<F>>) {
		let (mut sent, mut received) = (Vec::new(), Vec::new());
		self.each_list(
			|list| sent.push(list.to_vec()),
			|list| received.push(list.to_vec()),
		);
		(sent, received)
	}

	/// The same, each list to `sent` or `received` as it's found, in the
	/// same order.
	#[cfg(test)]
	fn each_list(&self, mut sent: impl FnMut(&[F]), mut received: impl FnMut(&[F])) {
		let rows = self.rows();
		let like: Vec<bool> = self.like_last().collect();
		let mut list = Vec::new();
		let mut said =
			|sums: &[Sum], word: &dyn Fn(Source, usize) -> u32, to: &mut dyn FnMut(&[F])| {
				list.clear();
				list.extend(sums.iter().map(|sum| sum.value(word)));
				if list.iter().any(|e| *e != F::ZERO) {
					to(&list);
				}
			};
		for (lists, to) in [
			(&self.circuit.sends, &mut sent as &mut dyn FnMut(&[F])),
			(&self.circuit.receives, &mut received),
		] {
			// What the last row looked at said, a list after a list, and where each
			// ends.
			let (mut last, mut ends) = (Vec::new(), Vec::new());
			for (row, like) in like.iter().enumerate() {
				if !like {
					let word = self.words_of(rows, row);
					last.clear();
					ends.clear();
					for sums in lists {
						said(sums, &word, &mut |list| {
							last.extend_from_slice(list);
							ends.push(last.len());
						});
					}
				}
				let mut from = 0;
				for end in &ends {
					to(&last[from..*end]);
					from = *end;
				}
			}
			if std::ptr::eq(lists, &self.circuit.sends) {
				let word = |_, word: usize| self.public[word];
				for sums in &self.circuit.public_sends {
					said(sums, &word, to);
				}
			}
		}
	}
}

/// Whether, over all of `tables`, what is sent on the bus is what is
/// received, each list as often. Allocates: for tests.
#[cfg(test)]
pub fn balanced(tables: &[Table]) -> bool {
	// Each list as numbers, which have an order, all of them side by side:
	// where each is, and then the lists in order.
	#[derive(Default)]
	struct Lists {
		numbers: Vec<u128>,
		/// Each with its numbers mixed into one, which most often says which
		/// of two comes first.
		spans: Vec<(u64, std::ops::Range<usize>)>,
	}
	impl Lists {
		fn add(&mut self, list: &[F]) {
			let start = self.numbers.len();
			self.numbers.extend(list.iter().map(|e| e.0));
			let mixed = list.iter().fold(0u64, |mixed, e| {
				let number = (e.0 as u64) ^ ((e.0 >> 64) as u64).rotate_left(32);
				(mixed.rotate_left(5) ^ number).wrapping_mul(0x9E37_79B9_7F4A_7C15)
			});
			self.spans.push((mixed, start..self.numbers.len()));
		}
		fn ordered(&self) -> Vec<(u64, &[u128])> {
			let mut lists: Vec<(u64, &[u128])> = (self.spans.iter())
				.map(|(mixed, span)| (*mixed, &self.numbers[span.clone()]))
				.collect();
			lists.sort_unstable();
			lists
		}
	}
	let (mut sent, mut received) = (Lists::default(), Lists::default());
	for table in tables {
		table.each_list(|list| sent.add(list), |list| received.add(list));
	}
	sent.ordered() == received.ordered()
}

/// The quarter round of BLAKE3: mixes two words of the message into
/// four of the state. Six additions.
#[allow(clippy::too_many_arguments)]
fn g<C: Ctx>(
	c: &mut C,
	state: &mut [C::V; 16],
	a: usize,
	b: usize,
	cc: usize,
	d: usize,
	mx: &C::V,
	my: &C::V,
) {
	for (m, turns) in [(mx, [16, 12]), (my, [8, 7])] {
		let sum = c.add(&state[a], &state[b]);
		state[a] = c.add(&sum, m);
		let mixed = c.xor(&state[d], &state[a]);
		state[d] = c.rotr(&mixed, turns[0]);
		state[cc] = c.add(&state[cc], &state[d]);
		let mixed = c.xor(&state[b], &state[cc]);
		state[b] = c.rotr(&mixed, turns[1]);
	}
}

/// The compression function of BLAKE3, as a row computes it: seven
/// rounds over the chaining value `cv` and the block `block`, with the
/// counter, the length of the block and the flags as `tail` has them,
/// in that order. The first eight words of what is given are the next
/// chaining value, and all sixteen a block of output.
///
/// The state is kept, as words of the row, after each round: so what
/// the next round adds is sixteen words, and not all that the rounds
/// before made of the block.
pub fn compress<C: Ctx>(
	c: &mut C,
	cv: &[C::V; 8],
	block: &[C::V; 16],
	tail: &[C::V; 4],
) -> [C::V; 16] {
	let mut state: [C::V; 16] = std::array::from_fn(|i| match i {
		0..8 => cv[i].clone(),
		8..12 => c.constant(IV[i - 8]),
		_ => tail[i - 12].clone(),
	});
	let mut block = block.clone();
	for round in 0..7 {
		if round > 0 {
			block = std::array::from_fn(|i| block[MSG_PERMUTATION[i]].clone());
		}
		// The columns, then the diagonals.
		for (i, [a, b, cc, d]) in [[0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15]]
			.into_iter()
			.chain([[0, 5, 10, 15], [1, 6, 11, 12], [2, 7, 8, 13], [3, 4, 9, 14]])
			.enumerate()
		{
			let (mx, my) = (block[2 * i].clone(), block[2 * i + 1].clone());
			g(c, &mut state, a, b, cc, d, &mx, &my);
		}
		for word in &mut state {
			*word = c.checkpoint(word);
		}
	}
	std::array::from_fn(|i| match i {
		0..8 => c.xor(&state[i], &state[i + 8]),
		_ => c.xor(&state[i], &cv[i - 8]),
	})
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::blake3;
	use crate::test_support::{FuzzRng, allocations_during};

	/// `count` words of no pattern, the same each time for a `seed`.
	fn words(seed: u8, count: usize) -> Vec<u32> {
		let mut rng = FuzzRng::new(u64::from(seed));
		(0..count).map(|_| rng.next() as u32).collect()
	}

	/// A row that is one compression: its chaining value, its block and
	/// the counter, length and flags are free words, in that order.
	fn compression<C: Ctx>(c: &mut C) -> [C::V; 16] {
		let cv: [C::V; 8] = std::array::from_fn(|_| c.free());
		let block: [C::V; 16] = std::array::from_fn(|_| c.free());
		let tail: [C::V; 4] = std::array::from_fn(|_| c.free());
		compress(c, &cv, &block, &tail)
	}

	/// The circuit of that row, and what it gives out, as expressions.
	fn compression_circuit() -> (Circuit, [Expr; 16]) {
		let mut symbolic = Symbolic::new();
		let out = compression(&mut symbolic);
		(symbolic.finish(0, 0), out)
	}

	/// The row that `free` makes, filled out to the circuit's length,
	/// and what it gives out.
	fn compression_row(circuit: &Circuit, free: &[u32]) -> (Vec<u32>, [u32; 16]) {
		let mut row = vec![0; 1 << circuit.log_cols];
		let mut concrete = Concrete::new(&mut row, free, &[], &[], &[]);
		let out = compression(&mut concrete);
		concrete.finish();
		(row, out)
	}

	#[test]
	fn circuit_expr() {
		let (a, b) = (Expr::word(Source::Row, 3), Expr::word(Source::Program, 1));
		let word = |source, word| match (source, word) {
			(Source::Row, 3) => 0x8000_0001,
			(Source::Program, 1) => 0x0000_ff00,
			_ => panic!("not named"),
		};
		assert_eq!(a.value(word), 0x8000_0001);
		assert_eq!(a.xor(&b).value(word), 0x8000_ff01);
		assert_eq!(a.rotr(4).value(word), 0x1800_0000);
		assert_eq!(a.rotr(30).rotr(6).value(word), 0x1800_0000);
		assert_eq!(a.xor(&b).rotr(8).value(word), 0x0180_00ff);
		assert_eq!(Expr::constant(7).xor(&a).value(word), 0x8000_0006);
		assert_eq!(Expr::constant(0x10).rotr(4).value(word), 1);
		// A word XORed with itself is gone, and with itself turned
		// otherwise is not.
		assert_eq!(a.xor(&a), Expr::default());
		assert_eq!(a.xor(&b).xor(&a), b);
		assert_eq!(a.xor(&a.rotr(1)).terms.len(), 2);
		// What is XORed is kept in one order, whichever way about.
		assert_eq!(a.xor(&b), b.xor(&a));
		assert_eq!(a.xor(&b).rotr(3), b.rotr(3).xor(&a.rotr(3)));
		// A word that is moved up loses its highest bit.
		let mut carried = a.clone();
		carried.terms[0].shifted = true;
		assert_eq!(carried.value(word), 2);
		assert_eq!(carried.rotr(1).value(word), 1);
	}

	#[test]
	fn circuit_sum() {
		let word = |_, word: usize| [1u32, 2, 3, 4, 5][word];
		// Words side by side, the first the lowest.
		assert_eq!(Sum::of(Source::Row, 0, 1).value(word), F(1));
		let whole = F(1 | 2 << 32 | 3 << 64 | 4 << 96);
		assert_eq!(Sum::of(Source::Row, 0, 4).value(word), whole);
		assert_eq!(Sum::of(Source::Row, 3, 2).value(word), F(4 | 5 << 32));
		// And sums of them, with a constant.
		let sum = Sum::of(Source::Row, 0, 4)
			.plus(&Sum::of(Source::Row, 1, 1))
			.plus(&Sum::constant(F(8)));
		assert_eq!(sum.value(word), whole + F(2) + F(8));
		assert_eq!(Sum::default().value(word), F::ZERO);
	}

	#[test]
	#[should_panic(expected = "no element of so many words")]
	fn circuit_sum_words() {
		Sum::of(Source::Row, 0, 5);
	}

	#[test]
	fn circuit_operations() {
		// Each thing that a row can do, both ways: the row that is
		// made satisfies the constraints that are left, and gives what
		// the words give.
		fn row<C: Ctx>(c: &mut C) -> Vec<C::V> {
			let (a, b) = (c.free(), c.free());
			let before = c.of(Source::Before, 1);
			let program = c.of(Source::Program, 0);
			let public = c.of(Source::Public, 0);
			let seven = c.constant(7);
			let sum = c.add(&a, &b);
			let and = c.and(&a, &before);
			let mixed = c.xor(&sum, &program);
			let turned = c.rotr(&mixed, 5);
			let kept = c.checkpoint(&turned);
			let more = c.add(&kept, &seven);
			let all = c.xor(&more, &public);
			let same = c.xor(&kept, &turned);
			c.zero(&same);
			vec![sum, and, kept, more, all]
		}
		let mut symbolic = Symbolic::new();
		let exprs = row(&mut symbolic);
		let circuit = symbolic.finish(1, 1);
		// Two free words, and a word for each addition, AND and
		// checkpoint: and a constraint for each of those, and for what
		// is to be zero.
		assert_eq!((circuit.log_cols, circuit.constraints.len()), (3, 5));

		let (program, public) = ([0x1234_5678u32, 0x0f0f_0f0f], [0xdead_beefu32]);
		let free = [words(1, 2), vec![0xffff_ffff, 1]];
		// Rows made into a table that held others: what's left of each is
		// zeros.
		let mut table = vec![ONES; 16];
		let mut outs = Vec::new();
		for (at, row_free) in free.iter().enumerate() {
			// The row before the first is the last. All that is read of
			// the row before is its second word, which is free: so it
			// is known before that row is made.
			let before = [0, free[(at + 1) % 2][1]];
			let place = &mut table[8 * at..8 * (at + 1)];
			let mut concrete =
				Concrete::new(place, row_free, &before, &program[at..at + 1], &public);
			outs.push(row(&mut concrete));
			assert_eq!(concrete.finish(), 6);
		}
		assert_eq!(table[6..8], [0, 0]);
		let table = Table {
			circuit: &circuit,
			words: &table,
			program: &program,
			public: &public,
		};
		assert_eq!(table.rows(), 2);
		assert_eq!(table.broken(), None);
		// A row's words, by where they are, as the row has them.
		let first = table.at(0);
		assert_eq!(first(Source::Row, 0), free[0][0]);
		assert_eq!(first(Source::Before, 1), free[1][1]);
		assert_eq!(first(Source::Program, 0), program[0]);
		assert_eq!(table.at(1)(Source::Program, 0), program[1]);
		assert_eq!(table.at(1)(Source::Public, 0), public[0]);
		// What the expressions come to, on the row, is what the words
		// came to.
		for (row, out) in outs.iter().enumerate() {
			let word = table.at(row);
			let values: Vec<u32> = exprs.iter().map(|expr| expr.value(word)).collect();
			assert_eq!(&values, out);
			// And they are what they are meant to be.
			let (a, b) = (free[row][0], free[row][1]);
			let before = word(Source::Before, 1);
			let sum = a.wrapping_add(b);
			let kept = (sum ^ program[row]).rotate_right(5);
			let more = kept.wrapping_add(7);
			assert_eq!(out, &[sum, a & before, kept, more, more ^ public[0]]);
		}
	}

	#[test]
	fn circuit_addition() {
		// The constraint of an addition is satisfied by the true
		// carries and by no others.
		let mut symbolic = Symbolic::new();
		let (a, b) = (symbolic.free(), symbolic.free());
		let sum = symbolic.add(&a, &b);
		let circuit = symbolic.finish(0, 0);
		assert_eq!(circuit.log_cols, 2);
		let pairs = [
			(0, 0),
			(1, 1),
			(ONES, 1),
			(ONES, ONES),
			(0x8000_0000, 0x8000_0000),
		];
		let more = words(2, 40);
		let pairs = pairs
			.into_iter()
			.chain(more.chunks(2).map(|two| (two[0], two[1])));
		for (x, y) in pairs {
			let free = [x, y];
			let mut row = vec![0; 4];
			let mut concrete = Concrete::new(&mut row, &free, &[], &[], &[]);
			let (a, b) = (concrete.free(), concrete.free());
			assert_eq!(concrete.add(&a, &b), x.wrapping_add(y));
			concrete.finish();
			let holds = |row: &[u32]| {
				let table = Table {
					circuit: &circuit,
					words: row,
					program: &[],
					public: &[],
				};
				table.broken().is_none()
			};
			assert!(holds(&row), "{:x} + {:x}", x, y);
			assert_eq!(sum.value(|_, word| row[word]), x.wrapping_add(y));
			// Any one bit of the carries otherwise, and it is not.
			for bit in 0..32 {
				let mut altered = row.clone();
				altered[2] ^= 1 << bit;
				assert!(!holds(&altered), "{:x} + {:x}, bit {}", x, y, bit);
			}
		}
	}

	#[test]
	fn circuit_compression() {
		let (circuit, out) = compression_circuit();
		// An addition for each of the six of a quarter round, eight of
		// those a round, and sixteen words kept: seven times over.
		assert_eq!(circuit.constraints.len(), 7 * (8 * 6 + 16));
		assert_eq!(circuit.log_cols, 9);
		assert!(circuit.muls.is_empty());
		for seed in 0..8 {
			let mut free = words(seed, 28);
			// Lengths and flags as they are in use, some of the time.
			if seed % 2 == 0 {
				(free[24], free[25], free[26], free[27]) = (seed as u32, 0, 64, 0b1011);
			}
			let (row, made) = compression_row(&circuit, &free);
			// It is BLAKE3's.
			let cv: [u32; 8] = free[..8].try_into().unwrap();
			let block: [u32; 16] = free[8..24].try_into().unwrap();
			let counter = u64::from(free[24]) | u64::from(free[25]) << 32;
			assert_eq!(
				made,
				blake3::compress(&cv, &block, counter, free[26], free[27])
			);
			// The row satisfies the circuit, and the expressions that
			// are given out are what was made.
			let table = Table {
				circuit: &circuit,
				words: &row,
				program: &[],
				public: &[],
			};
			assert_eq!(table.broken(), None);
			let values: Vec<u32> = out.iter().map(|e| e.value(|_, word| row[word])).collect();
			assert_eq!(values, made);
		}
	}

	#[test]
	fn circuit_compression_bound() {
		// With the chaining value, the block and the rest as they are,
		// no other word of the row can be other than it is: so what
		// the row gives out is the compression of them and nothing
		// else.
		let (circuit, _) = compression_circuit();
		let (row, _) = compression_row(&circuit, &words(9, 28));
		let used = 28 + circuit.constraints.len();
		for word in 28..used {
			let mut altered = row.clone();
			altered[word] ^= 1 << (word % 32);
			let table = Table {
				circuit: &circuit,
				words: &altered,
				program: &[],
				public: &[],
			};
			assert!(table.broken().is_some(), "word {}", word);
		}
		// The words that are left over are in no constraint.
		let mut altered = row.clone();
		altered[used] ^= 1;
		let table = Table {
			circuit: &circuit,
			words: &altered,
			program: &[],
			public: &[],
		};
		assert_eq!(table.broken(), None);
	}

	#[test]
	fn circuit_compression_reading() {
		// How much whoever checks a proof has to read of the circuit:
		// the words that its constraints name, in all.
		let (circuit, out) = compression_circuit();
		let terms = |expr: &Expr| expr.terms.len();
		let read: usize = circuit
			.constraints
			.iter()
			.map(|c| terms(&c.a) + terms(&c.b) + terms(&c.c))
			.sum();
		let most = circuit
			.constraints
			.iter()
			.map(|c| terms(&c.a).max(terms(&c.b)))
			.max();
		assert_eq!((read, most), (READ, Some(MOST)), "the circuit has changed");
		assert!(out.iter().all(|expr| expr.terms.len() == 2));
	}

	/// What the compression's circuit comes to, as it is written: kept
	/// here so that a change to it is seen.
	const READ: usize = 46_064;
	const MOST: usize = 211;

	#[test]
	fn circuit_disjoint_and_up() {
		// A word that is held to be nothing where a mask of the program
		// has bits, and one that is another moved up a bit.
		fn row<C: Ctx>(c: &mut C) -> C::V {
			let (a, b) = (c.free(), c.free());
			let mask = c.of(Source::Program, 0);
			c.disjoint(&a, &mask);
			let moved = c.up(&b);
			let same = c.xor(&moved, &a);
			c.zero(&same);
			moved
		}
		let mut symbolic = Symbolic::new();
		let moved = row(&mut symbolic);
		let circuit = symbolic.finish(1, 0);
		assert_eq!(circuit.constraints.len(), 2);
		let holds = |words: [u32; 2], program: u32| {
			let table = Table {
				circuit: &circuit,
				words: &words,
				program: &[program],
				public: &[],
			};
			table.broken().is_none()
		};
		// The first is the second moved up, and has no bit of the mask.
		assert!(holds([0x0000_0006, 0x8000_0003], 0xffff_fff9));
		assert!(!holds([0x0000_0006, 0x8000_0003], 0x0000_0002));
		assert!(!holds([0x0000_0007, 0x8000_0003], 0));
		let free = [6, 0x8000_0003];
		let mut made = [0; 2];
		let mut concrete = Concrete::new(&mut made, &free, &[], &[0], &[]);
		assert_eq!(row(&mut concrete), 6);
		assert_eq!(moved.value(|_, word| free[word]), 6);
	}

	#[test]
	#[should_panic(expected = "not a word of the row")]
	fn circuit_up_sum() {
		let mut symbolic = Symbolic::new();
		let (a, b) = (symbolic.free(), symbolic.free());
		symbolic.up(&a.xor(&b));
	}

	#[test]
	fn circuit_place() {
		let mut symbolic = Symbolic::new();
		let (a, b) = (symbolic.free(), symbolic.free());
		assert_eq!((symbolic.place(&a), symbolic.place(&b)), (0, 1));
		let kept = symbolic.checkpoint(&a.xor(&b));
		assert_eq!(symbolic.place(&kept), 2);
	}

	#[test]
	#[should_panic(expected = "not a word of the row")]
	fn circuit_place_turned() {
		let mut symbolic = Symbolic::new();
		let a = symbolic.free();
		symbolic.place(&a.rotr(1));
	}

	#[test]
	#[should_panic(expected = "not a word of the row")]
	fn circuit_place_sum() {
		let mut symbolic = Symbolic::new();
		let (a, b) = (symbolic.free(), symbolic.free());
		symbolic.place(&a.xor(&b));
	}

	#[test]
	#[should_panic(expected = "not a word of the row")]
	fn circuit_place_other() {
		let mut symbolic = Symbolic::new();
		let program = symbolic.of(Source::Program, 0);
		symbolic.place(&program);
	}

	#[test]
	#[should_panic(expected = "a word of the row is had as it is made")]
	fn circuit_of_row() {
		Symbolic::new().of(Source::Row, 0);
	}

	#[test]
	#[should_panic(expected = "a word of the row is had as it is made")]
	fn circuit_concrete_of_row() {
		Concrete::new(&mut [], &[], &[], &[], &[]).of(Source::Row, 0);
	}

	#[test]
	#[should_panic(expected = "a free word that nothing is given for")]
	fn circuit_no_free() {
		Concrete::new(&mut [0], &[], &[], &[], &[]).free();
	}

	#[test]
	#[should_panic(expected = "a row too short for its words")]
	fn circuit_row_too_short() {
		let mut row = [0];
		let mut concrete = Concrete::new(&mut row, &[], &[], &[], &[]);
		concrete.add(&1, &2);
		concrete.and(&1, &2);
	}

	#[test]
	fn circuit_nothing_allocates() {
		// Making a row of a compression into its place, and checking the
		// table, once the circuit is made.
		let (circuit, _) = compression_circuit();
		let free = words(3, 28);
		let mut row = vec![0; 1 << circuit.log_cols];
		let mut broken = None;
		let n = allocations_during(|| {
			let mut concrete = Concrete::new(&mut row, &free, &[], &[], &[]);
			compression(&mut concrete);
			concrete.finish();
			let table = Table {
				circuit: &circuit,
				words: &row,
				program: &[],
				public: &[],
			};
			broken = table.broken();
		});
		assert_eq!((n, broken), (0, None));
	}

	/// A circuit of rows of four words, an element: each row says that
	/// its element squared is the program's, sends its element with its
	/// program's first word as a number, and receives the element of
	/// the row before with the public value as the number.
	fn passing() -> Circuit {
		let mut symbolic = Symbolic::new();
		let words: [Expr; 4] = std::array::from_fn(|_| symbolic.free());
		let at = symbolic.place(&words[0]);
		let element = Sum::of(Source::Row, at, 4);
		let squared = Sum::of(Source::Program, 1, 4);
		symbolic.mul(element.clone(), element.clone(), squared);
		symbolic.send(vec![Sum::of(Source::Program, 0, 1), element]);
		let before = Sum::of(Source::Before, at, 4);
		symbolic.receive(vec![Sum::of(Source::Public, 0, 1), before]);
		symbolic.finish(5, 1)
	}

	/// The words of an element.
	fn split(element: F) -> [u32; 4] {
		std::array::from_fn(|i| (element.0 >> (32 * i)) as u32)
	}

	#[test]
	fn circuit_muls_and_bus() {
		let circuit = passing();
		assert_eq!((circuit.log_cols, circuit.muls.len()), (2, 1));
		assert_eq!((circuit.sends.len(), circuit.receives.len()), (1, 1));
		// Two rows, each sending under the number 9, which is the
		// public value: so each receives what the other sent.
		let elements = [F(3), F(0x1_0000_0001_0000_0002)];
		let rows: Vec<u32> = elements.iter().flat_map(|e| split(*e)).collect();
		let program = |tags: [u32; 2]| -> Vec<u32> {
			let each = elements.iter().zip(tags);
			each.flat_map(|(e, tag)| std::iter::once(tag).chain(split(e.square())))
				.collect()
		};
		let (tagged, public) = (program([9, 9]), [9u32]);
		let table = Table {
			circuit: &circuit,
			words: &rows,
			program: &tagged,
			public: &public,
		};
		assert_eq!(table.broken(), None);
		let (sent, received) = table.traffic();
		assert_eq!(sent, [[F(9), elements[0]], [F(9), elements[1]]]);
		assert_eq!(received, [[F(9), elements[1]], [F(9), elements[0]]]);
		assert!(balanced(&[table]));

		// A row that sends under another number than it is received
		// under: nothing is broken in the table, and the bus is not
		// balanced.
		let other = program([9, 8]);
		let unbalanced = Table {
			program: &other,
			..table
		};
		assert_eq!(unbalanced.broken(), None);
		assert!(!balanced(&[unbalanced]));
		// What one table sends, another may receive: two tables that
		// are each unbalanced, together are not.
		assert!(balanced(&[table, table]));
		assert!(balanced(&[]));

		// An element that is not the root of what the program has.
		let mut wrong = rows.clone();
		wrong[4] ^= 1;
		let broken = Table {
			words: &wrong,
			..table
		};
		assert_eq!(broken.broken(), Some(Broken::Mul { row: 1, at: 0 }));
	}

	#[test]
	fn rows_that_are_the_same_come_out_the_same() {
		// Rows that are sure to come out as the one before aren't looked at, and
		// it's as if each were: whatever rows come after one another, in runs, and
		// whichever of them breaks a rule.
		let circuit = passing();
		let mut rng = FuzzRng::new(17);
		let mut draw = |of: u64| rng.next() % of;
		let (mut skipped, mut broken) = (0, 0);
		for _ in 0..300 {
			let (mut words, mut program) = (Vec::new(), Vec::new());
			let (mut element, mut tag, mut wrong) = (F(1), 9, 0);
			for _ in 0..16 {
				// Most often a row is as the last; and else other in one thing.
				match draw(10) {
					0 => element = F(1 + u128::from(draw(2))),
					1 => tag = 8 + draw(2) as u32,
					2 => wrong = u32::from(draw(8) == 0),
					_ => (),
				}
				words.extend(split(element));
				let mut squared = split(element.square());
				squared[0] ^= wrong;
				program.push(tag);
				program.extend(squared);
			}
			let table = Table {
				circuit: &circuit,
				words: &words,
				program: &program,
				public: &[9],
			};
			let first = (0..16).find_map(|row| table.broken_at(row));
			assert_eq!(table.broken(), first);
			broken += usize::from(first.is_some());
			skipped += table.like_last().filter(|like| *like).count();
			let lists = |lists: &[Vec<Sum>]| -> Vec<Vec<F>> {
				let each = |row| {
					let word = table.at(row);
					let list =
						move |sums: &Vec<Sum>| sums.iter().map(|sum| sum.value(word)).collect();
					lists.iter().map(list)
				};
				(0..16).flat_map(each).collect()
			};
			let traffic = (lists(&circuit.sends), lists(&circuit.receives));
			assert_eq!(table.traffic(), traffic);
		}
		assert!(
			skipped > 1_000 && (50..250).contains(&broken),
			"{skipped} {broken}"
		);
	}

	#[test]
	fn circuit_public_sends() {
		// What a table sends of its public values, it sends once: and
		// a row receives it as it would anything.
		let mut symbolic = Symbolic::new();
		let words: [Expr; 4] = std::array::from_fn(|_| symbolic.free());
		let at = symbolic.place(&words[0]);
		symbolic.receive(vec![
			Sum::of(Source::Row, at + 2, 1),
			Sum::of(Source::Row, at, 2),
		]);
		symbolic.send_public(vec![Sum::constant(F(77)), Sum::of(Source::Public, 0, 2)]);
		let circuit = symbolic.finish(0, 2);
		// Two rows: one that receives the public value under the
		// number 77, and one that receives nothing.
		let table = |words: &[u32], public: [u32; 2]| {
			let table = Table {
				circuit: &circuit,
				words,
				program: &[],
				public: &public,
			};
			(table.traffic().0, balanced(&[table]))
		};
		let (sent, balances) = table(&[5, 6, 77, 0, 0, 0, 0, 0], [5, 6]);
		assert_eq!(sent, [[F(77), F(5 | 6 << 32)]]);
		assert!(balances);
		assert!(!table(&[5, 6, 77, 0, 0, 0, 0, 0], [5, 7]).1);
		assert!(!table(&[5, 6, 77, 0, 5, 6, 77, 0], [5, 6]).1);
		// A list the table sends that comes to nothing is not counted, as a
		// row's isn't.
		let mut symbolic = Symbolic::new();
		symbolic.send_public(vec![Sum::of(Source::Public, 0, 1)]);
		let nothing = symbolic.finish(0, 1);
		let quiet = Table {
			circuit: &nothing,
			words: &[0],
			program: &[],
			public: &[0],
		};
		assert_eq!(quiet.traffic(), (vec![], vec![]));
		// A public value of nothing is sent as that, under its number:
		// and received as that.
		assert!(!table(&[0; 8], [0, 0]).1);
		assert!(table(&[0, 0, 77, 0, 0, 0, 0, 0], [0, 0]).1);
	}

	#[test]
	#[should_panic(expected = "what the table sends is its public values")]
	fn circuit_public_sends_row() {
		let mut symbolic = Symbolic::new();
		symbolic.free();
		symbolic.send_public(vec![Sum::of(Source::Row, 0, 1)]);
	}

	#[test]
	fn circuit_bus_zeros() {
		// A list that is all zeros is not counted: a row with nothing
		// to say sends and receives nothing.
		let circuit = passing();
		let (rows, program, public) = ([0u32; 8], [0u32; 10], [0u32]);
		let table = Table {
			circuit: &circuit,
			words: &rows,
			program: &program,
			public: &public,
		};
		assert_eq!(table.broken(), None);
		assert_eq!(table.traffic(), (vec![], vec![]));
		assert!(balanced(&[table]));
	}

	#[test]
	fn circuit_broken() {
		// The first thing that is not so is told of, by its row and
		// which it is.
		let mut symbolic = Symbolic::new();
		let (a, b) = (symbolic.free(), symbolic.free());
		let and = symbolic.and(&a, &b);
		symbolic.zero(&and.xor(&Expr::constant(1)));
		let circuit = symbolic.finish(0, 0);
		let table = |words: &[u32]| {
			let table = Table {
				circuit: &circuit,
				words,
				program: &[],
				public: &[],
			};
			table.broken()
		};
		assert_eq!(table(&[3, 5, 1, 0, 7, 9, 1, 0]), None);
		assert_eq!(
			table(&[3, 5, 1, 0, 7, 9, 3, 0]),
			Some(Broken::Constraint { row: 1, at: 0 })
		);
		assert_eq!(
			table(&[2, 5, 0, 0, 7, 9, 1, 0]),
			Some(Broken::Constraint { row: 0, at: 1 })
		);
	}

	#[test]
	#[should_panic(expected = "not whole rows")]
	fn circuit_not_whole_rows() {
		let circuit = passing();
		let table = Table {
			circuit: &circuit,
			words: &[0; 6],
			program: &[0; 5],
			public: &[0],
		};
		table.rows();
	}

	#[test]
	#[should_panic(expected = "not whole rows")]
	fn circuit_no_rows() {
		let circuit = passing();
		let table = Table {
			circuit: &circuit,
			words: &[],
			program: &[],
			public: &[0],
		};
		table.rows();
	}

	#[test]
	#[should_panic(expected = "not a program for each row")]
	fn circuit_no_program() {
		let circuit = passing();
		let table = Table {
			circuit: &circuit,
			words: &[0; 8],
			program: &[0; 5],
			public: &[0],
		};
		table.rows();
	}

	#[test]
	#[should_panic(expected = "not the public values")]
	fn circuit_no_public() {
		let circuit = passing();
		let table = Table {
			circuit: &circuit,
			words: &[0; 4],
			program: &[0; 5],
			public: &[],
		};
		table.rows();
	}

	#[test]
	fn circuit_term_order() {
		// Terms are in one order: by where they are from, which word,
		// whether moved, and how far turned.
		let term = |source, word, shifted, rot| Term {
			source,
			word,
			shifted,
			rot,
		};
		let mut terms = [
			term(Source::Program, 0, false, 0),
			term(Source::Row, 2, true, 0),
			term(Source::Row, 2, false, 9),
			term(Source::Row, 1, false, 31),
		];
		terms.sort_unstable();
		assert_eq!(terms[0], term(Source::Row, 1, false, 31));
		assert_eq!(terms[1], term(Source::Row, 2, false, 9));
		assert_eq!(terms[3], term(Source::Program, 0, false, 0));
	}
}
