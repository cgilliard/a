//! What a circuit's checks come to, as sums over the bits of a row's
//! words: the step between a claim about what a circuit computes and a
//! claim about the words committed to.
//!
//! Everything a circuit says is said of things made from words by XOR and
//! by adding in the field: the three sides of a constraint, the three of a
//! multiplication, what's sent and received on the bus
//! ([`crate::circuit`]). In this field those are one operation, and a bit
//! is an element that's zero or one. So each such thing, under whatever
//! weights a proof has come to put on it, is a sum of the bits of the
//! words it names, each bit multiplied by an element that follows from the
//! circuit and the weights and nothing else, with a constant. Those
//! elements are a [`Weights`]: one for each bit of a row's words, of the
//! row before's, of the program's and of the public values.
//!
//! So a claim about one of those things at a point is a claim that the
//! rows' bits, under the weights and the rows under the point's, come to so
//! much, which the proof goes on from, in the argument. Whoever proves
//! and whoever checks make the same weights, by the same code.
//!
//! # At a point, without the whole
//!
//! Whoever proves needs all the weights. Whoever checks needs less: what
//! the weights are, as a polynomial of which bit and which word, at one
//! point; and what the sum has that's the same on every row. A [`Form`] is
//! a check's side as that's had: it goes through the circuit a word at a
//! time and adds each word's part, with a product for each word a
//! constraint names. It's written over any arithmetic ([`crate::alg`]),
//! since a verifier that's tables does this as one that's a program does.
//!
//! # The bits of a word
//!
//! Bit `bit` of word `word` is at place `32 word + bit`. A term of a
//! constraint reads a word turned, and perhaps first moved up a bit: so
//! bit `j` of what it gives is some other bit of the word, or none, and
//! that bit takes the weight of `j`.
//!
//! # Memory
//!
//! A [`Weights`] takes its room once, for a circuit, and is made again in
//! it for each check; a [`Form`] borrows what it's scaled by. Nothing here
//! allocates after that.

use crate::alg::Alg;
use crate::circuit::{Circuit, Constraint, Expr, Mul, Source, Sum, Term};
use crate::field::F;

/// How many bits a word has.
pub const WORD: usize = 32;

/// The least power of two that's `count` or more, as a power: what a list
/// of `count` things is filled out to.
pub fn log_of(count: usize) -> usize {
	count.next_power_of_two().trailing_zeros() as usize
}

/// An element for each bit a row can name, and a constant: a sum over
/// those bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Weights {
	/// For the bits of the row's own words.
	pub row: Vec<F>,
	/// For those of the row before.
	pub before: Vec<F>,
	/// For those of the program's words at the row.
	pub program: Vec<F>,
	/// For those of the public values.
	pub public: Vec<F>,
	pub constant: F,
}

impl Weights {
	/// Weights that are all nothing, for the rows of `circuit`: the room
	/// for them. Allocates: made once.
	pub fn none(circuit: &Circuit) -> Self {
		Self {
			row: vec![F::ZERO; WORD << circuit.log_cols],
			before: vec![F::ZERO; WORD << circuit.log_cols],
			program: vec![F::ZERO; WORD * circuit.program_cols],
			public: vec![F::ZERO; WORD * circuit.public_words],
			constant: F::ZERO,
		}
	}

	/// Makes them all nothing again.
	pub fn clear(&mut self) {
		for weights in [
			&mut self.row,
			&mut self.before,
			&mut self.program,
			&mut self.public,
		] {
			weights.fill(F::ZERO);
		}
		self.constant = F::ZERO;
	}

	/// The weights of the bits of the words of `source`.
	fn of(&mut self, source: Source) -> &mut [F] {
		match source {
			Source::Row => &mut self.row,
			Source::Before => &mut self.before,
			Source::Program => &mut self.program,
			Source::Public => &mut self.public,
		}
	}

	/// Adds the bits of `expr`, bit `j` under `scale` times `bits[j]`.
	/// There's a weight for each bit of a word at most.
	pub fn add_expr(&mut self, expr: &Expr, scale: F, bits: &[F]) {
		assert!(bits.len() <= WORD, "more bits than a word has");
		// The weight of each bit of what the expression gives: made once,
		// since every word of it takes the same.
		let mut scaled = [F::ZERO; WORD];
		for (to, &weight) in scaled.iter_mut().zip(bits) {
			*to = scale * weight;
		}
		let scaled = &scaled[..bits.len()];
		self.constant += over(scaled, expr.constant);
		for term in &expr.terms {
			let weights = self.of(term.source);
			for (j, weight) in scaled.iter().enumerate() {
				if let Some(bit) = bit_of(term, j) {
					weights[WORD * term.word + bit] += *weight;
				}
			}
		}
	}

	/// Adds the element `sum` is, under `scale`.
	pub fn add_sum(&mut self, sum: &Sum, scale: F) {
		self.constant += scale * sum.constant;
		for element in &sum.elements {
			let weights = self.of(element.source);
			// Bit `bit` of an element's word `i` is `x` to the power of its
			// place among the element's bits.
			for at in 0..WORD * element.words {
				weights[WORD * element.word + at] += scale * F(1 << at);
			}
		}
	}

	/// Adds `other`, all of it under `scale`.
	pub fn add(&mut self, other: &Weights, scale: F) {
		let pairs = [
			(&mut self.row, &other.row),
			(&mut self.before, &other.before),
			(&mut self.program, &other.program),
			(&mut self.public, &other.public),
		];
		for (ours, theirs) in pairs {
			for (weight, more) in ours.iter_mut().zip(theirs) {
				*weight += scale * *more;
			}
		}
		self.constant += scale * other.constant;
	}

	/// What the sum comes to on a row, when `word` gives each word the row
	/// can name.
	pub fn value(&self, word: impl Fn(Source, usize) -> u32) -> F {
		let sources = [
			(Source::Row, &self.row),
			(Source::Before, &self.before),
			(Source::Program, &self.program),
			(Source::Public, &self.public),
		];
		let mut value = self.constant;
		for (source, weights) in sources {
			for (at, bits) in weights.as_chunks::<WORD>().0.iter().enumerate() {
				value += over(bits, word(source, at));
			}
		}
		value
	}

	/// The part of the sum that's the same on every row: the constant, and
	/// what the public values `public` come to.
	pub fn fixed(&self, public: &[u32]) -> F {
		let words = self.public.as_chunks::<WORD>().0.iter().zip(public);
		words.fold(self.constant, |value, (bits, word)| {
			value + over(bits, *word)
		})
	}
}

/// The sum of `weights` over the bits `word` has.
pub fn over(weights: &[F], word: u32) -> F {
	let (mut sum, mut left) = (F::ZERO, word);
	while left != 0 {
		sum += weights[left.trailing_zeros() as usize];
		left &= left - 1;
	}
	sum
}

/// The sides of a constraint, in the order they're proven in.
pub const SIDES: [fn(&Constraint) -> &Expr; 3] = [|c| &c.a, |c| &c.b, |c| &c.c];

/// The sides of a multiplication, in the order they're proven in.
pub const FACTORS: [fn(&Mul) -> &Sum; 3] = [|m| &m.x, |m| &m.y, |m| &m.z];

/// Into `out`, the sum one side of all the constraints of `circuit` is:
/// bit `j` of side `side` of constraint `k`, under `each[k]` times
/// `bits[j]`.
pub fn of_constraints(
	out: &mut Weights,
	circuit: &Circuit,
	side: fn(&Constraint) -> &Expr,
	each: &[F],
	bits: &[F],
) {
	out.clear();
	for (constraint, scale) in circuit.constraints.iter().zip(each) {
		out.add_expr(side(constraint), *scale, bits);
	}
}

/// Into `out`, the sum one side of all the multiplications of `circuit`
/// is: side `side` of multiplication `l`, under `each[l]`.
pub fn of_muls(out: &mut Weights, circuit: &Circuit, side: fn(&Mul) -> &Sum, each: &[F]) {
	out.clear();
	for (mul, scale) in circuit.muls.iter().zip(each) {
		out.add_sum(side(mul), *scale);
	}
}

/// Into `out`, the sum of `lists` on the bus, list `s` under `each[s]`,
/// each list one element ([`fingerprint`]): where `each` is for more lists
/// than there are, and comes to one in all, as the weights of a point do.
///
/// Nothing of a list's element says how long the list is: a list, and the
/// same list with zeros after it, are one element, and a list of zeros is
/// the element of no list at all. So the circuits proven together are to
/// be such that no two lists of different lengths can be the same but for
/// zeros: which they are where the first word of every list is its kind,
/// never nothing in a list that's something, and all the lists of a kind
/// are of one length, or where every list is of one length. Tests of the
/// circuits proven together hold them to that: the bus itself doesn't.
pub fn of_bus(out: &mut Weights, lists: &[Vec<Sum>], each: &[F], gamma: F, alpha: F) {
	out.clear();
	// Every list has `gamma`, those that aren't there too: and their
	// weights come to one.
	out.constant = gamma;
	for (list, scale) in lists.iter().zip(each) {
		let mut power = *scale;
		for sum in list {
			out.add_sum(sum, power);
			power *= alpha;
		}
	}
}

/// What the list `list` is on the bus, on a row, as one element: `gamma`,
/// and each of its elements under a power of `alpha`, the first under one.
/// A list of nothing but zeros is `gamma`.
pub fn fingerprint(list: &[Sum], gamma: F, alpha: F, word: impl Fn(Source, usize) -> u32) -> F {
	let mut power = F::ONE;
	let mut value = gamma;
	for sum in list {
		value += power * sum.value(&word);
		power *= alpha;
	}
	value
}

/// The bit of a word that bit `j` of the term `term` is, if it's one: the
/// word turned, and perhaps first moved up.
fn bit_of(term: &Term, j: usize) -> Option<usize> {
	// Bit `j` of the word once turned is the bit this many places up,
	// round the top: and of a word moved up first, the bit below that, if
	// there is one.
	let turned = (j + term.rot as usize) % WORD;
	match term.shifted {
		false => Some(turned),
		true => turned.checked_sub(1),
	}
}

/// One side of a check, with the weights a proof has come to put on it: as
/// whoever checks has it, to work out what its weights are at a point.
pub enum Form<'a, V> {
	/// A side of the constraints: bit `j` of that side of constraint `k`,
	/// under `each[k]` times `bits[j]`.
	Constraint {
		side: fn(&Constraint) -> &Expr,
		each: &'a [V],
		bits: &'a [V],
	},
	/// A side of the multiplications: that of multiplication `l`, under
	/// `each[l]`.
	Mul {
		side: fn(&Mul) -> &Sum,
		each: &'a [V],
	},
	/// What's sent on the bus, or what's received: list `s`, made one
	/// element by `gamma` and `alpha`, under `each[s]`.
	Bus {
		lists: &'a [Vec<Sum>],
		each: &'a [V],
		gamma: V,
		alpha: V,
	},
}

/// How many ways a term can be turned: moved up or not, and by how many
/// bits.
const WAYS: usize = 2 * WORD;

/// Which way `term` is turned, as a number: those not moved up first, by
/// how far turned, then those that are.
fn way(term: &Term) -> usize {
	usize::from(term.shifted) * WORD + term.rot as usize
}

/// The ways in `ways`, a bit each, in order.
fn each_way(mut ways: u64) -> impl Iterator<Item = usize> {
	std::iter::from_fn(move || {
		(ways != 0).then(|| {
			let way = ways.trailing_zeros() as usize;
			ways &= ways - 1;
			way
		})
	})
}

impl<V: Clone> Form<'_, V> {
	/// What the sum has that's the same on every row: its constant, and
	/// what the public values come to, when `public` has a value for each
	/// word of them.
	pub fn fixed<A: Alg<V = V>>(&self, alg: &mut A, circuit: &Circuit, public: &[V]) -> V {
		match self {
			Form::Constraint { side, each, bits } => {
				let mut fixed = alg.zero();
				for (constraint, scale) in circuit.constraints.iter().zip(each.iter()) {
					let expr = side(constraint);
					let mut own = alg.zero();
					for (j, weight) in bits.iter().enumerate() {
						if expr.constant >> j & 1 == 1 {
							own = alg.add(&own, weight);
						}
					}
					let public_terms = expr
						.terms
						.iter()
						.filter(|term| term.source == Source::Public);
					for term in public_terms {
						// A public value a constraint reads is read by its bits,
						// which not every arithmetic has.
						let word = alg.bits(&public[term.word]);
						let word = word.expect("public values that are read by their bits");
						for (j, weight) in bits.iter().enumerate() {
							if let Some(bit) = bit_of(term, j) {
								own = alg.add_mul(&own, weight, &word[bit]);
							}
						}
					}
					fixed = alg.add_mul(&fixed, scale, &own);
				}
				fixed
			}
			Form::Mul { side, each } => {
				let mut fixed = alg.zero();
				for (mul, scale) in circuit.muls.iter().zip(each.iter()) {
					let own = sum_fixed(alg, side(mul), public);
					fixed = alg.add_mul(&fixed, scale, &own);
				}
				fixed
			}
			Form::Bus {
				lists,
				each,
				gamma,
				alpha,
			} => {
				let mut fixed = gamma.clone();
				for (list, scale) in lists.iter().zip(each.iter()) {
					let mut power = scale.clone();
					for sum in list {
						let own = sum_fixed(alg, sum, public);
						fixed = alg.add_mul(&fixed, &power, &own);
						power = alg.mul(&power, alpha);
					}
				}
				fixed
			}
		}
	}

	/// The weights of the bits of the words of `source`, as a polynomial of
	/// which bit and which word, at a point: `bit` is the weights of the
	/// point at each bit, and `word` at each word.
	pub fn at<A: Alg<V = V>>(
		&self,
		alg: &mut A,
		circuit: &Circuit,
		source: Source,
		bit: &[V],
		word: &[V],
	) -> V {
		match self {
			Form::Constraint { side, each, bits } => {
				// The words of a constraint turned one way are added, two to a
				// step, before anything is multiplied: and what each way has,
				// over all the constraints, is multiplied by what that way is
				// once. So a word a constraint names costs half a step, and not
				// a product. The ways are gone through in order, each of a
				// constraint's and then each of them all.
				let (one, nothing) = (alg.one(), alg.zero());
				let mut ways: [V; WAYS] = std::array::from_fn(|_| nothing.clone());
				let mut all = 0u64;
				for (constraint, scale) in circuit.constraints.iter().zip(each.iter()) {
					let terms = &side(constraint).terms;
					let named = terms.iter().filter(|term| term.source == source);
					let own = named.fold(0u64, |ways, term| ways | 1 << way(term));
					for at in each_way(own) {
						let mut sum = nothing.clone();
						let mut first: Option<&V> = None;
						let this_way = terms.iter().filter(|t| t.source == source && way(t) == at);
						for term in this_way {
							match first.take() {
								None => first = Some(&word[term.word]),
								Some(a) => {
									sum = alg.fused(a, &word[term.word], F::ZERO, &one, &sum)
								}
							}
						}
						if let Some(a) = first {
							sum = alg.fused(a, &nothing, F::ZERO, &one, &sum);
						}
						ways[at] = alg.add_mul(&ways[at], scale, &sum);
					}
					all |= own;
				}
				// What a word turned one way has, whichever word it is.
				let mut at = alg.zero();
				for way in each_way(all) {
					let term = Term {
						source,
						word: 0,
						shifted: way >= WORD,
						rot: (way % WORD) as u32,
					};
					let mut turned = alg.zero();
					for (j, weight) in bits.iter().enumerate() {
						if let Some(place) = bit_of(&term, j) {
							turned = alg.add_mul(&turned, weight, &bit[place]);
						}
					}
					at = alg.add_mul(&at, &ways[way], &turned);
				}
				at
			}
			Form::Mul { side, each } => {
				let places = places(alg, bit);
				let mut at = alg.zero();
				for (mul, scale) in circuit.muls.iter().zip(each.iter()) {
					let own = sum_at(alg, side(mul), source, word, &places);
					at = alg.add_mul(&at, scale, &own);
				}
				at
			}
			Form::Bus {
				lists, each, alpha, ..
			} => {
				let places = places(alg, bit);
				let mut at = alg.zero();
				for (list, scale) in lists.iter().zip(each.iter()) {
					let mut power = scale.clone();
					for sum in list {
						let own = sum_at(alg, sum, source, word, &places);
						at = alg.add_mul(&at, &power, &own);
						power = alg.mul(&power, alpha);
					}
				}
				at
			}
		}
	}
}

/// What a list a table sends of its public values is on the bus, as one
/// element ([`fingerprint`]): when `public` has a value for each word of
/// them.
pub fn fingerprint_of<A: Alg>(
	alg: &mut A,
	list: &[Sum],
	gamma: &A::V,
	alpha: &A::V,
	public: &[A::V],
) -> A::V {
	let mut power = alg.one();
	let mut value = gamma.clone();
	for sum in list {
		let own = sum_fixed(alg, sum, public);
		value = alg.add_mul(&value, &power, &own);
		power = alg.mul(&power, alpha);
	}
	value
}

/// What each of the four words of an element has, at the point whose
/// weights of the bits are `bit`: its bits are `x` to the powers of their
/// places among the element's.
fn places<A: Alg>(alg: &mut A, bit: &[A::V]) -> [A::V; 4] {
	let mut first = alg.zero();
	for (at, weight) in bit.iter().enumerate() {
		let scaled = alg.scale(weight, F(1 << at));
		first = alg.add(&first, &scaled);
	}
	std::array::from_fn(|word| alg.scale(&first, F(1 << (WORD * word))))
}

/// The part of `sum` that's words of `source`, at a point: `word` is the
/// weights of the point at each word, and `places` what each word of an
/// element has.
fn sum_at<A: Alg>(alg: &mut A, sum: &Sum, source: Source, word: &[A::V], places: &[A::V]) -> A::V {
	let mut at = alg.zero();
	let elements = sum
		.elements
		.iter()
		.filter(|element| element.source == source);
	for element in elements {
		for (i, place) in places.iter().enumerate().take(element.words) {
			at = alg.add_mul(&at, &word[element.word + i], place);
		}
	}
	at
}

/// The part of `sum` that's the same on every row: its constant, and its
/// public values.
fn sum_fixed<A: Alg>(alg: &mut A, sum: &Sum, public: &[A::V]) -> A::V {
	let mut fixed = alg.constant(sum.constant);
	let elements = sum
		.elements
		.iter()
		.filter(|element| element.source == Source::Public);
	for element in elements {
		for i in 0..element.words {
			let word = alg.scale(&public[element.word + i], F(1 << (WORD * i)));
			fixed = alg.add(&fixed, &word);
		}
	}
	fixed
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::alg::Field;
	use crate::circuit::{Ctx, Symbolic};
	use crate::field::some_elements;
	use crate::multilinear::{self, eq_table};
	use crate::test_support::{FuzzRng, allocations_during};

	/// The weights of `point` at each corner.
	fn table(point: &[F]) -> Vec<F> {
		let mut table = vec![F::ZERO; 1 << point.len()];
		eq_table(point, &mut table);
		table
	}

	fn evaluate(values: &[F], point: &[F]) -> F {
		multilinear::evaluate(values, point, &mut vec![F::ZERO; values.len() / 2 + 1])
	}

	/// A circuit that names words every way one can be named: of eight
	/// words a row, two of the program and two public.
	fn circuit() -> Circuit {
		let mut c = Symbolic::new();
		let (a, b) = (c.free(), c.free());
		let before = c.of(Source::Before, 1);
		let program = c.of(Source::Program, 1);
		let public = c.of(Source::Public, 0);
		let sum = c.add(&a, &b);
		let and = c.and(&sum.rotr(7), &before.xor(&program));
		let kept = c.checkpoint(&and.xor(&public).xor(&Expr::constant(0x8000_0401)));
		let more = c.add(&kept, &a.rotr(31));
		c.zero(&more.xor(&more));
		let (first, second) = (c.place(&a), c.place(&kept));
		let whole = Sum::of(Source::Row, first, 4);
		let half = Sum::of(Source::Before, second, 2).plus(&Sum::constant(F(9)));
		let fixed = Sum::of(Source::Program, 0, 2).plus(&Sum::of(Source::Public, 1, 1));
		c.mul(whole.clone(), half.clone(), fixed.clone());
		c.mul(half.clone(), fixed.clone(), whole.clone().plus(&half));
		c.send(vec![fixed.clone(), whole.clone()]);
		c.send(vec![half.clone()]);
		c.send(vec![whole.clone(), half.clone(), fixed.clone()]);
		c.receive(vec![half, fixed]);
		c.finish(2, 2)
	}

	/// Words of no pattern for a row, the row before it, its program and
	/// the public values, and what gives each by its name.
	fn row(seed: u8) -> impl Fn(Source, usize) -> u32 {
		let mut rng = FuzzRng::new(u64::from(seed));
		let words: Vec<u32> = (0..20).map(|_| rng.next() as u32).collect();
		move |source, word| match source {
			Source::Row => words[word],
			Source::Before => words[8 + word],
			Source::Program => words[16 + word],
			Source::Public => words[18 + word],
		}
	}

	#[test]
	fn logs() {
		let logs: Vec<usize> = [0, 1, 2, 3, 4, 5, 448, 512, 513].map(log_of).to_vec();
		assert_eq!(logs, [0, 0, 1, 2, 2, 3, 9, 9, 10]);
	}

	#[test]
	fn over_the_bits_of_a_word() {
		let weights = some_elements(1, 32);
		assert_eq!(over(&weights, 0), F::ZERO);
		assert_eq!(over(&weights, 1 << 5), weights[5]);
		assert_eq!(
			over(&weights, 0x8000_0003),
			weights[0] + weights[1] + weights[31]
		);
	}

	#[test]
	fn constraints() {
		// A side of all the constraints, under the weights of a point, is on
		// any row the bits of that side of each, under them.
		let circuit = circuit();
		assert_eq!(circuit.constraints.len(), 5);
		let each = table(&some_elements(2, 3));
		let bits = table(&some_elements(3, 5));
		let mut weights = Weights::none(&circuit);
		for (which, side) in SIDES.into_iter().enumerate() {
			of_constraints(&mut weights, &circuit, side, &each, &bits);
			for seed in 0..4 {
				let word = row(seed);
				let mut direct = F::ZERO;
				for (constraint, scale) in circuit.constraints.iter().zip(&each) {
					let value = side(constraint).value(&word);
					direct += *scale * over(&bits, value);
				}
				assert_eq!(weights.value(&word), direct, "side {which} row {seed}");
			}
		}
	}

	#[test]
	fn terms() {
		// A word turned, and one moved up first: each bit of what's given is
		// the bit of the word it is.
		let bits = table(&some_elements(4, 5));
		for rot in [0, 1, 7, 31] {
			for shifted in [false, true] {
				let mut expr = Expr::word(Source::Row, 2);
				expr.terms[0].shifted = shifted;
				let expr = expr.rotr(rot);
				let mut weights = Weights::none(&circuit());
				weights.add_expr(&expr, F(5), &bits);
				for bit in 0..32 {
					let word = |_, at: usize| if at == 2 { 1u32 << bit } else { 0 };
					let value = expr.value(word);
					assert_eq!(weights.value(word), F(5) * over(&bits, value));
					// One bit of the word is one bit of what's given, or none:
					// the highest, when it's moved up.
					assert_eq!(value.count_ones(), u32::from(!(shifted && bit == 31)));
				}
			}
		}
	}

	#[test]
	#[should_panic(expected = "more bits than a word has")]
	fn more_bits_than_a_word() {
		let mut weights = Weights::none(&circuit());
		weights.add_expr(&Expr::constant(1), F::ONE, &[F::ONE; 33]);
	}

	#[test]
	fn muls() {
		let circuit = circuit();
		let each = table(&some_elements(5, 1));
		let mut weights = Weights::none(&circuit);
		for (which, side) in FACTORS.into_iter().enumerate() {
			of_muls(&mut weights, &circuit, side, &each);
			for seed in 0..4 {
				let word = row(seed);
				let muls = circuit.muls.iter().zip(&each);
				let direct = muls.fold(F::ZERO, |sum, (mul, scale)| {
					sum + *scale * side(mul).value(&word)
				});
				assert_eq!(weights.value(&word), direct, "side {which} row {seed}");
			}
		}
	}

	#[test]
	fn bus() {
		// The lists that are sent, three of them, under the weights of a
		// point of four places: the place with no list is as a list of zeros,
		// which is `gamma`.
		let circuit = circuit();
		let each = table(&some_elements(6, 2));
		let (gamma, alpha) = (F(0x1234_5678_9abc), F(0xfedc_ba98));
		let mut weights = Weights::none(&circuit);
		for lists in [&circuit.sends, &circuit.receives] {
			of_bus(&mut weights, lists, &each, gamma, alpha);
			for seed in 0..4 {
				let word = row(seed);
				let mut direct = F::ZERO;
				for (s, scale) in each.iter().enumerate() {
					let list = lists.get(s).map_or(&[][..], |list| &list[..]);
					direct += *scale * fingerprint(list, gamma, alpha, &word);
				}
				assert_eq!(weights.value(&word), direct, "row {seed}");
			}
		}
		// A list is `gamma` and its elements under the powers of `alpha`:
		// and one that's all zeros is `gamma` alone.
		let word = row(7);
		let list = &circuit.sends[0];
		let (first, second) = (list[0].value(&word), list[1].value(&word));
		assert_eq!(
			fingerprint(list, gamma, alpha, &word),
			gamma + first + alpha * second
		);
		assert_eq!(fingerprint(&[], gamma, alpha, &word), gamma);
		let nothing = vec![Sum::of(Source::Row, 0, 4), Sum::of(Source::Row, 4, 2)];
		assert_eq!(fingerprint(&nothing, gamma, alpha, |_, _| 0), gamma);
	}

	/// That `form` is `weights`, as whoever checks has it: the same at a
	/// point, for the words of each kind, and the same in what doesn't go by
	/// the row.
	fn same(circuit: &Circuit, form: &Form<F>, weights: &Weights, seed: u8) {
		let alg = &mut Field;
		let word = row(seed);
		let public = [
			F(word(Source::Public, 0).into()),
			F(word(Source::Public, 1).into()),
		];
		let words = [word(Source::Public, 0), word(Source::Public, 1)];
		assert_eq!(form.fixed(alg, circuit, &public), weights.fixed(&words));
		let sources = [
			(Source::Row, &weights.row),
			(Source::Before, &weights.before),
			(Source::Program, &weights.program),
		];
		for (source, dense) in sources.into_iter().filter(|(_, dense)| !dense.is_empty()) {
			let point = some_elements(u64::from(seed) ^ 0x40, 5 + log_of(dense.len() / WORD));
			let (bit, word) = (table(&point[..5]), table(&point[5..]));
			let at = form.at(alg, circuit, source, &bit, &word);
			assert_eq!(at, evaluate(dense, &point), "{source:?}");
		}
	}

	#[test]
	fn public_words_moved_up() {
		// A public word read moved up and turned: what's fixed is its bits,
		// as the weights have them, the highest lost.
		let mut circuit = circuit();
		for (word, rot) in [(0, 0), (1, 5), (0, 31)] {
			let term = Term {
				source: Source::Public,
				word,
				shifted: true,
				rot,
			};
			circuit.constraints[2].b.terms.push(term);
		}
		let mut weights = Weights::none(&circuit);
		let bits = table(&some_elements(24, 5));
		let each = table(&some_elements(25, 3));
		for (seed, side) in SIDES.into_iter().enumerate() {
			of_constraints(&mut weights, &circuit, side, &each, &bits);
			let form = Form::Constraint {
				side,
				each: &each,
				bits: &bits,
			};
			same(&circuit, &form, &weights, 30 + seed as u8);
		}
	}

	#[test]
	fn forms() {
		// A side of a check, as whoever checks has it, is the weights whoever
		// proves makes: at any point.
		let circuit = circuit();
		let mut weights = Weights::none(&circuit);
		let bits = table(&some_elements(20, 5));
		let each = table(&some_elements(21, 3));
		for (seed, side) in SIDES.into_iter().enumerate() {
			of_constraints(&mut weights, &circuit, side, &each, &bits);
			let form = Form::Constraint {
				side,
				each: &each,
				bits: &bits,
			};
			same(&circuit, &form, &weights, seed as u8);
		}
		let each = table(&some_elements(22, 1));
		for (seed, side) in FACTORS.into_iter().enumerate() {
			of_muls(&mut weights, &circuit, side, &each);
			let form = Form::Mul { side, each: &each };
			same(&circuit, &form, &weights, 10 + seed as u8);
		}
		let each = table(&some_elements(23, 2));
		let (gamma, alpha) = (F(0x7777_1234), F(0xabcd_0000_1111));
		for (seed, lists) in [&circuit.sends, &circuit.receives].into_iter().enumerate() {
			of_bus(&mut weights, lists, &each, gamma, alpha);
			let form = Form::Bus {
				lists,
				each: &each,
				gamma,
				alpha,
			};
			same(&circuit, &form, &weights, 20 + seed as u8);
		}
	}

	#[test]
	fn a_constraint_with_many_words_one_way() {
		// Words turned one way in a constraint are added two by two, and an
		// odd one alone: whatever their number, the same as the weights.
		for count in 1..6 {
			let mut c = Symbolic::new();
			let words: Vec<Expr> = (0..8).map(|_| c.free()).collect();
			let mut side = Expr::default();
			for word in &words[..count] {
				side = side.xor(&word.rotr(3));
			}
			side = side.xor(&words[7]);
			c.disjoint(&side, &words[6].rotr(9));
			let circuit = c.finish(0, 0);
			let mut weights = Weights::none(&circuit);
			let each = [F(3)];
			let bits = table(&some_elements(30 + count as u64, 5));
			for (seed, side) in SIDES.into_iter().enumerate() {
				of_constraints(&mut weights, &circuit, side, &each, &bits);
				let form = Form::Constraint {
					side,
					each: &each,
					bits: &bits,
				};
				same(&circuit, &form, &weights, 40 + seed as u8);
			}
		}
	}

	#[test]
	fn fingerprints_of_public_values() {
		// A list of public values, as one element: by the values as whoever
		// checks has them, a value for each word.
		let list = vec![
			Sum::constant(F(7)),
			Sum::of(Source::Public, 0, 2),
			Sum::of(Source::Public, 1, 1).plus(&Sum::constant(F(3))),
		];
		let word = row(30);
		let public = [
			F(word(Source::Public, 0).into()),
			F(word(Source::Public, 1).into()),
		];
		let (gamma, alpha) = (F(0x55_0000_aaaa), F(0x1234_5678_9abc_def0));
		let made = fingerprint_of(&mut Field, &list, &gamma, &alpha, &public);
		assert_eq!(made, fingerprint(&list, gamma, alpha, &word));
		assert_eq!(
			fingerprint_of(&mut Field, &[], &gamma, &alpha, &public),
			gamma
		);
	}

	#[test]
	fn adding_and_what_is_fixed() {
		let circuit = circuit();
		let bits = table(&some_elements(8, 5));
		let mut a = Weights::none(&circuit);
		of_constraints(
			&mut a,
			&circuit,
			SIDES[0],
			&table(&some_elements(9, 3)),
			&bits,
		);
		let mut b = Weights::none(&circuit);
		of_muls(&mut b, &circuit, FACTORS[2], &table(&some_elements(10, 1)));
		let mut both = a.clone();
		both.add(&b, F(11));
		let word = row(12);
		assert_eq!(both.value(&word), a.value(&word) + F(11) * b.value(&word));
		// What's the same on every row is the constant and the public
		// values: the rest is what the other words bring.
		let public = [word(Source::Public, 0), word(Source::Public, 1)];
		let rest = |source, at| match source {
			Source::Public => 0,
			other => word(other, at),
		};
		let without = Weights {
			constant: F::ZERO,
			..both.clone()
		};
		assert_eq!(both.fixed(&public) + without.value(rest), both.value(&word));
		assert_eq!(Weights::none(&circuit).value(&word), F::ZERO);
		assert_eq!(Weights::none(&circuit).row.len(), WORD * 8);
		// And made again, they're as if new.
		both.clear();
		assert_eq!(both, Weights::none(&circuit));
	}

	#[test]
	fn nothing_allocates() {
		let circuit = circuit();
		let mut weights = Weights::none(&circuit);
		let bits = table(&some_elements(50, 5));
		let each = table(&some_elements(51, 3));
		let point = some_elements(52, 8);
		let (bit, word) = (table(&point[..5]), table(&point[5..]));
		let public = [F(1), F(2)];
		let mut made = F::ZERO;
		let n = allocations_during(|| {
			of_constraints(&mut weights, &circuit, SIDES[1], &each, &bits);
			of_muls(&mut weights, &circuit, FACTORS[0], &each);
			of_bus(&mut weights, &circuit.sends, &each, F(3), F(4));
			let form = Form::Constraint {
				side: SIDES[0],
				each: &each,
				bits: &bits,
			};
			made += form.at(&mut Field, &circuit, Source::Row, &bit, &word);
			made += form.fixed(&mut Field, &circuit, &public);
			let form = Form::Bus {
				lists: &circuit.sends,
				each: &each,
				gamma: F(3),
				alpha: F(4),
			};
			made += form.at(&mut Field, &circuit, Source::Before, &bit, &word);
			made += form.fixed(&mut Field, &circuit, &public);
		});
		assert_eq!(n, 0);
		assert_ne!(made, F::ZERO);
	}
}
