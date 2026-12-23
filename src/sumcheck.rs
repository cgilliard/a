//! The sumcheck (Lund, Fortnow, Karloff and Nisan's): the proof that a
//! polynomial's values on the cube add up to what's claimed. It leaves the
//! verifier with one value of the polynomial to find, at one point.
//!
//! # What's summed
//!
//! A sum of products of two multilinear polynomials, each times an element
//! ([`Product`]), and of multilinear polynomials alone, each likewise
//! ([`Single`]):
//!
//! ```text
//! h(x) = scale f(x) g(x) + ...  +  scale l(x) + ...
//! ```
//!
//! The claim is of the sum of `h` over the cube, or of that sum with each
//! corner weighted by the point `z`: the sum of `eq(z, x) h(x)`. The second
//! is how a claim that something holds at every corner becomes one claim,
//! and how a claim about a value at a point is brought down to the
//! polynomials the value is made of.
//!
//! # A round
//!
//! There's a round for each variable, the lowest first. With the variables
//! before it set to the challenges so far, and those after it summed over,
//! what's left is a polynomial of the round's one variable, of degree two,
//! since no variable is squared in `f` or `g`: `c0 + c1 X + c2 X^2`. The
//! claim so far must be its values at zero and one added. The prover sends
//! it, the verifier draws a challenge `r`, and the claim becomes the
//! polynomial at `r`: about one variable fewer. After the last round the
//! claim is `h` at the challenges, which the caller checks from what it
//! knows or is told of `f`, `g` and `l` there.
//!
//! A prover starting from a false claim has to send, in some round, a
//! polynomial that isn't the true one; and two polynomials of degree two
//! agree at no more than two of the `2^128` points a challenge may be.
//!
//! # What's sent
//!
//! Two of the three coefficients. The third is what the claim makes it, so
//! there's nothing for the verifier to check in a round, and nothing that
//! can be sent wrong.
//!
//! - Without weights, zero and one together give `c1 + c2`, since twice
//!   `c0` is zero in this field. `c0` and `c2` are sent; `c1` is the claim
//!   plus `c2`.
//! - Under the weights of `z`, the weight of the round's own variable is
//!   left out of the polynomial sent, as both sides know it: `1 + z_i` at
//!   zero and `z_i` at one. So the claim is `c0 + z_i (c1 + c2)`: `c1` and
//!   `c2` are sent, and `c0` follows with nothing divided. The polynomial
//!   then has degree two, where with the weight in it, it would have three.
//!   The weights of past rounds are left out too, so the claim at the end
//!   is `h` at the challenges, with no weight.
//!
//! The claim itself isn't taken into the transcript here: the caller makes
//! it follow from what the transcript has.
//!
//! # A sum of bits
//!
//! The sum a circuit's constraints come to is `a b + c` of three
//! polynomials whose values on the cube are all bits ([`prove_bits`]). Kept
//! as words, they're a 128th of their size as elements. The first seven
//! rounds go over 128 bits at a time, as many as come to one element once
//! those rounds' variables are set. In a round, every value is the weights
//! of a few bits; what a value can be is known beforehand, by a table a
//! byte, and so are its products. The second and third rounds hold how
//! much weight each pair of values has, and multiply each pair once. The
//! fourth looks its products up in a table of every two bytes. Later rounds
//! work a value out from its bits. Then the three are made elements, 128
//! bits to one, and the rest is the sumcheck of any sum. Under weights only
//! `h(0) + h(1)` is sent of a round's ends, so that's all that's worked
//! out.
//!
//! The weights of where 128 bits lie are made from two tables, of the lower
//! half of the variables and of the upper, so there are never more of them
//! than the root of their number.
//!
//! # Memory
//!
//! The prover works in the caller's memory: the polynomials are folded
//! where they lie, and each ends as its value at the challenges, in its
//! first place. A sum of bits works in room taken once ([`BitsRoom`]): 1 MB
//! of products, and the three polynomials once they're elements, a 128th of
//! the bits. Nothing here allocates. The long loops are divided among the
//! prover's threads ([`crate::par`]).

use crate::alg::{Alg, Field, Script};
use crate::field::F;
use crate::multilinear::{by_bytes, eq_table, fold, halve, under_bits, variables};
use crate::par::{self, LEAST};
use crate::transcript::Transcript;

/// What a round sends: two coefficients of its polynomial. Which two depends
/// on whether the sum is under weights.
pub type Round = [F; 2];

/// A product in a sum: `scale f g`, each polynomial by its values on the
/// cube.
pub struct Product<'a> {
	pub scale: F,
	pub f: &'a mut [F],
	pub g: &'a mut [F],
}

/// A polynomial alone in a sum: `scale l`.
pub struct Single<'a> {
	pub scale: F,
	pub l: &'a mut [F],
}

/// What's summed, from its polynomials at a point: `h` there, which the
/// claim a sumcheck ends with is to be. A product is its scale and its two
/// polynomials' values, a single its scale and its polynomial's value.
pub fn value(products: &[(F, F, F)], singles: &[(F, F)]) -> F {
	let sum = products
		.iter()
		.fold(F::ZERO, |sum, &(scale, f, g)| sum + scale * f * g);
	singles.iter().fold(sum, |sum, &(scale, l)| sum + scale * l)
}

/// What the parts of a sum on threads come to, added.
fn added<const N: usize>(parts: par::Made<[F; N]>) -> [F; N] {
	let add = |mut sum: [F; N], part: &[F; N]| {
		sum.iter_mut()
			.zip(part)
			.for_each(|(sum, part)| *sum += *part);
		sum
	};
	parts.as_slice().iter().fold([F::ZERO; N], add)
}

/// How many variables the polynomials of a sum are of. None at all, or
/// polynomials of different variables, are the caller's mistake.
fn variables_of(products: &[Product], singles: &[Single]) -> usize {
	let pairs = products.iter().flat_map(|p| [p.f.len(), p.g.len()]);
	let mut lens = pairs.chain(singles.iter().map(|s| s.l.len()));
	let len = lens.next().expect("nothing to sum");
	assert!(
		lens.all(|other| other == len),
		"polynomials of unlike variables"
	);
	variables(len)
}

/// Proves what a sum comes to over the cube: `products` and `singles`
/// added, under the weights of the point `under` if there is one. What it
/// comes to isn't asked for, as nothing sent depends on it.
///
/// Writes the rounds, to be sent, into `rounds`, and the challenges into
/// `point`: one each for each variable. That's the point the claim is left
/// at, and each polynomial is left with its value there in its first place.
/// `weights` has room for half as many values as a polynomial, where
/// there's a point.
pub fn prove(
	products: &mut [Product],
	singles: &mut [Single],
	under: Option<&[F]>,
	weights: &mut [F],
	transcript: &mut Transcript,
	rounds: &mut [Round],
	point: &mut [F],
) {
	run(
		products, singles, under, weights, None, transcript, rounds, point,
	);
}

/// A product that's nothing but where the lowest `join` variables are all
/// zeros, and there doesn't go by them: `scale f g`, `f` and `g` of the
/// variables after those, there.
pub struct Late<'a> {
	pub join: usize,
	pub product: Product<'a>,
}

/// [`prove`], with no weights, of `products` and the product `late` added:
/// which is proven as if it had a value at every corner, as the rest do,
/// and sends the same, but is kept at its own size. Its polynomials are
/// left at the point's coordinates after its `join`.
///
/// In a round before it joins, its two polynomials are each the same at
/// the two corners that differ in the round's variable, the second but for
/// the zeros: so it adds what it sums to, under all that the zeros have
/// been folded by so far, to the round's polynomial at zero, and nothing to
/// its highest coefficient. From the round it joins at, it's a product as
/// any other, under that too.
pub fn prove_joined(
	products: &mut [Product],
	late: Late,
	transcript: &mut Transcript,
	rounds: &mut [Round],
	point: &mut [F],
) {
	run(
		products,
		&mut [],
		None,
		&mut [],
		Some(late),
		transcript,
		rounds,
		point,
	);
}

/// What a product of a round comes to: at zero, at one if `weights` are
/// wanted, and its highest coefficient, each a sum over the `half` corners
/// of the variables after the round's own.
fn product_round(f: &[F], g: &[F], half: usize, weights: Option<&[F]>) -> [F; 3] {
	let weighed = |at: usize, value: F| match weights {
		Some(weights) => weights[at] * value,
		None => value,
	};
	let parts = par::ranges(half, LEAST, |corners| {
		let (mut zero, mut one, mut high) = (F::ZERO, F::ZERO, F::ZERO);
		for corner in corners {
			let (f0, f1) = (f[2 * corner], f[2 * corner + 1]);
			let (g0, g1) = (g[2 * corner], g[2 * corner + 1]);
			// Each of the two is a line in the round's variable, and the
			// highest coefficient of their product is the product of what
			// each rises by.
			zero += weighed(corner, f0 * g0);
			high += weighed(corner, (f0 + f1) * (g0 + g1));
			// At one it's only wanted for the coefficient sent under weights.
			if weights.is_some() {
				one += weighed(corner, f1 * g1);
			}
		}
		[zero, one, high]
	});
	added(parts)
}

/// [`prove`] and [`prove_joined`].
#[allow(clippy::too_many_arguments)]
fn run(
	products: &mut [Product],
	singles: &mut [Single],
	under: Option<&[F]>,
	weights: &mut [F],
	mut late: Option<Late>,
	transcript: &mut Transcript,
	rounds: &mut [Round],
	point: &mut [F],
) {
	let variables = variables_of(products, singles);
	assert!(
		under.is_none_or(|z| z.len() == variables),
		"a point of another length"
	);
	assert!(
		rounds.len() == variables && point.len() == variables,
		"rounds of another number"
	);
	// What the late product sums to, and what it's under: its scale, and
	// the zeros folded so far.
	let mut late_sum = F::ZERO;
	if let Some(Late { join, product }) = &mut late {
		assert!(*join <= variables, "one that joins after the last round");
		let Product { f, g, .. } = product;
		let len = 1 << (variables - *join);
		assert!(
			f.len() == len && g.len() == len,
			"polynomials of unlike variables"
		);
		let (f, g) = (&**f, &**g);
		let parts = par::ranges(len, LEAST, |corners| {
			[corners.fold(F::ZERO, |sum, corner| sum + f[corner] * g[corner])]
		});
		[late_sum] = added(parts);
	}
	// The weights of the corners of the variables after the round's own:
	// after the first, to begin with.
	let mut weights = match under {
		Some(z) if variables > 0 => {
			let weights = &mut weights[..1 << (variables - 1)];
			eq_table(&z[1..], weights);
			Some(weights)
		}
		_ => None,
	};
	let weighed = |weights: Option<&[F]>, at: usize, value: F| match weights {
		Some(weights) => weights[at] * value,
		None => value,
	};
	for round in 0..variables {
		let half = 1 << (variables - round - 1);
		// The round's polynomial at zero and at one, and its highest
		// coefficient: each a sum over the corners of the variables after.
		let (mut at_zero, mut at_one, mut leading) = (F::ZERO, F::ZERO, F::ZERO);
		let shared = weights.as_deref();
		let joined = late.as_ref().filter(|late| late.join <= round);
		let products_now = products.iter().chain(joined.map(|late| &late.product));
		for Product { scale, f, g } in products_now {
			let [zero, one, high] = product_round(f, g, half, shared);
			at_zero += *scale * zero;
			at_one += *scale * one;
			leading += *scale * high;
		}
		if let Some(late) = &late
			&& round < late.join
		{
			at_zero += late.product.scale * late_sum;
		}
		for Single { scale, l } in singles.iter() {
			let l = &**l;
			let parts = par::ranges(half, LEAST, |corners| {
				let (mut zero, mut one) = (F::ZERO, F::ZERO);
				for corner in corners {
					zero += weighed(shared, corner, l[2 * corner]);
					one += weighed(shared, corner, l[2 * corner + 1]);
				}
				[zero, one]
			});
			let [zero, one] = added(parts);
			at_zero += *scale * zero;
			at_one += *scale * one;
		}
		// At one, the polynomial is its three coefficients added.
		let sent = match weights {
			Some(_) => [at_zero + at_one + leading, leading],
			None => [at_zero, leading],
		};
		transcript.absorb_elements(&sent);
		let r = transcript.challenge();
		rounds[round] = sent;
		point[round] = r;
		// The round's variable is set in every polynomial, and the next
		// one's weight is left out of the weights: the two corners that
		// differ in it come to one weight.
		for Product { f, g, .. } in products.iter_mut() {
			fold(&mut f[..2 * half], r);
			fold(&mut g[..2 * half], r);
		}
		match &mut late {
			// Before it joins its zeros are folded: by `1 + r`, a zero being
			// at one.
			Some(late) if round < late.join => late.product.scale *= F::ONE + r,
			Some(late) => {
				let Product { f, g, .. } = &mut late.product;
				fold(&mut f[..2 * half], r);
				fold(&mut g[..2 * half], r);
			}
			None => {}
		}
		for Single { l, .. } in singles.iter_mut() {
			fold(&mut l[..2 * half], r);
		}
		if let Some(weights) = &mut weights
			&& half >= 2
		{
			halve(&mut weights[..half], |_, out, pairs| {
				for (to, &[zero, one]) in out.iter_mut().zip(pairs.as_chunks::<2>().0) {
					*to = zero + one;
				}
			});
		}
	}
}

/// How many of the first variables [`prove_bits`] takes together: 128
/// bits, one element.
const CHUNK: usize = 7;
/// How many variables say which bit of a word.
const LOG_WORD: usize = 5;
/// The most a part of a round of few bits holds: for each of the corners
/// after the round's own, two tables of pairs and one of values. The most
/// is in the third round: sixteen corners, of pairs of four bits.
const FEW: usize = 16 * (2 * 256 + 16);

/// Room for [`prove_bits`], taken once: for sums over so many variables
/// at most.
pub struct BitsRoom {
	most: usize,
	/// The weights of the lower halves of where the words lie, and of the
	/// upper.
	lows: Vec<F>,
	highs: Vec<F>,
	/// The product of every two values of eight bits each.
	products: Vec<F>,
	/// The three polynomials once the bits are one element, and the
	/// weights of the rest of the sum.
	sides: [Vec<F>; 3],
	weights: Vec<F>,
}

impl BitsRoom {
	/// Room for sums of `variables` variables at most. Allocates: made
	/// once.
	pub fn with_room(variables: usize) -> Self {
		let outer = variables - variables.min(CHUNK);
		let split = outer / 2;
		Self {
			most: variables,
			lows: vec![F::ZERO; 1 << split],
			highs: vec![F::ZERO; 1 << (outer - split)],
			products: vec![F::ZERO; 1 << 16],
			sides: std::array::from_fn(|_| vec![F::ZERO; 1 << outer]),
			weights: vec![F::ZERO; (1 << outer) / 2],
		}
	}
}

/// Three polynomials of bits, as [`prove_bits`] goes over them: some words
/// at a time, each time under the weight of where those words lie, which is
/// the weight of the lower half of that and the weight of the upper.
struct Bits<'a> {
	sides: &'a [[u32; 3]],
	/// How many words are taken at a time.
	per: usize,
	/// The weights of the lower halves, and how many bits such a half is:
	/// and those of the upper.
	lows: &'a [F],
	split: usize,
	highs: &'a [F],
}

impl Bits<'_> {
	/// The bits of the three that are taken together, at the place `at`.
	fn taken(&self, at: usize) -> [u128; 3] {
		let mut all = [0u128; 3];
		for words in self.sides[self.per * at..self.per * (at + 1)].iter().rev() {
			for (all, word) in all.iter_mut().zip(words) {
				*all = *all << 32 | u128::from(*word);
			}
		}
		all
	}

	/// How few of the upper halves a thread is begun for.
	fn least(&self) -> usize {
		(256 / self.lows.len()).max(1)
	}

	/// What `own` makes of the bits at each place, under the place's
	/// weight, added: by a part of the work for some of the upper halves,
	/// each with every lower half. `own` is given the bits and the weight,
	/// and adds to what it holds; `ended` makes two sums of what it held.
	fn weighed<H>(
		&self,
		held: impl Fn() -> H + Sync,
		own: impl Fn(&mut H, [u128; 3], F) + Sync,
		ended: impl Fn(&H) -> [F; 2] + Sync,
	) -> [F; 2] {
		let parts = par::ranges(self.highs.len(), self.least(), |upper| {
			let mut holds = held();
			for high in upper {
				for (low, weight) in self.lows.iter().enumerate() {
					let bits = self.taken(low + (high << self.split));
					own(&mut holds, bits, self.highs[high] * *weight);
				}
			}
			ended(&holds)
		});
		added(parts)
	}

	/// Two sums over the places, of what `own` makes of the bits at each
	/// under the place's weight.
	fn summed(&self, own: impl Fn([u128; 3]) -> [F; 2] + Sync) -> [F; 2] {
		let add = |sums: &mut [F; 2], bits, weight: F| {
			for (sum, own) in sums.iter_mut().zip(own(bits)) {
				*sum += weight * own;
			}
		};
		self.weighed(|| [F::ZERO; 2], add, |sums| *sums)
	}

	/// The first round. Nothing is set yet, and every value is a bit: so
	/// each of the two sums is the weights of the corners where a bit is
	/// one, and nothing is multiplied. At zero and at one are the even bits
	/// and the odd: added, a corner where both are one comes to nothing.
	fn of_bits(&self, inner: &[F]) -> [F; 2] {
		self.summed(|[a, b, c]| {
			let even = u128::MAX / 3;
			let held = (a & b) ^ c;
			let rise = (a ^ a >> 1) & (b ^ b >> 1);
			let mut own = [F::ZERO; 2];
			for (sum, bits) in own.iter_mut().zip([held ^ held >> 1, rise]) {
				let mut left = bits & even;
				while left != 0 {
					*sum += inner[left.trailing_zeros() as usize / 2];
					left &= left - 1;
				}
			}
			own
		})
	}

	/// A round in which a value is the weights of two bits, or of four.
	/// There are then few values the two of a product can be together:
	/// sixteen pairs, or 256. So nothing is multiplied as the bits are gone
	/// over. For each corner within the bits taken together, the place's
	/// weight is added to what's held for the pair found there; and at the
	/// end each pair is multiplied once, by all that's held for it.
	fn of_few(&self, round: usize, inner: &[F], so_far: &[[F; 256]]) -> [F; 2] {
		let width = 1usize << round;
		let (narrow, wide) = (1usize << width, 1usize << (2 * width));
		let run = (1u128 << width) - 1;
		// What's held for a corner: for each pair, at zero and at one
		// together, and of what the two rise by; and for each value of the
		// third polynomial, at zero and at one together.
		let each = 2 * wide + narrow;
		assert!(inner.len() * each <= FEW, "more held than there's room for");
		let mut alone = [F::ZERO; 16];
		for (bits, value) in alone.iter_mut().enumerate().take(narrow) {
			*value = under_bits(so_far, bits as u128);
		}
		let own = |held: &mut [F; FEW], [a, b, c]: [u128; 3], weight: F| {
			for (corner, held) in held.chunks_exact_mut(each).take(inner.len()).enumerate() {
				let from = corner << (round + 1);
				let at = |bits: u128, one: usize| (bits >> (from + one * width) & run) as usize;
				let (a0, a1, b0, b1) = (at(a, 0), at(a, 1), at(b, 0), at(b, 1));
				held[a0 << width | b0] += weight;
				held[a1 << width | b1] += weight;
				held[wide + ((a0 ^ a1) << width | (b0 ^ b1))] += weight;
				held[2 * wide + at(c, 0)] += weight;
				held[2 * wide + at(c, 1)] += weight;
			}
		};
		// Each pair, and each value alone, by what's held for it.
		let ended = |held: &[F; FEW]| {
			let mut whole = [F::ZERO; 2];
			for (weight, held) in inner.iter().zip(held.chunks_exact(each)) {
				let mut own = [F::ZERO; 2];
				for (x, first) in alone.iter().enumerate().take(narrow) {
					for (y, second) in alone.iter().enumerate().take(narrow) {
						let (pair, product) = (x << width | y, *first * *second);
						own[0] += product * held[pair];
						own[1] += product * held[wide + pair];
					}
					own[0] += *first * held[2 * wide + x];
				}
				for (sum, own) in whole.iter_mut().zip(own) {
					*sum += *weight * own;
				}
			}
			whole
		};
		self.weighed(|| [F::ZERO; FEW], own, ended)
	}

	/// A round in which a value is the weights of eight bits: the products
	/// of every two such values are made once, into `products`, and looked
	/// up.
	fn of_bytes(&self, inner: &[F], so_far: &[[F; 256]], products: &mut [F]) -> [F; 2] {
		let mut alone = [F::ZERO; 256];
		for (bits, value) in alone.iter_mut().enumerate() {
			*value = under_bits(so_far, bits as u128);
		}
		par::fill(products, LEAST, |pair| {
			alone[pair >> 8] * alone[pair & 0xff]
		});
		let products = &*products;
		self.summed(|[a, b, c]| {
			let mut own = [F::ZERO; 2];
			for (corner, weight) in inner.iter().enumerate() {
				let at = |bits: u128, one: usize| (bits >> (16 * corner + 8 * one)) as usize & 0xff;
				let (a0, a1, b0, b1) = (at(a, 0), at(a, 1), at(b, 0), at(b, 1));
				let ends = products[a0 << 8 | b0] + products[a1 << 8 | b1];
				own[0] += *weight * (ends + alone[at(c, 0)] + alone[at(c, 1)]);
				own[1] += *weight * products[(a0 ^ a1) << 8 | (b0 ^ b1)];
			}
			own
		})
	}

	/// A later round: each value is worked out from its bits, and the
	/// products are made as they're come to.
	fn of_runs(&self, round: usize, inner: &[F], so_far: &[[F; 256]]) -> [F; 2] {
		let width = 1u32 << round;
		let run = (1u128 << width) - 1;
		self.summed(|[a, b, c]| {
			let mut own = [F::ZERO; 2];
			for (corner, weight) in inner.iter().enumerate() {
				let from = (corner as u32) << (round + 1);
				let at_zero = |bits: u128| under_bits(so_far, bits >> from & run);
				let at_one = |bits: u128| under_bits(so_far, bits >> (from + width) & run);
				let (f0, f1) = (at_zero(a), at_one(a));
				let (g0, g1) = (at_zero(b), at_one(b));
				own[0] += *weight * (f0 * g0 + f1 * g1 + at_zero(c) + at_one(c));
				own[1] += *weight * ((f0 + f1) * (g0 + g1));
			}
			own
		})
	}
}

/// Into `tables`, what each value of each byte of the first bits comes to,
/// under the weights of `point`'s corners: as many tables as those weights
/// need. Gives them.
fn so_far<'a>(point: &[F], tables: &'a mut [[F; 256]; BITS_MOST / 8]) -> &'a [[F; 256]] {
	let mut weights = [F::ZERO; BITS_MOST];
	let weights = &mut weights[..1 << point.len()];
	eq_table(point, weights);
	let tables = &mut tables[..weights.len().div_ceil(8)];
	by_bytes(weights, tables);
	tables
}

/// How many bits are taken together at most: the weights of the corners of
/// the first variables.
const BITS_MOST: usize = 1 << CHUNK;

/// Proves what `a b + c` comes to over the cube, under the weights of the
/// point `under`: where `a`, `b` and `c` are three polynomials whose every
/// value on the cube is a bit, the bits 32 to a word and the lowest first,
/// and `sides` has a word of each together. It's [`prove`], of the product
/// of the first two and the third alone, and writes what that writes into
/// `rounds` and `point`: but the bits aren't made elements, and of the
/// weights there are never more than the root of their number.
///
/// Gives what the three are at the point, as [`prove`] leaves them: so the
/// claim left is the first two's product and the third added. Works in
/// `room`, which has room for so many variables.
pub fn prove_bits(
	sides: &[[u32; 3]],
	under: &[F],
	room: &mut BitsRoom,
	transcript: &mut Transcript,
	rounds: &mut [Round],
	point: &mut [F],
) -> [F; 3] {
	let variables = under.len();
	assert!(variables >= LOG_WORD, "less than a word");
	assert!(
		variables <= room.most,
		"more variables than there's room for"
	);
	assert!(
		sides.len() == 1 << (variables - LOG_WORD),
		"polynomials of unlike variables"
	);
	assert!(
		rounds.len() == variables && point.len() == variables,
		"rounds of another number"
	);
	// The bits are taken some words at a time: as many as come to one
	// element when the first rounds are done. The weights of a corner of
	// the variables after those are the weight of its lower half and that
	// of its upper, each from a table of its own.
	let first = variables.min(CHUNK);
	let outer = &under[first..];
	let split = outer.len() / 2;
	let BitsRoom {
		lows,
		highs,
		products,
		sides: folded,
		weights,
		..
	} = room;
	let (lows, highs) = (
		&mut lows[..1 << split],
		&mut highs[..1 << (outer.len() - split)],
	);
	eq_table(&outer[..split], lows);
	eq_table(&outer[split..], highs);
	let bits = Bits {
		sides,
		per: 1 << (first - LOG_WORD),
		lows,
		split,
		highs,
	};
	let mut tables = [[F::ZERO; 256]; BITS_MOST / 8];
	for round in 0..first {
		// Within the bits taken together: the weights of the corners of the
		// variables after the round's own, and what a run of bits comes to
		// with the variables before it set.
		let mut inner = [F::ZERO; BITS_MOST / 2];
		let inner = &mut inner[..1 << (first - round - 1)];
		eq_table(&under[round + 1..first], inner);
		let so_far = so_far(&point[..round], &mut tables);
		// The round's polynomial at zero and at one, added, and its highest
		// coefficient: all that's sent of it under weights.
		let [both, leading] = match round {
			0 => bits.of_bits(inner),
			1 | 2 => bits.of_few(round, inner, so_far),
			3 => bits.of_bytes(inner, so_far, products),
			_ => bits.of_runs(round, inner, so_far),
		};
		let sent = [both + leading, leading];
		transcript.absorb_elements(&sent);
		point[round] = transcript.challenge();
		rounds[round] = sent;
	}
	// The bits taken together are now one element: and the rest is a sum
	// as any other.
	let so_far = so_far(&point[..first], &mut tables);
	let [a, b, c] = folded;
	let len = 1 << outer.len();
	let three = [&mut a[..len], &mut b[..len], &mut c[..len]];
	par::lanes(three, LEAST / 8, |from, [a, b, c]| {
		for (at, ((a, b), c)) in a.iter_mut().zip(b).zip(c).enumerate() {
			let [x, y, z] = bits.taken(from + at).map(|bits| under_bits(so_far, bits));
			(*a, *b, *c) = (x, y, z);
		}
	});
	let (a, b, c) = (&mut a[..len], &mut b[..len], &mut c[..len]);
	let mut products = [Product {
		scale: F::ONE,
		f: a,
		g: b,
	}];
	let mut singles = [Single {
		scale: F::ONE,
		l: c,
	}];
	let (rounds, point) = (&mut rounds[first..], &mut point[first..]);
	prove(
		&mut products,
		&mut singles,
		Some(outer),
		weights,
		transcript,
		rounds,
		point,
	);
	let [Product { f, g, .. }] = products;
	let [Single { l, .. }] = singles;
	[f[0], g[0], l[0]]
}

/// Checks the rounds `rounds` of a sumcheck over as many variables as
/// `point` has room for, of a sum claimed to come to `claim`: under the
/// weights of the point `under`, if there is one. Writes the challenges
/// into `point` and returns what the sum's `h` must be there for the claim
/// to be true, which the caller checks: until it has, nothing is shown.
/// `None` only if the rounds aren't as many as the variables.
///
/// Written over any arithmetic and its transcript ([`crate::alg`]):
/// [`verify`] is this over the field's.
pub fn check<A: Alg, S: Script<A>>(
	alg: &mut A,
	script: &mut S,
	under: Option<&[A::V]>,
	claim: A::V,
	rounds: &[Round],
	point: &mut [A::V],
) -> Option<A::V> {
	let variables = point.len();
	assert!(
		under.is_none_or(|z| z.len() == variables),
		"a point of another length"
	);
	if rounds.len() != variables {
		return None;
	}
	let mut claim = claim;
	for (round, sent) in rounds.iter().enumerate() {
		let [s0, s1] = script.absorb_elements(alg, sent);
		let r = script.challenge(alg);
		// The coefficient that isn't sent is what the claim makes it.
		let [c0, c1, c2] = match under {
			Some(z) => {
				let both = alg.add(&s0, &s1);
				[alg.add_mul(&claim, &z[round], &both), s0, s1]
			}
			None => {
				let c1 = alg.add(&claim, &s1);
				[s0, c1, s1]
			}
		};
		let rest = alg.add_mul(&c1, &r, &c2);
		claim = alg.add_mul(&c0, &r, &rest);
		point[round] = r;
	}
	Some(claim)
}

/// [`check`], over the field.
pub fn verify(
	under: Option<&[F]>,
	claim: F,
	rounds: &[Round],
	transcript: &mut Transcript,
	point: &mut [F],
) -> Option<F> {
	check(&mut Field, transcript, under, claim, rounds, point)
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::field::some_elements;
	use crate::multilinear::evaluate;
	use crate::test_support::allocations_during;

	/// A sum, owning its polynomials: `scales` for the products, then the
	/// singles; `tables` two for each product, then one for each single.
	#[derive(Clone)]
	struct Owned {
		products: usize,
		scales: Vec<F>,
		tables: Vec<Vec<F>>,
	}

	impl Owned {
		/// Of `products` products and `singles` singles, of `variables`
		/// variables, of no pattern.
		fn new(seed: u64, variables: usize, products: usize, singles: usize) -> Self {
			let tables = (0..2 * products + singles)
				.map(|at| some_elements(seed * 100 + at as u64, 1 << variables))
				.collect();
			let scales = some_elements(seed * 100 + 99, products + singles);
			Self {
				products,
				scales,
				tables,
			}
		}

		/// Its products and singles, over its tables.
		fn parts(&mut self) -> (Vec<Product<'_>>, Vec<Single<'_>>) {
			let (pairs, alone) = self.tables.split_at_mut(2 * self.products);
			let products = pairs
				.as_chunks_mut::<2>()
				.0
				.iter_mut()
				.zip(&self.scales)
				.map(|(two, &scale)| {
					let (f, g) = two.split_at_mut(1);
					Product {
						scale,
						f: &mut f[0],
						g: &mut g[0],
					}
				})
				.collect();
			let singles = alone
				.iter_mut()
				.zip(&self.scales[self.products..])
				.map(|(l, &scale)| Single { scale, l })
				.collect();
			(products, singles)
		}

		/// `h` at the corner `at`.
		fn h(&self, at: usize) -> F {
			let (pairs, alone) = self.tables.split_at(2 * self.products);
			let products = pairs
				.as_chunks::<2>()
				.0
				.iter()
				.zip(&self.scales)
				.map(|(t, &s)| s * t[0][at] * t[1][at]);
			let singles = alone
				.iter()
				.zip(&self.scales[self.products..])
				.map(|(l, &s)| s * l[at]);
			products
				.chain(singles)
				.fold(F::ZERO, |sum, term| sum + term)
		}

		/// What it comes to over the cube, corner by corner, under the
		/// weights of `under` if there is one.
		fn total(&self, under: Option<&[F]>) -> F {
			let len = self.tables[0].len();
			let weights = under.map(|z| {
				let mut table = vec![F::ZERO; len];
				eq_table(z, &mut table);
				table
			});
			let weight = |at: usize| weights.as_ref().map_or(F::ONE, |w| w[at]);
			(0..len).fold(F::ZERO, |total, at| total + weight(at) * self.h(at))
		}

		/// `h` at `point`, from its polynomials there.
		fn value_at(&self, point: &[F]) -> F {
			let at = |t: &Vec<F>| evaluate(t, point, &mut vec![F::ZERO; t.len() / 2 + 1]);
			let (pairs, alone) = self.tables.split_at(2 * self.products);
			let products: Vec<(F, F, F)> = pairs
				.as_chunks::<2>()
				.0
				.iter()
				.zip(&self.scales)
				.map(|(t, &s)| (s, at(&t[0]), at(&t[1])))
				.collect();
			let singles: Vec<(F, F)> = alone
				.iter()
				.zip(&self.scales[self.products..])
				.map(|(l, &s)| (s, at(l)))
				.collect();
			value(&products, &singles)
		}

		/// Proves it, on a copy: the rounds, the point, and the copy, whose
		/// polynomials are left at the point.
		fn prove(
			&self,
			under: Option<&[F]>,
			transcript: &mut Transcript,
		) -> (Vec<Round>, Vec<F>, Owned) {
			let mut copy = self.clone();
			let variables = self.tables[0].len().trailing_zeros() as usize;
			let mut rounds = vec![[F::ZERO; 2]; variables];
			let mut point = vec![F::ZERO; variables];
			let mut weights = vec![F::ZERO; self.tables[0].len() / 2];
			let (mut products, mut singles) = copy.parts();
			prove(
				&mut products,
				&mut singles,
				under,
				&mut weights,
				transcript,
				&mut rounds,
				&mut point,
			);
			(rounds, point, copy)
		}
	}

	fn verified(
		under: Option<&[F]>,
		claim: F,
		rounds: &[Round],
		variables: usize,
	) -> Option<(Vec<F>, F)> {
		let mut point = vec![F::ZERO; variables];
		let left = verify(
			under,
			claim,
			rounds,
			&mut Transcript::new(b"sum"),
			&mut point,
		)?;
		Some((point, left))
	}

	#[test]
	fn on_threads_sums_are_proven() {
		// Of enough corners to be divided among the threads: the rounds
		// check, and come to what the polynomials are at the point.
		crate::par::tests::started();
		let variables = 15;
		let sum = Owned::new(7, variables, 1, 1);
		let z = some_elements(0x87, variables);
		for under in [None, Some(&z[..])] {
			let claim = sum.total(under);
			let mut prover = Transcript::new(b"sum");
			let (rounds, point, _) = sum.prove(under, &mut prover);
			let (checked, left) = verified(under, claim, &rounds, variables).unwrap();
			assert_eq!(checked, point);
			// The claim left is `h` at the challenges, with no weight.
			assert_eq!(left, sum.value_at(&point));
		}
	}

	#[test]
	fn sums_of_every_make_up_are_proven() {
		// With weights and without, over from no variables to five.
		for variables in 0..6 {
			for (products, singles) in [(1, 0), (0, 1), (2, 0), (1, 1), (3, 2)] {
				for weighed in [false, true] {
					let seed = (variables * 16 + products * 4 + singles) as u64;
					let sum = Owned::new(seed, variables, products, singles);
					let z = some_elements(seed ^ 0x80, variables);
					let under = weighed.then_some(&z[..]);
					let claim = sum.total(under);

					let mut prover = Transcript::new(b"sum");
					let (rounds, point, ended) = sum.prove(under, &mut prover);
					// The polynomials are left at the challenges.
					for (table, ended) in sum.tables.iter().zip(&ended.tables) {
						let at = evaluate(table, &point, &mut vec![F::ZERO; table.len() / 2 + 1]);
						assert_eq!(ended[0], at);
					}

					let mut verifier = Transcript::new(b"sum");
					let mut at = vec![F::ZERO; variables];
					let last = verify(under, claim, &rounds, &mut verifier, &mut at).unwrap();
					assert_eq!(at, point);
					// The claim left is `h` at the challenges, with no weight.
					assert_eq!(last, sum.value_at(&point), "{variables} variables");
					// And the two took the same steps.
					assert_eq!(prover, verifier);
				}
			}
		}
	}

	#[test]
	fn a_round_sends_two_coefficients() {
		// Of the round's polynomial, which is known by its values at three
		// points: here zero, one and `x`.
		let sum = Owned::new(1, 3, 2, 1);
		let z = some_elements(2, 3);
		for under in [None, Some(&z[..])] {
			let (rounds, _, _) = sum.prove(under, &mut Transcript::new(b"round"));
			// The first round's: the lowest variable is a corner's lowest
			// bit, and the others are summed over, under their weights
			// where there are weights.
			let after = under.map(|z| {
				let mut table = vec![F::ZERO; 4];
				eq_table(&z[1..], &mut table);
				table
			});
			let weight = |rest: usize| after.as_ref().map_or(F::ONE, |w| w[rest]);
			let fixed = |at: F| {
				// `h` with the lowest variable at `at`: each polynomial is a
				// line in it.
				let line = |table: &Vec<F>, rest: usize| {
					table[2 * rest] + at * (table[2 * rest] + table[2 * rest + 1])
				};
				let (pairs, alone) = sum.tables.split_at(4);
				(0..4).fold(F::ZERO, |total, rest| {
					let products = pairs
						.as_chunks::<2>()
						.0
						.iter()
						.zip(&sum.scales)
						.map(|(t, &s)| s * line(&t[0], rest) * line(&t[1], rest));
					let singles = alone
						.iter()
						.zip(&sum.scales[2..])
						.map(|(l, &s)| s * line(l, rest));
					let h = products.chain(singles).fold(F::ZERO, |h, term| h + term);
					total + weight(rest) * h
				})
			};
			let (zero, one, two) = (fixed(F::ZERO), fixed(F::ONE), fixed(F(2)));
			// From those, the coefficients: `c0` is the value at zero, and
			// the three added are the value at one.
			let c0 = zero;
			let together = zero + one;
			// At `x`: `c0 + c1 x + c2 x^2`, with `c1 + c2` known.
			let x = F(2);
			let c2 = (two + c0 + together * x) * (x * x + x).inv();
			let c1 = together + c2;
			match under {
				None => assert_eq!(rounds[0], [c0, c2]),
				Some(_) => assert_eq!(rounds[0], [c1, c2]),
			}
		}
	}

	#[test]
	fn a_false_claim_is_caught() {
		// A claim that isn't what the sum comes to leaves, at the end, a
		// claim that isn't `h` at the challenges: whatever the prover does,
		// short of guessing a challenge.
		for weighed in [false, true] {
			let sum = Owned::new(3, 4, 2, 1);
			let z = some_elements(4, 4);
			let under = weighed.then_some(&z[..]);
			let claim = sum.total(under);
			let (rounds, point, _) = sum.prove(under, &mut Transcript::new(b"sum"));
			let last = |claim: F, rounds: &[Round]| {
				let (point, last) = verified(under, claim, rounds, 4).unwrap();
				(last, sum.value_at(&point))
			};
			let (left, wanted) = last(claim, &rounds);
			assert_eq!(left, wanted);
			assert_eq!(wanted, sum.value_at(&point));
			// Another claim, with the honest rounds.
			let (left, wanted) = last(claim + F::ONE, &rounds);
			assert_ne!(left, wanted);
			// The true claim, with any one coefficient of any round changed.
			for round in 0..4 {
				for which in 0..2 {
					let mut altered = rounds.clone();
					altered[round][which] += F(5);
					let (left, wanted) = last(claim, &altered);
					assert_ne!(left, wanted, "round {round} coefficient {which}");
				}
			}
		}
	}

	#[test]
	fn rounds_must_be_as_many_as_the_variables() {
		let sum = Owned::new(5, 3, 1, 0);
		let (rounds, _, _) = sum.prove(None, &mut Transcript::new(b"sum"));
		let mut verifier = Transcript::new(b"sum");
		for (rounds, variables) in [(&rounds[..2], 3), (&rounds[..], 2), (&rounds[..], 4)] {
			let mut point = vec![F::ZERO; variables];
			assert!(verify(None, F::ONE, rounds, &mut verifier, &mut point).is_none());
		}
		// And nothing was taken into the transcript for them.
		assert_eq!(verifier, Transcript::new(b"sum"));
	}

	#[test]
	fn the_value_of_a_sum() {
		let products = [(F(1), F(2), F(3)), (F(2), F(4), F(5))];
		let expected = F(2) * F(3) + F(2) * F(4) * F(5) + F(3) * F(7);
		assert_eq!(value(&products, &[(F(3), F(7))]), expected);
		assert_eq!(value(&[], &[]), F::ZERO);
	}

	#[test]
	fn nothing_allocates() {
		let mut sum = Owned::new(7, 6, 2, 1);
		let z = some_elements(8, 6);
		let claim = sum.total(Some(&z));
		let (mut rounds, mut point, mut at) = ([[F::ZERO; 2]; 6], [F::ZERO; 6], [F::ZERO; 6]);
		let mut weights = [F::ZERO; 32];
		let (mut products, mut singles) = sum.parts();
		let mut left = None;
		let n = allocations_during(|| {
			let mut transcript = Transcript::new(b"sum");
			prove(
				&mut products,
				&mut singles,
				Some(&z),
				&mut weights,
				&mut transcript,
				&mut rounds,
				&mut point,
			);
			left = verify(
				Some(&z),
				claim,
				&rounds,
				&mut Transcript::new(b"sum"),
				&mut at,
			);
		});
		assert_eq!(n, 0);
		assert!(left.is_some() && at == point);
	}

	#[test]
	#[should_panic(expected = "nothing to sum")]
	fn nothing_to_sum() {
		prove(
			&mut [],
			&mut [],
			None,
			&mut [],
			&mut Transcript::new(b"sum"),
			&mut [],
			&mut [],
		);
	}

	#[test]
	#[should_panic(expected = "polynomials of unlike variables")]
	fn polynomials_of_unlike_variables() {
		let (mut f, mut g) = ([F::ONE; 4], [F::ONE; 2]);
		let mut products = [Product {
			scale: F::ONE,
			f: &mut f,
			g: &mut g,
		}];
		prove(
			&mut products,
			&mut [],
			None,
			&mut [],
			&mut Transcript::new(b"sum"),
			&mut [],
			&mut [],
		);
	}

	#[test]
	#[should_panic(expected = "a point of another length")]
	fn proving_under_a_point_of_another_length() {
		let mut l = [F::ONE; 4];
		let mut singles = [Single {
			scale: F::ONE,
			l: &mut l,
		}];
		let (mut rounds, mut point) = ([[F::ZERO; 2]; 2], [F::ZERO; 2]);
		let t = &mut Transcript::new(b"sum");
		prove(
			&mut [],
			&mut singles,
			Some(&[F::ONE]),
			&mut [F::ZERO; 2],
			t,
			&mut rounds,
			&mut point,
		);
	}

	#[test]
	#[should_panic(expected = "rounds of another number")]
	fn proving_into_rounds_of_another_number() {
		let mut l = [F::ONE; 4];
		let mut singles = [Single {
			scale: F::ONE,
			l: &mut l,
		}];
		let (mut rounds, mut point) = ([[F::ZERO; 2]; 1], [F::ZERO; 2]);
		prove(
			&mut [],
			&mut singles,
			None,
			&mut [],
			&mut Transcript::new(b"sum"),
			&mut rounds,
			&mut point,
		);
	}

	#[test]
	#[should_panic(expected = "a point of another length")]
	fn verifying_under_a_point_of_another_length() {
		verify(
			Some(&[F::ONE]),
			F::ONE,
			&[],
			&mut Transcript::new(b"sum"),
			&mut [F::ZERO; 2],
		);
	}

	/// Three polynomials of `variables` variables whose values are bits, a
	/// word to 32 of them: of no pattern, or with the third the first two's
	/// AND, so that `a b + c` is nothing at every corner.
	fn bits_of(seed: u64, variables: usize, holds: bool) -> [Vec<u32>; 3] {
		let mut rng = crate::test_support::FuzzRng::new(seed);
		let words = 1 << (variables - LOG_WORD);
		let mut of = |_| -> Vec<u32> { (0..words).map(|_| rng.next() as u32).collect() };
		let [a, b, mut c] = [0, 1, 2].map(&mut of);
		if holds {
			for ((c, a), b) in c.iter_mut().zip(&a).zip(&b) {
				*c = a & b;
			}
		}
		[a, b, c]
	}

	/// The bits of `words`, an element to each.
	fn spread(words: &[u32]) -> Vec<F> {
		let bits = |word: u32| (0..32).map(move |bit| F(u128::from(word >> bit & 1)));
		words.iter().copied().flat_map(bits).collect()
	}

	/// The three side by side, a word of each.
	fn sides_of([a, b, c]: &[Vec<u32>; 3]) -> Vec<[u32; 3]> {
		(0..a.len()).map(|at| [a[at], b[at], c[at]]).collect()
	}

	/// Proves the sum of bits both ways, kept as bits and an element to a
	/// bit, in `room`: they're to be the same in all they send and leave.
	/// Gives the rounds, the point and the three at the point.
	fn both_ways(
		three: &[Vec<u32>; 3],
		under: &[F],
		room: &mut BitsRoom,
	) -> (Vec<Round>, Vec<F>, [F; 3]) {
		let variables = under.len();
		let sum = Owned {
			products: 1,
			scales: vec![F::ONE; 2],
			tables: three.iter().map(|words| spread(words)).collect(),
		};
		let (mut ours, mut theirs) = (Transcript::new(b"sum"), Transcript::new(b"sum"));
		let mut rounds = vec![[F::ZERO; 2]; variables];
		let mut point = vec![F::ZERO; variables];
		let sides = sides_of(three);
		let ends = prove_bits(&sides, under, room, &mut ours, &mut rounds, &mut point);
		let (their_rounds, their_point, left) = sum.prove(Some(under), &mut theirs);
		assert_eq!(rounds, their_rounds, "{variables} variables");
		assert_eq!(point, their_point);
		assert_eq!(ends, [0, 1, 2].map(|side| left.tables[side][0]));
		assert_eq!(ours, theirs);
		// And it's taken, for what it comes to.
		let claim = sum.total(Some(under));
		let (checked, value) = verified(Some(under), claim, &rounds, variables).unwrap();
		assert_eq!(checked, point);
		assert_eq!(value, ends[0] * ends[1] + ends[2]);
		(rounds, point, ends)
	}

	#[test]
	fn sums_of_bits_are_proven_as_bits() {
		// The same rounds, point and ends as with an element to a bit, of
		// every way the first rounds go: whether or not the three are such
		// that it's nothing. One room, for the most variables, serves.
		let mut room = BitsRoom::with_room(13);
		for (variables, holds) in [
			(5, true),
			(6, false),
			(7, true),
			(8, false),
			(11, true),
			(13, false),
		] {
			let three = bits_of(variables as u64, variables, holds);
			let under = some_elements(40 + variables as u64, variables);
			both_ways(&three, &under, &mut room);
			if holds {
				let sum = Owned {
					products: 1,
					scales: vec![F::ONE; 2],
					tables: three.iter().map(|words| spread(words)).collect(),
				};
				assert_eq!(sum.total(Some(&under)), F::ZERO);
			}
		}
	}

	#[test]
	fn on_threads_sums_of_bits_are_proven() {
		// Enough places for the first rounds and the fold to be divided
		// among the threads.
		crate::par::tests::started();
		let variables = 18;
		let three = bits_of(77, variables, false);
		let under = some_elements(78, variables);
		both_ways(&three, &under, &mut BitsRoom::with_room(variables));
	}

	#[test]
	fn proving_bits_allocates_nothing() {
		let variables = 12;
		let three = bits_of(80, variables, true);
		let sides = sides_of(&three);
		let under = some_elements(81, variables);
		let mut room = BitsRoom::with_room(variables);
		let mut rounds = vec![[F::ZERO; 2]; variables];
		let mut point = vec![F::ZERO; variables];
		let mut transcript = Transcript::new(b"sum");
		let mut ends = [F::ZERO; 3];
		let n = allocations_during(|| {
			ends = prove_bits(
				&sides,
				&under,
				&mut room,
				&mut transcript,
				&mut rounds,
				&mut point,
			);
		});
		assert_eq!(n, 0);
		let (_, _, made) = both_ways(&three, &under, &mut BitsRoom::with_room(variables));
		assert_eq!(ends, made);
	}

	/// Proves bits of `variables` variables, `words` words of them, in room
	/// for `room` variables, into `rounds` rounds.
	fn prove_some_bits(variables: usize, words: usize, room: usize, rounds: usize) {
		let sides = vec![[1, 1, 1]; words];
		let mut rounds = vec![[F::ZERO; 2]; rounds];
		let mut point = rounds.iter().map(|_| F::ZERO).collect::<Vec<_>>();
		prove_bits(
			&sides,
			&vec![F::ONE; variables],
			&mut BitsRoom::with_room(room),
			&mut Transcript::new(b"sum"),
			&mut rounds,
			&mut point,
		);
	}

	#[test]
	#[should_panic(expected = "less than a word")]
	fn bits_of_less_than_a_word() {
		prove_some_bits(4, 0, 4, 4);
	}

	#[test]
	#[should_panic(expected = "polynomials of unlike variables")]
	fn bits_of_unlike_variables() {
		prove_some_bits(6, 1, 6, 6);
	}

	#[test]
	#[should_panic(expected = "more variables than there's room for")]
	fn bits_in_too_little_room() {
		prove_some_bits(9, 16, 8, 9);
	}

	#[test]
	#[should_panic(expected = "rounds of another number")]
	fn bits_into_rounds_of_another_number() {
		prove_some_bits(6, 2, 6, 5);
	}

	/// Proves `a b` and the late product `f g`, joining after `join` rounds,
	/// both ways: kept at its size, and spread over the whole cube with
	/// zeros as [`prove`] has it. They're to send and leave the same.
	fn joined_both_ways(seed: u64, variables: usize, join: usize) {
		let len = 1 << variables;
		let (a, b) = (some_elements(seed, len), some_elements(seed + 1, len));
		let small = 1 << (variables - join);
		let (f, g) = (
			some_elements(seed + 2, small),
			some_elements(seed + 3, small),
		);
		let low = (1 << join) - 1;
		let wide: Vec<F> = (0..len).map(|at| f[at >> join]).collect();
		let only: Vec<F> = (0..len)
			.map(|at| {
				if at & low == 0 {
					g[at >> join]
				} else {
					F::ZERO
				}
			})
			.collect();
		let scale = F(3);
		let mut theirs = Transcript::new(b"sum");
		let (mut ta, mut tb, mut tw, mut to) = (a.clone(), b.clone(), wide, only);
		let mut their_rounds = vec![[F::ZERO; 2]; variables];
		let mut their_point = vec![F::ZERO; variables];
		let mut products = [
			Product {
				scale: F::ONE,
				f: &mut ta,
				g: &mut tb,
			},
			Product {
				scale,
				f: &mut tw,
				g: &mut to,
			},
		];
		prove(
			&mut products,
			&mut [],
			None,
			&mut [],
			&mut theirs,
			&mut their_rounds,
			&mut their_point,
		);
		let mut ours = Transcript::new(b"sum");
		let (mut oa, mut ob, mut of, mut og) = (a, b, f, g);
		let mut rounds = vec![[F::ZERO; 2]; variables];
		let mut point = vec![F::ZERO; variables];
		let mut products = [Product {
			scale: F::ONE,
			f: &mut oa,
			g: &mut ob,
		}];
		let late = Late {
			join,
			product: Product {
				scale,
				f: &mut of,
				g: &mut og,
			},
		};
		prove_joined(&mut products, late, &mut ours, &mut rounds, &mut point);
		assert_eq!(
			rounds, their_rounds,
			"{variables} variables, joining at {join}"
		);
		assert_eq!(point, their_point);
		assert_eq!(ours, theirs);
		assert_eq!((oa[0], ob[0], of[0]), (ta[0], tb[0], tw[0]));
	}

	#[test]
	fn a_late_product_is_proven_as_if_spread_out() {
		for (variables, join) in [(0, 0), (3, 0), (3, 1), (4, 2), (5, 5), (6, 3), (8, 7)] {
			joined_both_ways(200 + variables as u64, variables, join);
		}
	}

	#[test]
	fn on_threads_a_late_product_is_proven() {
		crate::par::tests::started();
		joined_both_ways(300, 16, 1);
	}

	#[test]
	fn joining_allocates_nothing() {
		let (mut a, mut b) = (some_elements(1, 16), some_elements(2, 16));
		let (mut f, mut g) = (some_elements(3, 4), some_elements(4, 4));
		let (mut rounds, mut point) = ([[F::ZERO; 2]; 4], [F::ZERO; 4]);
		let mut transcript = Transcript::new(b"sum");
		let n = allocations_during(|| {
			let mut products = [Product {
				scale: F::ONE,
				f: &mut a,
				g: &mut b,
			}];
			let product = Product {
				scale: F::ONE,
				f: &mut f,
				g: &mut g,
			};
			let late = Late { join: 2, product };
			prove_joined(
				&mut products,
				late,
				&mut transcript,
				&mut rounds,
				&mut point,
			);
		});
		assert_eq!(n, 0);
		assert_ne!(point, [F::ZERO; 4]);
	}

	#[test]
	#[should_panic(expected = "one that joins after the last round")]
	fn a_late_product_after_the_last_round() {
		let (mut a, mut b, mut f, mut g) = ([F::ONE; 4], [F::ONE; 4], [F::ONE], [F::ONE]);
		let mut products = [Product {
			scale: F::ONE,
			f: &mut a,
			g: &mut b,
		}];
		let late = Late {
			join: 3,
			product: Product {
				scale: F::ONE,
				f: &mut f,
				g: &mut g,
			},
		};
		let t = &mut Transcript::new(b"sum");
		prove_joined(
			&mut products,
			late,
			t,
			&mut [[F::ZERO; 2]; 2],
			&mut [F::ZERO; 2],
		);
	}

	#[test]
	#[should_panic(expected = "polynomials of unlike variables")]
	fn a_late_product_of_another_size() {
		let (mut a, mut b, mut f, mut g) = ([F::ONE; 4], [F::ONE; 4], [F::ONE; 2], [F::ONE]);
		let mut products = [Product {
			scale: F::ONE,
			f: &mut a,
			g: &mut b,
		}];
		let late = Late {
			join: 1,
			product: Product {
				scale: F::ONE,
				f: &mut f,
				g: &mut g,
			},
		};
		let t = &mut Transcript::new(b"sum");
		prove_joined(
			&mut products,
			late,
			t,
			&mut [[F::ZERO; 2]; 2],
			&mut [F::ZERO; 2],
		);
	}
}
