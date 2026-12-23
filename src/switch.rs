//! Ring switching: what turns a claim about the bits of a committed
//! polynomial into a claim about its elements, which is what a commitment
//! can be opened for (after Diamond and Posen, in a form whose every step
//! is a sum, a product or a square of elements).
//!
//! # What's switched
//!
//! An element `f_p` of the committed polynomial holds 128 bits, bit `b` at
//! `x^b`: write `W[p, b]` for it. A proof comes to a claim about the bits,
//! as a polynomial of their own: its value `V` at a point, which is the
//! bits each under the weight of the point at its corner. The weight of bit
//! `b` of element `p` is a product, `y_p e_b`: `e_b` for the seven
//! coordinates that say which bit, and `y_p` for the rest, which say which
//! element. So
//!
//! ```text
//! V = the sum over p and b of y_p e_b W[p, b]
//! ```
//!
//! # How
//!
//! The prover sends 128 elements, `s_b`, said to be the sum over `p` of
//! `y_p W[p, b]` ([`sums`]). The verifier checks that the sum over `b` of
//! `e_b s_b` is `V`, draws a challenge `omega`, and is left with a claim
//! about the elements themselves:
//!
//! ```text
//! the sum over p of phi(y_p) f_p  =  the sum over b of x^b phi(s_b)
//!
//! phi(y) = the sum over t < 128 of omega^t y^(2^t)
//! ```
//!
//! - **True sums pass.** Squaring is adding, in this field: the square of a
//!   sum is the sum of the squares. So `phi` of a sum is the sum of `phi`,
//!   and since a bit is zero or one, `phi(s_b)` is the sum of `phi(y_p)`
//!   over the elements with bit `b`. Under `x^b`, over all the bits, each
//!   element's bits make the element.
//! - **False sums don't.** If the sums are off by `d_b`, not all zero, the
//!   two sides differ by a polynomial in `omega` of degree 127 at most,
//!   whose coefficient of `omega^t` is the sum over `b` of
//!   `x^b d_b^(2^t)`. Were all 128 of those zero, then, taking roots, the
//!   sum over `b` of `(x^b)^(2^j) d_b` would be zero for every `j`: and the
//!   matrix of those powers has an inverse, the `x^b` being independent
//!   over the two-element field (it's Moore's matrix). So the polynomial
//!   isn't nothing, and `omega` is one of its 127 roots at most.
//!
//! # The weights left
//!
//! `phi(y_p)` is a weight whoever checks can work out at a point, as an
//! opening needs ([`weight_at`]): `y_p` is `eq` of a point at corner `p`,
//! and since a corner is bits, that raised to `2^t` is `eq` of the point
//! with each coordinate raised to it. So the weights are 128 `eq`s, under
//! the powers of `omega`.
//!
//! # Several polynomials
//!
//! The sums of several are added, each under a challenge of its own drawn
//! after all the sums are sent, and the map is applied once to what they
//! come to. Each challenge then goes inside the map with its polynomial's
//! weights: `phi(scale y_p)`. Sums false for any one of them leave what's
//! added false, but for one chance among all the elements.
//!
//! # Memory
//!
//! Nothing here allocates: what's made goes into the caller's memory or
//! onto the stack. The prover's loops are divided among its threads
//! ([`crate::par`]).

use crate::alg::{self, Alg, Field};
use crate::field::F;
use crate::multilinear::{by_bytes, under_bits};
use crate::par;

/// How many bits an element holds.
pub const BITS: usize = 128;
/// The same, as a power of two: how many coordinates say which bit.
pub const LOG_BITS: usize = 7;

/// The most coordinates a point of the elements has, for [`weight_at`].
pub const MOST_VARIABLES: usize = 64;

/// The first 128 powers of `omega`, from one.
fn powers<A: Alg>(alg: &mut A, omega: &A::V) -> [A::V; BITS] {
	let one = alg.one();
	let mut powers: [A::V; BITS] = std::array::from_fn(|_| one.clone());
	for at in 1..BITS {
		powers[at] = alg.mul(&powers[at - 1], omega);
	}
	powers
}

/// `phi(y)`, when `powers` are the powers of the challenge.
fn phi_by<A: Alg>(alg: &mut A, powers: &[A::V], y: &A::V) -> A::V {
	let (mut value, mut squared) = (alg.zero(), y.clone());
	for (at, power) in powers.iter().enumerate() {
		value = alg.add_mul(&value, power, &squared);
		if at + 1 < BITS {
			squared = alg.square(&squared);
		}
	}
	value
}

/// `phi(y)`, with `omega` for the challenge: by what it is.
pub fn phi(omega: F, y: F) -> F {
	let alg = &mut Field;
	let powers = powers(alg, &omega);
	phi_by(alg, &powers, &y)
}

/// The 128 sums of a part of the work, on threads.
struct Sums([F; BITS]);

impl Default for Sums {
	fn default() -> Self {
		Self([F::ZERO; BITS])
	}
}

/// The sums the prover sends: for each bit `b`, the weights `y` of the
/// elements of `packed` that have the bit, added.
pub fn sums(packed: &[F], y: &[F]) -> [F; BITS] {
	let parts = par::ranges(packed.len().min(y.len()), 1 << 12, |part| {
		// An element's weight is wanted at each of its set bits. It's first
		// put with all that have the same byte in the same place: sixteen
		// sums an element, where its bits are some sixty.
		let mut held = [[F::ZERO; 256]; BITS / 8];
		for at in part {
			for (byte, held) in held.iter_mut().enumerate() {
				held[(packed[at].0 >> (8 * byte)) as usize & 0xff] += y[at];
			}
		}
		// And then what each value of a byte holds is each of its set bits'.
		let mut sums = Sums::default();
		for (byte, held) in held.iter().enumerate() {
			for (value, sum) in held.iter().enumerate() {
				let mut left = value;
				while left != 0 {
					sums.0[8 * byte + left.trailing_zeros() as usize] += *sum;
					left &= left - 1;
				}
			}
		}
		sums
	});
	let mut sums = [F::ZERO; BITS];
	for part in parts.as_slice() {
		for (sum, more) in sums.iter_mut().zip(&part.0) {
			*sum += *more;
		}
	}
	sums
}

/// What the claim about the elements is to come to: the sum over `b` of
/// `x^b phi(sums[b])`. Written over any arithmetic.
///
/// It isn't worked out as it's written, which would be the map applied 128
/// times. A power `2^t` of a sum is the sum of the powers: so the part of it
/// all with `omega^t` is one sum of the 128 `sums`, each multiplied by an
/// element known beforehand, and that sum raised to `2^t`. And those 128
/// parts are added, each under its power of `omega`, by squaring and adding
/// one at a time from the last: with `omega` itself raised to the powers
/// that undo the squarings that come after.
pub fn claim<A: Alg>(alg: &mut A, omega: &A::V, sums: &[A::V]) -> A::V {
	assert!(sums.len() == BITS, "sums of another number");
	// Part `t` wants `x^b` raised to `2^(128 - t)`, the element that raised
	// to `2^t` is `x^b` again, and `omega` likewise: from the last part,
	// each is the one before squared once more, and the first part's is
	// `x^b` and `omega` as they are.
	let first: [F; BITS] = std::array::from_fn(|bit| F(1 << bit));
	let mut by = first;
	let mut rooted = omega.clone();
	let mut claim = alg.zero();
	for t in (0..BITS).rev() {
		let (by, rooted) = match t {
			0 => (&first, omega),
			_ => {
				by.iter_mut().for_each(|e| *e = e.square());
				rooted = alg.square(&rooted);
				(&by, &rooted)
			}
		};
		let mut part = alg.zero();
		for (sum, by) in sums.iter().zip(by) {
			let by = alg.constant(*by);
			part = alg.add_mul(&part, &by, sum);
		}
		// What's had so far is squared, and comes under `omega` once more:
		// as it will be when it's been squared `t` times.
		let squared = alg.square(&claim);
		claim = alg.add_mul(&part, rooted, &squared);
	}
	claim
}

/// Into `out`, the weights the elements are left under: for each `y`,
/// `phi(scale y)`.
pub fn weights(omega: F, scale: F, y: &[F], out: &mut [F]) {
	assert!(out.len() == y.len(), "weights of another number");
	out.copy_from_slice(y);
	weigh(omega, scale, out);
}

/// [`weights`], where `y` lies: each becomes `phi(scale y)`.
pub fn weigh(omega: F, scale: F, y: &mut [F]) {
	// `phi` of a sum is the sum of `phi`: so it's known everywhere by what
	// it is on `scale x^b`, of which an element is a sum.
	let images: [F; BITS] = std::array::from_fn(|bit| phi(omega, scale * F(1 << bit)));
	let mut tables = [[F::ZERO; 256]; BITS / 8];
	by_bytes(&images, &mut tables);
	par::chunks(y, 1, 1 << 12, |_, part| {
		for y in part {
			*y = under_bits(&tables, y.0);
		}
	});
}

/// Those weights, as a polynomial of the corners, at the point `r`: when
/// each `y` is `eq` of the point `z` at its corner. Written over any
/// arithmetic.
pub fn weight_at<A: Alg>(alg: &mut A, omega: &A::V, scale: &A::V, z: &[A::V], r: &[A::V]) -> A::V {
	assert!(
		z.len() <= MOST_VARIABLES,
		"a point of more coordinates than there's room for"
	);
	let powers = powers(alg, omega);
	let nothing = alg.zero();
	let mut raised: [A::V; MOST_VARIABLES] =
		std::array::from_fn(|at| z.get(at).cloned().unwrap_or_else(|| nothing.clone()));
	let raised = &mut raised[..z.len()];
	let (mut value, mut scale) = (nothing.clone(), scale.clone());
	for (at, power) in powers.iter().enumerate() {
		let here = alg::eq(alg, raised, r);
		let scaled = alg.mul(&scale, &here);
		value = alg.add_mul(&value, power, &scaled);
		if at + 1 < BITS {
			scale = alg.square(&scale);
			for coordinate in raised.iter_mut() {
				*coordinate = alg.square(coordinate);
			}
		}
	}
	value
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::field::some_elements;
	use crate::multilinear::{self, eq_table};
	use crate::test_support::allocations_during;

	fn table(point: &[F]) -> Vec<F> {
		let mut table = vec![F::ZERO; 1 << point.len()];
		eq_table(point, &mut table);
		table
	}

	fn evaluate(values: &[F], point: &[F]) -> F {
		multilinear::evaluate(values, point, &mut vec![F::ZERO; values.len() / 2 + 1])
	}

	fn weights_of(omega: F, scale: F, y: &[F]) -> Vec<F> {
		let mut out = vec![F::ZERO; y.len()];
		weights(omega, scale, y, &mut out);
		out
	}

	/// The elements of `packed`, each under its weight, added.
	fn under(packed: &[F], weights: &[F]) -> F {
		let terms = packed.iter().zip(weights).map(|(f, g)| *f * *g);
		terms.fold(F::ZERO, |sum, term| sum + term)
	}

	#[test]
	fn the_map() {
		assert_eq!(1 << LOG_BITS, BITS);
		let omega = F(0x1357_9bdf);
		// It's the powers `2^t` of its argument, under the powers of the
		// challenge.
		let y = F(0xabc_def0_1234);
		let mut direct = F::ZERO;
		let (mut power, mut squared) = (F::ONE, y);
		for _ in 0..128 {
			direct += power * squared;
			power *= omega;
			squared = squared * squared;
		}
		assert_eq!(phi(omega, y), direct);
		// Of a sum it's the sum, and of nothing, nothing: but it isn't the
		// same when its argument is multiplied through.
		let (a, b) = (F(77), F(0x9999_0000_1111_2222));
		assert_eq!(phi(omega, a + b), phi(omega, a) + phi(omega, b));
		assert_eq!(phi(omega, F::ZERO), F::ZERO);
		assert_ne!(phi(omega, a * b), a * phi(omega, b));
		// With a challenge of nothing it's its argument.
		assert_eq!(phi(F::ZERO, y), y);
	}

	#[test]
	fn the_claim() {
		// The claim, as it's worked out, is what it's written as: the map of
		// each sum, under the power of `x` of its bit.
		for seed in 0..3 {
			let sent = some_elements(30 + seed, 128);
			let omega = some_elements(40 + seed, 1)[0];
			let terms = sent
				.iter()
				.enumerate()
				.map(|(bit, sum)| F(1 << bit) * phi(omega, *sum));
			let direct = terms.fold(F::ZERO, |sum, term| sum + term);
			assert_eq!(claim(&mut Field, &omega, &sent), direct);
		}
		assert_eq!(claim(&mut Field, &F(5), &[F::ZERO; 128]), F::ZERO);
	}

	#[test]
	#[should_panic(expected = "sums of another number")]
	fn a_claim_of_127_sums() {
		claim(&mut Field, &F(5), &[F::ONE; 127]);
	}

	#[test]
	fn true_sums_hold() {
		// With the true sums the two sides are the same: for one polynomial,
		// with any scale.
		let packed = some_elements(1, 32);
		let z = some_elements(2, 5);
		let y = table(&z);
		let sent = sums(&packed, &y);
		for (omega, scale) in [(F(3), F::ONE), (F(0xdead_beef_0bad_cafe), F(0x1111_2222))] {
			let scaled: Vec<F> = sent.iter().map(|sum| scale * *sum).collect();
			let g = weights_of(omega, scale, &y);
			assert_eq!(under(&packed, &g), claim(&mut Field, &omega, &scaled));
		}
		// And what the sums are of is the bits: under the weights of the
		// bits, they come to the bits' polynomial at the point.
		let low = some_elements(3, 7);
		let e = table(&low);
		let value = under(&sent, &e);
		let bits: Vec<F> = packed
			.iter()
			.flat_map(|f| (0..128).map(|bit| F(f.0 >> bit & 1)))
			.collect();
		let point: Vec<F> = low.iter().chain(&z).copied().collect();
		assert_eq!(value, evaluate(&bits, &point));
	}

	#[test]
	fn two_polynomials() {
		// Two of unlike lengths, their sums added under a challenge and the
		// map applied once.
		let (first, second) = (some_elements(4, 16), some_elements(5, 4));
		let (y, y2) = (table(&some_elements(6, 4)), table(&some_elements(7, 2)));
		let (omega, theta) = (F(0x0123_4567_89ab_cdef), F(0xfeed_f00d));
		let (s, s2) = (sums(&first, &y), sums(&second, &y2));
		let added: Vec<F> = s.iter().zip(&s2).map(|(a, b)| *a + theta * *b).collect();
		let left = under(&first, &weights_of(omega, F::ONE, &y))
			+ under(&second, &weights_of(omega, theta, &y2));
		assert_eq!(left, claim(&mut Field, &omega, &added));
	}

	#[test]
	fn false_sums_are_found_out() {
		// Sums off in any one place.
		let packed = some_elements(8, 8);
		let y = table(&some_elements(9, 3));
		let omega = F(0x5555_aaaa_3333_cccc);
		let sent = sums(&packed, &y);
		let left = under(&packed, &weights_of(omega, F::ONE, &y));
		assert_eq!(left, claim(&mut Field, &omega, &sent));
		for bit in [0, 1, 63, 64, 127] {
			let mut altered = sent;
			altered[bit] += F::ONE;
			assert_ne!(left, claim(&mut Field, &omega, &altered), "bit {bit}");
		}
		// Even off so that the bits' own check would pass: two sums off by
		// the same, under weights that are the same.
		let mut altered = sent;
		altered[3] += F(9);
		altered[4] += F(9);
		assert_ne!(left, claim(&mut Field, &omega, &altered));
	}

	#[test]
	fn weights_at_a_point() {
		// The weights are a polynomial of the corners, and at a point it's
		// what's worked out from the point alone.
		for variables in 0..5 {
			let z = some_elements(10 + variables as u64, variables);
			let r = some_elements(20 + variables as u64, variables);
			for (omega, scale) in [(F(2), F::ONE), (F(0x1f2e_3d4c_5b6a), F(0x99))] {
				let g = weights_of(omega, scale, &table(&z));
				assert_eq!(
					weight_at(&mut Field, &omega, &scale, &z, &r),
					evaluate(&g, &r)
				);
			}
		}
	}

	#[test]
	fn on_threads_it_is_the_same() {
		// Enough elements to be divided among the threads: each sum and
		// weight held to one made element by element.
		crate::par::tests::started();
		let n = 14;
		let packed = some_elements(60, 1 << n);
		let y = table(&some_elements(61, n));
		let sent = sums(&packed, &y);
		for bit in [0, 5, 64, 127] {
			let direct = packed.iter().zip(&y).filter(|(f, _)| f.0 >> bit & 1 == 1);
			assert_eq!(
				sent[bit],
				direct.fold(F::ZERO, |s, (_, w)| s + *w),
				"bit {bit}"
			);
		}
		let (omega, scale) = (F(0x4242_0001), F(17));
		let g = weights_of(omega, scale, &y);
		for at in [0, 1, 4097, (1 << n) - 1] {
			assert_eq!(g[at], phi(omega, scale * y[at]), "place {at}");
		}
	}

	#[test]
	#[should_panic(expected = "weights of another number")]
	fn weights_into_another_number() {
		weights(F(2), F::ONE, &[F::ONE; 4], &mut [F::ZERO; 3]);
	}

	#[test]
	#[should_panic(expected = "a point of more coordinates than there's room for")]
	fn weights_at_too_long_a_point() {
		let z = [F::ONE; MOST_VARIABLES + 1];
		weight_at(&mut Field, &F(2), &F::ONE, &z, &z);
	}

	#[test]
	fn nothing_allocates() {
		let packed = some_elements(70, 64);
		let y = table(&some_elements(71, 6));
		let mut out = vec![F::ZERO; 64];
		let (z, r) = (some_elements(72, 6), some_elements(73, 6));
		let mut made = F::ZERO;
		let n = allocations_during(|| {
			let sent = sums(&packed, &y);
			made += claim(&mut Field, &F(9), &sent);
			weights(F(9), F::ONE, &y, &mut out);
			made += weight_at(&mut Field, &F(9), &F::ONE, &z, &r);
		});
		assert_eq!(n, 0);
		assert_ne!(made, F::ZERO);
	}
}
