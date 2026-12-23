//! Multilinear polynomials over the [field](crate::field): polynomials of
//! several variables in which no variable is squared. They're what a proof
//! commits to and what its sums are over.
//!
//! One of `n` variables is known by its `2^n` values on the cube, the points
//! whose every coordinate is zero or one: any `2^n` values are those of
//! exactly one such polynomial. So a polynomial here is its values, a slice
//! of `2^n` elements. Bit `i` of a value's place in the slice is coordinate
//! `i` of its point: the value at `(1, 0, 1)` is at place `0b101`.
//!
//! Off the cube, the polynomial follows from those values. In one variable
//! it's the line through its two values: at `r`, the value at zero plus `r`
//! times their difference. In several, that's done to one variable at a
//! time, the lowest first ([`fold`]), each leaving a polynomial of one
//! variable fewer in half as many values. When none is left, the one value
//! is the polynomial at the point ([`evaluate`]).
//!
//! # `eq`
//!
//! The same the other way round: the polynomial at a point `z` is the sum
//! of its values on the cube, each times the weight of its corner for `z`.
//! That weight is [`eq`]: at two corners, one if they're the same corner and
//! zero if not, and multilinear in both. Proofs turn claims about a value at
//! a point into sums under these weights ([`eq_table`]).
//!
//! Adding and subtracting are the same in this field, so `1 - r` is `1 + r`,
//! and the difference of two values is their sum.
//!
//! # Memory
//!
//! Nothing here allocates: the caller hands in the memory, which a prover
//! takes once at startup. Long loops are divided among the prover's
//! threads ([`crate::par`]); what they make doesn't go by how.

use crate::field::F;
use crate::par::{self, LEAST};

/// How many variables a polynomial of `len` values has. A length that isn't
/// a power of two is the caller's mistake.
pub fn variables(len: usize) -> usize {
	assert!(len.is_power_of_two(), "values that are not a cube's");
	len.trailing_zeros() as usize
}

/// The weight of point `a` at point `b`, of as many coordinates: the
/// product over the coordinates of what's one where the two are the same
/// bit and zero where they're different bits. Of no coordinates, one.
pub fn eq(a: &[F], b: &[F]) -> F {
	assert!(a.len() == b.len(), "points of unlike lengths");
	// For one coordinate it's `a b + (1 + a)(1 + b)`, in which `a b`
	// appears twice, and so cancels.
	let each = a.iter().zip(b).map(|(&a, &b)| F::ONE + a + b);
	each.fold(F::ONE, |product, one| product * one)
}

/// [`eq`] of `point` at every corner of the cube, laid out as a
/// polynomial's values are, into `table`: `2^n` of them for a point of `n`
/// coordinates. They add up to one. A product each.
pub fn eq_table(point: &[F], table: &mut [F]) {
	assert!(table.len() == 1 << point.len(), "a table of another size");
	table[0] = F::ONE;
	// A coordinate at a time: each weight so far splits in two, for the
	// corner with a zero there and the corner with a one, which share it as
	// the coordinate says.
	for (i, &coordinate) in point.iter().enumerate() {
		let (zeros, ones) = table[..2 << i].split_at_mut(1 << i);
		par::pairs(zeros, ones, LEAST, |_, zeros, ones| {
			for (zero, one) in zeros.iter_mut().zip(ones) {
				*one = *zero * coordinate;
				*zero += *one;
			}
		});
	}
}

/// Halves `values` where they lie, on threads: entry `c` of the half is
/// made from entries `2c` and `2c + 1`. `work` is given where a part of the
/// half begins, the part, and the pairs it's made from, side by side.
///
/// Entry `c` is never past the pair it's made from, but on threads a part
/// may write where another has still to read. So the half is made a run at
/// a time, from the first: the run `[s, 2s)` reads `[2s, 4s)`, which no run
/// before has written, and writes where only the run before has read, which
/// is done. Each run is divided among the threads.
pub fn halve(values: &mut [F], work: impl Fn(usize, &mut [F], &[F]) + Sync) {
	assert!(values.len() >= 2, "nothing to halve");
	let half = values.len() / 2;
	// The first is made where one of its own pair is: from a copy of them.
	let pair = [values[0], values[1]];
	work(0, &mut values[..1], &pair);
	let mut s = 1;
	while s < half {
		let (low, high) = values.split_at_mut(2 * s);
		let (run, pairs) = (&mut low[s..], &high[..2 * s]);
		par::chunks(run, 1, LEAST, |from, part| {
			work(s + from, part, &pairs[2 * from..2 * (from + part.len())]);
		});
		s *= 2;
	}
}

/// Sets the lowest variable of the polynomial `values` to `r`, and returns
/// what's left: a polynomial of the other variables, in the first half of
/// `values`. A product each pair.
pub fn fold(values: &mut [F], r: F) -> &mut [F] {
	assert!(values.len() >= 2, "no variable to set");
	variables(values.len());
	// The two values that differ only in the lowest coordinate are side by
	// side. Pair `i` goes to place `i`, which is never past the pair, so
	// nothing is overwritten before it's read.
	let half = values.len() / 2;
	halve(values, |_, out, pairs| {
		for (to, &[zero, one]) in out.iter_mut().zip(pairs.as_chunks::<2>().0) {
			*to = zero + r * (zero + one);
		}
	});
	&mut values[..half]
}

/// The polynomial `values` at `point`, which has a coordinate for each of
/// its variables. `scratch` holds half as many values (one, for a
/// polynomial of no variables).
pub fn evaluate(values: &[F], point: &[F], scratch: &mut [F]) -> F {
	assert!(
		variables(values.len()) == point.len(),
		"a point of another length"
	);
	let Some((&first, rest)) = point.split_first() else {
		return values[0];
	};
	// The first fold goes straight into the scratch, then the rest in it.
	let half = values.len() / 2;
	assert!(scratch.len() >= half, "too little scratch");
	let mut left = &mut scratch[..half];
	par::chunks(left, 1, LEAST, |from, part| {
		let pairs = values[2 * from..].as_chunks::<2>().0;
		for (to, &[zero, one]) in part.iter_mut().zip(pairs) {
			*to = zero + first * (zero + one);
		}
	});
	for &coordinate in rest {
		left = fold(left, coordinate);
	}
	left[0]
}

/// Into `tables`, for each byte of some bits under `weights`, a weight to
/// a bit: what each value of the byte comes to, the weights of its set bits
/// added. A table for each eight weights, the last perhaps of fewer.
pub fn by_bytes(weights: &[F], tables: &mut [[F; 256]]) {
	assert!(
		tables.len() == weights.len().div_ceil(8),
		"tables of another number"
	);
	for (eight, table) in weights.chunks(8).zip(tables) {
		table[0] = F::ZERO;
		for value in 1..256usize {
			// A value is its lowest set bit, and the rest: a lesser value.
			let lowest = eight.get(value.trailing_zeros() as usize);
			table[value] = table[value & (value - 1)] + lowest.copied().unwrap_or(F::ZERO);
		}
	}
}

/// The weights of the set bits of `bits`, added: by the tables of
/// [`by_bytes`].
pub fn under_bits(tables: &[[F; 256]], bits: u128) -> F {
	let bytes = tables.iter().enumerate();
	bytes.fold(F::ZERO, |sum, (at, table)| {
		sum + table[(bits >> (8 * at)) as usize & 0xff]
	})
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::field::some_elements;
	use crate::test_support::allocations_during;

	/// The corner of the cube of `n` coordinates at place `place`.
	fn corner(place: usize, n: usize) -> Vec<F> {
		(0..n).map(|i| F((place >> i & 1) as u128)).collect()
	}

	fn table(point: &[F]) -> Vec<F> {
		let mut table = vec![F::ZERO; 1 << point.len()];
		eq_table(point, &mut table);
		table
	}

	fn at(values: &[F], point: &[F]) -> F {
		evaluate(values, point, &mut vec![F::ZERO; values.len() / 2])
	}

	#[test]
	fn variables_of_a_cube() {
		assert_eq!(variables(1), 0);
		assert_eq!(variables(2), 1);
		assert_eq!(variables(1 << 20), 20);
	}

	#[test]
	#[should_panic(expected = "values that are not a cube's")]
	fn six_values_are_not_a_cube() {
		variables(6);
	}

	#[test]
	#[should_panic(expected = "values that are not a cube's")]
	fn no_values_are_not_a_cube() {
		variables(0);
	}

	#[test]
	fn eq_at_corners_and_off_them() {
		// At two corners: one for the same corner, zero for another.
		for a in 0..8 {
			for b in 0..8 {
				let same = F(u128::from(a == b));
				assert_eq!(eq(&corner(a, 3), &corner(b, 3)), same);
			}
		}
		// The same either way round, and one of no coordinates.
		let points = some_elements(1, 8);
		assert_eq!(
			eq(&points[..4], &points[4..]),
			eq(&points[4..], &points[..4])
		);
		assert_eq!(eq(&[], &[]), F::ONE);
		// In one coordinate, it's the line through its two values.
		let (a, b) = (points[0], points[1]);
		assert_eq!(eq(&[a], &[b]), a * b + (F::ONE + a) * (F::ONE + b));
	}

	#[test]
	#[should_panic(expected = "points of unlike lengths")]
	fn eq_of_unlike_points() {
		eq(&[F::ONE], &[]);
	}

	#[test]
	fn eq_table_has_each_corners_weight() {
		assert_eq!(table(&[]), [F::ONE]);
		for n in 1..6 {
			let point = some_elements(n as u64, n);
			let table = table(&point);
			// Each is its corner's weight, and they add up to one.
			for (place, &weight) in table.iter().enumerate() {
				assert_eq!(weight, eq(&point, &corner(place, n)), "{place} of {n}");
			}
			let sum = table.iter().fold(F::ZERO, |sum, &weight| sum + weight);
			assert_eq!(sum, F::ONE);
		}
		// Of a corner: one at that corner and zero elsewhere.
		let table = table(&corner(5, 3));
		let ones: Vec<usize> = (0..8).filter(|&place| table[place] == F::ONE).collect();
		assert_eq!(ones, [5]);
		assert_eq!(table.iter().filter(|&&weight| weight == F::ZERO).count(), 7);
	}

	#[test]
	#[should_panic(expected = "a table of another size")]
	fn eq_table_of_another_size() {
		eq_table(&[F::ONE], &mut [F::ZERO; 4]);
	}

	#[test]
	fn evaluating() {
		// Of no variables, the polynomial is its one value.
		assert_eq!(evaluate(&[F(9)], &[], &mut []), F(9));
		for n in 1..6 {
			let values = some_elements(10 + n as u64, 1 << n);
			// On the cube, it's its values.
			for (place, &value) in values.iter().enumerate() {
				assert_eq!(at(&values, &corner(place, n)), value);
			}
			// Off it, the sum of them under the point's weights.
			let point = some_elements(20 + n as u64, n);
			let weighed = values.iter().zip(table(&point));
			let sum = weighed.fold(F::ZERO, |sum, (&value, weight)| sum + value * weight);
			assert_eq!(at(&values, &point), sum);
			// Along any one variable it's a line: at the point, between
			// what it is with a zero there and with a one, as far along as
			// the coordinate says.
			for i in 0..n {
				let (mut zero, mut one) = (point.clone(), point.clone());
				(zero[i], one[i]) = (F::ZERO, F::ONE);
				let (at_zero, at_one) = (at(&values, &zero), at(&values, &one));
				assert_eq!(at(&values, &point), at_zero + point[i] * (at_zero + at_one));
			}
		}
	}

	#[test]
	#[should_panic(expected = "a point of another length")]
	fn evaluating_at_a_point_of_another_length() {
		evaluate(&[F::ONE, F::ZERO], &[], &mut [F::ZERO]);
	}

	#[test]
	#[should_panic(expected = "too little scratch")]
	fn evaluating_with_too_little_scratch() {
		evaluate(&[F::ONE; 4], &[F::ONE; 2], &mut [F::ZERO]);
	}

	#[test]
	fn folding() {
		// A line, at a point along it.
		let mut line = [F(4), F(6)];
		assert_eq!(fold(&mut line, F(3)), [F(4) + F(3) * (F(4) + F(6))]);
		// At zero and at one, the lowest variable is set to a bit: what's
		// left is the values at the places with that bit.
		let values = some_elements(30, 16);
		for bit in 0..2 {
			let mut left = values.clone();
			let kept: Vec<F> = (0..8).map(|place| values[2 * place + bit]).collect();
			assert_eq!(fold(&mut left, F(bit as u128)), kept);
		}
		// What's left, at a point, is the whole at that point with the
		// coordinate before it.
		let point = some_elements(31, 4);
		let mut left = values.clone();
		let left = fold(&mut left, point[0]);
		assert_eq!(left.len(), 8);
		assert_eq!(at(left, &point[1..]), at(&values, &point));
	}

	#[test]
	#[should_panic(expected = "no variable to set")]
	fn folding_no_variable() {
		fold(&mut [F::ONE], F::ONE);
	}

	#[test]
	#[should_panic(expected = "values that are not a cube's")]
	fn folding_what_is_not_a_cube() {
		fold(&mut [F::ONE; 6], F::ONE);
	}

	#[test]
	fn on_threads_it_is_the_same() {
		// Long enough to be divided among the threads, and held to plain
		// loops.
		crate::par::tests::started();
		// A run of the half is divided once it's longer than twice `LEAST`.
		let n = 16;
		let values = some_elements(70, 1 << n);
		let point = some_elements(71, n);
		let r = point[0];
		let plain: Vec<F> = values.chunks(2).map(|p| p[0] + r * (p[0] + p[1])).collect();
		let mut folded = values.clone();
		assert_eq!(fold(&mut folded, r), &plain[..]);
		// Each entry of the half from its own pair, whatever the runs.
		let mut places: Vec<F> = (0..1u128 << n).map(F).collect();
		halve(&mut places, |from, out, pairs| {
			for (at, (to, pair)) in out.iter_mut().zip(pairs.chunks(2)).enumerate() {
				assert_eq!(
					(pair[0].0, pair[1].0),
					(2 * (from + at) as u128, 2 * (from + at) as u128 + 1)
				);
				*to = pair[0];
			}
		});
		assert!(
			places[..1 << (n - 1)]
				.iter()
				.enumerate()
				.all(|(at, x)| x.0 == 2 * at as u128)
		);
		let mut table = vec![F::ZERO; 1 << n];
		eq_table(&point, &mut table);
		for corner in [0, 1, 777, (1 << n) - 1] {
			let bits: Vec<F> = (0..n).map(|i| F((corner >> i & 1) as u128)).collect();
			assert_eq!(table[corner], eq(&point, &bits), "corner {corner}");
		}
		let mut scratch = vec![F::ZERO; 1 << (n - 1)];
		let mut each = values.clone();
		let mut left = &mut each[..];
		for &coordinate in &point {
			let len = left.len() / 2;
			for i in 0..len {
				left[i] = left[2 * i] + coordinate * (left[2 * i] + left[2 * i + 1]);
			}
			left = &mut left[..len];
		}
		assert_eq!(evaluate(&values, &point, &mut scratch), left[0]);
	}

	#[test]
	fn weights_of_bits_by_bytes() {
		// Each value of each byte is its bits' weights, added: and a number's
		// bits are its bytes'.
		for len in [1, 8, 13, 128] {
			let weights = some_elements(80 + len as u64, len);
			let mut tables = vec![[F::ONE; 256]; len.div_ceil(8)];
			by_bytes(&weights, &mut tables);
			for bits in [
				0u128,
				1,
				0xff,
				0x8000_0001,
				u128::MAX,
				0x1234_5678_9abc_def0,
			] {
				let direct = (0..len)
					.filter(|&b| bits >> b & 1 == 1)
					.fold(F::ZERO, |s, b| s + weights[b]);
				assert_eq!(under_bits(&tables, bits), direct, "{len} weights, {bits:x}");
			}
		}
	}

	#[test]
	#[should_panic(expected = "tables of another number")]
	fn by_bytes_into_too_few_tables() {
		by_bytes(&[F::ONE; 9], &mut [[F::ZERO; 256]; 1]);
	}

	#[test]
	#[should_panic(expected = "nothing to halve")]
	fn halving_one() {
		halve(&mut [F::ONE], |_, _, _| {});
	}

	#[test]
	fn nothing_allocates() {
		let values = some_elements(40, 1 << 10);
		let point = some_elements(41, 10);
		let (mut weights, mut scratch, mut copy) = (
			vec![F::ZERO; 1 << 10],
			vec![F::ZERO; 1 << 9],
			values.clone(),
		);
		let n = allocations_during(|| {
			eq_table(&point, &mut weights);
			evaluate(&values, &point, &mut scratch);
			fold(&mut copy, point[0]);
			eq(&point, &point);
		});
		assert_eq!(n, 0);
	}
}
