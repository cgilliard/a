//! Grand products: the proof that all the elements of a table, multiplied
//! together, come to what's claimed, with nothing committed to but the
//! table (Goldwasser, Kalai and Rothblum's protocol on a tree of products,
//! as Thaler gives it).
//!
//! It's what a proof's bus is checked by: everything sent on it, multiplied
//! together, must be everything received.
//!
//! # The tree
//!
//! The table is the leaves of a tree, `2^d` of them. A node is the product
//! of two in the level below: in a level of `2m`, the node at place `j` is
//! the product of those at `j` and `j + m`. So each level is half as long
//! as the one below, and at the top is one element, the product of them
//! all, which the prover names.
//!
//! (The reference prototype pairs `2j` with `2j + 1`. Pairing across the
//! halves instead leaves the two polynomials a level is made of lying
//! whole, each half of it, so the sumcheck folds them where they are, with
//! no copy.)
//!
//! # A level
//!
//! Each level is a multilinear polynomial by its values, and the highest
//! variable of the level below says which half a value is in. A claim that
//! the level `V` is `v` at a point `z` is a claim about the level below,
//! `V'`:
//!
//! ```text
//! the sum over x of eq(z, x) V'(x, 0) V'(x, 1) = v
//! ```
//!
//! since at each corner `x` the product is `V` there, and `V` at `z` is its
//! corners under the weights of `z`. A sumcheck ([`crate::sumcheck`])
//! brings that to a point `r`. The prover sends `V'(r, 0)` and `V'(r, 1)`;
//! their product must be the claim the sumcheck left. Then a challenge `t`
//! picks a point on the line between the two: the claim is now of `V'` at
//! `(r, t)`, one level down, and of one value where it was of two.
//!
//! At the top the point has no coordinates, and the claim is the product
//! the prover named. At the bottom it's a claim about the table itself at a
//! point, which the caller checks.
//!
//! # Several tables
//!
//! Tables of one length are proven together, for little more than one. At
//! each level a challenge for each table after the first combines their
//! claims into one, so there's one sumcheck a level; and all share the
//! points, so what's left at the bottom is each table at the same point.
//! How many tables is fixed when compiled (`N`), so nothing here allocates.
//!
//! # How it can go wrong
//!
//! A prover whose product is false must, at some level, get through: by a
//! challenge of a sumcheck round (two chances in `2^128`), by those that
//! combine the claims (one), or by the point on the line (one). There are
//! `d (d - 1) / 2` rounds for `2^d` leaves.

use crate::alg::{Alg, Field, Script};
use crate::field::F;
use crate::multilinear::variables;
use crate::par::{self, LEAST};
use crate::sumcheck::{self, Product, Round};
use crate::transcript::Transcript;

/// How many sumcheck rounds a proof for tables of `2^depth` elements has:
/// one for each variable of each level above the leaves.
pub const fn rounds(depth: usize) -> usize {
	depth * depth.saturating_sub(1) / 2
}

/// Where level `level` (from 1) starts in the room above a table of `len`.
fn offset(len: usize, level: usize) -> usize {
	len - (len >> (level - 1))
}

/// Proves what each of `tables`, all of one length `2^depth`, comes to with
/// its elements multiplied together, and returns those products.
///
/// The tables are folded where they lie, and spent. `above` has room for
/// the levels over them, one fewer than a table's elements for each table;
/// `weights` for a quarter of a table. Writes the rounds of every level,
/// from the top ([`rounds`] of them), into `rounds`; the two ends of each
/// level for each table into `ends`, one for each level; and into `point`
/// the point the proof leaves a claim at for each table, of `depth`
/// coordinates. The verifier is left to find each table there.
#[allow(clippy::too_many_arguments)]
pub fn prove<const N: usize>(
	mut tables: [&mut [F]; N],
	above: &mut [F],
	weights: &mut [F],
	transcript: &mut Transcript,
	rounds: &mut [Round],
	ends: &mut [[[F; 2]; N]],
	point: &mut [F],
) -> [F; N] {
	assert!(N > 0, "no table to multiply");
	let len = tables[0].len();
	let depth = variables(len);
	assert!(
		tables.iter().all(|table| table.len() == len),
		"tables of unlike lengths"
	);
	assert!(above.len() == N * (len - 1), "room of another size above");
	assert!(
		rounds.len() == self::rounds(depth) && ends.len() == depth && point.len() == depth,
		"a proof of another shape"
	);
	// Each tree, from the leaves up to the product.
	let mut rest = above;
	let mut uppers: [&mut [F]; N] = std::array::from_fn(|_| {
		let (upper, more) = std::mem::take(&mut rest).split_at_mut(len - 1);
		rest = more;
		upper
	});
	for (table, upper) in tables.iter().zip(uppers.iter_mut()) {
		let mut under: &[F] = table;
		let mut rest = &mut upper[..];
		while under.len() > 1 {
			let half = under.len() / 2;
			let (level, more) = rest.split_at_mut(half);
			par::fill(level, LEAST, |at| under[at] * under[at + half]);
			(under, rest) = (level, more);
		}
	}
	let products: [F; N] = std::array::from_fn(|i| match depth {
		0 => tables[i][0],
		_ => uppers[i][len - 2],
	});
	transcript.absorb_elements(&products);
	let mut done = 0;
	for under in (0..depth).rev() {
		let k = depth - under - 1;
		let level_len = len >> under;
		let half = level_len / 2;
		// What each table's claim is multiplied by to combine them: one for
		// the first, a challenge for each other.
		let scales: [F; N] = std::array::from_fn(|i| {
			if i == 0 {
				F::ONE
			} else {
				transcript.challenge()
			}
		});
		// The level below, of each tree, as the two polynomials a node is
		// the product of: its halves.
		let (mut ts, mut us) = (tables.iter_mut(), uppers.iter_mut());
		let mut products: [Product; N] = std::array::from_fn(|i| {
			let (table, upper) = (ts.next().expect("N"), us.next().expect("N"));
			let level: &mut [F] = match under {
				0 => table,
				_ => &mut upper[offset(len, under)..][..level_len],
			};
			let (f, g) = level.split_at_mut(half);
			Product {
				scale: scales[i],
				f,
				g,
			}
		});
		// The point the sumcheck is under is read before any challenge is
		// written over it, so it's kept aside.
		let mut z = [F::ZERO; usize::BITS as usize];
		z[..k].copy_from_slice(&point[..k]);
		let rounds = &mut rounds[done..done + k];
		sumcheck::prove(
			&mut products,
			&mut [],
			Some(&z[..k]),
			weights,
			transcript,
			rounds,
			&mut point[..k],
		);
		let level = &mut ends[depth - 1 - under];
		for (end, Product { f, g, .. }) in level.iter_mut().zip(&products) {
			*end = [f[0], g[0]];
		}
		transcript.absorb_elements(level.as_flattened());
		point[k] = transcript.challenge();
		done += k;
	}
	products
}

/// Checks a proof of the products of `N` tables of `2^depth` elements: the
/// products the prover named, its rounds, and its ends. Returns each
/// table's product and, for each, what it must be at `point` for the
/// products to be true: which the caller checks, and until it has, nothing
/// is shown. `point` is written with the point, of `depth` coordinates;
/// `scratch` has room for as many values. `None` if the proof isn't one.
///
/// Written over any arithmetic and its transcript ([`crate::alg`]):
/// [`verify`] is this over the field's.
#[allow(clippy::type_complexity, clippy::too_many_arguments)]
pub fn check<A: Alg, S: Script<A>, const N: usize>(
	alg: &mut A,
	script: &mut S,
	depth: usize,
	products: &[F; N],
	rounds: &[Round],
	ends: &[[[F; 2]; N]],
	point: &mut [A::V],
	scratch: &mut [A::V],
) -> Option<([A::V; N], [A::V; N])> {
	assert!(N > 0, "no table to multiply");
	assert!(
		point.len() == depth && scratch.len() >= depth,
		"a point of another length"
	);
	if rounds.len() != self::rounds(depth) || ends.len() != depth {
		return None;
	}
	let products = script.absorb_elements(alg, products);
	let mut claims = products.clone();
	let mut done = 0;
	for (k, level) in ends.iter().enumerate() {
		let scales: [A::V; N] = std::array::from_fn(|i| {
			if i == 0 {
				alg.one()
			} else {
				script.challenge(alg)
			}
		});
		let mut claim = alg.zero();
		for (scale, value) in scales.iter().zip(&claims) {
			claim = alg.add_mul(&claim, scale, value);
		}
		let r = &mut scratch[..k];
		let left = sumcheck::check(
			alg,
			script,
			Some(&point[..k]),
			claim,
			&rounds[done..done + k],
			r,
		)?;
		done += k;
		// What the sumcheck leaves is the products of the two values sent,
		// combined as the claims were.
		let mut sent: [[A::V; 2]; N] = std::array::from_fn(|_| [alg.zero(), alg.zero()]);
		script.absorb_into(alg, level.as_flattened(), sent.as_flattened_mut());
		let mut made = alg.zero();
		for (scale, [zero, one]) in scales.iter().zip(&sent) {
			let product = alg.mul(zero, one);
			made = alg.add_mul(&made, scale, &product);
		}
		alg.same(&made, &left)?;
		let t = script.challenge(alg);
		// Each claim is now of one value: that at `t` on the line through
		// the two.
		for (claim, [zero, one]) in claims.iter_mut().zip(&sent) {
			let rise = alg.add(zero, one);
			*claim = alg.add_mul(zero, &t, &rise);
		}
		point[..k].clone_from_slice(&scratch[..k]);
		point[k] = t;
	}
	Some((claims, products))
}

/// [`check`], over the field: each table's value at `point`, which the
/// caller checks.
pub fn verify<const N: usize>(
	depth: usize,
	products: &[F; N],
	rounds: &[Round],
	ends: &[[[F; 2]; N]],
	transcript: &mut Transcript,
	point: &mut [F],
) -> Option<[F; N]> {
	let mut scratch = [F::ZERO; usize::BITS as usize];
	let scratch = &mut scratch[..depth.min(usize::BITS as usize)];
	let (claims, _) = check(
		&mut Field, transcript, depth, products, rounds, ends, point, scratch,
	)?;
	Some(claims)
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::field::some_elements;
	use crate::multilinear::evaluate;
	use crate::test_support::allocations_during;

	/// A proof, as the tests keep it.
	#[derive(Clone, Debug, PartialEq)]
	struct Proof<const N: usize> {
		products: [F; N],
		rounds: Vec<Round>,
		ends: Vec<[[F; 2]; N]>,
	}

	/// `N` tables of `2^depth` elements.
	fn tables_of<const N: usize>(seed: u64, depth: usize) -> [Vec<F>; N] {
		std::array::from_fn(|i| some_elements(seed * 10 + i as u64, 1 << depth))
	}

	/// Proves the products of `tables`, on copies: the proof and the point.
	fn proven<const N: usize>(
		tables: &[Vec<F>; N],
		transcript: &mut Transcript,
	) -> (Proof<N>, Vec<F>) {
		let len = tables[0].len();
		let depth = len.trailing_zeros() as usize;
		let mut copies = tables.clone();
		let mut above = vec![F::ZERO; N * (len - 1)];
		let mut weights = vec![F::ZERO; len / 4];
		let mut rounds = vec![[F::ZERO; 2]; super::rounds(depth)];
		let mut ends = vec![[[F::ZERO; 2]; N]; depth];
		let mut point = vec![F::ZERO; depth];
		let tables = copies.each_mut().map(|t| &mut t[..]);
		let products = prove(
			tables,
			&mut above,
			&mut weights,
			transcript,
			&mut rounds,
			&mut ends,
			&mut point,
		);
		(
			Proof {
				products,
				rounds,
				ends,
			},
			point,
		)
	}

	/// What checking `proof` leaves: the point, and each table's value
	/// there.
	fn checked<const N: usize>(depth: usize, proof: &Proof<N>) -> Option<(Vec<F>, [F; N])> {
		let mut point = vec![F::ZERO; depth];
		let t = &mut Transcript::new(b"product");
		let claims = verify(
			depth,
			&proof.products,
			&proof.rounds,
			&proof.ends,
			t,
			&mut point,
		)?;
		Some((point, claims))
	}

	fn at(table: &[F], point: &[F]) -> F {
		evaluate(table, point, &mut vec![F::ZERO; table.len() / 2 + 1])
	}

	/// The elements of `table`, multiplied together one by one.
	fn product(table: &[F]) -> F {
		table.iter().fold(F::ONE, |product, &e| product * e)
	}

	fn proves<const N: usize>() {
		for depth in 0..6 {
			let tables: [Vec<F>; N] = tables_of((depth * 4 + N) as u64, depth);
			let mut prover = Transcript::new(b"product");
			let (proof, point) = proven(&tables, &mut prover);
			// The products are the products.
			assert_eq!(proof.products, tables.each_ref().map(|t| product(t)));
			let mut verifier = Transcript::new(b"product");
			let mut at_point = vec![F::ZERO; depth];
			let claims = verify(
				depth,
				&proof.products,
				&proof.rounds,
				&proof.ends,
				&mut verifier,
				&mut at_point,
			)
			.unwrap();
			assert_eq!(at_point, point);
			// What's left is each table at the point.
			assert_eq!(
				claims,
				tables.each_ref().map(|t| at(t, &point)),
				"depth {depth} of {N}"
			);
			assert_eq!(prover, verifier);
		}
	}

	#[test]
	fn products_of_one_two_or_three_tables_are_proven() {
		proves::<1>();
		proves::<2>();
		proves::<3>();
	}

	#[test]
	fn on_threads_products_are_proven() {
		// Tables long enough for their trees and sumchecks to be divided
		// among the threads.
		crate::par::tests::started();
		let depth = 15;
		let tables: [Vec<F>; 2] = tables_of(40, depth);
		let (proof, point) = proven(&tables, &mut Transcript::new(b"product"));
		assert_eq!(proof.products, tables.each_ref().map(|t| product(t)));
		let (at_point, claims) = checked(depth, &proof).unwrap();
		assert_eq!(at_point, point);
		assert_eq!(claims, tables.each_ref().map(|t| at(t, &point)));
	}

	#[test]
	fn rounds_by_depth() {
		// A round for each variable of each level above the leaves.
		let counts: Vec<usize> = (0..6).map(rounds).collect();
		assert_eq!(counts, [0, 0, 1, 3, 6, 10]);
	}

	#[test]
	fn a_proof_of_one_element() {
		// The product is the element: nothing is sent but it, and the claim
		// is of the table at the point of no coordinates, the element.
		let (proof, point) = proven(&[vec![F(7)]], &mut Transcript::new(b"product"));
		assert_eq!(proof.products, [F(7)]);
		assert!(proof.ends.is_empty() && point.is_empty());
		assert_eq!(checked(0, &proof), Some((vec![], [F(7)])));
	}

	#[test]
	fn a_zero_makes_the_product_zero() {
		let mut tables: [Vec<F>; 2] = tables_of(1, 3);
		tables[1][5] = F::ZERO;
		let (proof, _) = proven(&tables, &mut Transcript::new(b"product"));
		assert_eq!(proof.products[1], F::ZERO);
		let (point, claims) = checked(3, &proof).unwrap();
		assert_eq!(claims[1], at(&tables[1], &point));
	}

	#[test]
	fn a_false_product_is_caught() {
		// The same elements in another order come to the same, and are
		// another table: the claim left isn't of it.
		let tables: [Vec<F>; 2] = tables_of(2, 4);
		let (proof, _) = proven(&tables, &mut Transcript::new(b"product"));
		let (point, claims) = checked(4, &proof).unwrap();
		let mut turned = tables[0].clone();
		turned.swap(3, 9);
		assert_eq!(product(&turned), proof.products[0]);
		assert_eq!(claims[0], at(&tables[0], &point));
		assert_ne!(claims[0], at(&turned, &point));

		// Naming another product is refused at the top.
		let mut named = proof.clone();
		named.products[1] += F::ONE;
		assert!(checked(4, &named).is_none());

		// Nor can anything sent be changed: each change is refused, or
		// leaves a claim that isn't of the tables.
		let holds = |proof: &Proof<2>| {
			checked(4, proof)
				.is_some_and(|(point, claims)| claims == tables.each_ref().map(|t| at(t, &point)))
		};
		assert!(holds(&proof));
		for level in 0..4 {
			for table in 0..2 {
				for which in 0..2 {
					let mut altered = proof.clone();
					altered.ends[level][table][which] += F(3);
					assert!(!holds(&altered), "level {level} end");
				}
			}
		}
		for round in 0..rounds(4) {
			for which in 0..2 {
				let mut altered = proof.clone();
				altered.rounds[round][which] += F(3);
				assert!(!holds(&altered), "round {round}");
			}
		}
	}

	#[test]
	fn a_proof_of_another_shape_is_none() {
		let tables: [Vec<F>; 2] = tables_of(3, 3);
		let (proof, _) = proven(&tables, &mut Transcript::new(b"product"));
		assert!(checked(3, &proof).is_some());
		for depth in [2, 4] {
			let mut point = vec![F::ZERO; depth];
			let t = &mut Transcript::new(b"product");
			assert!(
				verify(
					depth,
					&proof.products,
					&proof.rounds,
					&proof.ends,
					t,
					&mut point
				)
				.is_none()
			);
		}
		let mut short = proof.clone();
		short.ends.pop();
		assert!(checked(3, &short).is_none());
		let mut short = proof.clone();
		short.rounds.pop();
		assert!(checked(3, &short).is_none());
		let mut long = proof.clone();
		long.rounds.push([F::ONE; 2]);
		assert!(checked(3, &long).is_none());
	}

	#[test]
	fn nothing_allocates() {
		let tables: [Vec<F>; 2] = tables_of(4, 5);
		let mut copies = tables.clone();
		let mut above = [F::ZERO; 2 * 31];
		let mut weights = [F::ZERO; 8];
		let mut rounds = [[F::ZERO; 2]; 10];
		let mut ends = [[[F::ZERO; 2]; 2]; 5];
		let (mut point, mut at_point) = ([F::ZERO; 5], [F::ZERO; 5]);
		let mut claims = None;
		let n = allocations_during(|| {
			let t = &mut Transcript::new(b"product");
			let tables = copies.each_mut().map(|t| &mut t[..]);
			let products = prove(
				tables,
				&mut above,
				&mut weights,
				t,
				&mut rounds,
				&mut ends,
				&mut point,
			);
			let t = &mut Transcript::new(b"product");
			claims = verify(5, &products, &rounds, &ends, t, &mut at_point);
		});
		assert_eq!(n, 0);
		assert_eq!(at_point, point);
		assert_eq!(claims, Some(tables.each_ref().map(|t| at(t, &point))));
	}

	#[test]
	#[should_panic(expected = "no table to multiply")]
	fn proving_no_tables() {
		prove::<0>(
			[],
			&mut [],
			&mut [],
			&mut Transcript::new(b"product"),
			&mut [],
			&mut [],
			&mut [],
		);
	}

	#[test]
	#[should_panic(expected = "no table to multiply")]
	fn verifying_no_tables() {
		verify::<0>(0, &[], &[], &[], &mut Transcript::new(b"product"), &mut []);
	}

	#[test]
	#[should_panic(expected = "tables of unlike lengths")]
	fn tables_of_unlike_lengths() {
		let (mut a, mut b) = ([F::ONE; 4], [F::ONE; 2]);
		let t = &mut Transcript::new(b"product");
		prove(
			[&mut a[..], &mut b[..]],
			&mut [F::ZERO; 6],
			&mut [],
			t,
			&mut [],
			&mut [],
			&mut [],
		);
	}

	#[test]
	#[should_panic(expected = "room of another size above")]
	fn room_of_another_size_above() {
		let mut a = [F::ONE; 4];
		let t = &mut Transcript::new(b"product");
		prove(
			[&mut a[..]],
			&mut [F::ZERO; 2],
			&mut [],
			t,
			&mut [],
			&mut [],
			&mut [],
		);
	}

	#[test]
	#[should_panic(expected = "a proof of another shape")]
	fn proving_into_a_proof_of_another_shape() {
		let mut a = [F::ONE; 4];
		let t = &mut Transcript::new(b"product");
		prove(
			[&mut a[..]],
			&mut [F::ZERO; 3],
			&mut [F::ZERO; 1],
			t,
			&mut [],
			&mut [[[F::ZERO; 2]]; 2],
			&mut [F::ZERO; 2],
		);
	}

	#[test]
	#[should_panic(expected = "a point of another length")]
	fn verifying_into_a_point_of_another_length() {
		verify(
			2,
			&[F::ONE],
			&[],
			&[],
			&mut Transcript::new(b"product"),
			&mut [F::ZERO; 1],
		);
	}
}
