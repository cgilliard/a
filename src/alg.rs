//! What the verifier is written over, so it's written once and does two
//! things: checks a proof, and (later) makes the tables whose proof shows
//! a proof was checked, for proofs of proofs.
//!
//! Checking a proof is adding and multiplying what the proof holds and the
//! challenges, and finding some results equal to others, with hashing for
//! the challenges and the trees. None of that needs to know what a value
//! *is*. So the verifier names two things and is given them:
//!
//! - **An arithmetic** ([`Alg`]): values that are added, multiplied and
//!   compared.
//! - **A transcript** ([`Script`]): what takes in what the prover sends,
//!   and gives challenges.
//!
//! Here are the two traits, and the field's own kind of each ([`Field`],
//! with [`Transcript`]). The other kind, whose values are rows of a table,
//! comes with proofs of proofs. Each trait has what the verifier uses so
//! far, and grows with it.
//!
//! # A value isn't had until it's taken in
//!
//! A proof holds elements, as sent. They become values of the arithmetic
//! only by being taken into the transcript ([`Script::absorb_elements`]).
//! So nothing the prover sent is computed with unless every challenge after
//! it was drawn knowing it.

use crate::domain::Hash;
use crate::field::F;
use crate::transcript::Transcript;

/// An arithmetic: values that are added, multiplied and compared.
pub trait Alg {
	/// A value: an element, or what stands for one.
	type V: Clone;

	/// The value the element `value` is, whatever's proven.
	fn constant(&mut self, value: F) -> Self::V;
	/// `a + b`.
	fn add(&mut self, a: &Self::V, b: &Self::V) -> Self::V;
	/// `a b`.
	fn mul(&mut self, a: &Self::V, b: &Self::V) -> Self::V;
	/// That `a` and `b` are the same: `None` if they're known not to be.
	fn same(&mut self, a: &Self::V, b: &Self::V) -> Option<()>;
	/// The 32 lowest bits of `word`, each a value that's zero or one: if
	/// this arithmetic can take a value apart.
	fn bits(&mut self, word: &Self::V) -> Option<[Self::V; 32]>;

	fn zero(&mut self) -> Self::V {
		self.constant(F::ZERO)
	}

	fn one(&mut self) -> Self::V {
		self.constant(F::ONE)
	}

	/// `a` times the element `by`.
	fn scale(&mut self, a: &Self::V, by: F) -> Self::V {
		let by = self.constant(by);
		self.mul(a, &by)
	}

	/// `a` squared.
	fn square(&mut self, a: &Self::V) -> Self::V {
		self.mul(a, a)
	}

	/// `a + b c`.
	fn add_mul(&mut self, a: &Self::V, b: &Self::V, c: &Self::V) -> Self::V {
		let product = self.mul(b, c);
		self.add(a, &product)
	}

	/// `(a + d + k) b + c`, `k` an element: all one row of a verifier's
	/// arithmetic as a table does, so what's written by it costs such a
	/// verifier one row, where by sums and products it would cost several.
	fn fused(&mut self, a: &Self::V, d: &Self::V, k: F, b: &Self::V, c: &Self::V) -> Self::V {
		let k = self.constant(k);
		let sum = self.add(a, d);
		let sum = self.add(&sum, &k);
		self.add_mul(c, &sum, b)
	}
}

/// The field's arithmetic: a value is an element.
pub struct Field;

impl Alg for Field {
	type V = F;

	fn constant(&mut self, value: F) -> F {
		value
	}

	fn add(&mut self, a: &F, b: &F) -> F {
		*a + *b
	}

	fn mul(&mut self, a: &F, b: &F) -> F {
		*a * *b
	}

	fn same(&mut self, a: &F, b: &F) -> Option<()> {
		(a == b).then_some(())
	}

	fn bits(&mut self, word: &F) -> Option<[F; 32]> {
		Some(std::array::from_fn(|bit| F(word.0 >> bit & 1)))
	}
}

/// A transcript for the arithmetic `A`: its challenges are values.
pub trait Script<A: Alg> {
	/// The root of a tree, as this transcript has one.
	type Root: Clone;
	/// A place among some leaves that the transcript chose.
	type Index: Clone;

	/// Takes in bytes both sides have beforehand.
	fn absorb(&mut self, alg: &mut A, bytes: &[u8]);
	/// Takes in a root both sides have beforehand, as this transcript has
	/// one.
	fn absorb_root(&mut self, alg: &mut A, root: &Self::Root);
	/// Takes in a root the prover sends, and gives it as a root.
	fn root(&mut self, alg: &mut A, sent: &Hash) -> Self::Root;
	/// A challenge worked for by `bits` bits, with the number `nonce` the
	/// prover sends for it: if the number does the work. With no bits
	/// asked, it's a challenge like any other and no number is looked at.
	fn ground(
		&mut self,
		alg: &mut A,
		bits: u32,
		nonce: impl FnOnce() -> Option<u64>,
	) -> Option<A::V>;
	/// A place among `2^bits`.
	fn index(&mut self, alg: &mut A, bits: u32) -> Self::Index;
	/// Takes in elements the prover sends, all in one, and gives them as
	/// values in `into`, of as many.
	fn absorb_into(&mut self, alg: &mut A, sent: &[F], into: &mut [A::V]);
	/// [`Script::absorb_into`], for a number of elements fixed when
	/// compiled.
	fn absorb_elements<const N: usize>(&mut self, alg: &mut A, sent: &[F; N]) -> [A::V; N] {
		let mut into = std::array::from_fn(|_| alg.zero());
		self.absorb_into(alg, sent, &mut into);
		into
	}
	/// A challenge.
	fn challenge(&mut self, alg: &mut A) -> A::V;
}

impl Script<Field> for Transcript {
	type Root = Hash;
	type Index = u64;

	fn absorb(&mut self, _: &mut Field, bytes: &[u8]) {
		Transcript::absorb(self, bytes);
	}

	fn absorb_root(&mut self, _: &mut Field, root: &Hash) {
		Transcript::absorb(self, root);
	}

	fn root(&mut self, _: &mut Field, sent: &Hash) -> Hash {
		Transcript::absorb(self, sent);
		*sent
	}

	fn ground(
		&mut self,
		_: &mut Field,
		bits: u32,
		nonce: impl FnOnce() -> Option<u64>,
	) -> Option<F> {
		match bits {
			0 => Some(Transcript::challenge(self)),
			bits => Transcript::ground(self, bits, nonce()?),
		}
	}

	fn index(&mut self, _: &mut Field, bits: u32) -> u64 {
		Transcript::index(self, bits)
	}

	fn absorb_into(&mut self, _: &mut Field, sent: &[F], into: &mut [F]) {
		Transcript::absorb_elements(self, sent);
		into.copy_from_slice(sent);
	}

	fn challenge(&mut self, _: &mut Field) -> F {
		Transcript::challenge(self)
	}
}

/// How much of the point `a` there is at the point `b`
/// ([`crate::multilinear::eq`]), over any arithmetic: for a coordinate,
/// `1 + a + b`, and the product of those.
pub fn eq<A: Alg>(alg: &mut A, a: &[A::V], b: &[A::V]) -> A::V {
	assert!(a.len() == b.len(), "points of unlike lengths");
	let (one, nothing) = (alg.one(), alg.zero());
	let each = a.iter().zip(b);
	each.fold(one, |product, (a, b)| {
		alg.fused(a, b, F::ONE, &product, &nothing)
	})
}

/// Into `table`, the weights of `point` at every corner of the cube
/// ([`crate::multilinear::eq_table`]), over any arithmetic.
pub fn eq_table<A: Alg>(alg: &mut A, point: &[A::V], table: &mut [A::V]) {
	assert!(table.len() == 1 << point.len(), "a table of another size");
	table[0] = alg.one();
	for (i, coordinate) in point.iter().enumerate() {
		let (zeros, ones) = table[..2 << i].split_at_mut(1 << i);
		for (zero, one) in zeros.iter_mut().zip(ones) {
			*one = alg.mul(zero, coordinate);
			*zero = alg.add(zero, one);
		}
	}
}

/// The sum of `a` and `b` multiplied place by place, over any arithmetic.
pub fn dot<A: Alg>(alg: &mut A, a: &[A::V], b: &[A::V]) -> A::V {
	assert!(a.len() == b.len(), "values of unlike lengths");
	let mut sum = alg.zero();
	for (a, b) in a.iter().zip(b) {
		sum = alg.add_mul(&sum, a, b);
	}
	sum
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn the_fields_arithmetic_is_the_fields() {
		let alg = &mut Field;
		let (a, b, c) = (F(6), F(7), F(9));
		assert_eq!(alg.constant(a), a);
		assert_eq!(alg.add(&a, &b), a + b);
		assert_eq!(alg.mul(&a, &b), a * b);
		assert_eq!(alg.add_mul(&a, &b, &c), a + b * c);
		assert_eq!(alg.scale(&a, F(3)), a * F(3));
		assert_eq!(alg.square(&a), a * a);
		let (p, q) = (
			crate::field::some_elements(5, 4),
			crate::field::some_elements(6, 4),
		);
		assert_eq!(eq(alg, &p, &q), crate::multilinear::eq(&p, &q));
		assert_eq!(eq(alg, &[], &[]), F::ONE);
		let mut ours = [F::ZERO; 16];
		eq_table(alg, &p, &mut ours);
		let mut theirs = [F::ZERO; 16];
		crate::multilinear::eq_table(&p, &mut theirs);
		assert_eq!(ours, theirs);
		let mut one = [F::ZERO];
		eq_table(alg, &[], &mut one);
		assert_eq!(one, [F::ONE]);
		assert_eq!(
			dot(alg, &p, &q),
			p.iter().zip(&q).fold(F::ZERO, |s, (a, b)| s + *a * *b)
		);
		assert_eq!(dot(alg, &[], &[]), F::ZERO);
		assert_eq!(
			alg.fused(&a, &b, F(9), &c, &F(4)),
			(a + b + F(9)) * c + F(4)
		);
		let bits = alg.bits(&F(0x1_8000_0005)).unwrap();
		assert_eq!(
			(bits[0], bits[1], bits[2], bits[31]),
			(F::ONE, F::ZERO, F::ONE, F::ONE)
		);
		assert_eq!(bits.iter().filter(|&&bit| bit == F::ONE).count(), 3);
		assert_eq!((alg.zero(), alg.one()), (F::ZERO, F::ONE));
		assert_eq!(alg.same(&a, &a), Some(()));
		assert_eq!(alg.same(&a, &b), None);
	}

	#[test]
	fn the_fields_transcript_is_the_transcript() {
		let (mut ours, mut plain) = (Transcript::new(b"alg"), Transcript::new(b"alg"));
		let sent = [F(1), F(2), F(3)];
		assert_eq!(Script::absorb_elements(&mut ours, &mut Field, &sent), sent);
		plain.absorb_elements(&sent);
		let mut into = [F::ZERO; 2];
		ours.absorb_into(&mut Field, &sent[..2], &mut into);
		assert_eq!(into, sent[..2]);
		plain.absorb_elements(&sent[..2]);
		assert_eq!(Script::challenge(&mut ours, &mut Field), plain.challenge());
		assert_eq!(ours, plain);
		// A root is absorbed as its bytes, and given back.
		assert_eq!(Script::root(&mut ours, &mut Field, &[5; 32]), [5; 32]);
		plain.absorb(&[5; 32]);
		assert_eq!(Script::index(&mut ours, &mut Field, 9), plain.index(9));
		// With no bits, a challenge, and no number is asked for.
		let none = || -> Option<u64> { panic!("no number is wanted") };
		assert_eq!(
			Script::ground(&mut ours, &mut Field, 0, none),
			Some(plain.challenge())
		);
		// With bits, the number's, if it does the work.
		let (nonce, challenge) = plain.clone().grind(3);
		assert_eq!(
			Script::ground(&mut ours.clone(), &mut Field, 3, || Some(nonce)),
			Some(challenge)
		);
		let wrong = (0..)
			.find(|&n| plain.clone().ground(3, n).is_none())
			.unwrap();
		assert_eq!(
			Script::ground(&mut ours.clone(), &mut Field, 3, || Some(wrong)),
			None
		);
		assert_eq!(Script::ground(&mut ours, &mut Field, 3, || None), None);
		assert_eq!(ours, plain);
	}

	#[test]
	#[should_panic(expected = "points of unlike lengths")]
	fn eq_of_unlike_points() {
		eq(&mut Field, &[F::ONE], &[]);
	}

	#[test]
	#[should_panic(expected = "a table of another size")]
	fn an_eq_table_of_another_size() {
		eq_table(&mut Field, &[F::ONE], &mut [F::ZERO; 4]);
	}

	#[test]
	#[should_panic(expected = "values of unlike lengths")]
	fn a_dot_of_unlike_lengths() {
		dot(&mut Field, &[F::ONE], &[]);
	}

	#[test]
	fn the_transcripts_takes_in_what_both_have() {
		// Bytes and a root, each as the transcript itself takes them.
		let (mut ours, mut theirs) = (Transcript::new(b"t"), Transcript::new(b"t"));
		Script::absorb(&mut ours, &mut Field, b"sizes");
		Script::absorb_root(&mut ours, &mut Field, &[7; 32]);
		theirs.absorb(b"sizes");
		theirs.absorb(&[7; 32]);
		assert_eq!(ours, theirs);
	}
}
