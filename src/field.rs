//! The field the proofs are over: polynomials whose coefficients are bits,
//! of degree below 128, multiplied modulo `x^128 + x^7 + x^2 + x + 1`.
//! There are `2^128` elements, and every one but zero has an inverse.
//! Which field it is is a rule of the network ([the proof](../docs/proof.md)).
//!
//! An element is its 128 coefficients, that of `x^i` in bit `i`. Adding
//! two adds each pair of coefficients, which for bits is XOR: so an element
//! added to itself is zero, and subtracting is adding.
//!
//! # The product
//!
//! In two steps: the product of the two polynomials, of degree up to 254,
//! and then what's left of it modulo `x^128 + x^7 + x^2 + x + 1`.
//!
//! The first step is three products of polynomials of degree below 64
//! (Karatsuba's way, where the plain way takes four). Processors have an
//! instruction for those, a product where nothing carries from one bit to
//! the next: `PCLMULQDQ` on x86-64, `PMULL` on arm64. It's used when the
//! processor the node runs on has it; the standard library asks the
//! processor once, and remembers. Otherwise, and on every other kind of
//! processor, the product goes four bits at a time ([`mul_portable`]). That
//! one is the definition: the others are tested against it bit for bit.
//!
//! Making a proof takes billions of products, and checking one a few
//! thousand, so the instruction matters to whoever proves. Calling it is
//! the one thing here the compiler can't see is safe, and it says so where
//! it is: this module is the only one with `unsafe` for speed.
//!
//! No product takes the same time for every pair of elements, and none has
//! to: what's multiplied is what a proof shows openly, and what its maker
//! knows already. Nothing secret.

use std::ops::{Add, AddAssign, Mul, MulAssign};

/// An element of the field: the coefficient of `x^i` is bit `i`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct F(pub u128);

/// What `x^128` is in the field: `x^7 + x^2 + x + 1`. [`reduce`] has it as
/// the four shifts it does.
#[cfg(test)]
const X128: u128 = 0x87;

impl F {
	pub const ZERO: F = F(0);
	pub const ONE: F = F(1);
	/// Bytes in an element, as it's sent and hashed.
	pub const BYTES: usize = 16;

	pub fn square(self) -> F {
		self * self
	}

	/// The inverse: what the element is multiplied by to give one. Zero
	/// has none, and gives zero.
	pub fn inv(self) -> F {
		// An element other than zero, raised to `2^128 - 1`, is one: so to
		// one less, it's the inverse. And `2^128 - 2` is `2 + 4 + ... +
		// 2^127`: 127 squares, and a product for each.
		let mut inverse = F::ONE;
		let mut power = self.square();
		for _ in 1..128 {
			inverse *= power;
			power = power.square();
		}
		inverse
	}

	/// From its bytes: the lowest coefficients first.
	pub fn from_bytes(bytes: &[u8; F::BYTES]) -> F {
		F(u128::from_le_bytes(*bytes))
	}

	/// Its bytes, the same on every system: the lowest coefficients first.
	pub fn to_bytes(self) -> [u8; F::BYTES] {
		self.0.to_le_bytes()
	}
}

impl Add for F {
	type Output = F;

	// The sum of two bits is their XOR.
	#[allow(clippy::suspicious_arithmetic_impl)]
	fn add(self, other: F) -> F {
		F(self.0 ^ other.0)
	}
}

impl AddAssign for F {
	#[allow(clippy::suspicious_op_assign_impl)]
	fn add_assign(&mut self, other: F) {
		self.0 ^= other.0;
	}
}

impl Mul for F {
	type Output = F;

	fn mul(self, other: F) -> F {
		F(mul(self.0, other.0))
	}
}

impl MulAssign for F {
	fn mul_assign(&mut self, other: F) {
		*self = *self * other;
	}
}

/// The product of two polynomials of degree below 64, with nothing taken
/// out: of degree below 127. The way every processor can do it.
fn clmul_portable(a: u64, b: u64) -> u128 {
	// `a` times each polynomial of degree below 4: one of half the number,
	// times `x`, plus `a` where the number is odd.
	let a = u128::from(a);
	let mut multiples = [0u128; 16];
	for i in 1..16 {
		multiples[i] = multiples[i >> 1] << 1;
		if i & 1 == 1 {
			multiples[i] ^= a;
		}
	}
	// Then `b` four coefficients at a time, the highest first.
	let mut product = 0;
	for four in (0..16).rev() {
		product = (product << 4) ^ multiples[(b >> (4 * four)) as usize & 15];
	}
	product
}

/// The product of the elements `a` and `b`, where `clmul` multiplies two
/// polynomials of degree below 64.
#[inline(always)]
fn mul_by(a: u128, b: u128, clmul: impl Fn(u64, u64) -> u128) -> u128 {
	let (a_low, a_high) = (a as u64, (a >> 64) as u64);
	let (b_low, b_high) = (b as u64, (b >> 64) as u64);
	// With `a = a_high x^64 + a_low`, and `b` the same, the product is
	// `high x^128 + middle x^64 + low`. The middle is what the product of
	// the two sums has more than the other two products.
	let low = clmul(a_low, b_low);
	let high = clmul(a_high, b_high);
	let middle = clmul(a_low ^ a_high, b_low ^ b_high) ^ low ^ high;
	reduce(low ^ (middle << 64), high ^ (middle >> 64))
}

/// `high x^128 + low` modulo `x^128 + x^7 + x^2 + x + 1`.
#[inline(always)]
fn reduce(low: u128, high: u128) -> u128 {
	// `x^128` is `x^7 + x^2 + x + 1`, so `high x^128` is `high` times that:
	// `high` four times, shifted. That pushes at most seven coefficients
	// past the top, which come down the same way and push none.
	let past = (high >> 127) ^ (high >> 126) ^ (high >> 121);
	let down = high ^ (high << 1) ^ (high << 2) ^ (high << 7);
	low ^ down ^ past ^ (past << 1) ^ (past << 2) ^ (past << 7)
}

/// The product of two elements, as every processor can make it: the
/// definition, which the other ways are tested against.
pub fn mul_portable(a: u128, b: u128) -> u128 {
	mul_by(a, b, clmul_portable)
}

/// The product of two elements, by the processor's instruction if it has
/// one.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[allow(unsafe_code)]
fn mul(a: u128, b: u128) -> u128 {
	if carryless::has() {
		// SAFETY: `carryless::mul` is safe but for the instruction it's
		// compiled to use, which a processor may not have: and this one has
		// just been found to have it.
		return unsafe { carryless::mul(a, b) };
	}
	mul_portable(a, b)
}

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
fn mul(a: u128, b: u128) -> u128 {
	mul_portable(a, b)
}

/// The product by x86-64's instruction, `PCLMULQDQ`.
#[cfg(target_arch = "x86_64")]
mod carryless {
	use std::arch::is_x86_feature_detected;
	use std::arch::x86_64::{
		_mm_clmulepi64_si128, _mm_cvtsi128_si64, _mm_set_epi64x, _mm_slli_si128, _mm_srli_si128,
		_mm_unpackhi_epi64, _mm_xor_si128,
	};

	/// Whether this processor has the instruction.
	pub fn has() -> bool {
		is_x86_feature_detected!("pclmulqdq")
	}

	/// `x^128` in the field, in the low half of a register.
	const X128: i64 = 0x87;

	/// The product of two elements. Only to be called where [`has`] is
	/// true.
	///
	/// All of it stays in the instruction's registers, the reduction too:
	/// moving the halves of each product out and back costs more than the
	/// products.
	#[target_feature(enable = "pclmulqdq")]
	pub fn mul(a: u128, b: u128) -> u128 {
		let a = _mm_set_epi64x((a >> 64) as i64, a as i64);
		let b = _mm_set_epi64x((b >> 64) as i64, b as i64);
		// The four products of a half of one by a half of the other. Those
		// of unlike halves straddle the middle: half below `x^128`, half
		// above.
		let low = _mm_clmulepi64_si128(a, b, 0x00);
		let high = _mm_clmulepi64_si128(a, b, 0x11);
		let middle = _mm_xor_si128(
			_mm_clmulepi64_si128(a, b, 0x10),
			_mm_clmulepi64_si128(a, b, 0x01),
		);
		let low = _mm_xor_si128(low, _mm_slli_si128(middle, 8));
		let high = _mm_xor_si128(high, _mm_srli_si128(middle, 8));
		// What's above `x^128` comes down multiplied by `x^128`'s value.
		// Its upper half first, to the middle: the few coefficients that
		// puts above `x^128` again join the lower half, which comes down
		// last and puts none there.
		let x128 = _mm_set_epi64x(0, X128);
		let down = _mm_clmulepi64_si128(high, x128, 0x01);
		let low = _mm_xor_si128(low, _mm_slli_si128(down, 8));
		let high = _mm_xor_si128(high, _mm_srli_si128(down, 8));
		let low = _mm_xor_si128(low, _mm_clmulepi64_si128(high, x128, 0x00));
		let upper = _mm_cvtsi128_si64(_mm_unpackhi_epi64(low, low)) as u64;
		u128::from(upper) << 64 | u128::from(_mm_cvtsi128_si64(low) as u64)
	}
}

/// The product by arm64's instruction, `PMULL`.
#[cfg(target_arch = "aarch64")]
mod carryless {
	use super::mul_by;
	use std::arch::aarch64::vmull_p64;
	use std::arch::is_aarch64_feature_detected;

	/// Whether this processor has the instruction. Those with the AES
	/// instructions have it: it came with them.
	pub fn has() -> bool {
		is_aarch64_feature_detected!("aes")
	}

	/// The product of two elements. Only to be called where [`has`] is
	/// true.
	#[target_feature(enable = "neon,aes")]
	pub fn mul(a: u128, b: u128) -> u128 {
		mul_by(a, b, |a, b| vmull_p64(a, b))
	}
}

/// `count` elements of no pattern, from `seed`: for tests.
#[cfg(test)]
pub fn some_elements(seed: u64, count: usize) -> Vec<F> {
	let mut rng = crate::test_support::FuzzRng::new(seed);
	(0..count)
		.map(|_| F(u128::from(rng.next()) << 64 | u128::from(rng.next())))
		.collect()
}

#[cfg(test)]
mod tests {
	use super::*;

	/// The product of two polynomials of degree below 64, by definition:
	/// `a` shifted to each coefficient `b` has.
	fn clmul_by_bits(a: u64, b: u64) -> u128 {
		let places = (0..64).filter(|i| b >> i & 1 == 1);
		places.fold(0, |product, i| product ^ u128::from(a) << i)
	}

	/// The product of two elements, by definition: `a` times `x` again and
	/// again, with what goes past the top brought down each time, added
	/// wherever `b` has a coefficient.
	fn mul_by_bits(a: u128, b: u128) -> u128 {
		let (mut product, mut a) = (0, a);
		for i in 0..128 {
			if b >> i & 1 == 1 {
				product ^= a;
			}
			let past = a >> 127;
			a = (a << 1) ^ (past * X128);
		}
		product
	}

	/// Elements to try: those at the edges, and `count` more from `seed`.
	fn elements(seed: u64, count: usize) -> Vec<u128> {
		let mut all = vec![0, 1, 2, 3, X128, 1 << 63, 1 << 64, 1 << 127, !0, !0 >> 1];
		all.extend(some_elements(seed, count).into_iter().map(|e| e.0));
		all
	}

	#[test]
	fn four_bits_at_a_time_is_one_at_a_time() {
		let halves: Vec<u64> = elements(1, 20).iter().map(|&e| e as u64).collect();
		for &a in &halves {
			for &b in &halves {
				assert_eq!(clmul_portable(a, b), clmul_by_bits(a, b));
			}
		}
		// The highest there is: nothing is lost off the top.
		assert_eq!(clmul_portable(1 << 63, 1 << 63), 1 << 126);
		assert_eq!(clmul_portable(!0, 1), u128::from(u64::MAX));
	}

	#[test]
	fn reducing_brings_down_what_is_above_the_top() {
		// Each coefficient above `x^128` comes down as `x^128` times a
		// power of `x`, and so does what that pushes up again.
		assert_eq!(reduce(5, 0), 5);
		assert_eq!(reduce(0, 1), X128);
		let mut power = X128;
		for i in 0..128 {
			assert_eq!(reduce(0, 1 << i), power, "x^{}", 128 + i);
			power = mul_by_bits(power, 2);
		}
		// All of them at once, with something below.
		let all = (0..128).fold(0, |sum, i| sum ^ reduce(0, 1 << i));
		assert_eq!(reduce(7, !0), all ^ 7);
	}

	/// Each way of making a product, including the processor's where it has
	/// the instruction, gives the definition's.
	#[test]
	fn every_product_is_the_definition() {
		let all = elements(2, 30);
		for &a in &all {
			for &b in &all {
				let product = mul_by_bits(a, b);
				assert_eq!(mul_portable(a, b), product, "{a:x} {b:x}");
				assert_eq!((F(a) * F(b)).0, product, "{a:x} {b:x}");
			}
		}
	}

	#[test]
	fn known_products() {
		// `x` by `x + 1` is `x^2 + x`.
		assert_eq!(F(2) * F(3), F(6));
		// `x^127` by `x`, and `x^64` by itself, are `x^128`.
		assert_eq!(F(1 << 127) * F(2), F(X128));
		assert_eq!(F(1 << 64).square(), F(X128));
		// Two elements with no pattern: as when this was written, in the
		// prototype too.
		let a = F(0x0123_4567_89ab_cdef_fedc_ba98_7654_3210);
		let b = F(0xf0e1_d2c3_b4a5_9687_7869_5a4b_3c2d_1e0f);
		assert_eq!(a * b, F(mul_by_bits(a.0, b.0)));
		assert_eq!((a * b).0, 0x0df1_6084_db63_b62f_5c05_aad4_bda0_4b48);
	}

	#[test]
	fn the_laws_of_a_field() {
		let all: Vec<F> = elements(3, 6).into_iter().map(F).collect();
		for &a in &all {
			assert_eq!(a + F::ZERO, a);
			assert_eq!(a + a, F::ZERO);
			assert_eq!(a * F::ONE, a);
			assert_eq!(a * F::ZERO, F::ZERO);
			assert_eq!(a.square(), a * a);
			for &b in &all {
				assert_eq!(a + b, b + a);
				assert_eq!(a * b, b * a);
				for &c in &all {
					assert_eq!((a + b) + c, a + (b + c));
					assert_eq!((a * b) * c, a * (b * c));
					assert_eq!(a * (b + c), a * b + a * c);
				}
			}
		}
		let (mut sum, mut product) = (F(5), F(5));
		sum += F(3);
		product *= F(3);
		assert_eq!((sum, product), (F(6), F(15)));
		assert_eq!(F::default(), F::ZERO);
	}

	#[test]
	fn inverses() {
		for a in elements(4, 20).into_iter().map(F) {
			if a == F::ZERO {
				assert_eq!(a.inv(), F::ZERO);
				continue;
			}
			assert_eq!(a * a.inv(), F::ONE, "{:x}", a.0);
			assert_eq!(a.inv().inv(), a);
			// Squared 128 times, an element is itself again.
			let squared = (0..128).fold(a, |power, _| power.square());
			assert_eq!(squared, a);
		}
		assert_eq!(F::ONE.inv(), F::ONE);
	}

	#[test]
	fn bytes_lowest_coefficients_first() {
		let mut bytes = [0u8; F::BYTES];
		bytes[0] = 0x87;
		assert_eq!(F::from_bytes(&bytes), F(X128));
		assert_eq!(F(1 << 120).to_bytes()[15], 1);
		for a in elements(5, 10).into_iter().map(F) {
			assert_eq!(F::from_bytes(&a.to_bytes()), a);
		}
	}
}
