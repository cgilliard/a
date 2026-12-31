//! Targets: what the result of a header's work must not be greater than,
//! how each header's target follows from the headers before it, and how
//! much work a chain of headers is.
//!
//! A target is a number of 256 bits. A result ([`crate::domain::Hash`]) is
//! read as one, its first byte the least, and meets the target if it is no
//! greater. No header holds its target: it follows from the heights and
//! times of the headers before, so every node works it out, and a header
//! can't lie about it.
//!
//! It follows by the rule Bitcoin Cash calls `aserti3-2d`. A chain is to
//! have a block every so many seconds from its first. Ahead of that, the
//! target is lower, and behind, higher: by half or by twice for each
//! half-life ahead or behind. The target of the header after the one at
//! height `h`, of time `t`, is
//!
//! ```text
//! first * 2^((t - began - spacing * h) / half_life)
//! ```
//!
//! where `first` is the target of the first header after the beginning,
//! and `began` the beginning's time. The power has 16 bits after the point,
//! and its fraction is made by the rule's own cubic, so every node comes
//! to the same target to the last bit.
//!
//! A header of a target stands for as many tries as it takes to meet it,
//! on average: `2^256 / (target + 1)`. A chain's work is the sum over its
//! headers, and the chain of the most work is the chain.
//!
//! As the reference has it, code and tests.

use crate::domain::Hash;
use std::cmp::Ordering;

/// A number of 256 bits: four words, the least first.
type Wide = [u64; 4];

/// A target.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Target(Wide);

/// How much work some headers are.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Work(Wide);

/// Which of two numbers is the greater.
fn compare(a: &Wide, b: &Wide) -> Ordering {
	a.iter().rev().cmp(b.iter().rev())
}

/// The number that `bytes` are, the first byte the least.
fn wide(bytes: &[u8; 32]) -> Wide {
	std::array::from_fn(|at| {
		u64::from_le_bytes(bytes[8 * at..][..8].try_into().expect("eight bytes"))
	})
}

/// The bytes of `number`, the least first.
fn bytes(number: &Wide) -> [u8; 32] {
	let mut bytes = [0; 32];
	let (eights, _) = bytes.as_chunks_mut::<8>();
	for (eight, word) in eights.iter_mut().zip(number) {
		*eight = word.to_le_bytes();
	}
	bytes
}

/// How many bits `number` is: where its highest set bit is, and one.
fn bits(number: &[u64]) -> u32 {
	let highest = number.iter().rposition(|word| *word != 0);
	highest.map_or(0, |at| 64 * at as u32 + 64 - number[at].leading_zeros())
}

/// `number` moved down by `by` bits.
fn down<const N: usize>(number: &[u64; N], by: u32) -> [u64; N] {
	let (words, within) = ((by / 64) as usize, by % 64);
	std::array::from_fn(|at| {
		let low = number.get(at + words).map_or(0, |word| word >> within);
		let high = match within {
			0 => 0,
			_ => number
				.get(at + words + 1)
				.map_or(0, |word| word << (64 - within)),
		};
		low | high
	})
}

/// `number` moved up by `by` bits, what goes over the top lost.
fn up<const N: usize>(number: &[u64; N], by: u32) -> [u64; N] {
	let (words, within) = ((by / 64) as usize, by % 64);
	std::array::from_fn(|at| {
		let from = |at: usize| at.checked_sub(words).and_then(|at| number.get(at)).copied();
		let low = from(at).map_or(0, |word| word << within);
		let high = match (within, at.checked_sub(1)) {
			(0, _) | (_, None) => 0,
			(_, Some(below)) => from(below).map_or(0, |word| word >> (64 - within)),
		};
		low | high
	})
}

impl Target {
	/// The target that everything meets.
	pub const MOST: Target = Target([u64::MAX; 4]);

	/// The target that `bytes` are, the first byte the least.
	pub fn from_bytes(bytes: &[u8; 32]) -> Self {
		Self(wide(bytes))
	}

	/// The target as bytes, the first the least.
	pub fn to_bytes(&self) -> [u8; 32] {
		bytes(&self.0)
	}

	/// The target that is met by one result in `2^bits`: by those
	/// whose highest `bits` bits are nothing.
	pub fn of_zeros(bits: u32) -> Self {
		assert!(bits <= 256, "more bits than a result has");
		Self(down(&Self::MOST.0, bits))
	}

	/// Whether the result `result` meets the target.
	pub fn met(&self, result: &Hash) -> bool {
		compare(&wide(result), &self.0) != Ordering::Greater
	}

	/// How much work a header of this target is: `2^256 / (target +
	/// 1)`, which is as many tries as it takes to meet it, on average.
	pub fn work(&self) -> Work {
		// `2^256` is one more than a number can be: so it is what is
		// left of the greatest number when the target and one are
		// taken from it, divided, and one more.
		let Some(divisor) = more(&self.0, &[1, 0, 0, 0]) else {
			return Work([1, 0, 0, 0]);
		};
		let left: Wide = std::array::from_fn(|at| !self.0[at]);
		let quotient = divided(&left, &divisor);
		// Of a target of nothing it is more than can be said, and is
		// the most that can.
		Work(more(&quotient, &[1, 0, 0, 0]).unwrap_or([u64::MAX; 4]))
	}
}

impl PartialOrd for Target {
	fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
		Some(self.cmp(other))
	}
}

impl Ord for Target {
	fn cmp(&self, other: &Self) -> Ordering {
		compare(&self.0, &other.0)
	}
}

/// `a + b`: nothing, if it is more than a number can be.
fn more(a: &Wide, b: &Wide) -> Option<Wide> {
	let mut sum = [0; 4];
	let mut carry = false;
	for at in 0..4 {
		let (first, over) = a[at].overflowing_add(b[at]);
		let (second, again) = first.overflowing_add(u64::from(carry));
		(sum[at], carry) = (second, over || again);
	}
	(!carry).then_some(sum)
}

/// `a - b`, if `b` is no more than `a`.
fn less(a: &Wide, b: &Wide) -> Option<Wide> {
	let mut difference = [0; 4];
	let mut borrow = false;
	for at in 0..4 {
		let (first, under) = a[at].overflowing_sub(b[at]);
		let (second, again) = first.overflowing_sub(u64::from(borrow));
		(difference[at], borrow) = (second, under || again);
	}
	(!borrow).then_some(difference)
}

/// `a / b`, what is left over lost: `b` is not nothing.
fn divided(a: &Wide, b: &Wide) -> Wide {
	// A bit of the quotient at a time, from the highest: what is left
	// is moved up a bit, the next bit of `a` comes in, and `b` is taken
	// from it where it can be.
	let (mut quotient, mut left) = ([0u64; 4], [0u64; 5]);
	let b = [b[0], b[1], b[2], b[3], 0];
	for bit in (0..256).rev() {
		left = up(&left, 1);
		left[0] |= a[bit / 64] >> (bit % 64) & 1;
		if left.iter().rev().cmp(b.iter().rev()) != Ordering::Less {
			let mut borrow = false;
			for at in 0..5 {
				let (first, under) = left[at].overflowing_sub(b[at]);
				let (second, again) = first.overflowing_sub(u64::from(borrow));
				(left[at], borrow) = (second, under || again);
			}
			quotient[bit / 64] |= 1 << (bit % 64);
		}
	}
	quotient
}

impl Work {
	/// This work and `other`: which stays at the most that can be
	/// said, if it is ever more.
	pub fn with(&self, other: &Work) -> Work {
		Work(more(&self.0, &other.0).unwrap_or([u64::MAX; 4]))
	}

	/// This work but `other`, which must be in it.
	pub fn without(&self, other: &Work) -> Work {
		Work(less(&self.0, &other.0).expect("work that's in it"))
	}

	/// Half of it, rounded down.
	pub fn half(&self) -> Work {
		Work(down(&self.0, 1))
	}

	/// The work as bytes, the first the least.
	pub fn to_bytes(&self) -> [u8; 32] {
		bytes(&self.0)
	}

	/// The work that `bytes` are.
	pub fn from_bytes(bytes: &[u8; 32]) -> Self {
		Self(wide(bytes))
	}

	/// The work rounded down to [`ROUNDED_BITS`] bits, in eight bytes: how
	/// far the bits are moved up, in the top byte, and the bits below it.
	/// As a `TIP` says a chain's work: [`Work::of_rounded`] of it is never
	/// more than the work.
	pub fn rounded(&self) -> u64 {
		let by = bits(&self.0).saturating_sub(ROUNDED_BITS);
		let kept = down(&self.0, by)[0];
		u64::from(by) << ROUNDED_BITS | kept
	}

	/// The work that `rounded` stands for ([`Work::rounded`]), or `None`
	/// if it's more than a work can be.
	pub fn of_rounded(rounded: u64) -> Option<Self> {
		let by = (rounded >> ROUNDED_BITS) as u32;
		let kept = rounded & ((1 << ROUNDED_BITS) - 1);
		if by + bits(&[kept]) > 256 {
			return None;
		}
		Some(Self(up(&[kept, 0, 0, 0], by)))
	}
}

/// The bits [`Work::rounded`] keeps.
pub const ROUNDED_BITS: u32 = 56;

impl PartialOrd for Work {
	fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
		Some(self.cmp(other))
	}
}

impl Ord for Work {
	fn cmp(&self, other: &Self) -> Ordering {
		compare(&self.0, &other.0)
	}
}

/// How many bits are after the point, in the power that a target is
/// moved by.
const POINT: u32 = 16;

/// When a chain's blocks are to be, and how its targets follow.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Schedule {
	/// How many seconds are to be between blocks.
	pub spacing: u64,
	/// How many seconds ahead halve the target, or behind double it.
	pub half_life: u64,
	/// The target of the first header after the beginning.
	pub first: Target,
	/// The greatest target that there may be.
	pub most: Target,
}

impl Schedule {
	/// The chain's: a block every ten minutes, and two days to halve
	/// or double.
	pub const fn main(first: Target, most: Target) -> Self {
		Self {
			spacing: 600,
			half_life: 2 * 24 * 3600,
			first,
			most,
		}
	}

	/// The target of the header after the one at the height `height`
	/// and of the time `time`, in a chain that began at the time
	/// `began`.
	pub fn after(&self, began: u64, height: u32, time: u64) -> Target {
		// How far behind the chain is, in seconds: less than nothing,
		// if it is ahead. Then as half-lives, with sixteen bits after
		// the point, cut toward nothing.
		let behind =
			i128::from(time) - i128::from(began) - i128::from(self.spacing) * i128::from(height);
		let power = (behind << POINT) / i128::from(self.half_life);
		// The whole half-lives, and what is after the point: which is
		// never less than nothing.
		let whole = power >> POINT;
		let part = power - (whole << POINT);
		// Two to the power of the part, by the rule's cubic, with
		// sixteen bits after the point: from one to less than two.
		let cubic =
			195_766_423_245_049 * part + 971_821_376 * part * part + 5127 * part * part * part;
		let factor = (((cubic + (1 << 47)) >> 48) + (1 << POINT)) as u64;
		// The first target times that: a number of five words.
		let mut product = [0u64; 5];
		let mut carry = 0u128;
		for (at, word) in self.first.0.iter().enumerate() {
			let whole = u128::from(*word) * u128::from(factor) + carry;
			(product[at], carry) = (whole as u64, whole >> 64);
		}
		product[4] = carry as u64;
		// And moved by the whole half-lives, less the sixteen bits.
		let by = whole - i128::from(POINT);
		let moved = match by {
			by if by <= 0 => down(&product, (-by).min(320) as u32),
			by if i128::from(bits(&product)) + by > 256 => return self.most,
			by => up(&product, by as u32),
		};
		let target = Target([moved[0], moved[1], moved[2], moved[3]]);
		// No more than the most, and never nothing.
		match moved {
			[.., over] if over != 0 => self.most,
			[0, 0, 0, 0, 0] => Target([1, 0, 0, 0]),
			_ => target.min(self.most),
		}
	}
}

#[cfg(test)]
mod tests {
	use super::{ROUNDED_BITS, Schedule, Target, Work, bits, bytes, divided, down, more, up, wide};

	/// The number that the hex digits `hex` are, the highest first.
	fn number(hex: &str) -> [u64; 4] {
		let whole = format!("{:0>64}", hex);
		std::array::from_fn(|at| u64::from_str_radix(&whole[48 - 16 * at..][..16], 16).unwrap())
	}

	#[test]
	fn target_numbers() {
		// A number is its bytes, the least first.
		let mut some = [0u8; 32];
		(some[0], some[8], some[31]) = (1, 2, 0x80);
		assert_eq!(wide(&some), [1, 2, 0, 0x80 << 56]);
		assert_eq!(bytes(&wide(&some)), some);
		assert_eq!(
			number("ff00000000000000000000000000000001"),
			[1, 0, 0xff, 0]
		);
		// Moved up and down, by words and by bits, and by nothing.
		let one = [1u64, 0, 0, 0];
		assert_eq!(up(&one, 0), one);
		assert_eq!(up(&one, 64), [0, 1, 0, 0]);
		assert_eq!(up(&one, 255), [0, 0, 0, 1 << 63]);
		assert_eq!(up(&one, 256), [0; 4]);
		assert_eq!(up(&[u64::MAX, 0, 0, 0], 4), [u64::MAX << 4, 15, 0, 0]);
		assert_eq!(down(&[0, 0, 0, 1 << 63], 255), one);
		assert_eq!(down(&[0, 1, 0, 0], 64), one);
		assert_eq!(down(&[0, 15, 0, 0], 4), [15 << 60, 0, 0, 0]);
		assert_eq!(down(&one, 1), [0; 4]);
		assert_eq!(down(&[7, 9, 0, 0], 0), [7, 9, 0, 0]);
		assert_eq!(
			(bits(&[0; 4]), bits(&one), bits(&[0, 0, 0, 1 << 63])),
			(0, 1, 256)
		);
		// Added, and divided.
		assert_eq!(more(&[u64::MAX, u64::MAX, 0, 0], &one), Some([0, 0, 1, 0]));
		assert_eq!(more(&[u64::MAX; 4], &one), None);
		assert_eq!(divided(&[100, 0, 0, 0], &[7, 0, 0, 0]), [14, 0, 0, 0]);
		assert_eq!(divided(&[0, 0, 0, 1], &[0, 1, 0, 0]), [0, 0, 1, 0]);
		assert_eq!(divided(&[u64::MAX; 4], &[u64::MAX; 4]), one);
		assert_eq!(divided(&[5, 0, 0, 0], &[u64::MAX; 4]), [0; 4]);
		let big = number("123456789abcdef0fedcba9876543210ffffffff00000000aaaaaaaa55555555");
		let by = number("fedcba98765432100f1e2d3c4b5a6978");
		assert_eq!(
			divided(&big, &by),
			number("1249249249249238eb52d08273155996")
		);
	}

	#[test]
	fn target_met() {
		// A result meets a target if it is no greater, as a number
		// whose first byte is the least.
		let target = Target::of_zeros(8);
		assert_eq!(target.to_bytes()[31], 0);
		assert_eq!(target.to_bytes()[..31], [0xff; 31]);
		let mut result = [0xff; 32];
		assert!(!target.met(&result));
		result[31] = 0;
		assert!(target.met(&result));
		result[31] = 1;
		result[..31].fill(0);
		assert!(!target.met(&result));
		assert!(Target::MOST.met(&[0xff; 32]));
		assert!(Target::of_zeros(256).met(&[0; 32]));
		assert!(!Target::of_zeros(256).met(&result));
		assert_eq!(Target::of_zeros(0), Target::MOST);
		assert_eq!(Target::from_bytes(&target.to_bytes()), target);
		assert!(Target::of_zeros(9) < target && target < Target::MOST);
	}

	#[test]
	#[should_panic(expected = "more bits than a result has")]
	fn target_too_many_zeros() {
		Target::of_zeros(257);
	}

	#[test]
	fn target_work() {
		// As many tries as it takes: one, for the target that
		// everything meets, and twice as many for each bit.
		assert_eq!(Target::MOST.work(), Work([1, 0, 0, 0]));
		assert_eq!(Target::of_zeros(1).work(), Work([2, 0, 0, 0]));
		assert_eq!(Target::of_zeros(70).work(), Work([0, 64, 0, 0]));
		assert_eq!(Target::of_zeros(256).work(), Work([u64::MAX; 4]));
		assert_eq!(
			Target([2, 0, 0, 0]).work(),
			Work(number(
				"5555555555555555555555555555555555555555555555555555555555555555"
			))
		);
		// Work is added, and the more is the greater.
		let (one, two) = (Target::of_zeros(3).work(), Target::of_zeros(5).work());
		assert_eq!(one.with(&two), Work([40, 0, 0, 0]));
		assert!(one < two && two < one.with(&two));
		assert_eq!(Work([u64::MAX; 4]).with(&one), Work([u64::MAX; 4]));
		assert_eq!(Work::from_bytes(&two.to_bytes()), two);
		assert_eq!(Work::default(), Work([0; 4]));
	}

	/// A schedule for the tests: the chain's, from a target that is
	/// met by one result in `2^32`.
	fn schedule() -> Schedule {
		Schedule::main(Target::of_zeros(32), Target::of_zeros(8))
	}

	#[test]
	fn target_follows() {
		let schedule = schedule();
		let began = 1_000_000;
		let first = schedule.first;
		// A chain that is where it is to be has the first target: the
		// header after the beginning, and any that is on time.
		assert_eq!(schedule.after(began, 0, began), first);
		assert_eq!(schedule.after(began, 144, began + 144 * 600), first);
		// Two days behind, twice the target: two days ahead, half.
		let day = 24 * 3600;
		assert_eq!(schedule.after(began, 0, began + 2 * day).0, up(&first.0, 1));
		assert_eq!(schedule.after(began, 288, began).0, down(&first.0, 1));
		assert_eq!(schedule.after(began, 0, began + 8 * day).0, up(&first.0, 4));
		// A time before the beginning's is as far ahead as it says.
		assert_eq!(
			schedule.after(began, 0, began - 2 * day).0,
			down(&first.0, 1)
		);
		// Between, by the cubic: a day behind is the square root of
		// two, near enough, and the target goes up as time goes by.
		let mut before = first;
		for hours in 1..48 {
			let target = schedule.after(began, 0, began + 3600 * hours);
			assert!(target > before, "hour {}", hours);
			before = target;
		}
		// A second is too little to move it by a part in `2^16`, cut
		// toward nothing.
		assert_eq!(schedule.after(began, 0, began + 1), first);
		assert_eq!(schedule.after(began, 1, began + 599), first);
		// And as the rule is reckoned with whole numbers of any size,
		// apart from this: a height, how long after the beginning,
		// and the target.
		let reckoned: [(u32, i64, &str); 8] = [
			(
				0,
				86400,
				"16a01fffffffffffffffffffffffffffffffffffffffffffffffffffe",
			),
			(
				0,
				3,
				"10000fffffffffffffffffffffffffffffffffffffffffffffffffffe",
			),
			(
				5,
				12345,
				"109ccfffffffffffffffffffffffffffffffffffffffffffffffffffe",
			),
			(
				1000,
				599000,
				"fefa7fffffffffffffffffffffffffffffffffffffffffffffffffff",
			),
			(
				77,
				1000000,
				"2ddf5fffffffffffffffffffffffffffffffffffffffffffffffffffd2",
			),
			(
				0,
				-86400,
				"b500ffffffffffffffffffffffffffffffffffffffffffffffffffff",
			),
			(
				3000,
				1,
				"2ff19fffffffffffffffffffffffffffffffffffffffffffffffff",
			),
			(
				0,
				4000000,
				"8ddb7fffffffffffffffffffffffffffffffffffffffffffffffffff722480",
			),
		];
		for (height, later, target) in reckoned {
			let time = (10_000_000 + later) as u64;
			assert_eq!(
				schedule.after(10_000_000, height, time).0,
				number(target),
				"{} {}",
				height,
				later
			);
		}
	}

	#[test]
	fn work_without_work_in_it() {
		let a = Work([5, u64::MAX, 7, 1]);
		let b = Work([6, 2, 0, 0]);
		assert_eq!(a.with(&b).without(&b), a);
		assert_eq!(a.without(&a), Work::default());
		assert_eq!(a.without(&b), Work([u64::MAX, u64::MAX - 3, 7, 1]));
	}

	#[test]
	#[should_panic(expected = "work that's in it")]
	fn work_without_more_than_it() {
		Work([5, 0, 0, 0]).without(&Work([0, 1, 0, 0]));
	}

	#[test]
	fn work_rounded() {
		// Small work is kept whole.
		for words in [[0, 0, 0, 0], [1, 0, 0, 0], [(1 << 56) - 1, 0, 0, 0]] {
			let work = Work(words);
			assert_eq!(work.rounded(), words[0]);
			assert_eq!(Work::of_rounded(work.rounded()), Some(work));
		}
		// More is cut to its top 56 bits: never more than it was, and less
		// by less than a bit of them.
		let mut rng = 0x1234_5678_9abc_def0u64;
		let mut next = || {
			rng ^= rng << 13;
			rng ^= rng >> 7;
			rng ^= rng << 17;
			rng
		};
		for _ in 0..1000 {
			let size = next() % 257;
			let words = down(&[next(), next(), next(), next()], 256 - size as u32);
			let work = Work(words);
			let back = Work::of_rounded(work.rounded()).unwrap();
			assert!(back <= work, "{work:?}");
			let by = bits(&words).saturating_sub(ROUNDED_BITS);
			let step = Work(up(&[1, 0, 0, 0], by));
			assert!(work < back.with(&step) || back.with(&step) == Work([u64::MAX; 4]));
		}
		let most = Work([u64::MAX; 4]);
		assert_eq!(most.rounded(), 200 << 56 | ((1 << 56) - 1));
		assert_eq!(
			Work::of_rounded(most.rounded()),
			Some(Work(up(&[(1 << 56) - 1, 0, 0, 0], 200)))
		);
		// Rounded, the more work stays no less.
		assert!(Work([0, 0, 1, 0]).rounded() > Work([u64::MAX, u64::MAX, 0, 0]).rounded());
		// Moved past the top isn't a work.
		assert_eq!(Work::of_rounded(201 << 56 | ((1 << 55) + 1)), None);
		assert!(Work::of_rounded(201 << 56 | ((1 << 55) - 1)).is_some());
		assert_eq!(Work::of_rounded(u64::MAX), None);
	}

	#[test]
	fn target_bounds() {
		// Never more than the most, however far behind: and never
		// nothing, however far ahead.
		let schedule = schedule();
		let began = 1 << 40;
		assert_eq!(
			schedule.after(began, 0, began + 25 * 2 * 24 * 3600),
			schedule.most
		);
		assert_eq!(
			schedule.after(began, 0, began + 23 * 2 * 24 * 3600).0,
			up(&schedule.first.0, 23)
		);
		assert_eq!(schedule.after(began, 0, u64::MAX), schedule.most);
		assert_eq!(schedule.after(0, u32::MAX, 0), Target([1, 0, 0, 0]));
		assert_eq!(schedule.after(began, 288 * 223, began).0, [1, 0, 0, 0]);
		assert_eq!(schedule.after(began, 288 * 224, began).0, [1, 0, 0, 0]);
		// A first target that is the most stays so when behind.
		let easy = Schedule::main(Target::MOST, Target::MOST);
		assert_eq!(easy.after(began, 0, began + 600), Target::MOST);
		assert_eq!(easy.after(began, 0, began + 10 * 24 * 3600), Target::MOST);
		assert!(easy.after(began, 10, began) < Target::MOST);
	}
}
