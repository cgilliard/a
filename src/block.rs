//! The root of a block's proof: the one row that holds all of it to how far
//! the chain has come ([`crate::reach`]), before the block and after. The
//! table states the hashes of the two as its public values, and asks itself
//! for them. As the reference has it, but for names and the set of what's
//! signed, which we haven't.
//!
//! From how far the chain had come, which the prover gives and the first
//! hash is of:
//!
//! - **the logic** begins as a block of the next height does
//!   ([`Registers::begin`]): with what such a block is given, at the next
//!   position. The row sends the first registers of the logic's thread
//!   ([`crate::items`]) and receives the last: with no transaction in hand,
//!   and as much made as spent and given. A block past the last has no
//!   coins to begin with, and holds nothing.
//! - **the state** begins at the root the chain had, and has done to it
//!   what the items asked: the row begins the state's thread
//!   ([`crate::change`]) and receives where it ends.
//! - **the header before the block's** goes on from the header the chain
//!   held, states the hash this proof begins from, and was worked, among the
//!   pairs of its height: what its work was done on is hashed here from those
//!   and the rest of it, which the prover gives; the seed from that and its
//!   nonce; and its id from that, the nonce, and the hash of what its work
//!   mixed, which the work's tables say ([`crate::worked`]).
//!
//! How far the chain has come with the block is then the next height, the
//! position the logic left, the root the state was left with, and that
//! header's id: of which the second hash is. Whether the header's work meets
//! its target, and its time, a node sees from the headers.
//!
//! # Part way through
//!
//! A block too large for one proof is proven in parts ([`crate::reach`]).
//! Its first is rooted here, but where it ends is the prover's to say, by a
//! mark: if the block doesn't end here, nothing is held of the logic's last
//! registers, and the second hash stated is of how far the block has come
//! ([`Within`]), not the chain.
//!
//! [`ASKS`] compressions, asked of the hashing table. The row allocates
//! nothing.

use crate::ask::{COMPRESSION, LOGIC, MIXED, REACH, STATE};
use crate::blake3::{CHUNK_END, CHUNK_START, KEYED_HASH, ROOT};
use crate::bus::{Bus, Gathered, Part, Silent};
use crate::circuit::{Circuit, Concrete, Ctx, Source, Sum, Symbolic};
use crate::coins::ERAS;
use crate::compression::{Call, Compressions};
use crate::domain::{Domain, Hash};
use crate::field::F;
use crate::header::Header;
use crate::logic::Registers;
use crate::reach::{self, Reach, Within};
use crate::work::{MIX, Params};

/// The flags of a hash's first block, of its last, and of one that's both.
pub(crate) const FIRST: u32 = KEYED_HASH | CHUNK_START;
pub(crate) const LAST: u32 = KEYED_HASH | CHUNK_END | ROOT;
pub(crate) const ALONE: u32 = FIRST | LAST;

/// The heads of the compressions the row asks for: the length hashed of the
/// block, and the flags.
pub(crate) const HEADS: [(u32, u32); 6] = [
	(64, FIRST),
	(12, LAST),
	(32, LAST),
	(64, ALONE),
	(64, LAST),
	(64, KEYED_HASH),
];
pub(crate) const FIRST_64: usize = 0;
pub(crate) const LAST_12: usize = 1;
const LAST_32: usize = 2;
const ALONE_64: usize = 3;
pub(crate) const LAST_64: usize = 4;
pub(crate) const MIDDLE_64: usize = 5;

/// The domains the row hashes in, as the first words of their keys.
const KEYS: [Domain; 6] = [
	Domain::Reach,
	Domain::HeaderWork,
	Domain::WorkSeed,
	Domain::WorkMix,
	Domain::Header,
	Domain::Within,
];

/// How many compressions the row asks for.
pub const ASKS: usize = 15;

/// How many runs of heights a table of the work can be of: the main
/// network's six.
pub const AGES: usize = 6;

/// Where the words of the row are: all of them the prover's to give.
pub mod at {
	use crate::reach::WORDS;

	/// How far the chain had come.
	pub const CAME: usize = 0;
	/// Its hash, and the first block's.
	pub const BEGIN_HALF: usize = CAME + WORDS;
	pub const BEGIN: usize = BEGIN_HALF + 8;
	/// The logic's last registers ([`crate::items::said`]).
	pub const LAST: usize = BEGIN + 8;
	/// The state's thread's kind and how many changes it ends after; and its
	/// kind and nothing, where it begins.
	pub const STATE_KIND: usize = LAST + 38;
	pub const CHANGES: usize = STATE_KIND + 1;
	pub const STATE_BEGINS: usize = CHANGES + 1;
	/// The logic's kind; its first item's number and what came before it.
	pub const LOGIC_KIND: usize = STATE_BEGINS + 2;
	pub const OPENS: usize = LOGIC_KIND + 1;
	/// What the block is given.
	pub const COINS: usize = OPENS + 2;
	/// Of the header before the block's: the rest's hash and its nonce; what
	/// its work was done on, and that hash's first block's; the seed.
	pub const REST: usize = COINS + 2;
	pub const NONCE: usize = REST + 8;
	pub const WORK_HALF: usize = NONCE + 8;
	pub const WORK: usize = WORK_HALF + 8;
	pub const SEED: usize = WORK + 8;
	/// What was mixed: its kind and the pairs picked among; the mix; its
	/// hash, and its first block's; the id's first block's.
	pub const MIXED_KIND: usize = SEED + 8;
	pub const MASK: usize = MIXED_KIND + 1;
	pub const MIX: usize = MASK + 1;
	pub const MIX_HALF: usize = MIX + 32;
	pub const MIXED: usize = MIX_HALF + 8;
	pub const ID_HALF: usize = MIXED + 8;
	/// How far the chain has come with the block: its tip is the id.
	pub const AFTER: usize = ID_HALF + 8;
	pub const END_HALF: usize = AFTER + WORDS;
	pub const END: usize = END_HALF + 8;
	/// The kind of what the row asks of itself.
	pub const REACH_KIND: usize = END + 8;
	/// The compressions' heads, three words each, and the keys' first words.
	pub const HEADS: usize = REACH_KIND + 1;
	pub const KEYS: usize = HEADS + 3 * super::HEADS.len();
	/// Which era of coins the block is of, and how far it is from its ends.
	pub const ERAS: usize = KEYS + super::KEYS.len();
	pub const ERA_GAPS: usize = ERAS + super::ERAS.len();
	/// Which age of the work's table the header before is of, likewise.
	pub const AGES: usize = ERA_GAPS + 2;
	pub const AGE_GAPS: usize = AGES + super::AGES;
	/// Whether the block ends here: all ones, or nothing. If it doesn't,
	/// how far the block has come, hashed: the chaining values between, and
	/// the hash. And the second hash stated: how far the chain has come, or
	/// that.
	pub const CLOSES: usize = AGE_GAPS + 2;
	pub const WITHIN_CVS: usize = CLOSES + 1;
	pub const WITHIN: usize = WITHIN_CVS + 24;
	pub const SAID: usize = WITHIN + 8;
	pub const FREE: usize = SAID + 8;
}

/// Where the logic's registers are within the words of a list
/// ([`crate::items::said`]).
mod reg {
	pub const ID: usize = 2;
	pub const BODY: usize = 10;
	pub const KEY: usize = 18;
	pub const FIRST: usize = 26;
	pub const NEXT: usize = 28;
	pub const SPENT: usize = 30;
	pub const MADE: usize = 34;
}

/// The words of what's fixed in the row: the kinds of its lists, and the
/// heads and keys of its hashes.
fn fixed() -> impl Iterator<Item = (usize, u32)> {
	let heads = HEADS.iter().enumerate().flat_map(|(at, (len, flags))| {
		[COMPRESSION, *len, *flags]
			.into_iter()
			.enumerate()
			.map(move |(word, value)| (at::HEADS + 3 * at + word, value))
	});
	let keys = KEYS
		.iter()
		.enumerate()
		.map(|(at, domain)| (at::KEYS + at, *domain as u32));
	let kinds = [
		(at::STATE_KIND, STATE),
		(at::STATE_BEGINS, STATE),
		(at::STATE_BEGINS + 1, 0),
		(at::LOGIC_KIND, LOGIC),
		(at::OPENS, 0),
		(at::OPENS + 1, 4),
		(at::MIXED_KIND, MIXED),
		(at::REACH_KIND, REACH),
	];
	kinds.into_iter().chain(heads).chain(keys)
}

/// The runs of heights of the ages of `params`'s table, and the mask of
/// each: a run a year, until the table is at its most.
fn ages(params: &Params) -> [(u32, u32, u32); AGES] {
	let count = (params.log_most - params.log_items + 1) as usize;
	assert!(count <= AGES, "more ages than there's room for");
	std::array::from_fn(|age| {
		let first = age as u32 * params.epoch;
		let last = match age + 1 == count {
			true => u32::MAX,
			false => first + params.epoch - 1,
		};
		match age < count {
			true => (first, last, params.mask_at(first)),
			false => (1, 0, 0),
		}
	})
}

/// That the word `at` of the row is `value`.
pub(crate) fn fix<C: Ctx>(c: &mut C, words: &[C::V], at: usize, value: u32) {
	let value = c.constant(value);
	let differs = c.xor(&words[at], &value);
	c.zero(&differs);
}

/// That `a` and `b` are the same.
pub(crate) fn same<C: Ctx>(c: &mut C, a: &[C::V], b: &[C::V]) {
	for (a, b) in a.iter().zip(b) {
		let differs = c.xor(a, b);
		c.zero(&differs);
	}
}

/// That `a + b` is `sum`, with nothing carried out of the top.
fn added<C: Ctx>(c: &mut C, a: &C::V, b: &C::V, sum: &C::V) {
	let (made, carries) = c.carried(a, b);
	let differs = c.xor(&made, sum);
	c.zero(&differs);
	let (top, one) = (c.rotr(&carries, 31), c.constant(1));
	let out = c.and(&top, &one);
	c.zero(&out);
}

/// Which of the runs of heights `runs` (the first and the last of each)
/// `value` is in: `masks` are the prover's, one set for that run, and `gaps`
/// how far `value` is above its first and below its last. A run whose last
/// is less than its first is none. Gives what's chosen of each of `of`, a
/// value for each run.
fn era<C: Ctx, const N: usize, const K: usize>(
	c: &mut C,
	words: &[C::V],
	(masks, gaps): (usize, usize),
	value: &C::V,
	runs: [(u32, u32); N],
	of: [[u32; N]; K],
) -> [C::V; K] {
	let masks = &words[masks..masks + N];
	let mut all = c.constant(0);
	for (at, mask) in masks.iter().enumerate() {
		let turned = c.rotr(mask, 1);
		let uneven = c.xor(mask, &turned);
		c.zero(&uneven);
		for other in &masks[at + 1..] {
			c.disjoint(mask, other);
		}
		all = c.xor(&all, mask);
		if runs[at].1 < runs[at].0 {
			c.zero(mask);
		}
	}
	let ones = c.constant(!0);
	let differs = c.xor(&all, &ones);
	c.zero(&differs);
	let mut chosen = |values: [u32; N]| {
		let mut sum = c.constant(0);
		for (mask, value) in masks.iter().zip(values) {
			let value = c.constant(value);
			let part = c.and(mask, &value);
			sum = c.xor(&sum, &part);
		}
		sum
	};
	let first = chosen(runs.map(|run| run.0));
	let last = chosen(runs.map(|run| run.1));
	let values = of.map(&mut chosen);
	added(c, &first, &words[gaps], value);
	added(c, value, &words[gaps + 1], &last);
	values
}

/// Asks for one compression: of the head `head`, with the chaining value
/// `cv` and the block `block`, given as `given`.
pub(crate) fn compress<V, B: Bus<V>>(
	bus: &mut B,
	head: &[V],
	cv: [Part<V>; 2],
	block: [Part<V>; 4],
	given: &[V],
) {
	let [a, b] = cv;
	let [d, e, f, g] = block;
	let (low, high) = given.split_at(4);
	bus.send(&[Some(head), a, b, d, e, f, g, Some(low), Some(high)]);
}

/// The row: its constraints and its lists.
fn row<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B, params: &Params) {
	let w: [C::V; at::FREE] = std::array::from_fn(|_| c.free());
	for (at, value) in fixed() {
		fix(c, &w, at, value);
	}
	let words = |at: usize, count: usize| -> &[C::V] { &w[at..at + count] };
	let head = |which: usize| words(at::HEADS + 3 * which, 3);
	let key = |which: usize| -> [Part<C::V>; 2] { [Some(words(at::KEYS + which, 1)), None] };
	let halves = |at: usize| -> [Part<C::V>; 2] { [Some(words(at, 4)), Some(words(at + 4, 4))] };
	let fours = |at: usize| -> [Part<C::V>; 4] {
		std::array::from_fn(|four| Some(words(at + 4 * four, 4)))
	};
	// How far the chain had come, hashed.
	let came = at::CAME;
	compress(
		bus,
		head(FIRST_64),
		key(0),
		fours(came),
		words(at::BEGIN_HALF, 8),
	);
	let rest = [Some(words(came + 16, 3)), None, None, None];
	compress(
		bus,
		head(LAST_12),
		halves(at::BEGIN_HALF),
		rest,
		words(at::BEGIN, 8),
	);
	// The logic: from what a block of the next height begins with, to where
	// it's whole and as much is made as was spent and given.
	let height = &w[at::AFTER];
	let one = c.constant(1);
	added(c, &w[came], &one, height);
	let runs = ERAS.map(|(first, last, _)| (first, last));
	let coins = ERAS.map(|(.., units)| units);
	let given = era(
		c,
		&w,
		(at::ERAS, at::ERA_GAPS),
		height,
		runs,
		[
			coins.map(|units| units as u32),
			coins.map(|units| (units >> 32) as u32),
		],
	);
	same(c, words(at::COINS, 2), &given);
	let logic = Some(words(at::LOGIC_KIND, 1));
	let next = Some(words(came + 1, 2));
	bus.send(&[
		logic,
		Some(words(at::OPENS, 2)),
		None,
		None,
		None,
		None,
		None,
		None,
		next,
		next,
		Some(words(at::COINS, 2)),
		None,
	]);
	let last = |of: usize, count: usize| Some(words(at::LAST + of, count));
	bus.receive(&[
		logic,
		last(0, 2),
		last(reg::ID, 4),
		last(reg::ID + 4, 4),
		last(reg::BODY, 4),
		last(reg::BODY + 4, 4),
		last(reg::KEY, 4),
		last(reg::KEY + 4, 4),
		last(reg::FIRST, 2),
		last(reg::NEXT, 2),
		last(reg::SPENT, 4),
		last(reg::MADE, 4),
	]);
	// Where the block ends: whole, and as much made as spent and given. Part
	// way through it, the logic is as the items left it.
	let closes = &w[at::CLOSES];
	mask(c, closes);
	same_if(
		c,
		closes,
		words(at::LAST + reg::BODY, 8),
		words(at::LAST + reg::ID, 8),
	);
	same_if(
		c,
		closes,
		words(at::LAST + reg::MADE, 4),
		words(at::LAST + reg::SPENT, 4),
	);
	same_if(
		c,
		closes,
		words(at::AFTER + 1, 2),
		words(at::LAST + reg::NEXT, 2),
	);
	// The state: from the root the chain had, to the one the changes leave.
	let [low, high] = halves(came + 3);
	bus.send(&[Some(words(at::STATE_BEGINS, 2)), low, high]);
	let [low, high] = halves(at::AFTER + 3);
	bus.receive(&[Some(words(at::STATE_KIND, 2)), low, high]);
	// The header before the block's: what its work was done on, the seed.
	let [tip_low, tip_high] = halves(came + 11);
	let [begin_low, begin_high] = halves(at::BEGIN);
	let block = [tip_low, tip_high, begin_low, begin_high];
	compress(bus, head(FIRST_64), key(1), block, words(at::WORK_HALF, 8));
	let [low, high] = halves(at::REST);
	compress(
		bus,
		head(LAST_32),
		halves(at::WORK_HALF),
		[low, high, None, None],
		words(at::WORK, 8),
	);
	let [work_low, work_high] = halves(at::WORK);
	let [nonce_low, nonce_high] = halves(at::NONCE);
	let opened = [work_low, work_high, nonce_low, nonce_high];
	compress(bus, head(ALONE_64), key(2), opened, words(at::SEED, 8));
	// What was mixed from that seed, among which pairs: the pairs of the
	// header's height.
	let ages = ages(params);
	let runs = ages.map(|(first, last, _)| (first, last));
	let [mask] = era(
		c,
		&w,
		(at::AGES, at::AGE_GAPS),
		&w[came],
		runs,
		[ages.map(|age| age.2)],
	);
	same(c, words(at::MASK, 1), &[mask]);
	let [low, high] = halves(at::SEED);
	let mix = fours(at::MIX);
	let more = fours(at::MIX + 16);
	bus.receive(&[
		Some(words(at::MIXED_KIND, 2)),
		low,
		high,
		mix[0],
		mix[1],
		mix[2],
		mix[3],
		more[0],
		more[1],
		more[2],
		more[3],
	]);
	// The mix's hash: and so the header's id, the tip after.
	compress(bus, head(FIRST_64), key(3), mix, words(at::MIX_HALF, 8));
	compress(
		bus,
		head(LAST_64),
		halves(at::MIX_HALF),
		more,
		words(at::MIXED, 8),
	);
	compress(bus, head(FIRST_64), key(4), opened, words(at::ID_HALF, 8));
	let [low, high] = halves(at::MIXED);
	compress(
		bus,
		head(LAST_32),
		halves(at::ID_HALF),
		[low, high, None, None],
		words(at::AFTER + 11, 8),
	);
	// How far the chain has come, hashed: and the two hashes stated.
	compress(
		bus,
		head(FIRST_64),
		key(0),
		fours(at::AFTER),
		words(at::END_HALF, 8),
	);
	let rest = [Some(words(at::AFTER + 16, 3)), None, None, None];
	compress(
		bus,
		head(LAST_12),
		halves(at::END_HALF),
		rest,
		words(at::END, 8),
	);
	// Or how far the block has come, hashed: and which of the two is stated.
	within(
		bus,
		&w,
		ROOT_LAID,
		(key(5), head(FIRST_64), head(MIDDLE_64), head(LAST_64)),
	);
	said(c, &w, (at::END, at::WITHIN, at::SAID), closes);
	let [begin_low, begin_high] = halves(at::BEGIN);
	let [said_low, said_high] = halves(at::SAID);
	bus.receive(&[
		Some(words(at::REACH_KIND, 1)),
		begin_low,
		begin_high,
		said_low,
		said_high,
	]);
}

/// That `mask` is all ones or nothing.
pub(crate) fn mask<C: Ctx>(c: &mut C, mask: &C::V) {
	let turned = c.rotr(mask, 1);
	let uneven = c.xor(mask, &turned);
	c.zero(&uneven);
}

/// That `a` and `b` are the same, where `mask` is all ones.
pub(crate) fn same_if<C: Ctx>(c: &mut C, mask: &C::V, a: &[C::V], b: &[C::V]) {
	for (a, b) in a.iter().zip(b) {
		let differs = c.xor(a, b);
		let seen = c.and(&differs, mask);
		c.zero(&seen);
	}
}

/// Where a row has the words of how far the block has come
/// ([`crate::reach::Within`]), and where the hash of them goes: the chaining
/// values between, and the hash.
#[derive(Clone, Copy)]
pub(crate) struct Laid {
	pub registers: usize,
	pub height: usize,
	pub changes: usize,
	pub state: usize,
	pub tip: usize,
	pub cvs: usize,
	pub hash: usize,
}

/// What a hash of how far the block has come is asked with: the key, and
/// the heads of its first, middle and last compressions.
pub(crate) type Hashing<'a, V> = ([Part<'a, V>; 2], &'a [V], &'a [V], &'a [V]);

/// Asks for the hash of how far the block has come, of the words of `w`
/// that `laid` says, of the key and heads `hashing` gives.
pub(crate) fn within<'a, V, B: Bus<V>>(
	bus: &mut B,
	w: &'a [V],
	laid: Laid,
	(key, first, middle, last): Hashing<'a, V>,
) {
	let words = |at: usize, count: usize| -> &[V] { &w[at..at + count] };
	let four = |at: usize| Some(words(at, 4));
	let regs = laid.registers;
	let cv = |which: usize| -> [Part<V>; 2] {
		let at = laid.cvs + 8 * which;
		[Some(words(at, 4)), Some(words(at + 4, 4))]
	};
	let blocks = [
		[four(regs), four(regs + 4), four(regs + 8), four(regs + 12)],
		[
			four(regs + 16),
			four(regs + 20),
			four(regs + 24),
			four(regs + 28),
		],
		[
			four(regs + 32),
			Some(words(regs + 36, 2)),
			Some(words(laid.height, 1)),
			Some(words(laid.changes, 1)),
		],
		[
			four(laid.state),
			four(laid.state + 4),
			four(laid.tip),
			four(laid.tip + 4),
		],
	];
	for (which, block) in blocks.into_iter().enumerate() {
		let (from, head) = match which {
			0 => (key, first),
			3 => (cv(2), last),
			_ => (cv(which - 1), middle),
		};
		let to = match which {
			3 => words(laid.hash, 8),
			_ => words(laid.cvs + 8 * which, 8),
		};
		compress(bus, head, from, block, to);
	}
}

/// The words of how far the block has come, hashed into the row `w` at the
/// places `laid` says, with the heads and key `hashed` takes: and the hash.
pub(crate) fn within_hashed<const N: usize>(
	w: &mut [u32; N],
	within: &Within,
	laid: Laid,
	hashed: &mut impl FnMut(&mut [u32; N], [u32; 8], [u32; 16], (u32, u32), usize) -> [u32; 8],
) -> [u32; 8] {
	let mut cv = [0; 8];
	cv[0] = Domain::Within as u32;
	for (which, part) in within.words().as_chunks::<16>().0.iter().enumerate() {
		let (head, to) = match which {
			0 => (HEADS[FIRST_64], laid.cvs),
			3 => (HEADS[LAST_64], laid.hash),
			_ => (HEADS[MIDDLE_64], laid.cvs + 8 * which),
		};
		cv = hashed(w, cv, *part, head, to);
	}
	cv
}

/// That what's stated after, at `said`, is how far the chain has come (at
/// `end`) where `closes` is all ones, and how far the block has come (at
/// `within`) where it's nothing.
pub(crate) fn said<C: Ctx>(
	c: &mut C,
	w: &[C::V],
	(end, within, said): (usize, usize, usize),
	closes: &C::V,
) {
	for at in 0..8 {
		let (end, within) = (&w[end + at], &w[within + at]);
		let differs = c.xor(end, within);
		let chosen = c.and(&differs, closes);
		let chosen = c.xor(within, &chosen);
		let differs = c.xor(&w[said + at], &chosen);
		c.zero(&differs);
	}
}

/// Where the root has how far the block has come.
const ROOT_LAID: Laid = Laid {
	registers: at::LAST,
	height: at::AFTER,
	changes: at::CHANGES,
	state: at::AFTER + 3,
	tip: at::AFTER + 11,
	cvs: at::WITHIN_CVS,
	hash: at::WITHIN,
};

/// How many words a root states: the two hashes.
pub const PUBLIC: usize = 16;

/// The circuit of the root, for work as `params` has it.
pub fn circuit(params: &Params) -> Circuit {
	let mut symbolic = Symbolic::new();
	let mut gathered = Gathered::default();
	row(&mut symbolic, &mut gathered, params);
	gathered.put(&mut symbolic);
	let public = (0..4).map(|at| Sum::of(Source::Public, 4 * at, 4));
	let list = std::iter::once(Sum::constant(F(REACH.into()))).chain(public);
	symbolic.send_public(list.collect());
	symbolic.finish(0, PUBLIC)
}

/// The words of `hash`, four bytes to a word.
pub(crate) fn words_of(hash: &Hash) -> [u32; 8] {
	let (fours, _) = hash.as_chunks::<4>();
	std::array::from_fn(|at| u32::from_le_bytes(fours[at]))
}

/// What the root of a block's proof is given.
pub struct Given<'a> {
	/// How far the chain had come.
	pub came: &'a Reach,
	/// The header before the block's.
	pub header: &'a Header,
	/// What its work mixed: the mask of the pairs, and the mix
	/// ([`crate::worked::Work::push`]).
	pub mixed: (u32, &'a [u32; MIX]),
	/// The logic's last registers, and their number.
	pub last: (u32, &'a Registers),
	/// How many changes there were, and the state's root they left.
	pub changed: (u32, &'a Hash),
	/// Whether the block ends here: if not, the second hash stated is of how
	/// far the block has come ([`Within`]).
	pub closes: bool,
}

/// The root's row, made: the words the prover gives, and the two hashes
/// stated.
#[derive(Clone, Copy, Debug)]
pub struct Root {
	pub free: [u32; at::FREE],
	pub public: [u32; PUBLIC],
}

impl Default for Root {
	fn default() -> Self {
		Self {
			free: [0; at::FREE],
			public: [0; PUBLIC],
		}
	}
}

/// The root's row, for work as `params` has it, of what it's `given`: its
/// hashes asked of `asked`. However wrong what it's given, a row is made:
/// it then doesn't hold.
pub fn root(params: &Params, given: &Given, asked: &mut Compressions) -> Root {
	let mut w = [0; at::FREE];
	for (at, value) in fixed() {
		w[at] = value;
	}
	let mut hashed = |w: &mut [u32; at::FREE],
	                  cv: [u32; 8],
	                  block: [u32; 16],
	                  (len, flags): (u32, u32),
	                  at: usize| {
		let given = asked.push(Call {
			cv,
			block,
			len,
			flags,
			counter: 0,
		});
		w[at..at + 8].copy_from_slice(&given);
		given
	};
	let key = |domain: Domain| -> [u32; 8] {
		std::array::from_fn(|at| if at == 0 { domain as u32 } else { 0 })
	};
	let block = |parts: &[&[u32]]| -> [u32; 16] {
		let mut block = [0; 16];
		let mut at = 0;
		for part in parts {
			block[at..at + part.len()].copy_from_slice(part);
			at += part.len();
		}
		block
	};
	// How far the chain had come.
	let came = given.came.words();
	w[at::CAME..at::CAME + reach::WORDS].copy_from_slice(&came);
	let half = hashed(
		&mut w,
		key(Domain::Reach),
		block(&[&came[..16]]),
		HEADS[FIRST_64],
		at::BEGIN_HALF,
	);
	let begin = hashed(
		&mut w,
		half,
		block(&[&came[16..]]),
		HEADS[LAST_12],
		at::BEGIN,
	);
	// The logic.
	let height = given.came.height.wrapping_add(1);
	let (number, last) = given.last;
	w[at::LAST..at::LAST + 38].copy_from_slice(&crate::items::register_words(number, last));
	let era = ERAS
		.iter()
		.position(|(first, last, _)| (*first..=*last).contains(&height));
	if let Some(era) = era {
		let (first, last, units) = ERAS[era];
		w[at::ERAS + era] = !0;
		w[at::ERA_GAPS..at::ERA_GAPS + 2].copy_from_slice(&[height - first, last - height]);
		w[at::COINS..at::COINS + 2].copy_from_slice(&[units as u32, (units >> 32) as u32]);
	}
	// The state.
	let (changes, state) = given.changed;
	w[at::CHANGES] = changes;
	// The header before.
	let header = given.header;
	let (rest, nonce) = (words_of(&header.rest()), words_of(&header.nonce));
	w[at::REST..at::REST + 8].copy_from_slice(&rest);
	w[at::NONCE..at::NONCE + 8].copy_from_slice(&nonce);
	let half = hashed(
		&mut w,
		key(Domain::HeaderWork),
		block(&[&came[11..], &begin]),
		HEADS[FIRST_64],
		at::WORK_HALF,
	);
	let work = hashed(&mut w, half, block(&[&rest]), HEADS[LAST_32], at::WORK);
	hashed(
		&mut w,
		key(Domain::WorkSeed),
		block(&[&work, &nonce]),
		HEADS[ALONE_64],
		at::SEED,
	);
	let (mask, mix) = given.mixed;
	w[at::MASK] = mask;
	w[at::MIX..at::MIX + MIX].copy_from_slice(mix);
	// The first age begins at nothing, and the last has no end.
	let came = given.came.height;
	let ages = ages(params);
	let age = ages
		.iter()
		.position(|(first, last, _)| (*first..=*last).contains(&came));
	let age = age.expect("every height is of an age");
	let (first, last, _) = ages[age];
	w[at::AGES + age] = !0;
	w[at::AGE_GAPS..at::AGE_GAPS + 2].copy_from_slice(&[came - first, last - came]);
	let half = hashed(
		&mut w,
		key(Domain::WorkMix),
		block(&[&mix[..16]]),
		HEADS[FIRST_64],
		at::MIX_HALF,
	);
	let mixed = hashed(
		&mut w,
		half,
		block(&[&mix[16..]]),
		HEADS[LAST_64],
		at::MIXED,
	);
	let half = hashed(
		&mut w,
		key(Domain::Header),
		block(&[&work, &nonce]),
		HEADS[FIRST_64],
		at::ID_HALF,
	);
	// How far the chain has come with the block.
	let mut after = [0; reach::WORDS];
	after[0] = height;
	after[1..3].copy_from_slice(&w[at::LAST + reg::NEXT..at::LAST + reg::NEXT + 2]);
	after[3..11].copy_from_slice(&words_of(state));
	w[at::AFTER..at::AFTER + reach::WORDS].copy_from_slice(&after);
	let id = hashed(
		&mut w,
		half,
		block(&[&mixed]),
		HEADS[LAST_32],
		at::AFTER + 11,
	);
	after[11..].copy_from_slice(&id);
	let half = hashed(
		&mut w,
		key(Domain::Reach),
		block(&[&after[..16]]),
		HEADS[FIRST_64],
		at::END_HALF,
	);
	let end = hashed(
		&mut w,
		half,
		block(&[&after[16..]]),
		HEADS[LAST_12],
		at::END,
	);
	// Or how far the block has come.
	let mut tip = [0; 32];
	for (four, word) in tip.as_chunks_mut::<4>().0.iter_mut().zip(id) {
		*four = word.to_le_bytes();
	}
	let within = Within {
		height,
		number,
		registers: *given.last.1,
		changes,
		state: *state,
		tip,
	};
	let cv = within_hashed(&mut w, &within, ROOT_LAID, &mut hashed);
	let said = match given.closes {
		true => end,
		false => cv,
	};
	w[at::CLOSES] = if given.closes { !0 } else { 0 };
	w[at::SAID..at::SAID + 8].copy_from_slice(&said);
	let mut public = [0; PUBLIC];
	public[..8].copy_from_slice(&begin);
	public[8..].copy_from_slice(&said);
	Root { free: w, public }
}

/// The words a root states, of the hashes of how far the chain had come
/// and has come.
pub fn stated(before: &Hash, after: &Hash) -> [u32; PUBLIC] {
	let mut public = [0; PUBLIC];
	public[..8].copy_from_slice(&words_of(before));
	public[8..].copy_from_slice(&words_of(after));
	public
}

/// Into `out`, the root's table, of the circuit `circuit` is (for work as
/// `params` has it): one row.
pub fn rows(root: &Root, params: &Params, circuit: &Circuit, out: &mut [u32]) {
	assert!(out.len() == 1 << circuit.log_cols, "rows of another number");
	let mut concrete = Concrete::new(out, &root.free, &[], &[], &root.public);
	row(&mut concrete, &mut Silent, params);
	concrete.finish();
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::circuit::{Table, balanced};
	use crate::coins::{COIN, LAST_BLOCK};
	use crate::compression;
	use crate::domain;
	use crate::network::DEV;
	use crate::test_support::{FuzzRng, allocations_during};
	use crate::transaction::{Draft, Signed, Transaction, output};
	use crate::work;
	use std::sync::OnceLock;

	/// Work that's quick: and its table's three ages, every ten blocks.
	const SMALL: Params = Params {
		steps: 5,
		reads: 3,
		log_items: 6,
		log_most: 8,
		epoch: 10,
		log_cache: 6,
	};

	fn circuits() -> &'static [Circuit; 3] {
		static MADE: OnceLock<[Circuit; 3]> = OnceLock::new();
		MADE.get_or_init(|| [circuit(&SMALL), compression::circuit(), others()])
	}

	/// The sizes of the elements of the lists the root sends and receives.
	const LOGIC_PARTS: [usize; 12] = [1, 2, 4, 4, 4, 4, 4, 4, 2, 2, 4, 4];
	const STATE_PARTS: [usize; 3] = [2, 4, 4];
	const MIXED_PARTS: [usize; 11] = [2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4];

	/// A table that stands for the rest of a block's: its one row receives
	/// the logic's first registers and sends its last, receives the state's
	/// first root and sends its last, and sends what the work mixed.
	fn others() -> Circuit {
		let mut symbolic = Symbolic::new();
		let first = symbolic.free();
		for _ in 1..OTHERS {
			symbolic.free();
		}
		let mut at = symbolic.place(&first);
		let mut layout = |sizes: &[usize]| -> Vec<Sum> {
			let list = sizes.iter().map(|count| {
				let sum = Sum::of(Source::Row, at, *count);
				at += count;
				sum
			});
			list.collect()
		};
		let (begins, ends) = (layout(&LOGIC_PARTS), layout(&LOGIC_PARTS));
		let (from, to) = (layout(&STATE_PARTS), layout(&STATE_PARTS));
		let mixed = layout(&MIXED_PARTS);
		symbolic.receive(begins);
		symbolic.send(ends);
		symbolic.receive(from);
		symbolic.send(to);
		symbolic.send(mixed);
		symbolic.finish(0, 0)
	}

	const OTHERS: usize = 2 * 39 + 2 * 10 + 42;

	/// Its row: the logic from `begin` to `end` (the number the last has),
	/// the state from `from` to `to` after `changes`, and `mixed` from the
	/// seed `seed`.
	fn other(
		logic: (&Registers, (u32, &Registers)),
		state: (&Hash, (u32, &Hash)),
		seed: &[u32; 8],
		mixed: (u32, &[u32; MIX]),
	) -> Vec<u32> {
		let mut words = vec![LOGIC];
		words.extend(crate::items::register_words(0, logic.0));
		words.push(LOGIC);
		words.extend(crate::items::register_words(logic.1.0, logic.1.1));
		words.extend([STATE, 0]);
		words.extend(words_of(state.0));
		words.extend([STATE, state.1.0]);
		words.extend(words_of(state.1.1));
		words.extend([MIXED, mixed.0]);
		words.extend(seed);
		words.extend(mixed.1);
		words.resize(1 << circuits()[2].log_cols, 0);
		words
	}

	const A: [u8; 32] = *b"one key, its halves not the same";

	/// A block of a reward alone, after `came`, with the header before it
	/// worked as `came` says: what its root is given, and what stands for the
	/// rest of its tables.
	struct Block {
		came: Reach,
		header: Header,
		mix: [u32; MIX],
		begin: Registers,
		end: Registers,
		root: Hash,
	}

	fn block(came: Reach) -> Block {
		let header = Header {
			before: came.tip,
			height: came.height,
			time: 1000,
			body: [5; 32],
			state: came.state,
			statement: came.hash(),
			aux: [6; 32],
			mix: [0; 32],
			nonce: [7; 32],
		};
		let mask = SMALL.mask_at(came.height);
		let seed = work::seed(&header.work(), &header.nonce);
		let mix = work::mixing(SMALL.reads, mask, &seed, |index| work::item(&SMALL, index));
		let mut bytes = [0u8; 128];
		for (four, word) in bytes.as_chunks_mut::<4>().0.iter_mut().zip(mix) {
			*four = word.to_le_bytes();
		}
		let header = Header {
			mix: domain::hash(Domain::WorkMix, &[&bytes]),
			..header
		};
		let begin = Registers::begin(came.height + 1, came.next).unwrap();
		let mut end = begin;
		let units = crate::coins::new_coins(came.height + 1).unwrap();
		let reward = Draft::new(&[], &[output(&A, units, &[1; 16])]).unwrap();
		let reward = Signed::without_checking(Transaction::read(reward.as_bytes()).unwrap());
		end.transaction(&DEV, &reward, |_| ()).unwrap();
		assert_eq!(end.end(), Ok(came.next + 1));
		Block {
			came,
			header,
			mix,
			begin,
			end,
			root: [8; 32],
		}
	}

	fn came() -> Reach {
		Reach {
			height: 14,
			next: (1 << 32) + 3,
			state: [3; 32],
			tip: std::array::from_fn(|at| at as u8),
		}
	}

	impl Block {
		fn given(&self) -> Given<'_> {
			Given {
				came: &self.came,
				header: &self.header,
				mixed: (SMALL.mask_at(self.came.height), &self.mix),
				last: (1, &self.end),
				changed: (1, &self.root),
				closes: true,
			}
		}

		/// How far the chain has come with the block.
		fn after(&self) -> Reach {
			Reach {
				height: self.came.height + 1,
				next: self.end.next,
				state: self.root,
				tip: self.header.id(),
			}
		}

		fn other(&self) -> Vec<u32> {
			let seed = work::seed(&self.header.work(), &self.header.nonce);
			let mask = SMALL.mask_at(self.came.height);
			other(
				(&self.begin, (1, &self.end)),
				(&self.came.state, (1, &self.root)),
				&seed,
				(mask, &self.mix),
			)
		}
	}

	/// The root's table, of the row `free` and what it states.
	fn made(root: &Root) -> Vec<u32> {
		let mut words = vec![0; 1 << circuits()[0].log_cols];
		rows(root, &SMALL, &circuits()[0], &mut words);
		words
	}

	fn hashed(asked: &Compressions) -> Vec<u32> {
		let circuit = &circuits()[1];
		let mut words = vec![0; (1 << circuit.log_cols) << asked.log_rows()];
		asked.rows(circuit, &mut words);
		words
	}

	/// Whether the root's row, of `free` stating `public`, holds, and is
	/// balanced with the hashes asked and `other`.
	fn holds(root: &Root, asked: &Compressions, other: &[u32]) -> bool {
		let (words, done) = (made(root), hashed(asked));
		let [circuit, hashing, others] = circuits();
		let root = Table {
			circuit,
			words: &words,
			program: &[],
			public: &root.public,
		};
		let tables = [
			root,
			Table {
				circuit: hashing,
				words: &done,
				program: &[],
				public: &[],
			},
			Table {
				circuit: others,
				words: other,
				program: &[],
				public: &[],
			},
		];
		tables[0].broken().is_none() && balanced(&tables)
	}

	fn rooted(block: &Block) -> (Root, Compressions) {
		let mut asked = Compressions::with_room(ASKS);
		let root = root(&SMALL, &block.given(), &mut asked);
		(root, asked)
	}

	#[test]
	fn the_circuit() {
		let circuit = &circuits()[0];
		assert_eq!((circuit.log_cols, circuit.constraints.len()), (9, 162));
		assert_eq!(
			(
				circuit.sends.len(),
				circuit.receives.len(),
				circuit.public_sends.len()
			),
			(17, 4, 1)
		);
		assert_eq!((circuit.public_words, circuit.program_cols), (PUBLIC, 0));
		assert!(circuit.muls.is_empty());
	}

	#[test]
	fn a_block_of_a_reward_alone() {
		// The two hashes stated are how far the chain had come and has come;
		// the work hashed is the header's, and its id the tip after.
		let block = block(came());
		let (root, asked) = rooted(&block);
		assert_eq!(asked.len(), ASKS);
		assert_eq!(
			root.public,
			stated(&block.came.hash(), &block.after().hash())
		);
		assert_eq!(
			root.free[at::WORK..at::WORK + 8],
			words_of(&block.header.work())
		);
		assert_eq!(
			root.free[at::AFTER + 11..at::AFTER + 19],
			words_of(&block.header.id())
		);
		assert!(holds(&root, &asked, &block.other()));
		// Stating anything else, it isn't balanced.
		for at in [0, 15] {
			let mut other = Root {
				free: root.free,
				public: root.public,
			};
			other.public[at] ^= 1;
			assert!(!holds(&other, &asked, &block.other()));
		}
		// Nor with the rest of the block other than it is.
		let mut wrong = block.other();
		for at in [
			1 + 28,
			39 + 34,
			2 * 39 + 3,
			2 * 39 + 10 + 5,
			OTHERS - 1,
			2 * 39 + 20 + 1,
		] {
			let was = wrong[at];
			wrong[at] ^= 1;
			assert!(!holds(&root, &asked, &wrong), "word {at}");
			wrong[at] = was;
		}
	}

	#[test]
	fn the_header_before_is_the_one_the_chain_states() {
		// A header that names another before it, or states another hash, has
		// another id: the chain after hasn't its tip.
		let block = block(came());
		for header in [
			Header {
				before: [9; 32],
				..block.header
			},
			Header {
				statement: [9; 32],
				..block.header
			},
		] {
			let other = Block {
				header,
				..super::tests::block(came())
			};
			let (root, _) = rooted(&other);
			assert_ne!(
				root.free[at::AFTER + 11..at::AFTER + 19],
				words_of(&header.id())
			);
			assert_ne!(root.public, stated(&came().hash(), &other.after().hash()));
		}
	}

	#[test]
	fn the_coins_of_each_era() {
		// What a block is given, at the ends of each era: and past the last,
		// or with a height that goes round, no block holds.
		for (first, last, units) in ERAS {
			for height in [first, last] {
				let block = block(Reach {
					height: height - 1,
					..came()
				});
				let (root, asked) = rooted(&block);
				assert_eq!(
					root.free[at::COINS..at::COINS + 2],
					[units as u32, (units >> 32) as u32]
				);
				assert!(holds(&root, &asked, &block.other()), "{height}");
			}
		}
		let mut far = block(came());
		for height in [LAST_BLOCK, u32::MAX] {
			far.came.height = height;
			let (root, _) = rooted(&far);
			let words = made(&root);
			let table = Table {
				circuit: &circuits()[0],
				words: &words,
				program: &[],
				public: &root.public,
			};
			assert!(table.broken().is_some(), "{height}");
		}
		assert_eq!(ERAS[0].2, 1500 * COIN);
	}

	#[test]
	fn the_pairs_of_each_age() {
		// The mask of the header's height: at the ends of each age, and in
		// the last, which has no end.
		for height in [0, 9, 10, 19, 20, 1000] {
			let block = block(Reach { height, ..came() });
			let (root, asked) = rooted(&block);
			assert_eq!(root.free[at::MASK], SMALL.mask_at(height));
			assert!(holds(&root, &asked, &block.other()), "{height}");
		}
		assert_eq!(
			ages(&work::Params::MAIN)[5],
			(5 * 52_560, u32::MAX, (1 << 28) - 1)
		);
		assert_eq!(ages(&SMALL)[3], (1, 0, 0));
	}

	/// Whether the root's row, with `change` made to its words, holds.
	fn forced(change: impl Fn(&mut [u32; at::FREE])) -> bool {
		forced_where(true, change)
	}

	/// The same, of a root that ends the block if `closes`.
	fn forced_where(closes: bool, change: impl Fn(&mut [u32; at::FREE])) -> bool {
		let block = block(came());
		let given = Given {
			closes,
			..block.given()
		};
		let mut root = root(&SMALL, &given, &mut Compressions::with_room(ASKS));
		change(&mut root.free);
		let words = made(&root);
		let table = Table {
			circuit: &circuits()[0],
			words: &words,
			program: &[],
			public: &root.public,
		};
		table.broken().is_none()
	}

	#[test]
	fn a_row_that_breaks_a_rule_doesnt_hold() {
		assert!(forced(|_| {}));
		// A block that isn't whole at the end, or makes other than it spent
		// and was given.
		assert!(!forced(|w| w[at::LAST + reg::BODY + 3] ^= 1));
		assert!(!forced(|w| w[at::LAST + reg::MADE] ^= 1));
		// Given other coins than its height's.
		assert!(!forced(|w| w[at::COINS + 1] ^= 1));
		// Of another height, or the next position other than the logic left.
		assert!(!forced(|w| w[at::AFTER] ^= 1));
		assert!(!forced(|w| w[at::AFTER + 1] ^= 1));
		// Its era or age not the one its height is in: or none, or two.
		assert!(!forced(|w| w[at::ERAS + 1] = !0));
		assert!(!forced(|w| w[at::ERAS] = 0));
		assert!(!forced(|w| w[at::ERAS] = 1));
		assert!(!forced(|w| w[at::ERA_GAPS] += 1));
		assert!(!forced(|w| w[at::AGES] = !0));
		assert!(!forced(|w| w[at::AGES + 1] = 0));
		assert!(!forced(|w| w[at::AGE_GAPS + 1] -= 1));
		assert!(!forced(|w| w[at::AGES + 3] = !0));
		assert!(!forced(|w| w[at::MASK] ^= 1));
		// A kind of list, a head or a key of a hash, that isn't what it is.
		for (at, _) in fixed() {
			assert!(!forced(|w| w[at] ^= 1), "word {at}");
		}
		// Said not to end the block, or neither to nor not to; or stating
		// other than it says.
		assert!(!forced(|w| w[at::CLOSES] = 0));
		assert!(!forced(|w| w[at::CLOSES] = 1));
		assert!(!forced(|w| w[at::SAID + 7] ^= 1));
	}

	#[test]
	fn part_way_the_end_is_nothing_held() {
		// A root that doesn't end the block holds nothing of its last
		// registers: but it must say which it is, and state that.
		assert!(forced_where(false, |_| {}));
		assert!(forced_where(false, |w| w[at::LAST + reg::BODY + 3] ^= 1));
		assert!(forced_where(false, |w| w[at::LAST + reg::MADE] ^= 1));
		assert!(forced_where(false, |w| w[at::AFTER + 1] ^= 1));
		assert!(!forced_where(false, |w| w[at::CLOSES] = !0));
		assert!(!forced_where(false, |w| w[at::CLOSES] = 1 << 31));
		assert!(!forced_where(false, |w| w[at::SAID] ^= 1));
		// The rest of what it holds, it holds as one that ends.
		assert!(!forced_where(false, |w| w[at::COINS + 1] ^= 1));
		assert!(!forced_where(false, |w| w[at::AFTER] ^= 1));
	}

	#[test]
	fn a_block_part_way() {
		// The first part of a block, ending in a transaction: what it states
		// after is how far the block has come, of the logic as it was left,
		// the state, the height and the header's id.
		let mut open = block(came()).begin;
		open.head(&DEV, &[7; 32]).unwrap();
		let part = Block {
			end: open,
			..block(came())
		};
		let mut asked = Compressions::with_room(ASKS);
		let given = Given {
			closes: false,
			..part.given()
		};
		let made = root(&SMALL, &given, &mut asked);
		assert_eq!(asked.len(), ASKS);
		let within = Within {
			height: came().height + 1,
			number: 1,
			registers: open,
			changes: 1,
			state: part.root,
			tip: part.header.id(),
		};
		assert_eq!(made.public, stated(&came().hash(), &within.hash()));
		assert!(holds(&made, &asked, &part.other()));
		// Said to end the block there, it doesn't hold: nor does one that
		// ends with the transaction whole, said not to, state the reach.
		let (closed, asked) = rooted(&part);
		assert!(!holds(&closed, &asked, &part.other()));
		let whole = block(came());
		let mut asked = Compressions::with_room(ASKS);
		let given = Given {
			closes: false,
			..whole.given()
		};
		let made = root(&SMALL, &given, &mut asked);
		assert_ne!(made.public, stated(&came().hash(), &whole.after().hash()));
		assert!(holds(&made, &asked, &whole.other()));
		let mut stating = made;
		stating.public = stated(&came().hash(), &whole.after().hash());
		assert!(!holds(&stating, &asked, &whole.other()));
	}

	/// What the root's row says, of `root`, each list as bytes.
	fn lists(root: &Root) -> Vec<Vec<[u8; F::BYTES]>> {
		let words = made(root);
		let table = Table {
			circuit: &circuits()[0],
			words: &words,
			program: &[],
			public: &root.public,
		};
		let (sent, received) = table.traffic();
		sent.iter()
			.chain(&received)
			.map(|list| list.iter().map(|e| e.to_bytes()).collect())
			.collect()
	}

	#[test]
	fn nothing_of_a_row_can_be_changed() {
		// A bit of any word the prover gives, changed: the row doesn't hold,
		// or what it says isn't what it was.
		let block = block(came());
		let (root, _) = rooted(&block);
		let before = lists(&root);
		let mut rng = FuzzRng::new(7);
		for word in 0..at::FREE {
			let mut changed = Root {
				free: root.free,
				public: root.public,
			};
			changed.free[word] ^= 1 << rng.below(32);
			let words = made(&changed);
			let table = Table {
				circuit: &circuits()[0],
				words: &words,
				program: &[],
				public: &changed.public,
			};
			assert!(
				table.broken().is_some() || lists(&changed) != before,
				"word {word}"
			);
		}
	}

	#[test]
	fn nothing_allocates() {
		let block = block(came());
		let mut asked = Compressions::with_room(ASKS);
		let mut words = vec![0; 1 << circuits()[0].log_cols];
		let given = block.given();
		let n = allocations_during(|| {
			let root = root(&SMALL, &given, &mut asked);
			rows(&root, &SMALL, &circuits()[0], &mut words);
		});
		assert_eq!(n, 0);
	}

	#[test]
	#[should_panic(expected = "rows of another number")]
	fn rows_of_another_number() {
		let (root, _) = rooted(&block(came()));
		rows(&root, &SMALL, &circuits()[0], &mut [0; 8]);
	}

	#[test]
	#[should_panic(expected = "more ages than there's room for")]
	fn more_ages_than_there_is_room_for() {
		ages(&Params {
			log_most: 12,
			..SMALL
		});
	}
}
