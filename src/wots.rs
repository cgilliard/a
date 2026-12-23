//! The WOTS+ keys of signatures, as a table: each of a signature's 68
//! chains taken from where the signature has it to its end, and the ends
//! hashed as one, to the key that the layer's tree has as a leaf
//! ([`crate::sphincs`], our parameter set). It's done for whoever asks
//! ([`crate::ask`]), and asks in its turn: every hash is the compression
//! table's to make ([`crate::compression`]).
//!
//! (A chain here is a WOTS+ hash chain, a part of a signature: three hashes
//! from a secret to a chain's end.)
//!
//! # The rows of a key
//!
//! Four rows a chain, and one more: 273. A chain's rows are its three steps
//! and one that takes its end. A chain's digit says where the signature has
//! it: the rows before do nothing, the row at the digit has the
//! signature's value, and each row after it has what the row before was
//! given. A digit of three has no step, and the signature's value is the
//! end.
//!
//! The ends are hashed as FIPS 205 has it, all 1,088 bytes as one keyed
//! BLAKE3 hash: four ends to a block, so the row that takes the end of each
//! fourth chain asks for a compression of the four. Those of the first 64
//! chains are a chunk, and of the last four a second (its counter one);
//! the last row asks for the parent of the two, the root.
//!
//! So a key is a compression for each step its digits leave, 102 of them on
//! average and at most 201, and 18 for its ends.
//!
//! # What holds a row to its place
//!
//! There's no program: whoever proves says where a key's rows begin and
//! end, and a row is held by the row before.
//!
//! - **Which row of a chain.** A word of one bit, at the bottom in the
//!   first row and eight places up each row after, so it's where it was
//!   after four: at the bottom the chain begins, at the top its end is
//!   taken.
//! - **Which chain, and which row of it.** Counts: one more chain where one
//!   begins, and one more row where none does. The last row is where the
//!   count of chains is 68.
//! - **The digit.** The message as it's signed, its first byte highest, and
//!   the checksum after it: moved up by a digit where each chain after the
//!   first begins, so the chain's digit is the top two bits. A row is in
//!   use from the row whose number in its chain is the digit, and not
//!   before; and once it is, to the chain's end.
//! - **The checksum.** What each of the first 64 digits is short of three,
//!   added up: at the last row it's what the checksum was given as.
//! - **The ends.** A block of four, each end put in its place by the low
//!   two bits of the chain's count. Each hash of four goes on from what the
//!   one before gave, but the first of each chunk, which is from the key.
//!
//! The last row receives the list that says the key: the key pair's place
//! (its layer, tree and leaf), the public seed, what was signed, and the
//! key the ends come to. What a signature *is*, the value each chain is
//! entered with, is said nowhere: any values come to some key, and it's
//! for whoever asked to find it the right one.
//!
//! # A row that's not in use
//!
//! It asks for nothing and says nothing: what it would ask or say is made
//! nothing by its saying it's not in use.
//!
//! # Memory
//!
//! The circuit is made once, as the node starts. The rows a proof needs are
//! gathered into room taken once ([`Wots::with_room`]), and made into the
//! caller's memory, divided among the prover's threads ([`crate::par`]):
//! each row needs only its own words and those the row before is given.
//! After setup, nothing allocates.

use crate::ask::{self, COMPRESSION, WOTS};
use crate::blake3::{CHUNK_END, CHUNK_START, KEYED_HASH, PARENT, ROOT};
use crate::circuit::{Circuit, Concrete, Ctx, Source, Sum, Symbolic};
use crate::compression::{Call, Compressions};
use crate::field::F;
use crate::par;

/// How many chains a key has: 64 digits of the message and 4 of the
/// checksum, each of two bits.
pub const CHAINS: usize = 68;
const DIGITS: usize = 64;
/// A chain's last step, and the most a digit is.
const END: u32 = 3;
/// How many rows a key has.
pub const ROWS: usize = 4 * CHAINS + 1;

/// The flags of a hash of one block that's all there is.
const ALONE: u32 = KEYED_HASH | CHUNK_START | CHUNK_END | ROOT;
/// What the type of a key's hash is in the first word of its label: the
/// type is that word's second byte ([`crate::sphincs`]).
const KEY_TYPE: u32 = 1 << 8;

/// Where the words are that the prover gives, all at the start of a row in
/// this order: of them, what the row after reads.
mod at {
	/// Masks, each all ones or nothing: whether the row is in use, is a
	/// key's first, is its last, has a step to do (or for the row that
	/// takes an end, always), and asks for the hash of the first chunk's
	/// last block.
	pub const ON: usize = 0;
	pub const FIRST: usize = 1;
	pub const LAST: usize = 2;
	pub const ACTIVE: usize = 3;
	pub const CLOSES: usize = 4;
	/// Whether the row begins a chain, takes its end, is of a chain of the
	/// checksum, and the low two bits of the chain's count: each held to
	/// what it says.
	pub const BEGINS: usize = 5;
	pub const ENDS: usize = 6;
	pub const LATE: usize = 7;
	pub const B0: usize = 8;
	pub const B1: usize = 9;
	/// Whether the row asks for a hash of four ends; whether a row of the
	/// key did before it; and whether one asked for the first chunk's
	/// last.
	pub const BLOCKS: usize = 10;
	pub const OPENED: usize = 11;
	pub const CLOSED: usize = 12;
	pub const MASKS: usize = 13;
	/// The bit for which row of its chain, the chain's count, and the row's.
	pub const STEP: usize = 13;
	pub const CHAIN: usize = 14;
	pub const COUNT: usize = 15;
	/// The public seed, four words; the first word of the key pair's label,
	/// and the tree; and the message, four words, as the compression has
	/// it.
	pub const SEED: usize = 16;
	pub const BASE: usize = 20;
	pub const TREE: usize = 21;
	pub const MESSAGE: usize = 22;
	/// The checksum as it's given, in the top byte; the digits still to
	/// come, five words, the first highest; and what the digits so far are
	/// short of three.
	pub const CLAIMED: usize = 26;
	pub const LEFT: usize = 27;
	pub const SUM: usize = 32;
	/// The block of four ends so far; what the last hash of four gave;
	/// and what the first chunk gave.
	pub const ACC: usize = 33;
	pub const RUN: usize = 49;
	pub const SAVED: usize = 57;
	/// The chain's value at the row, four words.
	pub const NODE: usize = 65;
	/// What's asked of the compression table: the kind, the length, the
	/// flags and the counter; the chaining value, the block, and what's
	/// given.
	pub const HEAD: usize = 69;
	pub const CV: usize = 73;
	pub const BLOCK: usize = 81;
	pub const GIVEN: usize = 97;
	pub const FREE: usize = 105;
}

/// What a row computes, as it is run: the first word of the list it
/// receives, whose words are one after another.
struct Row<V> {
	said: V,
}

/// A row, written once.
fn row<C: Ctx>(c: &mut C) -> Row<C::V> {
	let free: [C::V; at::FREE] = std::array::from_fn(|_| c.free());
	let w = |at: usize| free[at].clone();
	let (on, first, last, active, closes) = (
		w(at::ON),
		w(at::FIRST),
		w(at::LAST),
		w(at::ACTIVE),
		w(at::CLOSES),
	);
	let (begins, ends, late, b0, b1) = (
		w(at::BEGINS),
		w(at::ENDS),
		w(at::LATE),
		w(at::B0),
		w(at::B1),
	);
	let (blocks, opened, closed) = (w(at::BLOCKS), w(at::OPENED), w(at::CLOSED));
	let (step, chain, count) = (w(at::STEP), w(at::CHAIN), w(at::COUNT));
	let (base, tree, claimed, sum) = (w(at::BASE), w(at::TREE), w(at::CLAIMED), w(at::SUM));
	let words = |from: usize, count: usize| &free[from..from + count];
	let (seed, message, left) = (
		words(at::SEED, 4),
		words(at::MESSAGE, 4),
		words(at::LEFT, 5),
	);
	let (acc, run, saved) = (words(at::ACC, 16), words(at::RUN, 8), words(at::SAVED, 8));
	let (node, head, cv) = (words(at::NODE, 4), words(at::HEAD, 4), words(at::CV, 8));
	let (block, given) = (words(at::BLOCK, 16), words(at::GIVEN, 8));

	let before = |c: &mut C, at: usize| c.of(Source::Before, at);
	let (ones, one, three) = (c.constant(!0), c.constant(1), c.constant(END));
	let not = |c: &mut C, mask: &C::V| c.xor(mask, &ones);
	// That `word` is `to_be` where `mask` is set.
	let held = |c: &mut C, word: &C::V, to_be: &C::V, mask: &C::V| {
		let differs = c.xor(word, to_be);
		c.disjoint(&differs, mask);
	};
	let same = |c: &mut C, word: &C::V, at: usize, mask: &C::V| {
		let was = c.of(Source::Before, at);
		held(c, word, &was, mask);
	};

	// Each mask is one bit in every place. A row not in use is none of the
	// things a row may be.
	for mask in &free[..at::MASKS] {
		let turned = c.rotr(mask, 1);
		let uneven = c.xor(mask, &turned);
		c.zero(&uneven);
	}
	let off = not(c, &on);
	for word in [
		&first, &last, &active, &closes, &opened, &closed, &step, &chain, &count,
	] {
		c.disjoint(word, &off);
	}
	// A row in use that isn't a key's first goes on from the row before:
	// which is in use, and isn't a key's last.
	let goes = c.xor(&on, &first);
	let before_on = before(c, at::ON);
	let before_off = not(c, &before_on);
	c.disjoint(&goes, &before_off);
	let before_last = before(c, at::LAST);
	c.disjoint(&goes, &before_last);

	// Which row of its chain: one bit, at the bottom in a key's first row,
	// and eight places up each row. At the bottom the chain begins; at the
	// bit 24 its end is taken.
	held(c, &step, &one, &first);
	let was = before(c, at::STEP);
	let moved = c.rotr(&was, 24);
	held(c, &step, &moved, &goes);
	held(c, &begins, &step, &one);
	let high = c.rotr(&step, 24);
	held(c, &ends, &high, &one);
	// Which chain: nothing at first, and one more where a chain begins. Its
	// bit 6 is whether it's of the checksum; its low two bits, where its end
	// goes in a block.
	let begun = c.and(&begins, &one);
	let was = before(c, at::CHAIN);
	let next = c.add(&was, &begun);
	held(c, &chain, &next, &goes);
	c.disjoint(&chain, &first);
	let sixth = c.rotr(&chain, 6);
	held(c, &late, &sixth, &one);
	held(c, &b0, &chain, &one);
	let second = c.rotr(&chain, 1);
	held(c, &b1, &second, &one);
	// Which row of the chain, as a number: nothing where it begins.
	let within = c.xor(&on, &begins);
	let was = before(c, at::COUNT);
	let next = c.add(&was, &one);
	held(c, &count, &next, &within);
	c.disjoint(&count, &begins);
	// The last row begins the chain after the last, and comes after a row
	// that asks for a hash of four ends.
	let chains = c.constant(CHAINS as u32);
	held(c, &chain, &chains, &last);
	let not_begins = not(c, &begins);
	c.disjoint(&last, &not_begins);
	let before_blocks = before(c, at::BLOCKS);
	let before_no_blocks = not(c, &before_blocks);
	c.disjoint(&last, &before_no_blocks);

	// The same key pair, seed, message and checksum all through a key.
	let whole = (at::SEED..at::SEED + 4).chain(at::MESSAGE..at::MESSAGE + 4);
	for at in whole.chain([at::BASE, at::TREE, at::CLAIMED]) {
		same(c, &free[at], at, &goes);
	}

	// The digits to come: at first, the message with its first byte highest
	// in each word, and the checksum. Within a chain as they were, and where
	// one begins after the first, up by a digit: each word's top two bits
	// gone, and the next word's coming in at the bottom.
	let (odd, even) = (c.constant(0xff00_ff00), c.constant(0x00ff_00ff));
	for (word, own) in message.iter().enumerate() {
		let turned = c.rotr(own, 8);
		let a = c.and(&turned, &odd);
		let turned = c.rotr(own, 24);
		let b = c.and(&turned, &even);
		let swapped = c.xor(&a, &b);
		held(c, &left[word], &swapped, &first);
	}
	held(c, &left[4], &claimed, &first);
	let moves = c.xor(&begins, &first);
	let upper = c.constant(!END);
	let moves_upper = c.and(&moves, &upper);
	let moves_lower = c.xor(&moves, &moves_upper);
	for (word, own) in left.iter().enumerate() {
		same(c, own, at::LEFT + word, &within);
		let was = before(c, at::LEFT + word);
		let turned = c.rotr(&was, 30);
		held(c, own, &turned, &moves_upper);
		match word {
			4 => c.disjoint(own, &moves_lower),
			_ => {
				let below = before(c, at::LEFT + word + 1);
				let turned = c.rotr(&below, 30);
				held(c, own, &turned, &moves_lower);
			}
		}
	}
	// The chain's digit, in the low two bits.
	let digit = c.rotr(&left[0], 30);

	// A row has a step from the row whose number is the chain's digit. Once
	// it has, so has every row to the chain's end; the row that takes the
	// end always has, and the last row never.
	c.disjoint(&active, &last);
	let idle = not(c, &active);
	c.disjoint(&ends, &idle);
	let before_active = before(c, at::ACTIVE);
	let both = c.and(&active, &before_active);
	held(c, &before_active, &both, &within);
	let on_from = c.and(&both, &within);
	let entered = c.xor(&active, &on_from);
	let entered_digit = c.and(&entered, &three);
	held(c, &count, &digit, &entered_digit);

	// What the first 64 digits are short of three, added up where each
	// chain begins: at the last row, what the checksum was given as.
	let checks = c.and(&begins, &late);
	let counted = c.xor(&begins, &checks);
	let counted = c.and(&counted, &three);
	let short = c.xor(&digit, &three);
	let short = c.and(&counted, &short);
	let was = before(c, at::SUM);
	let next = c.add(&was, &short);
	held(c, &sum, &next, &goes);
	held(c, &sum, &short, &first);
	let top = c.rotr(&sum, 8);
	held(c, &top, &claimed, &last);

	// The value: the signature's where the chain is entered, what the row
	// before was given where it goes on, and nothing where there's no step.
	for (word, own) in node.iter().enumerate() {
		same(c, own, at::GIVEN + word, &on_from);
		c.disjoint(own, &idle);
	}

	// Which rows ask for a hash of four ends: those that take the end of a
	// chain whose low two bits are both set. Where each end goes in the
	// block.
	let ends_odd = c.and(&ends, &b0);
	let ends_high = c.and(&ends, &b1);
	let fourth = c.and(&ends_odd, &b1);
	let differs = c.xor(&blocks, &fourth);
	c.zero(&differs);
	let second = c.xor(&ends_odd, &blocks);
	let third = c.xor(&ends_high, &blocks);
	let firsts = c.xor(&ends, &ends_odd);
	let firsts = c.xor(&firsts, &ends_high);
	let firsts = c.xor(&firsts, &blocks);
	for (place, writes) in [firsts, second, third, blocks.clone()].iter().enumerate() {
		let keeps = c.xor(&goes, writes);
		for (word, value) in node.iter().enumerate() {
			let own = &acc[4 * place + word];
			same(c, own, at::ACC + 4 * place + word, &keeps);
			held(c, own, value, writes);
			c.disjoint(own, &first);
		}
	}
	// The first chunk's last block is the end of the chain 63's.
	let no_blocks = not(c, &blocks);
	c.disjoint(&closes, &no_blocks);
	let closing = c.constant(63);
	held(c, &chain, &closing, &closes);
	// Whether a row before, in the key, asked for a hash of four ends, and
	// whether for the first chunk's last.
	for (own, was, by) in [
		(&opened, at::OPENED, at::BLOCKS),
		(&closed, at::CLOSED, at::CLOSES),
	] {
		let (was, by) = (before(c, was), before(c, by));
		let both = c.and(&was, &by);
		let either = c.xor(&was, &by);
		let either = c.xor(&either, &both);
		held(c, own, &either, &goes);
		c.disjoint(own, &first);
	}
	// The hash of the second chunk's block is after the first chunk's last.
	let late_blocks = c.and(&late, &blocks);
	let not_closed = not(c, &closed);
	c.disjoint(&late_blocks, &not_closed);
	// What the last hash of four gave, and what the first chunk did.
	let before_closes = before(c, at::CLOSES);
	let after_blocks = c.and(&goes, &before_blocks);
	let after_close = c.and(&goes, &before_closes);
	let keeps_run = c.xor(&goes, &after_blocks);
	let keeps_saved = c.xor(&goes, &after_close);
	for word in 0..8 {
		same(c, &run[word], at::GIVEN + word, &after_blocks);
		same(c, &run[word], at::RUN + word, &keeps_run);
		c.disjoint(&run[word], &first);
		same(c, &saved[word], at::GIVEN + word, &after_close);
		same(c, &saved[word], at::SAVED + word, &keeps_saved);
		c.disjoint(&saved[word], &first);
	}

	// What's asked. A step hashes the value at the chain and the step. A
	// hash of four ends begins a chunk from the key if it's the key's first,
	// or of the second chunk, and otherwise goes on from the hash before:
	// the first chunk's last ends it, and the second chunk is all one. The
	// last row hashes the two chunks' outcomes as their parent, from the key.
	let not_late = not(c, &late);
	let goes_on = c.and(&opened, &not_late);
	let not_goes_on = not(c, &goes_on);
	let starts = c.and(&blocks, &not_goes_on);
	let finishes = c.xor(&closes, &late_blocks);
	let steps = c.xor(&active, &ends);
	let keyed = c.xor(&starts, &last);
	let running = c.xor(&blocks, &starts);
	let asks = c.xor(&steps, &blocks);
	let asks = c.xor(&asks, &last);
	let asks_not = not(c, &asks);
	let key_type = c.constant(KEY_TYPE);
	let key_base = c.xor(&base, &key_type);
	let nothing = c.constant(0);
	let label = [&base, &tree, &chain, &count];
	let key_label = [&key_base, &tree, &nothing, &nothing];
	for word in 0..8 {
		let (at_step, at_key) = match word {
			0..4 => (&seed[word], &seed[word]),
			_ => (label[word - 4], key_label[word - 4]),
		};
		held(c, &cv[word], at_step, &steps);
		held(c, &cv[word], at_key, &keyed);
		held(c, &cv[word], &run[word], &running);
		c.disjoint(&cv[word], &asks_not);
	}
	for word in 0..16 {
		match word {
			0..4 => held(c, &block[word], &node[word], &steps),
			_ => c.disjoint(&block[word], &steps),
		}
		held(c, &block[word], &acc[word], &blocks);
		let parent = match word {
			0..8 => saved[word].clone(),
			_ => before(c, at::GIVEN + word - 8),
		};
		held(c, &block[word], &parent, &last);
		c.disjoint(&block[word], &asks_not);
	}
	for word in given {
		c.disjoint(word, &asks_not);
	}
	let masked = |c: &mut C, mask: &C::V, value: u32| {
		let value = c.constant(value);
		c.and(mask, &value)
	};
	let kind = masked(c, &asks, COMPRESSION);
	let long = c.xor(&blocks, &last);
	let (short_len, long_len) = (masked(c, &steps, 16), masked(c, &long, 64));
	let len = c.xor(&short_len, &long_len);
	let mut flags = masked(c, &steps, ALONE);
	for (mask, flag) in [
		(&blocks, KEYED_HASH),
		(&starts, CHUNK_START),
		(&finishes, CHUNK_END),
		(&last, KEYED_HASH | PARENT | ROOT),
	] {
		let part = masked(c, mask, flag);
		flags = c.xor(&flags, &part);
	}
	let counter = c.and(&late_blocks, &one);
	for (own, to_be) in head.iter().zip([kind, len, flags, counter]) {
		let differs = c.xor(own, &to_be);
		c.zero(&differs);
	}

	// And what the last row says: each word of it, or nothing.
	let said = masked(c, &last, WOTS);
	for word in [&base, &tree].into_iter().chain(seed).chain(message) {
		c.and(&last, word);
	}
	for word in &given[..4] {
		c.and(&last, word);
	}
	Row { said }
}

/// The table's circuit. Allocates: made once.
pub fn circuit() -> Circuit {
	let mut symbolic = Symbolic::new();
	let made = row(&mut symbolic);
	let four = |word: usize| Sum::of(Source::Row, word, 4);
	let cv = [0, 4].map(|word| four(at::CV + word));
	let block = [0, 4, 8, 12].map(|word| four(at::BLOCK + word));
	let given = [0, 4].map(|word| four(at::GIVEN + word));
	symbolic.send(ask::compression(four(at::HEAD), cv, block, given));
	let said = symbolic.place(&made.said);
	let head = Sum::of(Source::Row, said, 3);
	symbolic.receive(ask::wots(
		head,
		four(said + 3),
		four(said + 7),
		four(said + 11),
	));
	symbolic.finish(0, 0)
}

/// Sixteen bytes as four words, the lowest byte of each first.
fn words(bytes: &[u8; 16]) -> [u32; 4] {
	std::array::from_fn(|at| u32::from_le_bytes(std::array::from_fn(|i| bytes[4 * at + i])))
}

/// The first word of a key pair's label: its layer, and the key pair from
/// the third byte on.
fn base(layer: u32, leaf: u32) -> u32 {
	assert!(
		layer < 1 << 8 && leaf < 1 << 16,
		"a place too large for its label"
	);
	layer | leaf << 16
}

/// The list that says a key, as it is on the bus: of the key pair at
/// `layer`, `tree` and `leaf` whose public seed is `seed`, for `message`,
/// the key `key`.
pub fn said(
	seed: &[u8; 16],
	(layer, tree, leaf): (u32, u32, u32),
	message: &[u8; 16],
	key: &[u8; 16],
) -> [F; 4] {
	let element = |words: &[u32]| {
		let whole = words.iter().rev();
		F(whole.fold(0, |whole, word| whole << 32 | u128::from(*word)))
	};
	[
		element(&[WOTS, base(layer, leaf), tree]),
		element(&words(seed)),
		element(&words(message)),
		element(&words(key)),
	]
}

/// The keys of the signatures of a proof, as they're gathered: each is
/// [`ROWS`] rows of the table.
#[derive(Clone, Debug)]
pub struct Wots {
	/// For each row, the words of it the prover gives.
	rows: Vec<[u32; at::FREE]>,
	/// The fewest rows the table is to have, as a power of two.
	least: usize,
}

impl Wots {
	/// Room for `keys` keys. Allocates: made once.
	pub fn with_room(keys: usize) -> Self {
		Self {
			rows: Vec::with_capacity(keys * ROWS),
			least: 0,
		}
	}

	/// None, and no fewest rows: the room is kept.
	pub fn clear(&mut self) {
		self.rows.clear();
		self.least = 0;
	}

	/// How many rows are in use.
	pub fn len(&self) -> usize {
		self.rows.len()
	}

	/// Whether none is.
	pub fn is_empty(&self) -> bool {
		self.rows.is_empty()
	}

	/// One more key: of the key pair at `layer`, `tree` and `leaf` whose
	/// public seed is `seed`, from `values`, a signature of `message`. The
	/// compressions it asks for are put with `asked`, and the key is given.
	pub fn push(
		&mut self,
		seed: &[u8; 16],
		(layer, tree, leaf): (u32, u32, u32),
		message: &[u8; 16],
		values: &[[u8; 16]],
		asked: &mut Compressions,
	) -> [u8; 16] {
		assert!(values.len() == CHAINS, "values of another number");
		assert!(
			self.rows.len() + ROWS <= self.rows.capacity(),
			"more keys than there's room for"
		);
		let (seed, message_words, base) = (words(seed), words(message), base(layer, leaf));
		let mut checksum = 0;
		for at in 0..DIGITS {
			checksum += END - u32::from(message[at / 4] >> (6 - 2 * (at % 4)) & 3);
		}
		let claimed = checksum << 24;
		let swapped = message_words.map(u32::swap_bytes);
		let mut left = [swapped[0], swapped[1], swapped[2], swapped[3], claimed];
		let key_cv = [
			seed[0],
			seed[1],
			seed[2],
			seed[3],
			base ^ KEY_TYPE,
			tree,
			0,
			0,
		];
		let (mut sum, mut opened, mut closed) = (0, false, false);
		let (mut acc, mut run, mut saved) = ([0; 16], [0; 8], [0; 8]);
		let (mut given, mut blocked, mut closing, mut was_active) = ([0; 8], false, false, false);
		for chain in 0..=CHAINS {
			let last = chain == CHAINS;
			if chain > 0 {
				for word in 0..5 {
					let below = left.get(word + 1).copied().unwrap_or(0);
					left[word] = left[word] << 2 | below >> 30;
				}
			}
			let digit = left[0] >> 30;
			if chain < DIGITS {
				sum += END - digit;
			}
			let rows = if last { 1 } else { 4 };
			for count in 0..rows {
				let first = chain == 0 && count == 0;
				if !first {
					if blocked {
						run = given;
					}
					if closing {
						saved = given;
					}
					(opened, closed) = (opened || blocked, closed || closing);
				}
				let ends = count == 3;
				let late = chain >= DIGITS;
				let active = !last && count >= digit;
				let entered = active && !(count > 0 && was_active);
				let node = match (active, entered) {
					(false, _) => [0; 4],
					(true, true) => words(&values[chain]),
					(true, false) => [given[0], given[1], given[2], given[3]],
				};
				if ends {
					acc[4 * (chain & 3)..][..4].copy_from_slice(&node);
				}
				let blocks = ends && chain & 3 == 3;
				let closes = blocks && chain == 63;
				let starts = blocks && (!opened || late);
				let call = if active && !ends {
					let mut block = [0; 16];
					block[..4].copy_from_slice(&node);
					let label = [base, tree, chain as u32, count];
					Some(Call {
						cv: [
							seed[0], seed[1], seed[2], seed[3], label[0], label[1], label[2],
							label[3],
						],
						block,
						len: 16,
						flags: ALONE,
						counter: 0,
					})
				} else if blocks {
					let start = if starts { CHUNK_START } else { 0 };
					let end = if closes || late { CHUNK_END } else { 0 };
					Some(Call {
						cv: if starts { key_cv } else { run },
						block: acc,
						len: 64,
						flags: KEYED_HASH | start | end,
						counter: u32::from(late),
					})
				} else if last {
					let mut block = [0; 16];
					block[..8].copy_from_slice(&saved);
					block[8..].copy_from_slice(&given);
					Some(Call {
						cv: key_cv,
						block,
						len: 64,
						flags: KEYED_HASH | PARENT | ROOT,
						counter: 0,
					})
				} else {
					None
				};
				given = call.map_or([0; 8], |call| asked.push(call));
				let call = call.unwrap_or_default();
				let mask = |set: bool| if set { !0 } else { 0 };
				let mut free = [0; at::FREE];
				let masks = [
					true,
					first,
					last,
					active,
					closes,
					count == 0,
					ends,
					late,
					chain & 1 == 1,
					chain & 2 == 2,
					blocks,
					opened,
					closed,
				];
				for (own, set) in free.iter_mut().zip(masks) {
					*own = mask(set);
				}
				free[at::STEP] = 1 << (8 * count);
				free[at::CHAIN] = chain as u32;
				free[at::COUNT] = count;
				free[at::SEED..][..4].copy_from_slice(&seed);
				free[at::BASE] = base;
				free[at::TREE] = tree;
				free[at::MESSAGE..][..4].copy_from_slice(&message_words);
				free[at::CLAIMED] = claimed;
				free[at::LEFT..][..5].copy_from_slice(&left);
				free[at::SUM] = sum;
				free[at::ACC..][..16].copy_from_slice(&acc);
				free[at::RUN..][..8].copy_from_slice(&run);
				free[at::SAVED..][..8].copy_from_slice(&saved);
				free[at::NODE..][..4].copy_from_slice(&node);
				let kind = if call.flags == 0 { 0 } else { COMPRESSION };
				free[at::HEAD..][..4].copy_from_slice(&[kind, call.len, call.flags, call.counter]);
				free[at::CV..][..8].copy_from_slice(&call.cv);
				free[at::BLOCK..][..16].copy_from_slice(&call.block);
				free[at::GIVEN..][..8].copy_from_slice(&given);
				self.rows.push(free);
				(blocked, closing, was_active) = (blocks, closes, active);
			}
		}
		let mut key = [0; 16];
		for (four, word) in key.as_chunks_mut::<4>().0.iter_mut().zip(given) {
			*four = word.to_le_bytes();
		}
		key
	}

	/// Has the table be of `2^log_rows` rows at the least.
	pub fn at_least(&mut self, log_rows: usize) {
		self.least = log_rows;
	}

	/// How many rows the table has, as a power of two: with rows that aren't
	/// in use to fill it out.
	pub fn log_rows(&self) -> usize {
		let needed = self.rows.len().next_power_of_two().trailing_zeros() as usize;
		needed.max(self.least)
	}

	/// Into `out`, the rows of the table, of the circuit `circuit` is
	/// ([`circuit`]): of `2^log_rows` rows.
	pub fn rows(&self, circuit: &Circuit, out: &mut [u32]) {
		let cols = 1usize << circuit.log_cols;
		let count = 1usize << self.log_rows();
		assert!(out.len() == cols * count, "rows of another number");
		let idle = [0; at::FREE];
		par::chunks(out, cols, cols << 4, |from, part| {
			for (at, place) in part.chunks_exact_mut(cols).enumerate() {
				let at = from / cols + at;
				let free = self.rows.get(at).unwrap_or(&idle);
				// The row before the first is the last.
				let before = self.rows.get((at + count - 1) % count).unwrap_or(&idle);
				let mut concrete = Concrete::new(place, free, before, &[], &[]);
				row(&mut concrete);
				concrete.finish();
			}
		});
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::argument::{Proof, Prover, Stated, Verifier};
	use crate::circuit::{Table, balanced};
	use crate::commit::Params;
	use crate::compression;
	use crate::sphincs;
	use crate::test_support::{FuzzRng, allocations_during};
	use crate::transcript::Transcript;
	use std::sync::OnceLock;

	/// The circuits, made once for all the tests.
	fn shared() -> &'static Circuit {
		static CIRCUIT: OnceLock<Circuit> = OnceLock::new();
		CIRCUIT.get_or_init(circuit)
	}

	fn hashing() -> &'static Circuit {
		static CIRCUIT: OnceLock<Circuit> = OnceLock::new();
		CIRCUIT.get_or_init(compression::circuit)
	}

	fn table<'a>(circuit: &'a Circuit, words: &'a [u32]) -> Table<'a> {
		Table {
			circuit,
			words,
			program: &[],
			public: &[],
		}
	}

	/// What a key is of: the seed, the place, the message and the values.
	struct Signed {
		seed: [u8; 16],
		place: (u32, u32, u32),
		message: [u8; 16],
		values: Vec<[u8; 16]>,
	}

	impl Signed {
		/// Of no pattern, but for the message.
		fn new(seed: u64, message: Option<[u8; 16]>) -> Self {
			let mut rng = FuzzRng::new(seed);
			let mut bytes = || -> [u8; 16] { std::array::from_fn(|_| rng.next() as u8) };
			let (seed, random) = (bytes(), bytes());
			let values = (0..CHAINS).map(|_| bytes()).collect();
			Self {
				seed,
				place: (2, 0x3f_ffff, 0x7ff),
				message: message.unwrap_or(random),
				values,
			}
		}

		fn push(&self, all: &mut Wots, asked: &mut Compressions) -> [u8; 16] {
			all.push(&self.seed, self.place, &self.message, &self.values, asked)
		}

		/// The key, as signatures are verified.
		fn key(&self) -> [u8; 16] {
			let (layer, tree, leaf) = self.place;
			let place = (layer, u64::from(tree), leaf);
			sphincs::wots_key_of(&self.seed, place, &self.message, &self.values)
		}

		fn said(&self) -> Vec<F> {
			said(&self.seed, self.place, &self.message, &self.key()).to_vec()
		}

		/// How many steps its digits leave.
		fn steps(&self) -> usize {
			let mut digits: Vec<u32> = (0..DIGITS)
				.map(|at| u32::from(self.message[at / 4] >> (6 - 2 * (at % 4)) & 3))
				.collect();
			let checksum: u32 = digits.iter().map(|digit| END - digit).sum();
			digits.extend((0..4).map(|at| checksum >> (6 - 2 * at) & 3));
			digits.iter().map(|digit| (END - digit) as usize).sum()
		}
	}

	/// The keys of `all`, gathered.
	fn gathered(all: &[Signed]) -> (Wots, Compressions) {
		let mut keys = Wots::with_room(all.len());
		let mut asked = Compressions::with_room(all.len() * (4 * CHAINS + 18));
		for signed in all {
			signed.push(&mut keys, &mut asked);
		}
		(keys, asked)
	}

	fn rows_of(keys: &Wots) -> Vec<u32> {
		let mut words = vec![0; (1 << shared().log_cols) << keys.log_rows()];
		keys.rows(shared(), &mut words);
		words
	}

	fn hashed(asked: &Compressions) -> Vec<u32> {
		let mut words = vec![0; (1 << hashing().log_cols) << asked.log_rows()];
		asked.rows(hashing(), &mut words);
		words
	}

	/// A table that asks for keys: each row a key's list, and nothing said
	/// of its words.
	fn asker() -> Circuit {
		let mut symbolic = Symbolic::new();
		let first = symbolic.free();
		for _ in 1..15 {
			symbolic.free();
		}
		let at = symbolic.place(&first);
		let four = |from: usize| Sum::of(Source::Row, at + from, 4);
		let head = Sum::of(Source::Row, at, 3);
		symbolic.send(ask::wots(head, four(3), four(7), four(11)));
		symbolic.finish(0, 0)
	}

	/// Its rows, for `all`.
	fn asking(circuit: &Circuit, all: &[Signed]) -> Vec<u32> {
		let cols = 1usize << circuit.log_cols;
		let mut words = vec![0u32; cols * all.len().next_power_of_two()];
		for (signed, row) in all.iter().zip(words.chunks_exact_mut(cols)) {
			let (layer, tree, leaf) = signed.place;
			let mut own = vec![WOTS, base(layer, leaf), tree];
			for bytes in [&signed.seed, &signed.message, &signed.key()] {
				own.extend(super::words(bytes));
			}
			row[..15].copy_from_slice(&own);
		}
		words
	}

	/// The lists that row `row` sends and receives, all zeros or not.
	fn lists(table: &Table, row: usize) -> Vec<Vec<F>> {
		let word = table.at(row);
		let circuit = table.circuit;
		let all = circuit.sends.iter().chain(&circuit.receives);
		all.map(|list| list.iter().map(|sum| sum.value(&word)).collect())
			.collect()
	}

	#[test]
	fn the_circuit() {
		let circuit = shared();
		assert_eq!((circuit.log_cols, circuit.program_cols), (8, 0));
		assert_eq!(circuit.constraints.len(), 349);
		assert!(circuit.muls.is_empty() && circuit.public_sends.is_empty());
		assert_eq!((circuit.sends.len(), circuit.sends[0].len()), (1, 9));
		assert_eq!((circuit.receives.len(), circuit.receives[0].len()), (1, 4));
	}

	/// Messages whose digits are all nothing, all three, and of no pattern.
	fn messages() -> Vec<Signed> {
		let some = [None, Some([0; 16]), Some([0xff; 16]), Some([0x1b; 16])];
		let all = some.into_iter().chain([None; 3]);
		all.enumerate()
			.map(|(at, message)| Signed::new(at as u64, message))
			.collect()
	}

	#[test]
	fn a_key_is_the_one_signatures_are_verified_with() {
		// What it gives is the key the node's own code comes to; and it asks
		// for a compression for each step and 18 for the ends.
		for signed in messages() {
			let mut keys = Wots::with_room(1);
			let mut asked = Compressions::with_room(4 * CHAINS + 18);
			let key = signed.push(&mut keys, &mut asked);
			assert_eq!(key, signed.key());
			assert_eq!(asked.len(), signed.steps() + 18);
			assert_eq!((keys.len(), keys.is_empty()), (ROWS, false));
		}
		// All nothing is the most steps, and its checksum (192) the digits 3, 0, 0
		// and 0; all three, none but the checksum's.
		let all = messages();
		assert_eq!((all[1].steps(), all[2].steps()), (192 + 9, 3 * 4));
	}

	#[test]
	fn the_rows_hold() {
		// The rows of keys: what they ask is what was asked, and what they
		// say is each key.
		let all = messages();
		let (keys, asked) = gathered(&all);
		let words = rows_of(&keys);
		let table = table(shared(), &words);
		assert_eq!(table.broken(), None);
		let (sent, received) = table.traffic();
		let calls: Vec<Vec<F>> = asked
			.calls()
			.iter()
			.map(|call| call.said().to_vec())
			.collect();
		assert_eq!(sent, calls);
		let keys: Vec<Vec<F>> = all.iter().map(Signed::said).collect();
		assert_eq!(received, keys);
	}

	#[test]
	fn asked_and_asking() {
		// With whoever asks for the keys and the table that hashes: what's
		// sent is what's received. Not with a key other than it is, or a
		// hash.
		let all = [Signed::new(5, None), Signed::new(6, None)];
		let (keys, asked) = gathered(&all);
		let (asker, words, done) = (asker(), rows_of(&keys), hashed(&asked));
		let asking = asking(&asker, &all);
		let tables = |asking: &[u32], done: &[u32]| {
			balanced(&[
				table(&asker, asking),
				table(shared(), &words),
				table(hashing(), done),
			])
		};
		assert!(tables(&asking, &done));
		let mut wrong = asking.clone();
		wrong[12] ^= 1;
		assert!(!tables(&wrong, &done));
		let mut other = Compressions::with_room(asked.len());
		other.append(&asked);
		let mut calls = other.calls().to_vec();
		calls[7].block[2] ^= 1;
		let mut other = Compressions::with_room(calls.len());
		for call in calls {
			other.push(call);
		}
		assert!(!tables(&asking, &hashed(&other)));
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_proven_with_whoever_asks() {
		let all = [Signed::new(8, None)];
		let (keys, asked) = gathered(&all);
		let (asker, words, done) = (asker(), rows_of(&keys), hashed(&asked));
		let asking = asking(&asker, &all);
		let template = Params {
			variables: 0,
			log_rate: 1,
			arity: 2,
			last: 1,
			join: None,
			queries: 4,
			query_bits: 0,
			round_bits: 0,
		};
		let proven = |done: &[u32]| {
			let tables = [
				table(&asker, &asking),
				table(shared(), &words),
				table(hashing(), done),
			];
			let stated = tables.each_ref().map(Stated::of);
			let mut proof = Proof::shaped(&template, &stated);
			let mut transcript = Transcript::new(b"keys");
			Prover::new(&template, &stated).prove(&tables, None, &mut transcript, &mut proof);
			let mut transcript = Transcript::new(b"keys");
			Verifier::new(&template, &stated).verify(&stated, None, &proof, &mut transcript)
		};
		assert!(proven(&done));
		// The hashing table's last row in use, said to give other than it
		// does: so the key isn't what the keys table has it as.
		let mut wrong = done.clone();
		let cols = 1 << hashing().log_cols;
		let given = hashing().receives[0][7].elements[0].word;
		wrong[cols * (asked.len() - 1) + given] ^= 1;
		assert!(!proven(&wrong));
	}

	#[test]
	fn nothing_of_a_row_can_be_changed() {
		// A bit of any word the prover gives, at rows of each sort, changed,
		// and the row and the one after made again: one of them doesn't hold,
		// or what one of them asks or says isn't what it was.
		let signed = Signed::new(21, None);
		let (keys, _) = gathered(&[Signed::new(20, None), signed]);
		let words = rows_of(&keys);
		let cols = 1usize << shared().log_cols;
		let count = 1usize << keys.log_rows();
		let mut rng = FuzzRng::new(22);
		let sorts = [
			0, 1, 2, 3, 4, 7, 15, 16, 19, 31, 255, 256, 259, 263, 271, 272,
		];
		let random: Vec<usize> = (0..12).map(|_| rng.below(ROWS)).collect();
		for row in sorts.into_iter().chain(random).map(|row| ROWS + row) {
			let before = lists(&table(shared(), &words), row);
			let after = lists(&table(shared(), &words), row + 1);
			for word in 0..at::FREE {
				let mut free = keys.rows.clone();
				free[row][word] ^= 1 << rng.below(32);
				let mut changed = words.clone();
				for at in [row, row + 1] {
					let idle = [0; at::FREE];
					let own = free.get(at).unwrap_or(&idle);
					let was = free.get((at + count - 1) % count).unwrap_or(&idle);
					let place = &mut changed[cols * at..][..cols];
					let mut concrete = Concrete::new(place, own, was, &[], &[]);
					super::row(&mut concrete);
					concrete.finish();
				}
				let changed = table(shared(), &changed);
				let held = changed.broken_at(row).is_none() && changed.broken_at(row + 1).is_none();
				let same = lists(&changed, row) == before && lists(&changed, row + 1) == after;
				assert!(!(held && same), "row {row}, word {word}");
			}
		}
	}

	#[test]
	fn a_row_not_in_use_says_nothing() {
		let (keys, _) = gathered(&[Signed::new(30, None)]);
		let words = rows_of(&keys);
		let table = table(shared(), &words);
		for row in ROWS..1 << keys.log_rows() {
			assert!(lists(&table, row).iter().flatten().all(|e| *e == F::ZERO));
		}
		// And the first row of a table is after its last.
		let mut keys = keys;
		keys.at_least(9);
		assert_eq!(keys.log_rows(), 9);
		assert_eq!(table.rows(), 512);
	}

	#[test]
	fn a_key_cut_short_or_gone_on_isnt_one() {
		// The last row only where the chains are all done; and nothing after it
		// goes on from it.
		let (keys, _) = gathered(&[Signed::new(31, None)]);
		let words = rows_of(&keys);
		for (row, word) in [(ROWS - 2, at::LAST), (ROWS - 5, at::LAST), (ROWS, at::ON)] {
			let mut free = keys.rows.clone();
			if row == ROWS {
				// A row after the last, as if the key went on.
				let mut more = free[ROWS - 2];
				more[at::FIRST] = 0;
				free.push(more);
			} else {
				free[row][word] = !0;
			}
			let mut changed = words.clone();
			let cols = 1usize << shared().log_cols;
			for at in [row, row + 1] {
				let idle = [0; at::FREE];
				let own = free.get(at).unwrap_or(&idle);
				let was = free.get(at.wrapping_sub(1)).unwrap_or(&idle);
				let place = &mut changed[cols * at..][..cols];
				let mut concrete = Concrete::new(place, own, was, &[], &[]);
				super::row(&mut concrete);
				concrete.finish();
			}
			assert!(table(shared(), &changed).broken().is_some(), "row {row}");
		}
	}

	#[test]
	fn on_threads_the_rows_are_made() {
		// Rows enough to be divided among the threads: each as made one after
		// another.
		crate::par::tests::started();
		let all: Vec<Signed> = (40..46).map(|seed| Signed::new(seed, None)).collect();
		let (keys, _) = gathered(&all);
		let words = rows_of(&keys);
		let cols = 1usize << shared().log_cols;
		let count = 1usize << keys.log_rows();
		let mut alone = vec![0; words.len()];
		let idle = [0; at::FREE];
		for (at, place) in alone.chunks_exact_mut(cols).enumerate() {
			let own = keys.rows.get(at).unwrap_or(&idle);
			let was = keys.rows.get((at + count - 1) % count).unwrap_or(&idle);
			let mut concrete = Concrete::new(place, own, was, &[], &[]);
			row(&mut concrete);
			concrete.finish();
		}
		assert!(words == alone);
		assert_eq!(table(shared(), &words).broken(), None);
	}

	#[test]
	fn nothing_allocates() {
		let signed = Signed::new(50, None);
		let mut keys = Wots::with_room(1);
		let mut asked = Compressions::with_room(4 * CHAINS + 18);
		let mut words = vec![0; (1 << shared().log_cols) << 9];
		let n = allocations_during(|| {
			signed.push(&mut keys, &mut asked);
			keys.rows(shared(), &mut words);
			keys.clear();
			asked.clear();
		});
		assert_eq!(n, 0);
		assert!(keys.is_empty() && asked.is_empty());
		assert_eq!(table(shared(), &words).traffic().1.len(), 1);
	}

	#[test]
	#[should_panic(expected = "values of another number")]
	fn values_of_another_number() {
		let mut signed = Signed::new(1, None);
		signed.values.pop();
		gathered(&[signed]);
	}

	#[test]
	#[should_panic(expected = "more keys than there's room for")]
	fn more_than_there_is_room_for() {
		let signed = Signed::new(1, None);
		let mut asked = Compressions::with_room(4 * CHAINS + 18);
		signed.push(&mut Wots::with_room(0), &mut asked);
	}

	#[test]
	#[should_panic(expected = "a place too large for its label")]
	fn a_place_too_large() {
		let mut signed = Signed::new(1, None);
		signed.place.2 = 1 << 16;
		gathered(&[signed]);
	}

	#[test]
	#[should_panic(expected = "rows of another number")]
	fn rows_of_another_number() {
		let (keys, _) = gathered(&[Signed::new(1, None)]);
		keys.rows(shared(), &mut [0; 256]);
	}
}
