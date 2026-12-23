//! A header's work as tables ([`crate::work`]): the text and the cache, the
//! items the work reads and the steps they're made by, and the mixing of
//! them. The reference's tables, with its layouts and constraints.
//!
//! **The text and the cache are read as memories.** The text is a table of a
//! row for each window, whose program is the text: a row's program is the
//! window's number and its words. Whoever reads a window receives it from
//! the bus and sends it back, with a count of how many times it had been
//! read, one more. The text's own row sends each window with a count of
//! nothing and receives it with whatever count it came to, the one word of
//! the row the prover gives. So a window that's read is the text's: what a
//! reader receives was sent by the text's row, or by a reader that received
//! the same words with a count one less, and a run of readers that began from
//! no row of the text would have to go round every count a word can be,
//! which is more rows than a table has. The cache is a table of the same
//! circuit, with the cache as its program: a row an entry.
//!
//! **A step** is a row: the item's mix as the step finds it, the entry of
//! the cache and the window of the text the mix picks, and the mix as it
//! leaves it. An item's rows lie one after another, as the levels of a way
//! up a tree do ([`crate::climb`]): the first says it's the first and
//! receives the mix the item begins with; each other has the mix the row
//! before left; and the last, as many steps from the first as an item is,
//! says the mix it leaves, with the item's number.
//!
//! **An item** is a row, where it begins and where it ends. It reads the
//! window its number picks, has it hashed under the number's key, and says
//! the mix the item begins with, which is that hash twice over. It receives
//! what its last step leaves, has that hashed under its two keys, and says
//! the item: its number, and the two hashes.
//!
//! **A read** of a header's work is a row: the mix as it is, the two items
//! and the window it picks, and the mix after. The items come from the items'
//! table by their numbers, the window from the text. One header's reads lie
//! one after another, likewise: the first has the mix the seed begins, and
//! the last says what was mixed, among which pairs, from what seed. What the
//! seed is the hash of, and what the mix is hashed to, is for whoever
//! receives that (the block's own table, step 7).
//!
//! A word is multiplied by FNV's prime as three additions and three parts
//! moved up: the prime is `3 + 16 + 3 * 128 + 2^24`.
//!
//! A row not in use says it isn't, and all its lists are then nothing.
//! Making rows allocates nothing: they're kept in room made beforehand.

use crate::ask::{BEGINS, CACHE, COMPRESSION, ITEM, MIXED, STEPPED, TEXT};
use crate::blake3::{CHUNK_END, CHUNK_START, KEYED_HASH, ROOT};
use crate::bus::{Bus, Gathered, Part, Silent};
use crate::circuit::{Circuit, Concrete, Ctx, Source, Sum, Symbolic};
use crate::compression::{Call, Compressions};
use crate::domain::Domain;
use crate::field::F;
use crate::par;
use crate::work::{
	ENTRY, Item, MIX, Params, WINDOWS, begun, cache, end_key, first, mixed, picked, picks,
	step_picks, stepped, window,
};

/// The flags of a hash of one block that's all of what's hashed.
const FLAGS: u32 = KEYED_HASH | CHUNK_START | CHUNK_END | ROOT;

/// How many words of program a row of the text has: what says it's a
/// window, the window's number, and its 16 words, which are 18 of them. A
/// program is a power of two of words a row.
pub const PROGRAM: usize = 32;

/// How many words a row of the text is: the count, and no more anything is
/// said of. A row is no less than an element.
pub const TEXT_ROW: usize = 4;

/// The circuit of the text, and of the cache, which is read the same way
/// and is a table of this circuit with a program of its own.
pub fn text() -> Circuit {
	let mut symbolic = Symbolic::new();
	for _ in 0..TEXT_ROW {
		symbolic.free();
	}
	let list = |count: Sum| -> Vec<Sum> {
		let window = (0..4).map(|at| Sum::of(Source::Program, 2 + 4 * at, 4));
		[Sum::of(Source::Program, 0, 2), count]
			.into_iter()
			.chain(window)
			.collect()
	};
	symbolic.send(list(Sum::constant(F::ZERO)));
	symbolic.receive(list(Sum::of(Source::Row, 0, 1)));
	symbolic.finish(PROGRAM, 0)
}

/// The program of a memory of `count` rows, each `words(at)`, said to be of
/// `kind`.
fn memory(kind: u32, count: usize, words: impl Fn(usize) -> [u32; 16]) -> Vec<u32> {
	let mut program = vec![0; PROGRAM * count];
	let (rows, _) = program.as_chunks_mut::<PROGRAM>();
	for (at, row) in rows.iter_mut().enumerate() {
		row[..2].copy_from_slice(&[kind, at as u32]);
		row[2..18].copy_from_slice(&words(at));
	}
	program
}

/// The program of the cache of `2^log` entries: for each entry, that it's
/// one, its number and its words. Made once: it allocates.
pub fn cache_program(log: u32) -> Vec<u32> {
	let cache = cache(log);
	memory(CACHE, 1 << log, |at| *cache.entry(at))
}

/// The program of the text: for each window, that it's one, its number and
/// its words. Made once: it allocates.
pub fn program() -> Vec<u32> {
	memory(TEXT, WINDOWS, window)
}

/// Where the words of a step's row are. Those the row after reads are among
/// the first, which the prover gives.
mod step {
	/// Whether the row is in use, is the first of an item, is the last:
	/// each all ones or nothing.
	pub const ON: usize = 0;
	/// How many steps the item has come, this one with them.
	pub const COUNT: usize = 3;
	/// The item's number.
	pub const INDEX: usize = 4;
	/// The item's mix as the step finds it.
	#[cfg(test)]
	pub const MIX: usize = 5;
	/// The entry of the cache, and how many times it had been read, before
	/// this read and after.
	#[cfg(test)]
	pub const ENTRY: usize = 21;
	#[cfg(test)]
	pub const LOOKED: usize = 37;
	/// The window, and how many times it had been read.
	#[cfg(test)]
	pub const WINDOW: usize = 39;
	#[cfg(test)]
	pub const READ: usize = 55;
	/// The mix as the step leaves it.
	pub const OUT: usize = 57;
	pub const FREE: usize = 73;
}

/// Where the words of an item's row are.
mod made {
	/// The item's number: after whether the row is in use.
	#[cfg(test)]
	pub const INDEX: usize = 1;
	/// The key the item begins under, the window its number picks with how
	/// many times it had been read, and the hash.
	#[cfg(test)]
	pub const KEY: usize = 2;
	#[cfg(test)]
	pub const WINDOW: usize = 10;
	#[cfg(test)]
	pub const HASH: usize = 28;
	/// The mix the steps leave.
	#[cfg(test)]
	pub const MIX: usize = 36;
	/// The two keys it's hashed under, and the two hashes.
	#[cfg(test)]
	pub const KEYS: usize = 52;
	#[cfg(test)]
	pub const HALVES: usize = 68;
	pub const FREE: usize = 84;
}

/// Where the words of a read's row are, likewise.
mod mix {
	/// How many reads came before this one.
	pub const COUNT: usize = 3;
	/// What leaves the pairs of items picked among.
	pub const MASK: usize = 4;
	pub const SEED: usize = 5;
	/// The mix as the read finds it.
	#[cfg(test)]
	pub const MIX: usize = 13;
	/// The two items, the window, and how many times it had been read.
	#[cfg(test)]
	pub const ITEMS: usize = 45;
	/// The mix as the read leaves it.
	pub const OUT: usize = 95;
	pub const FREE: usize = 127;
}

/// What every row of a run of rows has: whether it's in use, is the first
/// of its run, is the last, and whether it goes on from the row before.
struct Run<V> {
	on: V,
	starts: V,
	ends: V,
	goes: V,
}

/// `N` words the prover gives.
fn free<C: Ctx, const N: usize>(c: &mut C) -> [C::V; N] {
	std::array::from_fn(|_| c.free())
}

/// That `word` is `to_be`, where `mask` is set.
fn held<C: Ctx>(c: &mut C, word: &C::V, to_be: &C::V, mask: &C::V) {
	let differs = c.xor(word, to_be);
	c.disjoint(&differs, mask);
}

/// That `mask` is one bit in every place.
fn uniform<C: Ctx>(c: &mut C, mask: &C::V) {
	let turned = c.rotr(mask, 1);
	let uneven = c.xor(mask, &turned);
	c.zero(&uneven);
}

/// The first three words of a row of a run, and what holds them: each is
/// one bit in every place; a row not in use is neither first nor last; and
/// one in use that isn't the first goes on from the row before, which must
/// be in use.
fn run<C: Ctx>(c: &mut C) -> Run<C::V> {
	let [on, starts, ends] = free(c);
	for mask in [&on, &starts, &ends] {
		uniform(c, mask);
	}
	let ones = c.constant(!0);
	let off = c.xor(&on, &ones);
	c.disjoint(&starts, &off);
	c.disjoint(&ends, &off);
	let goes = c.xor(&on, &starts);
	let before_on = c.of(Source::Before, step::ON);
	let before_off = c.xor(&before_on, &ones);
	c.disjoint(&goes, &before_off);
	Run {
		on,
		starts,
		ends,
		goes,
	}
}

/// That `count`, which is the word `at` of the row, is `from` at the first
/// row of a run, one more each row, and `to` at the last.
fn counted<C: Ctx>(c: &mut C, run: &Run<C::V>, count: &C::V, at: usize, (from, to): (u32, u32)) {
	let (one, from, to) = (c.constant(1), c.constant(from), c.constant(to));
	let was = c.of(Source::Before, at);
	let next = c.add(&was, &one);
	held(c, count, &next, &run.goes);
	held(c, count, &from, &run.starts);
	held(c, count, &to, &run.ends);
}

/// Each of `words`, or nothing where `mask` isn't set: as words of the row,
/// one after another.
fn masked<C: Ctx, const N: usize>(c: &mut C, mask: &C::V, words: &[C::V]) -> [C::V; N] {
	assert_eq!(words.len(), N);
	std::array::from_fn(|at| c.and(mask, &words[at]))
}

/// Each of the constants `words`, or nothing where `mask` isn't set.
fn gated<C: Ctx, const N: usize>(c: &mut C, mask: &C::V, words: [u32; N]) -> [C::V; N] {
	words.map(|word| {
		let word = c.constant(word);
		c.and(mask, &word)
	})
}

/// 16 words as four parts.
fn four<V>(words: &[V]) -> [Part<'_, V>; 4] {
	let (fours, _) = words.as_chunks::<4>();
	std::array::from_fn(|at| Some(&fours[at][..]))
}

/// A read of a memory, the text or the cache: `of` is the kind of its rows
/// on the bus, and how many of them there are. The row that the low bits of
/// `by` pick is `words`, which had been read `read[0]` times, and has now
/// been read `read[1]`: one more, in a row in use.
fn read<C: Ctx, B: Bus<C::V>>(
	c: &mut C,
	bus: &mut B,
	on: &C::V,
	of: (u32, usize),
	by: &C::V,
	read: &[C::V],
	words: &[C::V],
) {
	let (kind, low, one) = (c.constant(of.0), c.constant(of.1 as u32 - 1), c.constant(1));
	let head = [c.and(on, &kind), c.and(by, &low)];
	let one = c.and(on, &one);
	let after = c.add(&read[0], &one);
	let differs = c.xor(&read[1], &after);
	c.zero(&differs);
	let [a, b, d, e] = four(words);
	bus.receive(&[Some(&head), Some(&read[..1]), a, b, d, e]);
	bus.send(&[Some(&head), Some(&read[1..2]), a, b, d, e]);
}

/// A step of an item, of which an item is `steps`, made from a cache of
/// `2^log_cache` entries ([`crate::work::stepped`]).
fn step_row<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B, steps: u32, log_cache: u32) {
	let run = run(c);
	let [count, index] = free(c);
	let mix: [C::V; ENTRY] = free(c);
	let entry: [C::V; ENTRY] = free(c);
	let looked: [C::V; 2] = free(c);
	let window: [C::V; 16] = free(c);
	let reads: [C::V; 2] = free(c);
	let out: [C::V; ENTRY] = free(c);
	counted(c, &run, &count, step::COUNT, (1, steps));
	// The same item all the way: and the mix is what the row before left,
	// or at the first, what the item begins with, which is received.
	let was = c.of(Source::Before, step::INDEX);
	held(c, &index, &was, &run.goes);
	for (at, word) in mix.iter().enumerate() {
		let was = c.of(Source::Before, step::OUT + at);
		held(c, word, &was, &run.goes);
	}
	let [kind] = gated(c, &run.starts, [BEGINS]);
	let head: [C::V; 2] = [kind, c.and(&run.starts, &index)];
	let begun: [C::V; ENTRY] = masked(c, &run.starts, &mix);
	let [a, b, d, e] = four(&begun);
	bus.receive(&[Some(&head), a, b, d, e]);
	// What the mix picks: an entry of the cache by its first word, and a
	// window of the text by its tenth.
	let cached = (CACHE, 1 << log_cache);
	read(c, bus, &run.on, cached, &mix[0], &looked, &entry);
	read(c, bus, &run.on, (TEXT, WINDOWS), &mix[9], &reads, &window);
	// The mix after: each word is the word after it times the prime, with a
	// word of the entry and a word of the window.
	for (at, word) in out.iter().enumerate() {
		let product = times_prime(c, &mix[(at + 1) % ENTRY]);
		let with = c.xor(&entry[at], &window[at]);
		let after = c.xor(&product, &with);
		let differs = c.xor(word, &after);
		c.zero(&differs);
	}
	// And at the last, what the steps leave.
	let [kind] = gated(c, &run.ends, [STEPPED]);
	let head: [C::V; 2] = [kind, c.and(&run.ends, &index)];
	let left: [C::V; ENTRY] = masked(c, &run.ends, &out);
	let [a, b, d, e] = four(&left);
	bus.send(&[Some(&head), a, b, d, e]);
}

/// Asks for the hash of `block` under `key`, given as `given`: one
/// compression, of `asked` (the compression's kind, its length and flags).
fn hashed<C: Ctx, B: Bus<C::V>>(
	bus: &mut B,
	asked: &[C::V],
	key: &[C::V],
	block: &[C::V],
	given: &[C::V],
) {
	let [a, b, d, e] = four(block);
	let (key, given) = (key.split_at(4), given.split_at(4));
	bus.send(&[
		Some(asked),
		Some(key.0),
		Some(key.1),
		a,
		b,
		d,
		e,
		Some(given.0),
		Some(given.1),
	]);
}

/// An item, where it begins and where it ends ([`crate::work::item_begun`],
/// [`crate::work::item_ended`]).
fn item_row<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
	let on = c.free();
	uniform(c, &on);
	let index = c.free();
	let key: [C::V; 8] = free(c);
	let window: [C::V; 16] = free(c);
	let reads: [C::V; 2] = free(c);
	let hash: [C::V; 8] = free(c);
	let mix: [C::V; ENTRY] = free(c);
	let keys: [C::V; 16] = free(c);
	let halves: [C::V; 16] = free(c);
	// The three keys: the item's number under the domain's, and which of the
	// three it is.
	let (domain, nothing) = (c.constant(Domain::WorkItem as u32), c.constant(0));
	for (which, key) in [&key[..], &keys[..8], &keys[8..]].into_iter().enumerate() {
		let which = c.constant(which as u32);
		for (at, word) in key.iter().enumerate() {
			let to_be = [&domain, &index, &which]
				.get(at)
				.copied()
				.unwrap_or(&nothing);
			held(c, word, to_be, &on);
		}
	}
	// The window the number picks, hashed under the first key: and the mix
	// the item begins with, which is that twice over.
	read(c, bus, &on, (TEXT, WINDOWS), &index, &reads, &window);
	let asked = gated(c, &on, [COMPRESSION, 64, FLAGS]);
	hashed::<C, B>(bus, &asked, &key, &window, &hash);
	let [kind] = gated(c, &on, [BEGINS]);
	let head = [kind, c.and(&on, &index)];
	let (low, high) = hash.split_at(4);
	bus.send(&[Some(&head), Some(low), Some(high), Some(low), Some(high)]);
	// What the steps leave, hashed under the other two: the item.
	let [kind] = gated(c, &on, [STEPPED]);
	let head = [kind, c.and(&on, &index)];
	let [a, b, d, e] = four(&mix);
	bus.receive(&[Some(&head), a, b, d, e]);
	hashed::<C, B>(bus, &asked, &keys[..8], &mix, &halves[..8]);
	hashed::<C, B>(bus, &asked, &keys[8..], &mix, &halves[8..]);
	let [kind] = gated(c, &on, [ITEM]);
	let head = [kind, c.and(&on, &index)];
	let [a, b, d, e] = four(&halves);
	bus.send(&[Some(&head), a, b, d, e]);
}

/// `a` times FNV's prime, what's carried out of the top lost: of a word of
/// the row as it is.
fn times_prime<C: Ctx>(c: &mut C, a: &C::V) -> C::V {
	// `of` moved up by `by` bits: turned, and what came round to the bottom
	// left out.
	let up = |c: &mut C, of: &C::V, by: u32| {
		let (turned, kept) = (c.rotr(of, 32 - by), c.constant(!0 << by));
		c.and(&turned, &kept)
	};
	let twice = c.up(a);
	let thrice = c.add(a, &twice);
	let sum = up(c, a, 4);
	let sum = c.add(&thrice, &sum);
	let more = up(c, &thrice, 7);
	let sum = c.add(&sum, &more);
	let more = up(c, a, 24);
	c.add(&sum, &more)
}

/// A read of a header's work, of which the work is `reads`.
fn mix_row<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B, reads: u32) {
	let run = run(c);
	let [count, mask] = free(c);
	let seed: [C::V; 8] = free(c);
	let mix: [C::V; MIX] = free(c);
	let items: [C::V; 32] = free(c);
	let window: [C::V; 16] = free(c);
	let read_counts: [C::V; 2] = free(c);
	let out: [C::V; MIX] = free(c);
	counted(c, &run, &count, mix::COUNT, (0, reads - 1));
	// The same pairs and the same seed all the way: and the mix is what the
	// row before left, or at the first, what the seed begins.
	let was = c.of(Source::Before, mix::MASK);
	held(c, &mask, &was, &run.goes);
	for (at, word) in seed.iter().enumerate() {
		let was = c.of(Source::Before, mix::SEED + at);
		held(c, word, &was, &run.goes);
	}
	for (at, word) in mix.iter().enumerate() {
		let was = c.of(Source::Before, mix::OUT + at);
		held(c, word, &was, &run.goes);
		held(c, word, &seed[at % 8], &run.starts);
	}
	// What the read picks: a pair of items, and a window.
	let picked = [(0, 0), (1, 16)].map(|(of_seed, of_mix)| {
		let numbered = c.xor(&count, &seed[of_seed]);
		let numbered = c.checkpoint(&numbered);
		let product = times_prime(c, &numbered);
		c.xor(&product, &mix[of_mix])
	});
	let pair = c.and(&picked[0], &mask);
	let (kind, one) = (c.constant(ITEM), c.constant(1));
	let one = c.and(&run.on, &one);
	let (first, second) = items.split_at(16);
	for (which, item) in [first, second].into_iter().enumerate() {
		// The first of the pair is twice the pair's number, and the second
		// is one more.
		let mut index = c.up(&pair);
		if which == 1 {
			index = c.xor(&index, &one);
		}
		let head = [c.and(&run.on, &kind), c.checkpoint(&index)];
		let [a, b, d, e] = four(item);
		bus.receive(&[Some(&head), a, b, d, e]);
	}
	read(
		c,
		bus,
		&run.on,
		(TEXT, WINDOWS),
		&picked[1],
		&read_counts,
		&window,
	);
	// The mix after: each word times the prime, with a word of the items and
	// a word of the window.
	for (at, word) in mix.iter().enumerate() {
		let product = times_prime(c, word);
		let with = c.xor(&items[at], &window[at % 16]);
		let after = c.xor(&product, &with);
		let differs = c.xor(&out[at], &after);
		c.zero(&differs);
	}
	// And at the last, what was mixed.
	let [kind] = gated(c, &run.ends, [MIXED]);
	let head = [kind, c.and(&run.ends, &mask)];
	let from: [C::V; 8] = masked(c, &run.ends, &seed);
	let last: [C::V; MIX] = masked(c, &run.ends, &out);
	let (low, high) = from.split_at(4);
	let [a, b, d, e] = four(&last[..16]);
	let [f, g, h, i] = four(&last[16..]);
	bus.send(&[Some(&head), Some(low), Some(high), a, b, d, e, f, g, h, i]);
}

/// The circuit a row makes, with its lists on the bus.
fn circuit(row: impl FnOnce(&mut Symbolic, &mut Gathered)) -> Circuit {
	let mut symbolic = Symbolic::new();
	let mut gathered = Gathered::default();
	row(&mut symbolic, &mut gathered);
	gathered.put(&mut symbolic);
	symbolic.finish(0, 0)
}

/// The circuit of the steps of items of `steps` steps each, made from a
/// cache of `2^log_cache` entries.
pub fn steps(steps: u32, log_cache: u32) -> Circuit {
	circuit(|c, bus| step_row(c, bus, steps, log_cache))
}

/// The circuit of the items: where each begins, and ends.
pub fn items() -> Circuit {
	circuit(item_row)
}

/// The circuit of the mixing of work that's `reads` reads.
pub fn mixing(reads: u32) -> Circuit {
	assert!(reads > 0, "work of no reads");
	circuit(|c, bus| mix_row(c, bus, reads))
}

/// Into `out`, the rows of a table of runs of `circuit`, `2^log_rows` of
/// them, when `given` is what the prover gives each row in use and `row`
/// makes a row. The row before the first is the last.
fn rows<const N: usize>(
	circuit: &Circuit,
	given: &[[u32; N]],
	log_rows: usize,
	out: &mut [u32],
	row: impl Fn(&mut Concrete) + Sync,
) {
	let cols = 1usize << circuit.log_cols;
	let count = 1usize << log_rows;
	assert!(out.len() == cols * count, "rows of another number");
	let idle = [0; N];
	par::chunks(out, cols, cols << 4, |from, part| {
		for (at, place) in part.chunks_exact_mut(cols).enumerate() {
			let at = from / cols + at;
			let free = given.get(at).unwrap_or(&idle);
			let before = given.get((at + count - 1) % count).unwrap_or(&idle);
			let mut concrete = Concrete::new(place, free, before, &[], &[]);
			row(&mut concrete);
			concrete.finish();
		}
	});
}

/// The tables of the work, by what they're of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Of {
	Items,
	Steps,
	Mixing,
}

/// The work of some headers, as it's gathered for a proof: each item a row,
/// each step of it and each read a row, with the hashes the items ask for
/// put with the table that does them, and each window's reads counted, and
/// each entry's of the cache.
pub struct Work {
	params: Params,
	items: Vec<[u32; made::FREE]>,
	steps: Vec<[u32; step::FREE]>,
	mixes: Vec<[u32; mix::FREE]>,
	/// How many times each window has been read, and each entry of the
	/// cache.
	read: Vec<u32>,
	looked: Vec<u32>,
	/// The hashes the items asked for.
	pub asked: Compressions,
	/// The fewest rows the steps' table is to have, as a power of two.
	least: usize,
}

impl Work {
	/// No work yet, of the kind `params` says, with room for that of
	/// `headers` headers. The cache is made, if it isn't yet.
	pub fn with_room(params: Params, headers: usize) -> Self {
		let items = 2 * params.reads as usize * headers;
		cache(params.log_cache);
		Self {
			params,
			items: Vec::with_capacity(items),
			steps: Vec::with_capacity(items * params.steps as usize),
			mixes: Vec::with_capacity(params.reads as usize * headers),
			read: vec![0; WINDOWS],
			looked: vec![0; 1 << params.log_cache],
			asked: Compressions::with_room(3 * items),
			least: 0,
		}
	}

	/// None, and no fewest rows: the room is kept.
	pub fn clear(&mut self) {
		self.items.clear();
		self.steps.clear();
		self.mixes.clear();
		self.read.fill(0);
		self.looked.fill(0);
		self.asked.clear();
		self.least = 0;
	}

	/// How many rows of each table are in use.
	pub fn len(&self, of: Of) -> usize {
		match of {
			Of::Items => self.items.len(),
			Of::Steps => self.steps.len(),
			Of::Mixing => self.mixes.len(),
		}
	}

	/// Whether there's no work.
	pub fn is_empty(&self) -> bool {
		self.mixes.is_empty()
	}

	/// A read of the window `at`: how many times it had been read, and has
	/// been now.
	fn read(&mut self, at: usize) -> [u32; 2] {
		self.read[at] += 1;
		[self.read[at] - 1, self.read[at]]
	}

	/// A read of the entry `at` of the cache, likewise.
	fn looked(&mut self, at: usize) -> [u32; 2] {
		self.looked[at] += 1;
		[self.looked[at] - 1, self.looked[at]]
	}

	/// A hash of one block under `key`, asked for: what it is.
	fn hashed(&mut self, key: [u32; 8], block: [u32; 16]) -> [u32; 8] {
		self.asked.push(Call {
			cv: key,
			block,
			len: 64,
			flags: FLAGS,
			counter: 0,
		})
	}

	/// The item numbered `index`: a row, and each step of it a row.
	fn item(&mut self, index: u32) -> Item {
		let mask = |set: bool| if set { !0 } else { 0 };
		let (steps, log_cache) = (self.params.steps, self.params.log_cache);
		let cache = cache(log_cache);
		assert!(
			self.items.len() < self.items.capacity()
				&& self.steps.len() + (steps as usize) <= self.steps.capacity(),
			"more work than there's room for"
		);
		// Where it begins.
		let (key, at) = (first(index), picked(index));
		let text = window(at);
		let hash = self.hashed(key, text);
		let mut row = [0; made::FREE];
		row[..2].copy_from_slice(&[!0, index]);
		row[2..10].copy_from_slice(&key);
		row[10..26].copy_from_slice(&text);
		row[26..28].copy_from_slice(&self.read(at));
		row[28..36].copy_from_slice(&hash);
		// Its steps.
		let mut mix: [u32; ENTRY] = std::array::from_fn(|at| hash[at % 8]);
		for count in 1..=steps {
			let (entry, at) = step_picks(&mix, log_cache);
			let (entry_words, text) = (*cache.entry(entry), window(at));
			let after = stepped(&mix, &entry_words, &text);
			let mut free = [0; step::FREE];
			free[..5].copy_from_slice(&[!0, mask(count == 1), mask(count == steps), count, index]);
			free[5..21].copy_from_slice(&mix);
			free[21..37].copy_from_slice(&entry_words);
			free[37..39].copy_from_slice(&self.looked(entry));
			free[39..55].copy_from_slice(&text);
			free[55..57].copy_from_slice(&self.read(at));
			free[57..73].copy_from_slice(&after);
			self.steps.push(free);
			mix = after;
		}
		// And where it ends.
		let keys = [end_key(index, false), end_key(index, true)];
		let halves = keys.map(|key| self.hashed(key, mix));
		row[36..52].copy_from_slice(&mix);
		row[52..60].copy_from_slice(&keys[0]);
		row[60..68].copy_from_slice(&keys[1]);
		row[68..76].copy_from_slice(&halves[0]);
		row[76..84].copy_from_slice(&halves[1]);
		self.items.push(row);
		std::array::from_fn(|at| halves[at / 8][at % 8])
	}

	/// The mixing of one header's work, which begins from `seed`, among the
	/// pairs of items `mask` leaves ([`crate::work::mixing`]): each read a
	/// row, and each item read made, a step a row. Gives the mix it comes
	/// to.
	pub fn push(&mut self, mask: u32, seed: &[u32; 8]) -> [u32; MIX] {
		let set = |set: bool| if set { !0 } else { 0 };
		let reads = self.params.reads;
		assert!(
			self.mixes.len() + reads as usize <= self.mixes.capacity(),
			"more work than there's room for"
		);
		let mut mix = begun(seed);
		for read in 0..reads {
			let (index, at) = picks(read, seed, &mix, mask);
			let (first, second) = (self.item(index), self.item(index + 1));
			let text = window(at);
			let after = mixed(&mix, [&first, &second], &text);
			let mut free = [0; mix::FREE];
			free[..5].copy_from_slice(&[!0, set(read == 0), set(read + 1 == reads), read, mask]);
			free[5..13].copy_from_slice(seed);
			free[13..45].copy_from_slice(&mix);
			free[45..61].copy_from_slice(&first);
			free[61..77].copy_from_slice(&second);
			free[77..93].copy_from_slice(&text);
			free[93..95].copy_from_slice(&self.read(at));
			free[95..127].copy_from_slice(&after);
			self.mixes.push(free);
			mix = after;
		}
		mix
	}

	/// Has the steps' table be of `2^log_rows` rows at the least.
	pub fn at_least(&mut self, log_rows: usize) {
		self.least = log_rows;
	}

	/// How many rows a table has, as a power of two: with rows not in use to
	/// fill it out.
	pub fn log_rows(&self, of: Of) -> usize {
		let needed = self.len(of).next_power_of_two().trailing_zeros() as usize;
		match of {
			Of::Steps => needed.max(self.least),
			_ => needed,
		}
	}

	/// Into `out`, the rows of a memory's table: for each row, how many
	/// times it was read.
	fn counts(counts: &[u32], out: &mut [u32]) {
		assert!(
			out.len() == TEXT_ROW * counts.len(),
			"rows of another number"
		);
		let (rows, _) = out.as_chunks_mut::<TEXT_ROW>();
		for (row, count) in rows.iter_mut().zip(counts) {
			*row = [*count, 0, 0, 0];
		}
	}

	/// Into `out`, the rows of the text's table: [`WINDOWS`] of them.
	pub fn text(&self, out: &mut [u32]) {
		Self::counts(&self.read, out);
	}

	/// Into `out`, the rows of the cache's table: an entry a row.
	pub fn cache(&self, out: &mut [u32]) {
		Self::counts(&self.looked, out);
	}

	/// Into `out`, the rows of the table `of`, of the circuit it's of.
	pub fn rows(&self, of: Of, circuit: &Circuit, out: &mut [u32]) {
		let (steps, log_cache, reads) =
			(self.params.steps, self.params.log_cache, self.params.reads);
		let log_rows = self.log_rows(of);
		match of {
			Of::Items => rows(circuit, &self.items, log_rows, out, |c| {
				item_row(c, &mut Silent)
			}),
			Of::Steps => rows(circuit, &self.steps, log_rows, out, |c| {
				step_row(c, &mut Silent, steps, log_cache)
			}),
			Of::Mixing => rows(circuit, &self.mixes, log_rows, out, |c| {
				mix_row(c, &mut Silent, reads)
			}),
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::argument::{Proof, Prover, Stated, Verifier, commit_programs};
	use crate::circuit::{Table, balanced};
	use crate::commit::Params as Commitment;
	use crate::compression;
	use crate::test_support::allocations_during;
	use crate::transcript::Transcript;
	use crate::work::{self, PRIME, item};
	use std::sync::OnceLock;

	/// How many rules hold an item's row, a step's and a read's: the
	/// reference's.
	const ITEM_RULES: usize = 39;
	const STEP_RULES: usize = 201;
	const MIX_RULES: usize = 408;

	/// Work that's quick: few steps, few reads, a small table.
	const SMALL: Params = Params {
		steps: 5,
		reads: 3,
		log_items: 6,
		log_most: 8,
		epoch: 10,
		log_cache: 6,
	};

	/// What's the same for every test, made once: the circuits of the text,
	/// the items, the steps, the mixing and the compressions, of what takes
	/// what was mixed, and the programs of the text and of the cache.
	struct Shared {
		text: Circuit,
		items: Circuit,
		steps: Circuit,
		mixing: Circuit,
		compressions: Circuit,
		taker: Circuit,
		program: Vec<u32>,
		cache: Vec<u32>,
	}

	fn shared() -> &'static Shared {
		static MADE: OnceLock<Shared> = OnceLock::new();
		MADE.get_or_init(|| Shared {
			text: text(),
			items: items(),
			steps: steps(SMALL.steps, SMALL.log_cache),
			mixing: mixing(SMALL.reads),
			compressions: compression::circuit(),
			taker: taker(),
			program: program(),
			cache: cache_program(SMALL.log_cache),
		})
	}

	/// A table that takes what was mixed: its one row receives the list
	/// that says so, and nothing else is said of its words.
	fn taker() -> Circuit {
		let mut symbolic = Symbolic::new();
		for _ in 0..2 + 8 + MIX {
			symbolic.free();
		}
		let rest = (0..10).map(|at| Sum::of(Source::Row, 2 + 4 * at, 4));
		symbolic.receive(
			std::iter::once(Sum::of(Source::Row, 0, 2))
				.chain(rest)
				.collect(),
		);
		symbolic.finish(0, 0)
	}

	/// The row of that table, which takes that `mix` was mixed from `seed`
	/// among the pairs `mask` leaves.
	fn taken(mask: u32, seed: &[u32; 8], mix: &[u32; MIX]) -> Vec<u32> {
		let mut words = vec![MIXED, mask];
		words.extend(seed);
		words.extend(mix);
		words.resize(64, 0);
		words
	}

	const SEED: [u32; 8] = [0x1234_5678, 0x9abc_def0, 3, 4, 5, 6, 7, 0xffff_ffff];

	/// The work of one header, gathered: and the mix it came to.
	fn gathered() -> (Work, [u32; MIX]) {
		let mut work = Work::with_room(SMALL, 1);
		let mix = work.push(31, &SEED);
		(work, mix)
	}

	/// The text's table with only the windows `work` read, which is as good
	/// as the whole of it for what's sent and received, and quicker to look
	/// through: its rows, and its program.
	fn short(work: &Work) -> (Vec<u32>, Vec<u32>) {
		let whole = &shared().program;
		let read: Vec<usize> = (0..WINDOWS).filter(|at| work.read[*at] > 0).collect();
		let count = read.len().next_power_of_two();
		let mut rows: Vec<u32> = read
			.iter()
			.flat_map(|at| [work.read[*at], 0, 0, 0])
			.collect();
		let mut program: Vec<u32> = read
			.iter()
			.flat_map(|at| &whole[PROGRAM * at..][..PROGRAM])
			.copied()
			.collect();
		rows.resize(TEXT_ROW * count, 0);
		program.resize(PROGRAM * count, 0);
		(rows, program)
	}

	/// How many tables there are, and which each is.
	const TABLES: usize = 7;
	const CACHE_AT: usize = 1;
	const ITEMS_AT: usize = 2;
	const STEPS_AT: usize = 3;
	const MIXING_AT: usize = 4;
	const TAKEN_AT: usize = 6;

	/// The rows of every table: the text, the cache, the items, the steps,
	/// the mixing, the compressions, and what takes the mix. And last, the
	/// programs of the text and of the cache.
	type Rows = [Vec<u32>; TABLES + 2];

	fn made(work: &Work, of: Of, circuit: &Circuit) -> Vec<u32> {
		let mut words = vec![0; (1 << circuit.log_cols) << work.log_rows(of)];
		work.rows(of, circuit, &mut words);
		words
	}

	fn asked(work: &Work) -> Vec<u32> {
		let circuit = &shared().compressions;
		let mut words = vec![0; (1 << circuit.log_cols) << work.asked.log_rows()];
		work.asked.rows(circuit, &mut words);
		words
	}

	fn cached(work: &Work) -> Vec<u32> {
		let mut words = vec![0; TEXT_ROW * work.looked.len()];
		work.cache(&mut words);
		words
	}

	fn whole_text(work: &Work) -> Vec<u32> {
		let mut words = vec![0; TEXT_ROW * WINDOWS];
		work.text(&mut words);
		words
	}

	fn rows_of(work: &Work, taken: Vec<u32>) -> Rows {
		let shared = shared();
		let (text, program) = short(work);
		[
			text,
			cached(work),
			made(work, Of::Items, &shared.items),
			made(work, Of::Steps, &shared.steps),
			made(work, Of::Mixing, &shared.mixing),
			asked(work),
			taken,
			program,
			shared.cache.clone(),
		]
	}

	/// Those rows as tables.
	fn tables(rows: &Rows) -> Vec<Table<'_>> {
		let shared = shared();
		let circuits = [
			&shared.text,
			&shared.text,
			&shared.items,
			&shared.steps,
			&shared.mixing,
			&shared.compressions,
			&shared.taker,
		];
		let mut tables = Vec::with_capacity(TABLES);
		for (at, (circuit, words)) in circuits.into_iter().zip(rows).enumerate() {
			let program: &[u32] = match at {
				0 => &rows[TABLES],
				CACHE_AT => &rows[TABLES + 1],
				_ => &[],
			};
			tables.push(Table {
				circuit,
				words,
				program,
				public: &[],
			});
		}
		tables
	}

	/// Whether every table holds, and what they send is what they receive.
	fn holds(rows: &Rows) -> bool {
		let tables = tables(rows);
		tables.iter().all(|table| table.broken().is_none()) && balanced(&tables)
	}

	#[test]
	fn the_circuits() {
		// The text is a word a row, with its program, and so is the cache;
		// an item is a narrow row, a step a wider one, for its 16 products,
		// and a read the widest, for its 34.
		let shared = shared();
		let sizes = [&shared.text, &shared.items, &shared.steps, &shared.mixing]
			.map(|circuit| (circuit.log_cols, circuit.constraints.len()));
		assert_eq!(
			sizes,
			[(2, 0), (7, ITEM_RULES), (8, STEP_RULES), (9, MIX_RULES)]
		);
		assert_eq!(
			(shared.text.program_cols, shared.program.len()),
			(PROGRAM, PROGRAM * WINDOWS)
		);
		assert_eq!(&shared.program[PROGRAM * 9..][..2], &[TEXT, 9]);
		assert_eq!(shared.program[PROGRAM * 9 + 2..][..16], window(9));
		// The cache's program is of the same kind: an entry a row.
		assert_eq!(shared.cache.len(), PROGRAM << SMALL.log_cache);
		assert_eq!(&shared.cache[PROGRAM * 9..][..2], &[CACHE, 9]);
		let entry = work::cache(SMALL.log_cache).entry(9);
		assert_eq!(shared.cache[PROGRAM * 9 + 2..][..16], entry[..]);
		assert!(
			shared.cache[PROGRAM * 9 + 18..PROGRAM * 10]
				.iter()
				.all(|word| *word == 0)
		);
		// An item reads the text, asks for three hashes, and says how it
		// begins and what it is, having received what its steps left. A step
		// receives how the item begins, at the first, reads the cache and the
		// text, and says what it leaves, at the last. A read receives two
		// items, reads the text, and says the mix.
		let traffic = [&shared.text, &shared.items, &shared.steps, &shared.mixing]
			.map(|circuit| (circuit.sends.len(), circuit.receives.len()));
		assert_eq!(traffic, [(1, 1), (6, 2), (3, 3), (2, 3)]);
		for circuit in [&shared.items, &shared.steps, &shared.mixing] {
			assert!(circuit.muls.is_empty() && circuit.public_sends.is_empty());
			assert_eq!((circuit.program_cols, circuit.public_words), (0, 0));
		}
	}

	#[test]
	fn times_the_prime() {
		// A word times the prime, as the row makes it.
		for a in [
			0,
			1,
			2,
			0x8000_0000,
			0xffff_ffff,
			0x1234_5678,
			0x00ff_ff00,
			PRIME,
		] {
			let mut row = [0; 64];
			let free = [a];
			let mut concrete = Concrete::new(&mut row, &free, &[], &[], &[]);
			let word = concrete.free();
			assert_eq!(
				times_prime(&mut concrete, &word),
				a.wrapping_mul(PRIME),
				"{a:#x}"
			);
		}
	}

	#[test]
	fn a_headers_work() {
		// A header's work, each step and each read a row: the mix is the
		// work's, every table holds, and what they send is what they
		// receive.
		let (work, mix) = gathered();
		assert_eq!(
			mix,
			work::mixing(SMALL.reads, 31, &SEED, |index| item(&SMALL, index))
		);
		// Two items a read, each of five steps: and three hashes an item.
		assert_eq!(
			[Of::Items, Of::Steps, Of::Mixing].map(|of| work.len(of)),
			[6, 2 * 3 * 5, 3]
		);
		assert_eq!(work.asked.len(), 6 * 3);
		// Each window read is counted: one where each item begins, a step
		// each, and a read each. And each entry of the cache: a step each.
		assert_eq!(whole_text(&work).iter().sum::<u32>(), 6 + 30 + 3);
		assert_eq!(cached(&work).iter().sum::<u32>(), 30);
		let all = rows_of(&work, taken(31, &SEED, &mix));
		let sizes = [ITEMS_AT, STEPS_AT, MIXING_AT].map(|at| all[at].len());
		assert_eq!(sizes, [8 * 128, 32 * 256, 4 * 512]);
		assert!(holds(&all));
		// An entry of the cache counted as read once more, or once less,
		// than it was.
		let read = all[CACHE_AT].iter().position(|count| *count > 0).unwrap();
		for count in [0, 9] {
			let mut other = all.clone();
			other[CACHE_AT][read] = count;
			assert!(!balanced(&tables(&other)));
		}
		// What was mixed is that mix, from that seed, among those pairs: and
		// nothing else.
		let mut other = mix;
		other[31] ^= 1;
		let mut seed = SEED;
		seed[7] ^= 1;
		for taken in [
			taken(31, &SEED, &other),
			taken(31, &seed, &mix),
			taken(63, &SEED, &mix),
		] {
			assert!(!balanced(&tables(&rows_of(&work, taken))));
		}
		// Nor is the work of another header's seed what was mixed from this
		// one.
		let mut two = Work::with_room(SMALL, 2);
		let first = two.push(31, &SEED);
		let second = two.push(63, &seed);
		assert_eq!(first, mix);
		assert_ne!(second, mix);
		assert_eq!((two.len(Of::Steps), two.len(Of::Mixing)), (60, 6));
		assert_eq!(two.asked.len(), 12 * 3);
		// Two headers' work in one set of tables, with the whole of the
		// text: each is said, and one of them isn't both.
		let mut both = taken(31, &SEED, &first);
		both.extend(taken(63, &seed, &second));
		let mut all = rows_of(&two, both);
		(all[0], all[TABLES]) = (whole_text(&two), shared().program.clone());
		assert_eq!(all[0].len(), 4 * WINDOWS);
		assert!(holds(&all));
		let mut one = all.clone();
		one[TAKEN_AT].truncate(64);
		assert!(!balanced(&tables(&one)));
	}

	/// How many words of a row are used, when `row` makes it.
	fn used(row: impl Fn(&mut Concrete)) -> usize {
		let (nothing, mut words) = ([0; 512], [0; 512]);
		let mut concrete = Concrete::new(&mut words, &nothing, &nothing, &[], &[]);
		row(&mut concrete);
		concrete.finish()
	}

	/// What the one row `row` of a table of `circuit` sends and receives,
	/// each list as bytes, and sorted.
	fn traffic(circuit: &Circuit, row: &[u32]) -> [Vec<Vec<[u8; F::BYTES]>>; 2] {
		let table = Table {
			circuit,
			words: row,
			program: &[],
			public: &[],
		};
		let (sends, receives) = table.traffic();
		[sends, receives].map(|lists| {
			let mut lists: Vec<Vec<[u8; F::BYTES]>> = lists
				.iter()
				.map(|list| list.iter().map(|element| element.to_bytes()).collect())
				.collect();
			lists.sort();
			lists
		})
	}

	/// That no word of the row `row` of the table `which` can be other than
	/// it is: with a bit of it turned, the row no longer holds, or the
	/// row after doesn't, or what it sends and receives is other than it
	/// was.
	fn bound(all: &Rows, which: usize, row: usize, used: usize) {
		let circuit = tables(all)[which].circuit;
		let cols = 1usize << circuit.log_cols;
		let own = |rows: &Rows| rows[which][cols * row..][..cols].to_vec();
		let before = traffic(circuit, &own(all));
		for word in 0..used {
			let mut altered = all.clone();
			altered[which][cols * row + word] ^= 1;
			let tables = tables(&altered);
			let broken = tables[which].broken_at(row).is_some()
				|| tables[which].broken_at(row + 1).is_some();
			let said = traffic(circuit, &own(&altered)) != before;
			assert!(broken || said, "table {which}, row {row}, word {word}");
		}
	}

	#[test]
	fn nothing_of_a_row_can_be_changed() {
		// No word of an item, of a step or of a read can be other than it
		// is: of the first row of a run, of one within it, and of the last.
		let (work, mix) = gathered();
		let all = rows_of(&work, taken(31, &SEED, &mix));
		assert!(holds(&all));
		let words = used(|c| item_row(c, &mut Silent));
		assert!(words > made::FREE && words <= 128, "{words}");
		for row in 0..3 {
			bound(&all, ITEMS_AT, row, words);
		}
		let words = used(|c| step_row(c, &mut Silent, SMALL.steps, SMALL.log_cache));
		assert!(words > step::FREE && words <= 256, "{words}");
		for row in [0, 2, 4, 5] {
			bound(&all, STEPS_AT, row, words);
		}
		let words = used(|c| mix_row(c, &mut Silent, SMALL.reads));
		assert!(words > mix::FREE && words <= 512);
		for row in 0..3 {
			bound(&all, MIXING_AT, row, words);
		}
	}

	/// The work of one header with `change` made to what the prover gives
	/// the items' rows, the steps' or the reads': whether the tables the
	/// rows are of still hold.
	fn forced(change: impl Fn(&mut Work)) -> bool {
		let (mut work, _) = gathered();
		change(&mut work);
		let shared = shared();
		let steps = made(&work, Of::Steps, &shared.steps);
		let mixing = made(&work, Of::Mixing, &shared.mixing);
		let items = made(&work, Of::Items, &shared.items);
		let table = |circuit: &'static Circuit, words: &'_ [u32]| {
			let table = Table {
				circuit,
				words,
				program: &[],
				public: &[],
			};
			table.broken().is_none()
		};
		table(&shared.items, &items)
			&& table(&shared.steps, &steps)
			&& table(&shared.mixing, &mixing)
	}

	/// The work of one header with `change` made: whether every table still
	/// holds and balances.
	fn balances(change: impl Fn(&mut Work)) -> bool {
		let (mut work, mix) = gathered();
		change(&mut work);
		balanced(&tables(&rows_of(&work, taken(31, &SEED, &mix))))
	}

	#[test]
	fn a_row_that_breaks_a_rule_doesnt_hold() {
		// What holds the rows of an item together, and of a header's work:
		// each tried by a prover who gives whatever might get by.
		assert!(forced(|_| {}));
		// An item cut short, or that goes on past its steps.
		assert!(!forced(|work| {
			work.steps[3][2] = !0;
			work.steps[4][1] = !0;
			work.steps[4][2] = 0;
		}));
		// One whose last row doesn't say it is: the rows hold, and what its
		// steps leave is said by nothing, so the item that wants it has it
		// from nowhere. As a window that isn't the text's is no matter of the
		// rows, and isn't what the text sends: nor is an entry that isn't the
		// cache's.
		let changes: [fn(&mut Work); 4] = [
			|work| work.steps[4][2] = 0,
			|work| work.items[0][made::WINDOW] ^= 1,
			|work| {
				work.steps[4][step::ENTRY] ^= 1;
				work.steps[4][step::OUT] ^= 1;
			},
			|work| {
				work.steps[4][step::WINDOW + 2] ^= 1;
				work.steps[4][step::OUT + 2] ^= 1;
			},
		];
		for change in changes {
			assert!(forced(change));
			assert!(!balances(change));
		}
		assert!(!forced(|work| {
			work.steps[4][2] = 0;
			work.steps[5][1] = 0;
		}));
		// Steps of another number all the way hold as rows: and receive how
		// no item begins.
		let renumbered = |work: &mut Work| {
			work.steps[..5]
				.iter_mut()
				.for_each(|row| row[step::INDEX] ^= 1)
		};
		assert!(forced(renumbered));
		assert!(!balances(renumbered));
		// An item that doesn't begin under its number's key, or end under its
		// two: with a key of the prover's own, or another number's, or the
		// same key twice.
		assert!(!forced(|work| work.items[0][made::KEY + 5] = 1));
		assert!(!forced(|work| work.items[0][made::KEY] = 0));
		assert!(!forced(|work| work.items[0][made::KEY + 1] ^= 1));
		assert!(!forced(|work| work.items[0][made::KEY + 2] = 1));
		assert!(!forced(|work| work.items[1][made::KEYS + 1] ^= 1));
		assert!(!forced(|work| work.items[1][made::KEYS + 2] = 2));
		assert!(!forced(|work| work.items[1][made::KEYS + 8 + 2] = 1));
		assert!(!forced(|work| work.items[1][made::KEYS + 8 + 7] = 1));
		// What it begins with is the bus's to hold, and what its steps left,
		// and its hashes: an item with another holds as a row, and isn't what
		// was said. Another number holds no key.
		for at in [
			made::INDEX,
			made::HASH + 3,
			made::MIX + 9,
			made::HALVES + 12,
		] {
			let change = |work: &mut Work| work.items[2][at] ^= 1;
			let items = {
				let (mut work, _) = gathered();
				change(&mut work);
				made(&work, Of::Items, &shared().items)
			};
			let table = Table {
				circuit: &shared().items,
				words: &items,
				program: &[],
				public: &[],
			};
			assert_eq!(table.broken().is_none(), at != made::INDEX, "word {at}");
			assert!(!balances(change));
		}
		// A step that changes its number on the way, or whose mix isn't what
		// the row before left.
		assert!(!forced(|work| work.steps[2][step::INDEX] ^= 1));
		assert!(!forced(|work| work.steps[2][step::MIX + 3] ^= 1));
		// Or that leaves other than the mix with the entry and the window
		// mixed in: each word from the word after it.
		assert!(!forced(|work| work.steps[1][step::OUT + 5] ^= 1));
		assert!(!forced(|work| work.steps[4][step::OUT + 15] ^= 1 << 31));
		assert!(!forced(|work| work.steps[4][step::ENTRY + 7] ^= 1));
		// A count that doesn't go up by one, or begins elsewhere.
		assert!(!forced(|work| work.steps[2][step::COUNT] = 2));
		assert!(!forced(|work| work.steps[0][step::COUNT] = 0));
		// A row that goes on from one not in use: the first of the table,
		// when the row before it is the last.
		assert!(!forced(|work| work.steps[0][1] = 0));
		// A read not counted as one more: of the text, or of the cache.
		assert!(!forced(|work| work.steps[1][step::READ + 1] += 1));
		assert!(!forced(|work| work.steps[1][step::LOOKED + 1] += 1));
		assert!(!forced(|work| work.items[1][made::WINDOW + 17] += 1));
		// A row not in use that says it begins an item.
		assert!(!forced(|work| {
			let mut idle = [0; step::FREE];
			idle[1] = !0;
			work.steps.push(idle);
		}));
		// A mask that isn't one bit in every place.
		assert!(!forced(|work| work.steps[1][0] = 1));
		assert!(!forced(|work| work.items[1][0] = 1));
		// Work that begins from other than its seed, or that reads on from
		// other than what the read before left.
		assert!(!forced(|work| work.mixes[0][mix::MIX + 9] ^= 1));
		assert!(!forced(|work| work.mixes[1][mix::MIX + 9] ^= 1));
		// That changes its seed or its pairs on the way.
		assert!(!forced(|work| work.mixes[2][mix::SEED + 2] ^= 1));
		assert!(!forced(|work| work.mixes[2][mix::MASK] = 63));
		// That ends a read early, or doesn't number its reads.
		assert!(!forced(|work| work.mixes[1][2] = !0));
		assert!(!forced(|work| work.mixes[1][mix::COUNT] = 2));
		// Whose mix after a read isn't the items mixed in.
		assert!(!forced(|work| work.mixes[1][mix::OUT + 20] ^= 1 << 31));
		// The items themselves are the bus's to hold: a read with another
		// item still holds as a row, and isn't what the steps said.
		let another = |work: &mut Work| {
			work.mixes[0][mix::ITEMS + 3] ^= 1;
			work.mixes[0][mix::OUT + 3] ^= 1;
			work.mixes[1][mix::MIX + 3] ^= 1;
		};
		let mixing = {
			let (mut work, _) = gathered();
			another(&mut work);
			made(&work, Of::Mixing, &shared().mixing)
		};
		let table = Table {
			circuit: &shared().mixing,
			words: &mixing,
			program: &[],
			public: &[],
		};
		assert!(table.broken_at(0).is_none());
		assert!(!balances(another));
	}

	/// A table that reads the text and does nothing else: a row is whether
	/// it's in use, a word that picks a window, the counts before and after,
	/// and the window.
	fn reader() -> Circuit {
		super::circuit(reading)
	}

	fn reading<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
		let words: [C::V; 20] = free(c);
		read(
			c,
			bus,
			&words[0],
			(TEXT, WINDOWS),
			&words[1],
			&words[2..4],
			&words[4..],
		);
	}

	/// Whether the text, read as `reads` says (each a word that picks, the
	/// count before and the window), is balanced with the text's own table
	/// when that says each window was read `counted` times.
	fn read_as(reads: &[(u32, u32, [u32; 16])], counted: &[(usize, u32)]) -> bool {
		let circuit = reader();
		let cols = 1usize << circuit.log_cols;
		let mut words = vec![0u32; cols * reads.len().next_power_of_two()];
		for ((by, count, window), row) in reads.iter().zip(words.chunks_exact_mut(cols)) {
			let mut free = vec![!0, *by, *count, *count + 1];
			free.extend(window);
			let mut concrete = Concrete::new(row, &free, &[], &[], &[]);
			reading(&mut concrete, &mut Silent);
			concrete.finish();
		}
		// Of the text, the windows spoken of: the rest are read by nothing,
		// and say nothing.
		let shared = shared();
		let mut spoken: Vec<usize> = reads.iter().map(|(by, ..)| picked(*by)).collect();
		spoken.extend(counted.iter().map(|(at, _)| at));
		spoken.sort();
		spoken.dedup();
		let count = |at: &usize| {
			counted
				.iter()
				.find(|(of, _)| of == at)
				.map_or(0, |(_, count)| *count)
		};
		let rows = spoken.len().next_power_of_two();
		let mut counts: Vec<u32> = spoken.iter().flat_map(|at| [count(at), 0, 0, 0]).collect();
		let mut program: Vec<u32> = spoken
			.iter()
			.flat_map(|at| &shared.program[PROGRAM * at..][..PROGRAM])
			.copied()
			.collect();
		counts.resize(TEXT_ROW * rows, 0);
		program.resize(PROGRAM * rows, 0);
		let readers = Table {
			circuit: &circuit,
			words: &words,
			program: &[],
			public: &[],
		};
		let text = Table {
			circuit: &shared.text,
			words: &counts,
			program: &program,
			public: &[],
		};
		readers.broken().is_none() && balanced(&[text, readers])
	}

	#[test]
	fn the_text_read_as_a_memory() {
		// A window that's read is the text's, and each read is counted.
		assert!(read_as(&[], &[(3, 0)]));
		let (seven, last) = (window(7), window(WINDOWS - 1));
		// A window is picked by the low bits of a word.
		assert!(read_as(&[(7, 0, seven)], &[(7, 1)]));
		assert!(read_as(&[(0xabcd_8007, 0, seven)], &[(7, 1)]));
		assert!(read_as(&[(0xffff_ffff, 0, last)], &[(WINDOWS - 1, 1)]));
		// Three reads of one window and one of another, in any order of rows.
		let reads = [
			(7, 1, seven),
			(0x7fff, 0, last),
			(7, 0, seven),
			(7, 2, seven),
		];
		assert!(read_as(&reads, &[(7, 3), (WINDOWS - 1, 1)]));
		// A read the text doesn't count, or counts twice.
		assert!(!read_as(&[(7, 0, seven)], &[]));
		assert!(!read_as(&[(7, 0, seven)], &[(7, 2)]));
		// Two reads that are both the first.
		assert!(!read_as(&[(7, 0, seven), (7, 0, seven)], &[(7, 2)]));
		assert!(!read_as(&[(7, 0, seven), (7, 0, seven)], &[(7, 1)]));
		// A window that's another window's words, or no window's.
		assert!(!read_as(&[(7, 0, last)], &[(7, 1)]));
		let mut other = seven;
		other[15] ^= 1 << 31;
		assert!(!read_as(&[(7, 0, other)], &[(7, 1)]));
		// Such a window read round and round, from no row of the text: the
		// count never comes back to where it began.
		assert!(!read_as(
			&[(7, 5, other), (7, 6, other), (7, 7, other)],
			&[]
		));
		// A row not in use reads nothing, whatever it holds.
		let circuit = reader();
		let mut junk = vec![0u32; 1 << circuit.log_cols];
		junk[1..20].fill(9);
		junk[21] = 9;
		let table = Table {
			circuit: &circuit,
			words: &junk,
			program: &[],
			public: &[],
		};
		let (sends, receives) = table.traffic();
		assert_eq!(sends, receives);
	}

	#[test]
	#[should_panic(expected = "work of no reads")]
	fn no_reads() {
		mixing(0);
	}

	#[test]
	fn at_least() {
		let (mut work, mix) = gathered();
		work.at_least(7);
		let all = rows_of(&work, taken(31, &SEED, &mix));
		assert_eq!(all[STEPS_AT].len(), 128 * 256);
		assert!(holds(&all));
		// Cleared, it's as new, with its room.
		work.clear();
		assert!(work.is_empty() && work.asked.is_empty());
		assert_eq!(work.log_rows(Of::Steps), 0);
		assert!(whole_text(&work).iter().all(|count| *count == 0));
		assert_eq!(work.push(31, &SEED), mix);
		assert!(holds(&rows_of(&work, taken(31, &SEED, &mix))));
	}

	#[test]
	fn on_threads_the_rows_are_made() {
		// Rows enough to be divided among the threads: as one thread makes
		// them.
		crate::par::tests::started();
		let mut work = Work::with_room(SMALL, 4);
		for at in 0..4 {
			work.push(31, &[at; 8]);
		}
		let circuit = &shared().steps;
		let words = made(&work, Of::Steps, circuit);
		let cols = 1 << circuit.log_cols;
		let count = 1 << work.log_rows(Of::Steps);
		for at in 0..count {
			let mut row = vec![0; cols];
			let idle = [0; step::FREE];
			let free = work.steps.get(at).unwrap_or(&idle);
			let before = work.steps.get((at + count - 1) % count).unwrap_or(&idle);
			let mut concrete = Concrete::new(&mut row, free, before, &[], &[]);
			step_row(&mut concrete, &mut Silent, SMALL.steps, SMALL.log_cache);
			concrete.finish();
			assert!(words[cols * at..][..cols] == row[..], "row {at}");
		}
	}

	#[test]
	fn nothing_allocates() {
		let mut work = Work::with_room(SMALL, 1);
		let shared = shared();
		let circuits = [
			(Of::Items, &shared.items),
			(Of::Steps, &shared.steps),
			(Of::Mixing, &shared.mixing),
		];
		let mut words: Vec<Vec<u32>> = circuits
			.iter()
			.map(|(_, circuit)| vec![0; (1 << circuit.log_cols) << 5])
			.collect();
		let (mut text, mut cache) = (
			vec![0; TEXT_ROW * WINDOWS],
			vec![0; TEXT_ROW << SMALL.log_cache],
		);
		let n = allocations_during(|| {
			work.push(31, &SEED);
			work.at_least(5);
			for ((of, circuit), words) in circuits.iter().zip(&mut words) {
				let rows = (1 << circuit.log_cols) << work.log_rows(*of);
				work.rows(*of, circuit, &mut words[..rows]);
			}
			work.text(&mut text);
			work.cache(&mut cache);
			work.clear();
		});
		assert_eq!(n, 0);
	}

	#[test]
	#[should_panic(expected = "more work than there's room for")]
	fn more_than_there_is_room_for() {
		let mut work = Work::with_room(SMALL, 1);
		work.push(31, &SEED);
		work.push(31, &SEED);
	}

	#[test]
	#[should_panic(expected = "rows of another number")]
	fn rows_of_another_number() {
		let (work, _) = gathered();
		work.rows(Of::Items, &shared().items, &mut [0; 8]);
	}

	#[test]
	#[should_panic(expected = "rows of another number")]
	fn text_of_another_number() {
		let (work, _) = gathered();
		work.text(&mut [0; 8]);
	}

	/// A commitment for the tests: of no strength, and quick.
	#[cfg(not(coverage))]
	fn template() -> Commitment {
		Commitment {
			variables: 0,
			log_rate: 1,
			arity: 2,
			last: 1,
			join: None,
			queries: 4,
			query_bits: 0,
			round_bits: 0,
		}
	}

	/// Proves `tables`, of which the first is the text, and gives whether
	/// the proof is taken: and whether it's taken by one who has another
	/// text. The text's program is committed to with the rows and is to be
	/// no more than they are: so this is for work of the main network's
	/// size, whose tables are greater than the text.
	#[cfg(not(coverage))]
	fn proven(tables: &[Table]) -> (bool, bool) {
		let stated: Vec<Stated> = tables.iter().map(Stated::of).collect();
		let programs = commit_programs(&template(), tables);
		let mut proof = Proof::shaped(&template(), &stated);
		let mut transcript = Transcript::new(b"worked");
		Prover::new(&template(), &stated).prove(
			tables,
			Some(&programs),
			&mut transcript,
			&mut proof,
		);
		let takes = |root: &[u8; 32]| {
			let mut transcript = Transcript::new(b"worked");
			Verifier::new(&template(), &stated).verify(&stated, Some(root), &proof, &mut transcript)
		};
		let mut other = tables[0].program.to_vec();
		other[PROGRAM * 5 + 3] ^= 1;
		let mut altered = tables.to_vec();
		altered[0].program = &other;
		// Nor with another cache.
		let mut cache = tables[CACHE_AT].program.to_vec();
		cache[PROGRAM * 5 + 3] ^= 1;
		let mut recached = tables.to_vec();
		recached[CACHE_AT].program = &cache;
		let recached = commit_programs(&template(), &recached).root();
		assert!(!takes(&recached));
		let another = commit_programs(&template(), &altered).root();
		(takes(&programs.root()), takes(&another))
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_main_work_proven() {
		// 128 items of 256 steps: 32,768 rows of steps, in a table they
		// fill, and three hashes an item.
		let params = Params::MAIN;
		let mut work = Work::with_room(params, 1);
		let mask = params.mask_at(0);
		let mix = work.push(mask, &SEED);
		work.at_least(16);
		assert_eq!(
			mix,
			work::mixing(params.reads, mask, &SEED, |index| item(&params, index))
		);
		assert_eq!(
			(work.len(Of::Steps), work.len(Of::Mixing)),
			(128 * params.steps as usize, 64)
		);
		assert_eq!(work.asked.len(), 384);
		let (steps, mixing) = (steps(params.steps, params.log_cache), mixing(params.reads));
		let shared = shared();
		let mut cache = vec![0; TEXT_ROW << params.log_cache];
		work.cache(&mut cache);
		let rows: Rows = [
			whole_text(&work),
			cache,
			made(&work, Of::Items, &shared.items),
			made(&work, Of::Steps, &steps),
			made(&work, Of::Mixing, &mixing),
			asked(&work),
			taken(mask, &SEED, &mix),
			shared.program.clone(),
			cache_program(params.log_cache),
		];
		let sizes = (
			rows[STEPS_AT].len() >> 8,
			rows[5].len() >> 9,
			rows[CACHE_AT].len() >> 2,
		);
		assert_eq!(sizes, (1 << 16, 512, 1 << 18));
		let mut tables = tables(&rows);
		(tables[STEPS_AT].circuit, tables[MIXING_AT].circuit) = (&steps, &mixing);
		assert!(tables.iter().all(|table| table.broken().is_none()) && balanced(&tables));
		assert_eq!(proven(&tables), (true, false));
		// And not of another mix.
		let mut other = mix;
		other[0] ^= 1;
		let other = taken(mask, &SEED, &other);
		tables[TAKEN_AT].words = &other;
		assert!(!proven(&tables).0);
	}
}
