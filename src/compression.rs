//! The compression table: a table whose every row is one use of BLAKE3's
//! compression function, done for whoever asks ([`crate::ask`]). It's the
//! one table of a block's proof that has the compression's constraints:
//! every other table that wants something hashed asks this one, a block at
//! a time.
//!
//! # A row
//!
//! A chaining value, a block of sixteen words, how many bytes of the block
//! are hashed, BLAKE3's flags and the chunk the block is of: and the first
//! eight words of what the compression gives for them
//! ([`crate::circuit::compress`]). The counter is that one word, its high
//! word nothing: nothing a proof hashes is of 2^32 chunks. The row receives
//! the list that says so. It holds whoever sent that list to nothing else:
//! what the chaining value is to be, and what flags, is for whoever asks.
//!
//! # A row that's not in use
//!
//! Its kind is nothing, and so is all that goes in; and what comes out,
//! which a compression of nothing still is something, is said as nothing.
//! So its list is nothing, and the bus doesn't count it.
//!
//! # A hash
//!
//! A hash of some bytes, with a key, is BLAKE3's: a compression for each 64
//! bytes of a chunk, the first from the key and each after it from what the
//! one before gave; and for more than a chunk, a compression of each two
//! chunks' or parents' outcomes ([`Compressions::keyed`]). A domain's hash
//! ([`crate::domain`]) is that with the domain's key ([`Compressions::hash`]).
//!
//! # Memory
//!
//! The circuit is made once, as the node starts. The compressions a proof
//! asks for are gathered into room taken once ([`Compressions::with_room`]),
//! and the rows are made into the caller's memory, divided among the
//! prover's threads ([`crate::par`]): after setup, nothing allocates.

use crate::ask::{self, COMPRESSION};
use crate::blake3::{self, BLOCK_LEN, CHUNK_END, CHUNK_LEN, CHUNK_START, KEYED_HASH, PARENT, ROOT};
use crate::circuit::{Circuit, Concrete, Ctx, Source, Sum, Symbolic, compress};
use crate::domain::{Domain, Hash};
use crate::field::F;
use crate::par;

/// How many words of a row are free: the kind, the length, the flags and
/// the counter, the chaining value, the block, and whether the row is in
/// use.
const FREE: usize = 4 + 8 + 16 + 1;

/// One compression: what goes in.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Call {
	pub cv: [u32; 8],
	pub block: [u32; 16],
	/// How many bytes of the block are hashed.
	pub len: u32,
	pub flags: u32,
	/// The chunk the block is of; nothing for a parent.
	pub counter: u32,
}

impl Call {
	/// What it gives: the first eight words.
	pub fn given(&self) -> [u32; 8] {
		let out = blake3::compress(
			&self.cv,
			&self.block,
			u64::from(self.counter),
			self.len,
			self.flags,
		);
		std::array::from_fn(|at| out[at])
	}

	/// The list that says it, as it is on the bus: an element for each part
	/// ([`ask::compression`]).
	pub fn said(&self) -> [F; 9] {
		let given = self.given();
		let element = |words: &[u32]| {
			let whole = words.iter().rev();
			F(whole.fold(0, |whole, word| whole << 32 | u128::from(*word)))
		};
		// Four words to an element, the head as well.
		fn four(words: &[u32]) -> impl Iterator<Item = &[u32]> {
			words.as_chunks::<4>().0.iter().map(|four| four.as_slice())
		}
		let rest = four(&self.cv).chain(four(&self.block)).chain(four(&given));
		let mut rest = rest.map(element);
		let head = element(&[COMPRESSION, self.len, self.flags, self.counter]);
		std::array::from_fn(|at| match at {
			0 => head,
			_ => rest.next().expect("eight parts after the head"),
		})
	}
}

/// What a row computes, as it is run: the parts its list names.
struct Row<V> {
	/// The kind, and after it the length, the flags and the counter.
	kind: V,
	cv: [V; 8],
	block: [V; 16],
	/// What the compression gives, or nothing.
	given: [V; 8],
}

/// A row, written once.
fn row<C: Ctx>(c: &mut C) -> Row<C::V> {
	let (kind, len, flags, counter) = (c.free(), c.free(), c.free(), c.free());
	let cv: [C::V; 8] = std::array::from_fn(|_| c.free());
	let block: [C::V; 16] = std::array::from_fn(|_| c.free());
	// Whether the row is in use, as a word that's all ones or nothing: it's
	// one bit in every place, and the bit is the kind's.
	let on = c.free();
	let turned = c.rotr(&on, 1);
	let uneven = c.xor(&on, &turned);
	c.zero(&uneven);
	let (is, is_not) = (c.constant(COMPRESSION), c.constant(!COMPRESSION));
	c.disjoint(&kind, &is_not);
	let differs = c.xor(&kind, &on);
	c.disjoint(&differs, &is);
	// A row that's not in use has nothing going in.
	let ones = c.constant(!0);
	let off = c.xor(&on, &ones);
	for word in [&len, &flags, &counter]
		.into_iter()
		.chain(&cv)
		.chain(&block)
	{
		c.disjoint(word, &off);
	}
	let nothing = c.constant(0);
	let out = compress(c, &cv, &block, &[counter, nothing, len, flags]);
	// And what comes out of it is said as nothing.
	let given = std::array::from_fn(|at| c.and(&out[at], &on));
	Row {
		kind,
		cv,
		block,
		given,
	}
}

/// The compression table's circuit. Allocates: made once.
pub fn circuit() -> Circuit {
	let mut symbolic = Symbolic::new();
	let made = row(&mut symbolic);
	let four = |symbolic: &Symbolic, first: &_| Sum::of(Source::Row, symbolic.place(first), 4);
	let head = Sum::of(Source::Row, symbolic.place(&made.kind), 4);
	let cv = [0, 4].map(|at| four(&symbolic, &made.cv[at]));
	let block = [0, 4, 8, 12].map(|at| four(&symbolic, &made.block[at]));
	let given = [0, 4].map(|at| four(&symbolic, &made.given[at]));
	symbolic.receive(ask::compression(head, cv, block, given));
	symbolic.finish(0, 0)
}

/// The compressions asked for in a proof, as they're gathered: each is a
/// row of the table.
#[derive(Clone, Debug)]
pub struct Compressions {
	calls: Vec<Call>,
	/// The fewest rows the table is to have, as a power of two.
	least: usize,
}

impl Compressions {
	/// Room for `most` compressions. Allocates: made once.
	pub fn with_room(most: usize) -> Self {
		Self {
			calls: Vec::with_capacity(most),
			least: 0,
		}
	}

	/// None, and no fewest rows: the room is kept.
	pub fn clear(&mut self) {
		self.calls.clear();
		self.least = 0;
	}

	/// How many there are.
	pub fn len(&self) -> usize {
		self.calls.len()
	}

	/// Whether there are none.
	pub fn is_empty(&self) -> bool {
		self.calls.is_empty()
	}

	/// The compressions, in the order they were asked for.
	pub fn calls(&self) -> &[Call] {
		&self.calls
	}

	/// One more: what it gives is given.
	pub fn push(&mut self, call: Call) -> [u32; 8] {
		assert!(
			self.calls.len() < self.calls.capacity(),
			"more compressions than there's room for"
		);
		self.calls.push(call);
		call.given()
	}

	/// The hash of `parts`, one after the other, in `domain`: what
	/// [`crate::domain::hash`] gives, a compression at a time.
	pub fn hash(&mut self, domain: Domain, parts: &[&[u8]]) -> Hash {
		let words = self.keyed([domain as u32, 0, 0, 0, 0, 0, 0, 0], parts);
		let mut digest = [0; 32];
		for (four, word) in digest.as_chunks_mut::<4>().0.iter_mut().zip(words) {
			four.copy_from_slice(&word.to_le_bytes());
		}
		digest
	}

	/// The first eight words of BLAKE3's hash of `parts`, one after the
	/// other, keyed with `key` (as BLAKE3 reads a key, a word a four bytes,
	/// the lowest first): a compression at a time.
	pub fn keyed(&mut self, key: [u32; 8], parts: &[&[u8]]) -> [u32; 8] {
		self.whole((key, KEYED_HASH), parts)
	}

	/// The same, of BLAKE3's hash with no key ([`blake3::hash_parts`]).
	pub fn plain(&mut self, parts: &[&[u8]]) -> [u32; 8] {
		self.whole((blake3::IV, 0), parts)
	}

	/// The hash of `parts` from `key`, each compression with the flag `mode`
	/// as well: whether it's keyed.
	fn whole(&mut self, key: ([u32; 8], u32), parts: &[&[u8]]) -> [u32; 8] {
		let total: usize = parts.iter().map(|part| part.len()).sum();
		// Nothing at all is still a chunk: of no bytes.
		let chunks = total.div_ceil(CHUNK_LEN).max(1);
		self.subtree(key, parts, total, 0, chunks, true)
	}

	/// What `count` chunks from chunk `first` on give: as BLAKE3 has it, a
	/// chunk's last compression, or a parent's of the subtree of the most
	/// chunks that's a power of two less than `count`, and the rest.
	/// `root` says whether it's the whole hash.
	fn subtree(
		&mut self,
		key: ([u32; 8], u32),
		parts: &[&[u8]],
		total: usize,
		first: usize,
		count: usize,
		root: bool,
	) -> [u32; 8] {
		let root = if root { ROOT } else { 0 };
		if count == 1 {
			return self.chunk(key, parts, total, first, root);
		}
		let left = 1 << (count - 1).ilog2();
		let a = self.subtree(key, parts, total, first, left, false);
		let b = self.subtree(key, parts, total, first + left, count - left, false);
		self.push(Call {
			cv: key.0,
			block: std::array::from_fn(|at| if at < 8 { a[at] } else { b[at - 8] }),
			len: BLOCK_LEN as u32,
			flags: key.1 | PARENT | root,
			counter: 0,
		})
	}

	/// What chunk `at` gives, its last compression with the flags `root`.
	fn chunk(
		&mut self,
		(key, mode): ([u32; 8], u32),
		parts: &[&[u8]],
		total: usize,
		at: usize,
		root: u32,
	) -> [u32; 8] {
		let start = at * CHUNK_LEN;
		let len = (total - start).min(CHUNK_LEN);
		// Nothing at all is still a block: of no bytes.
		let blocks = len.div_ceil(BLOCK_LEN).max(1);
		let mut cv = key;
		for block in 0..blocks {
			let from = start + block * BLOCK_LEN;
			let len = (start + len - from).min(BLOCK_LEN);
			let mut whole = [0u8; BLOCK_LEN];
			bytes_at(parts, from, &mut whole[..len]);
			let mut flags = mode;
			if block == 0 {
				flags |= CHUNK_START;
			}
			if block + 1 == blocks {
				flags |= CHUNK_END | root;
			}
			let word = |at: usize| u32::from_le_bytes(std::array::from_fn(|i| whole[4 * at + i]));
			cv = self.push(Call {
				cv,
				block: std::array::from_fn(word),
				len: len as u32,
				flags,
				counter: at as u32,
			});
		}
		cv
	}

	/// Puts the compressions of `other` with these: one table then does
	/// both.
	pub fn append(&mut self, other: &Compressions) {
		assert!(
			self.calls.len() + other.calls.len() <= self.calls.capacity(),
			"more compressions than there's room for"
		);
		self.calls.extend_from_slice(&other.calls);
	}

	/// Has the table be of `2^log_rows` rows at the least.
	pub fn at_least(&mut self, log_rows: usize) {
		self.least = log_rows;
	}

	/// How many rows the table has, as a power of two: with rows that aren't
	/// in use to fill it out.
	pub fn log_rows(&self) -> usize {
		let needed = self.calls.len().next_power_of_two().trailing_zeros() as usize;
		needed.max(self.least)
	}

	/// Into `out`, the rows of the table, of the circuit `circuit` is
	/// ([`circuit`]): of `2^log_rows` rows.
	pub fn rows(&self, circuit: &Circuit, out: &mut [u32]) {
		let cols = 1usize << circuit.log_cols;
		assert!(
			out.len() == cols << self.log_rows(),
			"rows of another number"
		);
		par::chunks(out, cols, cols << 4, |from, part| {
			// (Those that aren't in use are all the same: made once a chunk.)
			let used = self.calls.len().saturating_sub(from / cols);
			let made = (part.len() / cols).min(used + 1);
			for (at, place) in part[..made * cols].chunks_exact_mut(cols).enumerate() {
				let call = self.calls.get(from / cols + at);
				let (kind, on) = call.map_or((0, 0), |_| (COMPRESSION, !0));
				let call = call.copied().unwrap_or_default();
				let mut free = [0u32; FREE];
				free[..4].copy_from_slice(&[kind, call.len, call.flags, call.counter]);
				free[4..12].copy_from_slice(&call.cv);
				free[12..28].copy_from_slice(&call.block);
				free[28] = on;
				let mut concrete = Concrete::new(place, &free, &[], &[], &[]);
				row(&mut concrete);
				concrete.finish();
			}
			for at in made..part.len() / cols {
				part.copy_within((made - 1) * cols..made * cols, at * cols);
			}
		});
	}
}

/// Into `out`, the bytes of `parts`, one after the other, from byte `from`
/// on.
fn bytes_at(parts: &[&[u8]], mut from: usize, out: &mut [u8]) {
	let mut filled = 0;
	for part in parts {
		if filled == out.len() {
			break;
		}
		if from >= part.len() {
			from -= part.len();
			continue;
		}
		let take = (part.len() - from).min(out.len() - filled);
		out[filled..filled + take].copy_from_slice(&part[from..from + take]);
		filled += take;
		from = 0;
	}
	assert!(filled == out.len(), "bytes past the parts' end");
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::argument::{Proof, Prover, Stated, Verifier};
	use crate::circuit::{Table, balanced};
	use crate::commit::Params;
	use crate::domain;
	use crate::test_support::{FuzzRng, allocations_during};
	use crate::transcript::Transcript;
	use std::sync::OnceLock;

	/// The circuit, made once for all the tests.
	fn shared() -> &'static Circuit {
		static CIRCUIT: OnceLock<Circuit> = OnceLock::new();
		CIRCUIT.get_or_init(circuit)
	}

	/// A table of the compressions.
	fn table(words: &[u32]) -> Table<'_> {
		Table {
			circuit: shared(),
			words,
			program: &[],
			public: &[],
		}
	}

	/// The rows of `all`.
	fn rows_of(all: &Compressions) -> Vec<u32> {
		let mut words = vec![0; 512 << all.log_rows()];
		all.rows(shared(), &mut words);
		words
	}

	/// Some compressions of no pattern.
	fn calls(seed: u64, count: usize) -> Vec<Call> {
		let mut rng = FuzzRng::new(seed);
		let mut word = || rng.next() as u32;
		let call = |_| Call {
			cv: std::array::from_fn(|_| word()),
			block: std::array::from_fn(|_| word()),
			len: word() % 65,
			flags: word() % 128,
			counter: word(),
		};
		(0..count).map(call).collect()
	}

	/// The compressions `calls`, gathered.
	fn gathered(calls: &[Call]) -> Compressions {
		let mut all = Compressions::with_room(calls.len());
		for call in calls {
			all.push(*call);
		}
		all
	}

	/// A table that asks: a row holds a compression and what it's said to
	/// give, and sends the list that says so. Nothing else is said of its
	/// words.
	fn asker() -> Circuit {
		let mut symbolic = Symbolic::new();
		let first = symbolic.free();
		for _ in 1..4 + 8 + 16 + 8 {
			symbolic.free();
		}
		let at = symbolic.place(&first);
		let four = |from: usize| Sum::of(Source::Row, at + from, 4);
		let (cv, block) = ([4, 8].map(four), [12, 16, 20, 24].map(four));
		symbolic.send(ask::compression(four(0), cv, block, [28, 32].map(four)));
		symbolic.finish(0, 0)
	}

	/// The rows of a table that asks for `calls`, each said to give what
	/// `given` makes of it.
	fn asking(circuit: &Circuit, calls: &[Call], given: impl Fn(&Call) -> [u32; 8]) -> Vec<u32> {
		let cols = 1usize << circuit.log_cols;
		let mut words = vec![0u32; cols * calls.len().next_power_of_two()];
		for (call, row) in calls.iter().zip(words.chunks_exact_mut(cols)) {
			let head = [COMPRESSION, call.len, call.flags, call.counter];
			let all = head.iter().chain(&call.cv).chain(&call.block);
			let all: Vec<u32> = all.copied().chain(given(call)).collect();
			row[..all.len()].copy_from_slice(&all);
		}
		words
	}

	#[test]
	fn the_circuit() {
		// A row and its constraints are each within 512: there's room for
		// a compression and for saying it, and for little more.
		let circuit = shared();
		assert_eq!((circuit.log_cols, circuit.program_cols), (9, 0));
		assert_eq!(circuit.constraints.len(), 448 + 3 + 27 + 8);
		assert!(circuit.muls.is_empty() && circuit.sends.is_empty());
		assert_eq!(circuit.receives.len(), 1);
		assert_eq!(circuit.receives[0].len(), 9);
		assert!(circuit.public_sends.is_empty());
	}

	#[test]
	fn each_compression_is_a_row() {
		// Each compression is a row that holds, and receives the list that
		// says it: and the rows not in use receive nothing.
		for count in [0, 1, 3, 4] {
			let asked = calls(count as u64, count);
			let mut all = Compressions::with_room(count);
			for call in &asked {
				assert_eq!(all.push(*call), call.given());
			}
			assert_eq!((all.len(), all.is_empty()), (count, count == 0));
			assert_eq!(all.calls(), asked);
			let words = rows_of(&all);
			assert_eq!(words.len(), 512 * count.next_power_of_two());
			let table = table(&words);
			assert_eq!(table.broken(), None);
			let (sent, received) = table.traffic();
			assert!(sent.is_empty());
			let said: Vec<Vec<F>> = asked.iter().map(|call| call.said().to_vec()).collect();
			assert_eq!(received, said);
		}
		// What a compression gives is BLAKE3's.
		let call = calls(9, 1)[0];
		let counter = u64::from(call.counter);
		let out = blake3::compress(&call.cv, &call.block, counter, call.len, call.flags);
		assert_eq!(call.given(), out[..8]);
	}

	#[test]
	fn on_threads_the_rows_are_made() {
		// Rows enough to be divided among the threads: each the same as
		// made alone.
		crate::par::tests::started();
		let asked = calls(40, 61);
		let all = gathered(&asked);
		let words = rows_of(&all);
		assert_eq!(table(&words).broken(), None);
		for (at, call) in asked.iter().enumerate().step_by(7) {
			let alone = rows_of(&gathered(&[*call]));
			assert_eq!(words[512 * at..512 * (at + 1)], alone[..]);
		}
		assert_eq!(table(&words).traffic().1.len(), 61);
		// Those that aren't in use too, wherever the threads' parts are cut.
		let none = rows_of(&gathered(&[]));
		for count in [0, 1, 15, 16, 17, 40, 63, 64] {
			let mut some = gathered(&calls(41, count));
			some.at_least(6);
			let words = rows_of(&some);
			assert_eq!(words.len(), 64 * 512);
			let unused = &words[512 * count..];
			assert!(unused.chunks(512).all(|row| row == none), "{count}");
			assert_eq!(table(&words).traffic().1.len(), count);
			assert_eq!(table(&words).broken(), None);
		}
	}

	#[test]
	fn rows_at_the_least() {
		let mut all = gathered(&calls(1, 1));
		assert_eq!(all.log_rows(), 0);
		all.at_least(2);
		assert_eq!(all.log_rows(), 2);
		let words = rows_of(&all);
		assert_eq!(words.len(), 4 * 512);
		assert_eq!(table(&words).broken(), None);
		assert_eq!(table(&words).traffic().1.len(), 1);
		// Cleared, there are none, and no fewest.
		all.clear();
		assert_eq!((all.len(), all.log_rows()), (0, 0));
	}

	#[test]
	fn no_row_says_what_isnt_so() {
		// No word a row's list names can be other than it is: a row can't
		// say a compression that's not one.
		let asked = calls(5, 3);
		let words = rows_of(&gathered(&asked));
		let given = shared().receives[0][7].elements[0].word;
		// The kind, the length, the flags, the chaining value, the block,
		// whether it's in use: and what's given.
		for at in (0..FREE).chain(given..given + 8) {
			for bit in [1, 1 << 31] {
				let mut altered = words.clone();
				altered[512 + at] ^= bit;
				assert!(table(&altered).broken().is_some(), "word {at}");
			}
		}
		// A row not in use has nothing in it: not a kind, not anything to
		// hash, and nothing given.
		for at in (0..FREE).chain(given..given + 8) {
			let mut altered = words.clone();
			assert_eq!(altered[3 * 512 + at], 0);
			altered[3 * 512 + at] ^= 1;
			assert!(table(&altered).broken().is_some(), "word {at}");
		}
		// Nor is a row in use by its kind alone, or by all but its kind.
		let mut altered = words.clone();
		altered[3 * 512] = COMPRESSION;
		assert!(table(&altered).broken().is_some());
		let mut altered = words.clone();
		altered[512] = 0;
		assert!(table(&altered).broken().is_some());
	}

	#[test]
	fn in_use_is_all_ones() {
		// A row whose word for being in use is some ones and not all, made
		// as a row is, of a compression whose words are all within those
		// ones: what it says it gives is only some of what's given, and it
		// doesn't hold.
		for on in [1, !0 ^ 2, !0 ^ (1 << 31), 0x5555_5555] {
			let call = calls(6, 1)[0];
			let mut free = [0u32; FREE];
			free[..4].copy_from_slice(&[COMPRESSION, call.len, call.flags, call.counter]);
			free[4..12].copy_from_slice(&call.cv);
			free[12..28].copy_from_slice(&call.block);
			for word in &mut free[1..28] {
				*word &= on;
			}
			free[28] = on;
			let mut words = vec![0; 512];
			let mut concrete = Concrete::new(&mut words, &free, &[], &[], &[]);
			row(&mut concrete);
			concrete.finish();
			assert!(table(&words).broken().is_some(), "{on:#x}");
		}
	}

	#[test]
	fn what_is_asked_is_done() {
		// A table that asks, and the table that does what's asked: what the
		// one sends is what the other receives.
		let asked = calls(7, 3);
		let (asker, done) = (asker(), rows_of(&gathered(&asked)));
		let with = |words: &[u32]| {
			let asking = Table {
				circuit: &asker,
				words,
				program: &[],
				public: &[],
			};
			balanced(&[asking, table(&done)])
		};
		assert!(with(&asking(&asker, &asked, Call::given)));
		// In any order.
		let other = [asked[2], asked[0], asked[1]];
		assert!(with(&asking(&asker, &other, Call::given)));
		// One said to give what it doesn't: nothing does that.
		let wrong = |call: &Call| {
			let mut given = call.given();
			given[3] ^= 1;
			given
		};
		assert!(!with(&asking(&asker, &asked, wrong)));
		// One that wasn't done; one done and not asked for; and one asked
		// for twice and done once.
		assert!(!with(&asking(&asker, &calls(8, 3), Call::given)));
		assert!(!with(&asking(&asker, &asked[..2], Call::given)));
		let twice = [asked[0], asked[0], asked[1], asked[2]];
		assert!(!with(&asking(&asker, &twice, Call::given)));
		// Nothing asked of nothing done.
		let none = rows_of(&Compressions::with_room(0));
		assert!(balanced(&[table(&none)]));
	}

	#[test]
	fn proven_with_whoever_asks() {
		// The two, proven together.
		let asked = calls(11, 2);
		let (asker, done) = (asker(), rows_of(&gathered(&asked)));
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
		let proven = |given: &dyn Fn(&Call) -> [u32; 8]| {
			let words = asking(&asker, &asked, given);
			let asking = Table {
				circuit: &asker,
				words: &words,
				program: &[],
				public: &[],
			};
			let tables = [asking, table(&done)];
			let stated = [Stated::of(&tables[0]), Stated::of(&tables[1])];
			let mut proof = Proof::shaped(&template, &stated);
			let mut transcript = Transcript::new(b"asked");
			let mut prover = Prover::new(&template, &stated);
			prover.prove(&tables, None, &mut transcript, &mut proof);
			let mut transcript = Transcript::new(b"asked");
			Verifier::new(&template, &stated).verify(&stated, None, &proof, &mut transcript)
		};
		assert!(proven(&Call::given));
		assert!(!proven(&|call| call.given().map(|word| word ^ 2)));
	}

	#[test]
	fn a_hash_a_compression_at_a_time() {
		// A hash, a compression at a time, is the hash: and each
		// compression begins from what the one before gave.
		let bytes: Vec<u8> = (0..1024u32).map(|at| (at * 11 + 5) as u8).collect();
		for len in [0, 1, 63, 64, 65, 128, 500, 1024] {
			let mut all = Compressions::with_room(16);
			let digest = all.hash(Domain::Leaf, &[&bytes[..len]]);
			assert_eq!(
				digest,
				domain::hash(Domain::Leaf, &[&bytes[..len]]),
				"{len} bytes"
			);
			let calls = all.calls();
			assert_eq!(calls.len(), len.div_ceil(64).max(1));
			assert_eq!(calls[0].cv, [Domain::Leaf as u32, 0, 0, 0, 0, 0, 0, 0]);
			for two in calls.windows(2) {
				assert_eq!(two[1].cv, two[0].given());
			}
			let lens: u32 = calls.iter().map(|call| call.len).sum();
			assert_eq!(lens as usize, len);
			// In parts, it's the same.
			let (one, two) = bytes[..len].split_at(len / 3);
			let mut parts = Compressions::with_room(16);
			assert_eq!(parts.hash(Domain::Leaf, &[one, &[], two]), digest);
			assert_eq!(parts.calls(), all.calls());
		}
	}

	#[test]
	fn nothing_allocates() {
		let bytes = [7u8; 300];
		let mut all = Compressions::with_room(16);
		let more = gathered(&calls(3, 2));
		let mut words = vec![0; 512 * 8];
		// Made before, should this test be the first to need it.
		let circuit = shared();
		let n = allocations_during(|| {
			all.hash(Domain::Output, &[&bytes[..100], &bytes[100..]]);
			all.append(&more);
			all.push(Call::default());
			all.rows(circuit, &mut words);
			all.clear();
		});
		assert_eq!(n, 0);
		assert_eq!(table(&words).traffic().1.len(), 5 + 2 + 1);
	}

	#[test]
	fn a_hash_with_no_key() {
		let bytes: Vec<u8> = (0..3000u32).map(|at| (at * 5 + 1) as u8).collect();
		for (len, count) in [(0, 1), (102, 2), (1024, 16), (3000, 49)] {
			let mut all = Compressions::with_room(64);
			let given = all.plain(&[&bytes[..len / 3], &bytes[len / 3..len]]);
			let given: Vec<u8> = given.iter().flat_map(|word| word.to_le_bytes()).collect();
			assert_eq!(given, blake3::hash(&bytes[..len]), "{len} bytes");
			assert_eq!(all.len(), count);
			assert!(all.calls().iter().all(|call| call.flags & KEYED_HASH == 0));
			assert!(
				all.calls()
					.iter()
					.all(|call| call.flags & CHUNK_START == 0 || call.cv == blake3::IV)
			);
		}
	}

	#[test]
	fn a_hash_of_more_than_a_chunk() {
		// As BLAKE3 has it, with any key: each chunk from the key, its
		// blocks counted as of it, and the parents from the key, the last
		// of them the root.
		let bytes: Vec<u8> = (0..5000u32).map(|at| (at * 7 + 3) as u8).collect();
		let key: [u8; 32] = std::array::from_fn(|at| (at * 9) as u8);
		let words: [u32; 8] =
			std::array::from_fn(|at| u32::from_le_bytes(std::array::from_fn(|i| key[4 * at + i])));
		for (len, count) in [(1025, 18), (1088, 18), (2048, 33), (3073, 52), (5000, 83)] {
			let mut all = Compressions::with_room(100);
			let (one, two) = bytes[..len].split_at(len / 2);
			let given = all.keyed(words, &[one, two]);
			let hash = blake3::keyed_hash(&key, &bytes[..len]);
			let given: Vec<u8> = given.iter().flat_map(|word| word.to_le_bytes()).collect();
			assert_eq!(given, hash, "{len} bytes");
			let calls = all.calls();
			assert_eq!(calls.len(), count, "{len} bytes");
			assert!(calls.iter().all(|call| call.flags & KEYED_HASH != 0));
			let roots = calls.iter().filter(|call| call.flags & ROOT != 0);
			assert_eq!(roots.count(), 1);
			assert_eq!(calls[count - 1].flags, KEYED_HASH | PARENT | ROOT);
			let chunks = len.div_ceil(CHUNK_LEN);
			let starts = calls.iter().filter(|call| call.flags & CHUNK_START != 0);
			let counters: Vec<u32> = starts.map(|call| call.counter).collect();
			assert_eq!(counters, (0..chunks as u32).collect::<Vec<_>>());
			let parents = calls.iter().filter(|call| call.flags & PARENT != 0);
			assert!(
				parents
					.clone()
					.all(|call| call.counter == 0 && call.cv == words)
			);
			assert_eq!(parents.count(), chunks - 1);
		}
	}

	#[test]
	#[should_panic(expected = "more compressions than there's room for")]
	fn more_than_there_is_room_for() {
		Compressions::with_room(1).hash(Domain::Leaf, &[&[0; 65]]);
	}

	#[test]
	#[should_panic(expected = "more compressions than there's room for")]
	fn appending_more_than_there_is_room_for() {
		let mut all = gathered(&calls(1, 2));
		all.append(&gathered(&calls(2, 1)));
	}

	#[test]
	#[should_panic(expected = "rows of another number")]
	fn rows_into_room_of_another_size() {
		gathered(&calls(1, 3)).rows(shared(), &mut [0; 512 * 2]);
	}

	#[test]
	fn the_asking_tables_circuit() {
		// The table that asks, in these tests, is as narrow as what it says.
		let asker = asker();
		assert_eq!((asker.log_cols, asker.constraints.len()), (6, 0));
		assert_eq!(asker.sends[0].len(), 9);
	}
}
