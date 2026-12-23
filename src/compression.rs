//! The compression table: a table whose every row is one use of BLAKE3's
//! compression function, done for whoever asks ([`crate::ask`]). It's the
//! one table of a block's proof that has the compression's constraints:
//! every other table that wants something hashed asks this one, a block at
//! a time.
//!
//! # A row
//!
//! A chaining value, a block of sixteen words, how many bytes of the block
//! are hashed, and BLAKE3's flags: and the first eight words of what the
//! compression gives for them ([`crate::circuit::compress`]). The counter
//! is nothing: all a proof hashes is less than a chunk. The row receives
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
//! A hash of some bytes, in a domain ([`crate::domain`]), is a compression
//! for each 64 bytes of them: the first from the domain's key, each after
//! it from what the one before gave ([`Compressions::hash`]).
//!
//! # Memory
//!
//! The circuit is made once, as the node starts. The compressions a proof
//! asks for are gathered into room taken once ([`Compressions::with_room`]),
//! and the rows are made into the caller's memory, divided among the
//! prover's threads ([`crate::par`]): after setup, nothing allocates.

use crate::ask::{self, COMPRESSION};
use crate::blake3::{self, BLOCK_LEN, CHUNK_END, CHUNK_LEN, CHUNK_START, KEYED_HASH, ROOT};
use crate::circuit::{Circuit, Concrete, Ctx, Source, Sum, Symbolic, compress};
use crate::domain::{Domain, Hash};
use crate::field::F;
use crate::par;

/// How many words of a row are free: the kind, the length and the flags,
/// the chaining value, the block, and whether the row is in use.
const FREE: usize = 3 + 8 + 16 + 1;

/// One compression: what goes in.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Call {
	pub cv: [u32; 8],
	pub block: [u32; 16],
	/// How many bytes of the block are hashed.
	pub len: u32,
	pub flags: u32,
}

impl Call {
	/// What it gives: the first eight words.
	pub fn given(&self) -> [u32; 8] {
		let out = blake3::compress(&self.cv, &self.block, 0, self.len, self.flags);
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
		// The head is three words; the rest are four to an element.
		fn four(words: &[u32]) -> impl Iterator<Item = &[u32]> {
			words.as_chunks::<4>().0.iter().map(|four| four.as_slice())
		}
		let rest = four(&self.cv).chain(four(&self.block)).chain(four(&given));
		let mut rest = rest.map(element);
		let head = element(&[COMPRESSION, self.len, self.flags]);
		std::array::from_fn(|at| match at {
			0 => head,
			_ => rest.next().expect("eight parts after the head"),
		})
	}
}

/// What a row computes, as it is run: the parts its list names.
struct Row<V> {
	/// The kind, and after it the length and the flags.
	kind: V,
	cv: [V; 8],
	block: [V; 16],
	/// What the compression gives, or nothing.
	given: [V; 8],
}

/// A row, written once.
fn row<C: Ctx>(c: &mut C) -> Row<C::V> {
	let (kind, len, flags) = (c.free(), c.free(), c.free());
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
	for word in [&len, &flags].into_iter().chain(&cv).chain(&block) {
		c.disjoint(word, &off);
	}
	let nothing = c.constant(0);
	let out = compress(c, &cv, &block, &[nothing.clone(), nothing, len, flags]);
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
	let head = Sum::of(Source::Row, symbolic.place(&made.kind), 3);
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
	/// [`crate::domain::hash`] gives, a compression at a time, each from
	/// what the one before gave. At most a chunk.
	pub fn hash(&mut self, domain: Domain, parts: &[&[u8]]) -> Hash {
		let total: usize = parts.iter().map(|part| part.len()).sum();
		assert!(total <= CHUNK_LEN, "more than is hashed as one chunk");
		let mut bytes = parts.iter().flat_map(|part| part.iter().copied());
		let mut cv = [domain as u32, 0, 0, 0, 0, 0, 0, 0];
		// Nothing at all is still a block: of no bytes.
		let blocks = total.div_ceil(BLOCK_LEN).max(1);
		for at in 0..blocks {
			let len = (total - BLOCK_LEN * at).min(BLOCK_LEN);
			let mut whole = [0u8; BLOCK_LEN];
			for byte in &mut whole[..len] {
				*byte = bytes.next().expect("as many bytes as there are");
			}
			let mut flags = KEYED_HASH;
			if at == 0 {
				flags |= CHUNK_START;
			}
			if at + 1 == blocks {
				flags |= CHUNK_END | ROOT;
			}
			let word = |at: usize| u32::from_le_bytes(std::array::from_fn(|i| whole[4 * at + i]));
			cv = self.push(Call {
				cv,
				block: std::array::from_fn(word),
				len: len as u32,
				flags,
			});
		}
		let mut digest = [0; 32];
		for (four, word) in digest.as_chunks_mut::<4>().0.iter_mut().zip(cv) {
			four.copy_from_slice(&word.to_le_bytes());
		}
		digest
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
			for (at, place) in part.chunks_exact_mut(cols).enumerate() {
				let call = self.calls.get(from / cols + at);
				let (kind, on) = call.map_or((0, 0), |_| (COMPRESSION, !0));
				let call = call.copied().unwrap_or_default();
				let mut free = [0u32; FREE];
				free[..3].copy_from_slice(&[kind, call.len, call.flags]);
				free[3..11].copy_from_slice(&call.cv);
				free[11..27].copy_from_slice(&call.block);
				free[27] = on;
				let mut concrete = Concrete::new(place, &free, &[], &[], &[]);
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
		for _ in 1..3 + 8 + 16 + 8 {
			symbolic.free();
		}
		let at = symbolic.place(&first);
		let four = |from: usize| Sum::of(Source::Row, at + from, 4);
		let head = Sum::of(Source::Row, at, 3);
		let (cv, block) = ([3, 7].map(four), [11, 15, 19, 23].map(four));
		symbolic.send(ask::compression(head, cv, block, [27, 31].map(four)));
		symbolic.finish(0, 0)
	}

	/// The rows of a table that asks for `calls`, each said to give what
	/// `given` makes of it.
	fn asking(circuit: &Circuit, calls: &[Call], given: impl Fn(&Call) -> [u32; 8]) -> Vec<u32> {
		let cols = 1usize << circuit.log_cols;
		let mut words = vec![0u32; cols * calls.len().next_power_of_two()];
		for (call, row) in calls.iter().zip(words.chunks_exact_mut(cols)) {
			let head = [COMPRESSION, call.len, call.flags];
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
		assert_eq!(circuit.constraints.len(), 448 + 3 + 26 + 8);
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
		let out = blake3::compress(&call.cv, &call.block, 0, call.len, call.flags);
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
			free[..3].copy_from_slice(&[COMPRESSION, call.len, call.flags]);
			free[3..11].copy_from_slice(&call.cv);
			free[11..27].copy_from_slice(&call.block);
			for word in &mut free[1..27] {
				*word &= on;
			}
			free[27] = on;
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
		let n = allocations_during(|| {
			all.hash(Domain::Output, &[&bytes[..100], &bytes[100..]]);
			all.append(&more);
			all.push(Call::default());
			all.rows(shared(), &mut words);
			all.clear();
		});
		assert_eq!(n, 0);
		assert_eq!(table(&words).traffic().1.len(), 5 + 2 + 1);
	}

	#[test]
	#[should_panic(expected = "more than is hashed as one chunk")]
	fn hashing_more_than_a_chunk() {
		Compressions::with_room(32).hash(Domain::Leaf, &[&[0; 1000], &[0; 25]]);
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
