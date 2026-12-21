//! BLAKE3, written from the specification
//! (<https://github.com/BLAKE3-team/BLAKE3-specs>) and following the
//! structure of the official reference implementation.
//!
//! Portable code only: no SIMD, no multithreading, no allocation and no
//! `unsafe`. Supports all three modes (hash, keyed hash and key derivation),
//! input given in pieces, and output of any length (the "XOF"). Tested
//! against the official test vectors in `blake3/test_vectors.json`.

/// Default output length in bytes.
pub const OUT_LEN: usize = 32;
/// Key length in bytes, for `keyed_hash`.
pub const KEY_LEN: usize = 32;

const BLOCK_LEN: usize = 64;
const CHUNK_LEN: usize = 1024;

// Domain flags.
const CHUNK_START: u32 = 1 << 0;
const CHUNK_END: u32 = 1 << 1;
const PARENT: u32 = 1 << 2;
const ROOT: u32 = 1 << 3;
const KEYED_HASH: u32 = 1 << 4;
const DERIVE_KEY_CONTEXT: u32 = 1 << 5;
const DERIVE_KEY_MATERIAL: u32 = 1 << 6;

/// The same initial values as SHA-256.
const IV: [u32; 8] = [
	0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
];

const MSG_PERMUTATION: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

/// Hashes `input`.
pub fn hash(input: &[u8]) -> [u8; OUT_LEN] {
	Hasher::new().update(input).finalize()
}

/// Hashes `input` with a secret `key`: a MAC or PRF.
pub fn keyed_hash(key: &[u8; KEY_LEN], input: &[u8]) -> [u8; OUT_LEN] {
	Hasher::new_keyed(key).update(input).finalize()
}

/// Derives a key from `key_material`. `context` should be a hard-coded,
/// globally unique string describing what the key is for, e.g.
/// "tabminer 2026-12-21 session keys".
pub fn derive_key(context: &str, key_material: &[u8]) -> [u8; OUT_LEN] {
	Hasher::new_derive_key(context)
		.update(key_material)
		.finalize()
}

/// Incremental hasher: feed input with `update`, then read any amount of
/// output with `finalize` or `finalize_xof`.
///
/// Deliberately not `Debug`: in keyed mode it holds the key.
#[derive(Clone)]
pub struct Hasher {
	chunk_state: ChunkState,
	key_words: [u32; 8],
	/// Chaining values of completed subtrees. 54 is enough for 2^64 bytes of
	/// input (2^54 chunks).
	cv_stack: [[u32; 8]; 54],
	cv_stack_len: u8,
	flags: u32,
}

impl Default for Hasher {
	fn default() -> Self {
		Self::new()
	}
}

impl Hasher {
	/// For plain hashing.
	pub fn new() -> Self {
		Self::with_key_words(IV, 0)
	}

	/// For keyed hashing.
	pub fn new_keyed(key: &[u8; KEY_LEN]) -> Self {
		Self::with_key_words(words(key), KEYED_HASH)
	}

	/// For key derivation; see `derive_key`.
	pub fn new_derive_key(context: &str) -> Self {
		let mut context_hasher = Self::with_key_words(IV, DERIVE_KEY_CONTEXT);
		context_hasher.update(context.as_bytes());
		let context_key = context_hasher.finalize();
		Self::with_key_words(words(&context_key), DERIVE_KEY_MATERIAL)
	}

	fn with_key_words(key_words: [u32; 8], flags: u32) -> Self {
		Self {
			chunk_state: ChunkState::new(key_words, 0, flags),
			key_words,
			cv_stack: [[0; 8]; 54],
			cv_stack_len: 0,
			flags,
		}
	}

	/// Adds more input. Splitting the input differently never changes the
	/// result.
	pub fn update(&mut self, mut input: &[u8]) -> &mut Self {
		while !input.is_empty() {
			// A full chunk is only finished once more input arrives, because
			// if it turns out to be the last one it's the root and is
			// compressed differently.
			if self.chunk_state.len() == CHUNK_LEN {
				let chunk_cv = self.chunk_state.output().chaining_value();
				let total_chunks = self.chunk_state.chunk_counter + 1;
				self.add_chunk_chaining_value(chunk_cv, total_chunks);
				self.chunk_state = ChunkState::new(self.key_words, total_chunks, self.flags);
			}
			let take = (CHUNK_LEN - self.chunk_state.len()).min(input.len());
			self.chunk_state.update(&input[..take]);
			input = &input[take..];
		}
		self
	}

	/// The default 32-byte output.
	pub fn finalize(&self) -> [u8; OUT_LEN] {
		let mut out = [0; OUT_LEN];
		self.finalize_xof(&mut out);
		out
	}

	/// Fills `out` with output of any length. Shorter outputs are prefixes of
	/// longer ones.
	pub fn finalize_xof(&self, out: &mut [u8]) {
		let mut output = self.chunk_state.output();
		for cv in self.cv_stack[..self.cv_stack_len as usize].iter().rev() {
			output = parent_output(*cv, output.chaining_value(), self.key_words, self.flags);
		}
		output.root_output_bytes(out);
	}

	/// Merges completed subtrees, like carrying in binary addition: the
	/// number of trailing zero bits in `total_chunks` is how many merges
	/// this chunk completes.
	fn add_chunk_chaining_value(&mut self, mut new_cv: [u32; 8], mut total_chunks: u64) {
		while total_chunks & 1 == 0 {
			self.cv_stack_len -= 1;
			let left = self.cv_stack[self.cv_stack_len as usize];
			new_cv = parent_output(left, new_cv, self.key_words, self.flags).chaining_value();
			total_chunks >>= 1;
		}
		self.cv_stack[self.cv_stack_len as usize] = new_cv;
		self.cv_stack_len += 1;
	}
}

/// The state of the chunk currently being hashed.
#[derive(Clone)]
struct ChunkState {
	chaining_value: [u32; 8],
	chunk_counter: u64,
	block: [u8; BLOCK_LEN],
	block_len: u8,
	blocks_compressed: u8,
	flags: u32,
}

impl ChunkState {
	fn new(key_words: [u32; 8], chunk_counter: u64, flags: u32) -> Self {
		Self {
			chaining_value: key_words,
			chunk_counter,
			block: [0; BLOCK_LEN],
			block_len: 0,
			blocks_compressed: 0,
			flags,
		}
	}

	fn len(&self) -> usize {
		BLOCK_LEN * self.blocks_compressed as usize + self.block_len as usize
	}

	fn start_flag(&self) -> u32 {
		if self.blocks_compressed == 0 {
			CHUNK_START
		} else {
			0
		}
	}

	fn update(&mut self, mut input: &[u8]) {
		while !input.is_empty() {
			// Like chunks, a full block is only compressed once more input
			// arrives, since the last block of a chunk is flagged differently.
			if self.block_len as usize == BLOCK_LEN {
				self.chaining_value = first_8_words(compress(
					&self.chaining_value,
					&words(&self.block),
					self.chunk_counter,
					BLOCK_LEN as u32,
					self.flags | self.start_flag(),
				));
				self.blocks_compressed += 1;
				self.block = [0; BLOCK_LEN];
				self.block_len = 0;
			}
			let start = self.block_len as usize;
			let take = (BLOCK_LEN - start).min(input.len());
			self.block[start..start + take].copy_from_slice(&input[..take]);
			self.block_len += take as u8;
			input = &input[take..];
		}
	}

	fn output(&self) -> Output {
		Output {
			input_chaining_value: self.chaining_value,
			block_words: words(&self.block),
			counter: self.chunk_counter,
			block_len: self.block_len as u32,
			flags: self.flags | self.start_flag() | CHUNK_END,
		}
	}
}

/// A compression waiting to happen: either a node's chaining value, or, for
/// the root, any number of output bytes.
#[derive(Clone, Copy)]
struct Output {
	input_chaining_value: [u32; 8],
	block_words: [u32; 16],
	counter: u64,
	block_len: u32,
	flags: u32,
}

impl Output {
	fn chaining_value(&self) -> [u32; 8] {
		first_8_words(compress(
			&self.input_chaining_value,
			&self.block_words,
			self.counter,
			self.block_len,
			self.flags,
		))
	}

	/// The root's output: each 64-byte block comes from compressing the root
	/// node again with an incrementing output counter.
	fn root_output_bytes(&self, out: &mut [u8]) {
		for (output_block_counter, out_block) in out.chunks_mut(2 * OUT_LEN).enumerate() {
			let words = compress(
				&self.input_chaining_value,
				&self.block_words,
				output_block_counter as u64,
				self.block_len,
				self.flags | ROOT,
			);
			for (word, out_word) in words.iter().zip(out_block.chunks_mut(4)) {
				out_word.copy_from_slice(&word.to_le_bytes()[..out_word.len()]);
			}
		}
	}
}

fn parent_output(left: [u32; 8], right: [u32; 8], key_words: [u32; 8], flags: u32) -> Output {
	let mut block_words = [0; 16];
	block_words[..8].copy_from_slice(&left);
	block_words[8..].copy_from_slice(&right);
	Output {
		input_chaining_value: key_words,
		block_words,
		counter: 0,
		block_len: BLOCK_LEN as u32,
		flags: PARENT | flags,
	}
}

/// The compression function: 7 rounds over a 16-word state.
fn compress(
	chaining_value: &[u32; 8],
	block_words: &[u32; 16],
	counter: u64,
	block_len: u32,
	flags: u32,
) -> [u32; 16] {
	let cv = chaining_value;
	let mut state = [
		cv[0],
		cv[1],
		cv[2],
		cv[3],
		cv[4],
		cv[5],
		cv[6],
		cv[7],
		IV[0],
		IV[1],
		IV[2],
		IV[3],
		counter as u32,
		(counter >> 32) as u32,
		block_len,
		flags,
	];
	let mut block = *block_words;
	round(&mut state, &block);
	for _ in 0..6 {
		permute(&mut block);
		round(&mut state, &block);
	}
	for i in 0..8 {
		state[i] ^= state[i + 8];
		state[i + 8] ^= cv[i];
	}
	state
}

fn round(state: &mut [u32; 16], m: &[u32; 16]) {
	// Columns.
	g(state, 0, 4, 8, 12, m[0], m[1]);
	g(state, 1, 5, 9, 13, m[2], m[3]);
	g(state, 2, 6, 10, 14, m[4], m[5]);
	g(state, 3, 7, 11, 15, m[6], m[7]);
	// Diagonals.
	g(state, 0, 5, 10, 15, m[8], m[9]);
	g(state, 1, 6, 11, 12, m[10], m[11]);
	g(state, 2, 7, 8, 13, m[12], m[13]);
	g(state, 3, 4, 9, 14, m[14], m[15]);
}

/// The mixing function.
fn g(state: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
	state[a] = state[a].wrapping_add(state[b]).wrapping_add(mx);
	state[d] = (state[d] ^ state[a]).rotate_right(16);
	state[c] = state[c].wrapping_add(state[d]);
	state[b] = (state[b] ^ state[c]).rotate_right(12);
	state[a] = state[a].wrapping_add(state[b]).wrapping_add(my);
	state[d] = (state[d] ^ state[a]).rotate_right(8);
	state[c] = state[c].wrapping_add(state[d]);
	state[b] = (state[b] ^ state[c]).rotate_right(7);
}

fn permute(m: &mut [u32; 16]) {
	let original = *m;
	for (i, &from) in MSG_PERMUTATION.iter().enumerate() {
		m[i] = original[from];
	}
}

fn first_8_words(words: [u32; 16]) -> [u32; 8] {
	let mut out = [0; 8];
	out.copy_from_slice(&words[..8]);
	out
}

/// Little-endian words from bytes: a 32-byte key or a 64-byte block.
fn words<const N: usize, const B: usize>(bytes: &[u8; B]) -> [u32; N] {
	let mut out = [0; N];
	let (chunks, _) = bytes.as_chunks::<4>();
	for (word, chunk) in out.iter_mut().zip(chunks) {
		*word = u32::from_le_bytes(*chunk);
	}
	out
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::allocations_during;

	/// The official test vectors, unchanged from
	/// <https://github.com/BLAKE3-team/BLAKE3/blob/master/test_vectors/test_vectors.json>
	/// (last changed upstream in commit ae3e8e6b3a5a, 2020-09-29; SHA-256
	/// dcb91ea8accc77e6d6e632af7cdc1a99a9f3ae78cf648da595c7d064db32f624).
	const TEST_VECTORS: &str = include_str!("blake3/test_vectors.json");

	struct Case {
		input_len: usize,
		hash: Vec<u8>,
		keyed_hash: Vec<u8>,
		derive_key: Vec<u8>,
	}

	/// The value of the next `"name": "..."` at or after `from`, and the
	/// offset just past it. The file's layout is fixed, so this is all the
	/// JSON parsing it needs.
	fn string_field<'a>(json: &'a str, name: &str, from: usize) -> (&'a str, usize) {
		let key = format!("\"{name}\": \"");
		let start = from + json[from..].find(&key).unwrap() + key.len();
		let end = start + json[start..].find('"').unwrap();
		(&json[start..end], end)
	}

	fn hex(s: &str) -> Vec<u8> {
		(0..s.len())
			.step_by(2)
			.map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
			.collect()
	}

	fn vectors() -> (Vec<u8>, String, Vec<Case>) {
		let json = TEST_VECTORS;
		let (key, _) = string_field(json, "key", 0);
		let (context, _) = string_field(json, "context_string", 0);
		let mut cases = Vec::new();
		let mut at = 0;
		let input_len_key = "\"input_len\": ";
		while let Some(found) = json[at..].find(input_len_key) {
			let start = at + found + input_len_key.len();
			let digits = json[start..].find(|c: char| !c.is_ascii_digit()).unwrap();
			let input_len = json[start..start + digits].parse().unwrap();
			let (hash, at1) = string_field(json, "hash", start);
			let (keyed_hash, at2) = string_field(json, "keyed_hash", at1);
			let (derive_key, at3) = string_field(json, "derive_key", at2);
			cases.push(Case {
				input_len,
				hash: hex(hash),
				keyed_hash: hex(keyed_hash),
				derive_key: hex(derive_key),
			});
			at = at3;
		}
		(key.as_bytes().to_vec(), context.to_string(), cases)
	}

	/// The test vectors' input: 0, 1, ..., 250, 0, 1, ...
	fn input(len: usize) -> Vec<u8> {
		(0..len).map(|i| (i % 251) as u8).collect()
	}

	fn xof(hasher: &Hasher, len: usize) -> Vec<u8> {
		let mut out = vec![0; len];
		hasher.finalize_xof(&mut out);
		out
	}

	#[test]
	fn official_test_vectors() {
		let (key, context, cases) = vectors();
		let key: [u8; KEY_LEN] = key.try_into().unwrap();
		assert_eq!(cases.len(), 35);
		for case in &cases {
			let input = input(case.input_len);
			let len = case.input_len;
			for (mode, hasher, expected, one_shot) in [
				("hash", Hasher::new(), &case.hash, hash(&input)),
				(
					"keyed_hash",
					Hasher::new_keyed(&key),
					&case.keyed_hash,
					keyed_hash(&key, &input),
				),
				(
					"derive_key",
					Hasher::new_derive_key(&context),
					&case.derive_key,
					derive_key(&context, &input),
				),
			] {
				let mut hasher = hasher;
				hasher.update(&input);
				// Each vector is 131 bytes of extended output...
				assert_eq!(
					&xof(&hasher, expected.len()),
					expected,
					"{mode}, input_len {len}"
				);
				// ...whose first 32 bytes are the default output.
				assert_eq!(hasher.finalize(), expected[..OUT_LEN], "{mode}, {len}");
				assert_eq!(one_shot, expected[..OUT_LEN], "{mode} one-shot, {len}");
			}
		}
	}

	#[test]
	fn splitting_the_input_never_changes_the_result() {
		let input = input(102_400);
		let expected = hash(&input);
		// Piece sizes around the block (64) and chunk (1024) boundaries.
		for piece in [1, 7, 63, 64, 65, 127, 1023, 1024, 1025, 4096, 50_000] {
			let mut hasher = Hasher::new();
			for part in input.chunks(piece) {
				hasher.update(part);
			}
			assert_eq!(hasher.finalize(), expected, "pieces of {piece}");
		}
		// Uneven pieces, including empty ones.
		let mut hasher = Hasher::new();
		let mut rest = &input[..];
		for size in [0, 1, 0, 64, 1000, 3, 1024, 0, 2047].iter().cycle() {
			if rest.is_empty() {
				break;
			}
			let take = (*size).min(rest.len());
			hasher.update(&rest[..take]);
			rest = &rest[take..];
			if *size == 2047 {
				hasher.update(&[]);
			}
		}
		assert_eq!(hasher.finalize(), expected);
	}

	#[test]
	fn shorter_outputs_are_prefixes_of_longer_ones() {
		let mut hasher = Hasher::new_keyed(&[7; KEY_LEN]);
		hasher.update(&input(5000));
		let long = xof(&hasher, 1000);
		for len in [0, 1, 31, 32, 33, 63, 64, 65, 128, 999] {
			assert_eq!(xof(&hasher, len), long[..len], "{len}");
		}
	}

	#[test]
	fn finalize_does_not_consume_the_hasher() {
		let mut hasher = Hasher::new();
		hasher.update(b"abc");
		let first = hasher.finalize();
		assert_eq!(hasher.finalize(), first);
		hasher.update(b"def");
		assert_eq!(hasher.finalize(), hash(b"abcdef"));
	}

	#[test]
	fn modes_and_keys_give_different_outputs() {
		let data = b"tabminer";
		let plain = hash(data);
		let keyed = keyed_hash(&[1; KEY_LEN], data);
		assert_ne!(plain, keyed);
		assert_ne!(keyed, keyed_hash(&[2; KEY_LEN], data));
		assert_ne!(derive_key("context a", data), derive_key("context b", data));
		assert_ne!(derive_key("context a", data), plain);
	}

	#[test]
	fn does_not_allocate() {
		let input = input(10_000);
		let key = [3; KEY_LEN];
		let mut out = [0u8; 300];
		let n = allocations_during(|| {
			hash(&input);
			keyed_hash(&key, &input);
			derive_key("tabminer test", &input);
			let mut hasher = Hasher::new();
			hasher.update(&input[..100]).update(&input[100..]);
			hasher.finalize_xof(&mut out);
		});
		assert_eq!(n, 0);
	}
}
