//! Signatures of transactions, as a table: a row a signature, which checks
//! it as [`crate::sphincs`] does (our parameter set), and asks the other
//! tables for each part ([`crate::ask`]). It's done for whoever asks: what it
//! says is that the key whose seed and root it names signed the message,
//! a transaction's commitment ([`crate::transaction`]).
//!
//! # A row
//!
//! All of a signature, and what it asks for:
//!
//! - **The digest.** BLAKE3, with no key, of the randomizer, the key's seed
//!   and root, the header of the context, the context and the message: 102
//!   bytes, so two compressions, of blocks whose layout is fixed. The
//!   context is the transaction's, so it's in the circuit as constants. The
//!   row has the digest's first 23 bytes as the ten FORS indices, the tree
//!   and the leaf, and holds them to the digest bit by bit, each word with
//!   its first byte highest; bits the digest has that nothing takes are let
//!   be.
//! - **FORS.** For each of the ten trees: a compression of the secret value
//!   the signature has, at the leaf's label, and a climb of fourteen levels
//!   from it ([`crate::climb`]). Then the hash of the ten roots, 160 bytes,
//!   three compressions: the FORS key.
//! - **The layers.** For each of the three: the WOTS+ key from a signature
//!   of the key below ([`crate::wots`]), and a climb of eleven levels from
//!   it, to the root of the layer's tree. The tree and leaf of each layer
//!   are those of the one below, moved up by eleven bits.
//! - **The key.** The last root is the key's.
//!
//! The row receives the list that says the signature: the key's seed and
//! root, and the message. What a signature *is* (the randomizer, the
//! values, the paths) is said nowhere but in what's asked of the other
//! tables, which don't say it either.
//!
//! # A row that's not in use
//!
//! It holds nothing, and asks and says nothing.
//!
//! # Memory
//!
//! The circuit is made once, as the node starts. The rows a proof needs are
//! gathered into room taken once ([`Signatures::with_room`]), with what they
//! ask of the other tables put with those tables'; and made into the
//! caller's memory, divided among the prover's threads ([`crate::par`]).
//! After setup, nothing allocates.

use crate::ask::{self, CLIMB, COMPRESSION, SIGNED, WOTS};
use crate::blake3::{CHUNK_END, CHUNK_START, IV, KEYED_HASH, ROOT};
use crate::circuit::{Circuit, Concrete, Ctx, Source, Sum, Symbolic};
use crate::climb::{self, Climbs};
use crate::compression::{Call, Compressions};
use crate::field::F;
use crate::par;
use crate::sphincs::{PUBLIC_KEY_SIZE, SIGNATURE_SIZE};
use crate::transaction::CONTEXT;
use crate::wots::{self, Wots};

/// Our set's sizes ([`crate::sphincs`]).
const N: usize = 16;
const FORS_TREES: usize = 10;
const FORS_HEIGHT: usize = 14;
const LAYERS: usize = 3;
const XMSS_HEIGHT: usize = 11;
/// What the signature has for a FORS tree, and for a layer.
const FORS_TREE: usize = N * (1 + FORS_HEIGHT);
const LAYER: usize = N * (wots::CHAINS + XMSS_HEIGHT);

/// The types of hash, in the second byte of a label's first word.
const FORS_TYPE: u32 = 3 << 8;
const ROOTS_TYPE: u32 = 4 << 8;
const TREE_TYPE: u32 = 2 << 8;

/// The flags of a hash of one block that's all there is.
const ALONE: u32 = KEYED_HASH | CHUNK_START | CHUNK_END | ROOT;

/// The digest's blocks: the bytes after the key's root, of the first; and
/// the length of the second.
const HEADER: [u8; 2] = [0, CONTEXT.len() as u8];
const SECOND: u32 = (3 * N + 2 + CONTEXT.len() + 32 - 64) as u32;

/// The compressions a signature asks for itself: the digest's two, a FORS
/// leaf a tree, and the roots' three.
pub const OWN: usize = 2 + FORS_TREES + 3;
/// The levels of its climbs, and its WOTS+ keys.
pub const LEVELS: usize = FORS_TREES * FORS_HEIGHT + LAYERS * XMSS_HEIGHT;
pub const KEYS: usize = LAYERS;
/// The most compressions a signature asks for of all the tables: its own,
/// a level, and each key's most.
pub const MOST: usize = OWN + LEVELS + KEYS * (201 + 18);

/// Where the words are that the prover gives, all at the start of a row in
/// this order.
mod at {
	/// Whether the row is in use: all ones or nothing.
	pub const ON: usize = 0;
	/// The key's seed and root, the message, and the randomizer.
	pub const SEED: usize = 1;
	pub const ROOT: usize = 5;
	pub const MESSAGE: usize = 9;
	pub const RANDOM: usize = 17;
	/// What the digest's two compressions give.
	pub const FIRST: usize = 21;
	pub const DIGEST: usize = 29;
	/// What the digest chooses: ten FORS indices, the tree, the leaf.
	pub const INDICES: usize = 37;
	pub const TREE: usize = 47;
	pub const LEAF: usize = 48;
	/// FORS: the secret values, four words each; what each one's hash
	/// gives, eight; the roots, four.
	pub const VALUES: usize = 49;
	pub const LEAVES: usize = 89;
	pub const ROOTS: usize = 169;
	/// What the roots' three compressions give.
	pub const KEY: usize = 209;
	/// Each layer's WOTS+ key, and its tree's root.
	pub const KEYS: usize = 233;
	pub const NODES: usize = 245;
	pub const FREE: usize = 257;
}

/// Four bytes as a word, the lowest first.
fn word(bytes: &[u8]) -> u32 {
	u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]])
}

/// The words of the digest's blocks that are constants: of the first, the
/// last four (the header and the context's first fourteen bytes); of the
/// second, the first (the context's next four), and the second's low half
/// (its last two).
fn constants() -> ([u32; 4], u32, u32) {
	let mut first = [0u8; 16];
	first[..2].copy_from_slice(&HEADER);
	first[2..].copy_from_slice(&CONTEXT[..14]);
	let first = std::array::from_fn(|at| word(&first[4 * at..]));
	let last = u32::from(CONTEXT[18]) | u32::from(CONTEXT[19]) << 8;
	(first, word(&CONTEXT[14..]), last)
}

/// Where in the digest each thing it chooses is, as bits from the first,
/// highest first: each FORS index, and the low 22 bits of the next three
/// bytes, and the low 11 of the two after.
fn fields() -> [(usize, usize, usize); FORS_TREES + 2] {
	std::array::from_fn(|at| match at {
		0..FORS_TREES => (at::INDICES + at, FORS_HEIGHT * at, FORS_HEIGHT),
		FORS_TREES => (at::TREE, 144 + 2, 22),
		_ => (at::LEAF, 168 + 5, 11),
	})
}

/// In the digest's word `word`, a field from bit `start` of `len` bits:
/// what to turn it down by, and the bits of the word it's at.
fn piece(word: usize, start: usize, len: usize) -> Option<(u32, u32)> {
	// A field's bit `b` is the bit `b + shift` of the word.
	let shift = 32 + 32 * word as i64 - (start + len) as i64;
	if shift >= 32 || shift + len as i64 <= 0 {
		return None;
	}
	let bits = ((1u64 << len) - 1) as i64;
	let mask = match shift {
		0.. => (bits << shift) & 0xffff_ffff,
		_ => bits >> -shift,
	};
	Some(((32 - shift).rem_euclid(32) as u32, mask as u32))
}

/// What a row computes, as it is run: the first word of each group of words
/// one after another that a list names.
struct Row<V> {
	/// What's asked of the compression table: the kind, the length and the
	/// flags, for each of the digest's blocks, a FORS leaf, and each of the
	/// roots' blocks.
	heads: [V; 6],
	iv: V,
	after_root: V,
	second: V,
	/// Each FORS leaf's label, after the seed, and the roots'.
	labels: [V; FORS_TREES],
	roots: V,
	/// The head of a FORS climb's list; and for each layer, the heads of
	/// its key's list and its climb's, and the place of its leaf.
	fors: V,
	keys: [V; LAYERS],
	climbs: [V; LAYERS],
	places: [V; LAYERS],
	said: V,
}

/// A row, written once.
fn row<C: Ctx>(c: &mut C) -> Row<C::V> {
	let free: [C::V; at::FREE] = std::array::from_fn(|_| c.free());
	let on = free[at::ON].clone();
	let words = |from: usize, count: usize| &free[from..from + count];
	let (message, digest) = (words(at::MESSAGE, 8), words(at::DIGEST, 8));
	let (tree, leaf) = (free[at::TREE].clone(), free[at::LEAF].clone());
	let ones = c.constant(!0);
	let masked = |c: &mut C, value: u32| {
		let value = c.constant(value);
		c.and(&on, &value)
	};
	let constant = |c: &mut C, value: u32| c.constant(value);

	// Whether in use is one bit in every place; a row not in use holds
	// nothing.
	let turned = c.rotr(&on, 1);
	let uneven = c.xor(&on, &turned);
	c.zero(&uneven);
	let off = c.xor(&on, &ones);
	for word in &free[1..] {
		c.disjoint(word, &off);
	}

	// The heads of what's asked of the compression table.
	let heads = [
		(64, CHUNK_START),
		(SECOND, CHUNK_END | ROOT),
		(16, ALONE),
		(64, KEYED_HASH | CHUNK_START),
		(64, KEYED_HASH),
		(32, KEYED_HASH | CHUNK_END | ROOT),
	]
	.map(|(len, flags)| {
		let head = masked(c, COMPRESSION);
		masked(c, len);
		masked(c, flags);
		head
	});
	// The digest: from BLAKE3's IV, the randomizer, the key and the
	// constants; then the context's last and the message, two bytes later
	// in each word than in its own.
	let iv = masked(c, IV[0]);
	for value in &IV[1..] {
		masked(c, *value);
	}
	let (after_root, start, end) = constants();
	let after = masked(c, after_root[0]);
	for value in &after_root[1..] {
		masked(c, *value);
	}
	let end = masked(c, end);
	let low_half = constant(c, 0xffff);
	let halves: [(C::V, C::V); 8] = std::array::from_fn(|at| {
		let turned = c.rotr(&message[at], 16);
		let low = c.and(&turned, &low_half);
		(c.xor(&turned, &low), low)
	});
	let (highs, lows) = (
		halves.each_ref().map(|half| &half.0),
		halves.each_ref().map(|half| &half.1),
	);
	let second = masked(c, start);
	let first = c.xor(&end, highs[0]);
	c.checkpoint(&first);
	for at in 0..7 {
		let both = c.xor(lows[at], highs[at + 1]);
		c.checkpoint(&both);
	}
	c.checkpoint(lows[7]);

	// What the digest chooses: each in its bits, and those held to the
	// digest's, its words turned to have their first byte highest.
	let fields = fields();
	for (at, _, len) in fields {
		let above = constant(c, !((1u32 << len) - 1));
		c.disjoint(&free[at], &above);
	}
	let (odd, even) = (constant(c, 0xff00_ff00), constant(c, 0x00ff_00ff));
	for (at, own) in digest[..6].iter().enumerate() {
		let turned = c.rotr(own, 8);
		let a = c.and(&turned, &odd);
		let turned = c.rotr(own, 24);
		let b = c.and(&turned, &even);
		let swapped = c.xor(&a, &b);
		let mut made = constant(c, 0);
		let mut covered = 0;
		for (field, start, len) in fields {
			let Some((by, bits)) = piece(at, start, len) else {
				continue;
			};
			let turned = c.rotr(&free[field], by);
			let part = match bits.count_ones() as usize == len {
				true => turned,
				false => {
					let bits = constant(c, bits);
					c.and(&turned, &bits)
				}
			};
			made = c.xor(&made, &part);
			covered |= bits;
		}
		let covered = constant(c, covered);
		let differs = c.xor(&swapped, &made);
		c.disjoint(&differs, &covered);
	}

	// FORS: each leaf's label, of the key pair the digest's leaf is; and the
	// roots'.
	let (fors_type, roots_type) = (masked(c, FORS_TYPE), masked(c, ROOTS_TYPE));
	let high = c.rotr(&leaf, 16);
	let fors_base = c.xor(&fors_type, &high);
	let roots_base = c.xor(&roots_type, &high);
	// Each tree's first leaf, the first's nothing.
	let trees: [C::V; FORS_TREES] = std::array::from_fn(|at| match at {
		0 => constant(c, 0),
		_ => masked(c, (at << FORS_HEIGHT) as u32),
	});
	let nothing = constant(c, 0);
	let labels: [C::V; FORS_TREES] = std::array::from_fn(|at| {
		let place = c.xor(&free[at::INDICES + at], &trees[at]);
		let label = c.checkpoint(&fors_base);
		for word in [&tree, &nothing, &place] {
			c.checkpoint(word);
		}
		label
	});
	let roots = c.checkpoint(&roots_base);
	for word in [&tree, &nothing, &nothing] {
		c.checkpoint(word);
	}
	let fors = masked(c, CLIMB);
	for word in [&fors_base, &tree] {
		c.checkpoint(word);
	}
	masked(c, FORS_HEIGHT as u32);

	// The layers: each tree and leaf those of the one below, moved up.
	let low_leaf = constant(c, (1 << XMSS_HEIGHT) - 1);
	let leaf_1 = c.and(&tree, &low_leaf);
	let above = c.xor(&tree, &leaf_1);
	let above = c.rotr(&above, XMSS_HEIGHT as u32);
	let tree_1 = c.checkpoint(&above);
	let at_layer = [
		(tree.clone(), leaf.clone()),
		(tree_1.clone(), leaf_1.clone()),
		(nothing.clone(), tree_1),
	];
	let layers: [C::V; LAYERS] = std::array::from_fn(|layer| match layer {
		0 => constant(c, 0),
		_ => masked(c, layer as u32),
	});
	let heads_of: [(C::V, C::V); LAYERS] = std::array::from_fn(|layer| {
		let (tree, leaf) = &at_layer[layer];
		let high = c.rotr(leaf, 16);
		let base = c.xor(&layers[layer], &high);
		let key = masked(c, WOTS);
		c.checkpoint(&base);
		c.checkpoint(tree);
		let climb = masked(c, CLIMB);
		masked(c, layer as u32 | TREE_TYPE);
		c.checkpoint(tree);
		masked(c, XMSS_HEIGHT as u32);
		(key, climb)
	});
	// The last root is the key's.
	for word in 0..4 {
		let differs = c.xor(&free[at::NODES + 8 + word], &free[at::ROOT + word]);
		c.zero(&differs);
	}
	let said = masked(c, SIGNED);
	let places = at_layer.map(|(_, leaf)| leaf);
	Row {
		heads,
		iv,
		after_root: after,
		second,
		labels,
		roots,
		fors,
		keys: heads_of.each_ref().map(|both| both.0.clone()),
		climbs: heads_of.each_ref().map(|both| both.1.clone()),
		places,
		said,
	}
}

/// The table's circuit. Allocates: made once.
pub fn circuit() -> Circuit {
	let mut symbolic = Symbolic::new();
	let made = row(&mut symbolic);
	let place = |symbolic: &Symbolic, at: &_| symbolic.place(at);
	let of = |word: usize, words: usize| Sum::of(Source::Row, word, words);
	let four = |word: usize| of(word, 4);
	let halves = |word: usize| [four(word), four(word + 4)];
	let nothing = Sum::constant(F::ZERO);
	let heads = made
		.heads
		.each_ref()
		.map(|head| of(place(&symbolic, head), 3));
	let seed = four(at::SEED);
	let mut sends = Vec::new();
	// The digest.
	let iv = place(&symbolic, &made.iv);
	let block = [
		four(at::RANDOM),
		seed.clone(),
		four(at::ROOT),
		four(place(&symbolic, &made.after_root)),
	];
	sends.push(ask::compression(
		heads[0].clone(),
		halves(iv),
		block,
		halves(at::FIRST),
	));
	let second = place(&symbolic, &made.second);
	let block = [
		four(second),
		four(second + 4),
		of(second + 8, 2),
		nothing.clone(),
	];
	sends.push(ask::compression(
		heads[1].clone(),
		halves(at::FIRST),
		block,
		halves(at::DIGEST),
	));
	// FORS.
	let fors = four(place(&symbolic, &made.fors));
	for (tree, label) in made.labels.iter().enumerate() {
		let label = place(&symbolic, label);
		let leaf = at::LEAVES + 8 * tree;
		let block = [
			four(at::VALUES + 4 * tree),
			nothing.clone(),
			nothing.clone(),
			nothing.clone(),
		];
		sends.push(ask::compression(
			heads[2].clone(),
			[seed.clone(), four(label)],
			block,
			halves(leaf),
		));
		let root = four(at::ROOTS + 4 * tree);
		sends.push(ask::climb(
			fors.clone(),
			seed.clone(),
			four(leaf),
			of(label + 3, 1),
			root,
		));
	}
	let roots = |from: usize| four(at::ROOTS + 4 * from);
	let blocks = [
		[roots(0), roots(1), roots(2), roots(3)],
		[roots(4), roots(5), roots(6), roots(7)],
		[roots(8), roots(9), nothing.clone(), nothing.clone()],
	];
	let chained = [
		[seed.clone(), four(place(&symbolic, &made.roots))],
		halves(at::KEY),
		halves(at::KEY + 8),
	];
	for (at, (block, cv)) in blocks.into_iter().zip(chained).enumerate() {
		sends.push(ask::compression(
			heads[3 + at].clone(),
			cv,
			block,
			halves(at::KEY + 8 * at),
		));
	}
	// The layers.
	for layer in 0..LAYERS {
		let below = match layer {
			0 => four(at::KEY + 16),
			_ => four(at::NODES + 4 * (layer - 1)),
		};
		let (key, node) = (four(at::KEYS + 4 * layer), four(at::NODES + 4 * layer));
		let head = of(place(&symbolic, &made.keys[layer]), 3);
		sends.push(ask::wots(head, seed.clone(), below, key.clone()));
		let head = four(place(&symbolic, &made.climbs[layer]));
		let leaf = of(place(&symbolic, &made.places[layer]), 1);
		sends.push(ask::climb(head, seed.clone(), key, leaf, node));
	}
	for list in sends {
		symbolic.send(list);
	}
	let said = of(place(&symbolic, &made.said), 1);
	symbolic.receive(ask::signed(said, seed, four(at::ROOT), halves(at::MESSAGE)));
	symbolic.finish(0, 0)
}

/// Sixteen bytes as four words.
fn words(bytes: &[u8]) -> [u32; 4] {
	std::array::from_fn(|at| word(&bytes[4 * at..]))
}

/// Four words as sixteen bytes.
fn bytes(words: &[u32]) -> [u8; 16] {
	std::array::from_fn(|at| words[at / 4].to_le_bytes()[at % 4])
}

/// The list that says a signature of `message` by the key `key`, as it is
/// on the bus.
pub fn said(key: &[u8; PUBLIC_KEY_SIZE], message: &[u8; 32]) -> [F; 5] {
	let element = |words: &[u32]| {
		let whole = words.iter().rev();
		F(whole.fold(0, |whole, word| whole << 32 | u128::from(*word)))
	};
	[
		element(&[SIGNED]),
		element(&words(&key[..N])),
		element(&words(&key[N..])),
		element(&words(&message[..16])),
		element(&words(&message[16..])),
	]
}

/// The `count` bits of `bytes` from bit `at` on, the first bit of each byte
/// its highest.
fn bits(bytes: &[u8], at: usize, count: usize) -> u32 {
	(at..at + count).fold(0, |value, bit| {
		value << 1 | u32::from(bytes[bit / 8] >> (7 - bit % 8) & 1)
	})
}

/// The tables a signature asks of, as they're gathered.
pub struct Asked<'a> {
	pub compressions: &'a mut Compressions,
	pub keys: &'a mut Wots,
	pub climbs: &'a mut Climbs,
}

/// The signatures of a proof, as they're gathered: a row each.
#[derive(Clone, Debug)]
pub struct Signatures {
	/// For each row, the words of it the prover gives.
	rows: Vec<[u32; at::FREE]>,
	/// The fewest rows the table is to have, as a power of two.
	least: usize,
}

impl Signatures {
	/// Room for `count` signatures. Allocates: made once.
	pub fn with_room(count: usize) -> Self {
		Self {
			rows: Vec::with_capacity(count),
			least: 0,
		}
	}

	/// None, and no fewest rows: the room is kept.
	pub fn clear(&mut self) {
		self.rows.clear();
		self.least = 0;
	}

	/// How many there are.
	pub fn len(&self) -> usize {
		self.rows.len()
	}

	/// Whether there are none.
	pub fn is_empty(&self) -> bool {
		self.rows.is_empty()
	}

	/// One more: `signature`, of `message`, by the key `key`. What it asks
	/// for is put with `asked`. Whether it's a signature of the message by
	/// the key is given: one that isn't makes a row that doesn't hold.
	pub fn push(
		&mut self,
		key: &[u8; PUBLIC_KEY_SIZE],
		message: &[u8; 32],
		signature: &[u8; SIGNATURE_SIZE],
		asked: Asked,
	) -> bool {
		assert!(
			self.rows.len() < self.rows.capacity(),
			"more signatures than there's room for"
		);
		let Asked {
			compressions,
			keys,
			climbs,
		} = asked;
		let (seed, root) = key.split_at(N);
		let seed: &[u8; N] = seed.try_into().expect("a seed's bytes");
		let mut free = [0; at::FREE];
		free[at::ON] = !0;
		free[at::SEED..][..4].copy_from_slice(&words(seed));
		free[at::ROOT..][..4].copy_from_slice(&words(root));
		free[at::MESSAGE..][..4].copy_from_slice(&words(&message[..16]));
		free[at::MESSAGE + 4..][..4].copy_from_slice(&words(&message[16..]));
		let (random, rest) = signature.split_at(N);
		free[at::RANDOM..][..4].copy_from_slice(&words(random));

		// The digest, and what it chooses.
		let parts = [random, seed, root, &HEADER, CONTEXT, message];
		let digest = compressions.plain(&parts);
		let first = compressions.calls()[compressions.len() - 2].given();
		free[at::FIRST..][..8].copy_from_slice(&first);
		free[at::DIGEST..][..8].copy_from_slice(&digest);
		let digest: [u8; 32] = std::array::from_fn(|at| digest[at / 4].to_le_bytes()[at % 4]);
		for (field, start, len) in fields() {
			free[field] = bits(&digest, start, len);
		}
		let (tree, leaf) = (free[at::TREE], free[at::LEAF]);

		// FORS.
		let seed_words = words(seed);
		let fors_base = FORS_TYPE | leaf << 16;
		let (fors, rest) = rest.split_at(FORS_TREES * FORS_TREE);
		let mut fors_roots = [0u8; FORS_TREES * N];
		for (at, given) in fors.as_chunks::<FORS_TREE>().0.iter().enumerate() {
			let (value, path) = given.split_at(N);
			let place = (at << FORS_HEIGHT) as u32 | free[at::INDICES + at];
			let label = [fors_base, tree, 0, place];
			let [a, b, c, d] = seed_words;
			let mut block = [0; 16];
			block[..4].copy_from_slice(&words(value));
			let given = compressions.push(Call {
				cv: [a, b, c, d, label[0], label[1], label[2], label[3]],
				block,
				len: N as u32,
				flags: ALONE,
				counter: 0,
			});
			free[at::VALUES + 4 * at..][..4].copy_from_slice(&words(value));
			free[at::LEAVES + 8 * at..][..8].copy_from_slice(&given);
			let of = climb::Of {
				seed,
				label: [fors_base, tree],
				leaf: &bytes(&given),
				place,
			};
			let root = climbs.push(of, path.as_chunks::<N>().0, compressions);
			free[at::ROOTS + 4 * at..][..4].copy_from_slice(&words(&root));
			fors_roots[N * at..][..N].copy_from_slice(&root);
		}
		let [a, b, c, d] = seed_words;
		let roots_key = [a, b, c, d, ROOTS_TYPE | leaf << 16, tree, 0, 0];
		compressions.keyed(roots_key, &[&fors_roots]);
		let calls = compressions.calls();
		for at in 0..3 {
			let given = calls[calls.len() - 3 + at].given();
			free[at::KEY + 8 * at..][..8].copy_from_slice(&given);
		}

		// The layers.
		let mut node = bytes(&free[at::KEY + 16..]);
		let (mut tree, mut leaf) = (tree, leaf);
		for (layer, given) in rest.as_chunks::<LAYER>().0.iter().enumerate() {
			let (values, path) = given.split_at(N * wots::CHAINS);
			let place = (layer as u32, tree, leaf);
			let key = keys.push(seed, place, &node, values.as_chunks::<N>().0, compressions);
			let of = climb::Of {
				seed,
				label: [layer as u32 | TREE_TYPE, tree],
				leaf: &key,
				place: leaf,
			};
			node = climbs.push(of, path.as_chunks::<N>().0, compressions);
			free[at::KEYS + 4 * layer..][..4].copy_from_slice(&words(&key));
			free[at::NODES + 4 * layer..][..4].copy_from_slice(&words(&node));
			(tree, leaf) = (tree >> XMSS_HEIGHT, tree & ((1 << XMSS_HEIGHT) - 1));
		}
		self.rows.push(free);
		node == root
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
		assert!(
			out.len() == cols << self.log_rows(),
			"rows of another number"
		);
		let idle = [0; at::FREE];
		par::chunks(out, cols, cols << 2, |from, part| {
			for (at, place) in part.chunks_exact_mut(cols).enumerate() {
				let free = self.rows.get(from / cols + at).unwrap_or(&idle);
				let mut concrete = Concrete::new(place, free, &[], &[], &[]);
				row(&mut concrete);
				concrete.finish();
			}
		});
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::circuit::{Table, balanced};
	use crate::compression;
	use crate::test_support::allocations_during;
	use std::sync::OnceLock;

	/// The circuits, made once for all the tests.
	fn circuits() -> &'static [Circuit; 4] {
		static CIRCUITS: OnceLock<[Circuit; 4]> = OnceLock::new();
		CIRCUITS.get_or_init(|| {
			[
				circuit(),
				wots::circuit(),
				climb::circuit(),
				compression::circuit(),
			]
		})
	}

	fn table<'a>(circuit: &'a Circuit, words: &'a [u32]) -> Table<'a> {
		Table {
			circuit,
			words,
			program: &[],
			public: &[],
		}
	}

	fn hex(s: &str) -> Vec<u8> {
		(0..s.len() / 2)
			.map(|at| u8::from_str_radix(&s[2 * at..2 * at + 2], 16).unwrap())
			.collect()
	}

	/// The vectors' signature of a transaction: the key, the message and the
	/// signature.
	fn signed() -> ([u8; PUBLIC_KEY_SIZE], [u8; 32], Vec<u8>) {
		let vectors = include_str!("sphincs/vectors.txt");
		let line = vectors
			.lines()
			.find(|line| line.starts_with("transaction "))
			.unwrap();
		let f: Vec<&str> = line.split(' ').collect();
		let key = hex(f[4]).try_into().unwrap();
		(key, hex(f[6]).try_into().unwrap(), hex(f[7]))
	}

	/// All the tables, gathered for `all`.
	struct Gathered {
		signatures: Signatures,
		compressions: Compressions,
		keys: Wots,
		climbs: Climbs,
		held: Vec<bool>,
	}

	fn gathered(all: &[([u8; PUBLIC_KEY_SIZE], [u8; 32], Vec<u8>)]) -> Gathered {
		let count = all.len();
		let mut tables = Gathered {
			signatures: Signatures::with_room(count),
			compressions: Compressions::with_room(count * MOST),
			keys: Wots::with_room(count * KEYS),
			climbs: Climbs::with_room(count * LEVELS),
			held: Vec::new(),
		};
		for (key, message, signature) in all {
			let asked = Asked {
				compressions: &mut tables.compressions,
				keys: &mut tables.keys,
				climbs: &mut tables.climbs,
			};
			let signature = signature[..].try_into().unwrap();
			tables
				.held
				.push(tables.signatures.push(key, message, signature, asked));
		}
		tables
	}

	/// Each table's rows: the signatures', the keys', the climbs', the
	/// compressions'.
	fn rows_of(tables: &Gathered) -> [Vec<u32>; 4] {
		let [signed, keys, climbs, hashing] = circuits();
		let words =
			|circuit: &Circuit, log_rows: usize| vec![0; (1 << circuit.log_cols) << log_rows];
		let mut all = [
			words(signed, tables.signatures.log_rows()),
			words(keys, tables.keys.log_rows()),
			words(climbs, tables.climbs.log_rows()),
			words(hashing, tables.compressions.log_rows()),
		];
		tables.signatures.rows(signed, &mut all[0]);
		tables.keys.rows(keys, &mut all[1]);
		tables.climbs.rows(climbs, &mut all[2]);
		tables.compressions.rows(hashing, &mut all[3]);
		all
	}

	/// That the signature table's rows don't hold: made alone.
	fn signatures_broken(tables: &Gathered) -> bool {
		let circuit = &circuits()[0];
		let mut words = vec![0; (1 << circuit.log_cols) << tables.signatures.log_rows()];
		tables.signatures.rows(circuit, &mut words);
		table(circuit, &words).broken().is_some()
	}

	/// A table that asks for signatures: each row a signature's list.
	fn asker() -> Circuit {
		let mut symbolic = Symbolic::new();
		let first = symbolic.free();
		for _ in 1..17 {
			symbolic.free();
		}
		let at = symbolic.place(&first);
		let four = |from: usize| Sum::of(Source::Row, at + from, 4);
		let kind = Sum::of(Source::Row, at, 1);
		symbolic.send(ask::signed(kind, four(1), four(5), [four(9), four(13)]));
		symbolic.finish(0, 0)
	}

	fn asking(circuit: &Circuit, all: &[([u8; PUBLIC_KEY_SIZE], [u8; 32], Vec<u8>)]) -> Vec<u32> {
		let cols = 1usize << circuit.log_cols;
		let mut words = vec![0u32; cols * all.len().next_power_of_two()];
		for ((key, message, _), row) in all.iter().zip(words.chunks_exact_mut(cols)) {
			row[0] = SIGNED;
			for (at, sixteen) in [&key[..N], &key[N..], &message[..16], &message[16..]]
				.iter()
				.enumerate()
			{
				row[1 + 4 * at..][..4].copy_from_slice(&super::words(sixteen));
			}
		}
		words
	}

	#[test]
	fn the_circuit() {
		let circuit = &circuits()[0];
		assert_eq!((circuit.log_cols, circuit.program_cols), (9, 0));
		assert_eq!(circuit.constraints.len(), 435);
		assert!(circuit.muls.is_empty() && circuit.public_sends.is_empty());
		assert_eq!(circuit.sends.len(), 2 + 2 * FORS_TREES + 3 + 2 * LAYERS);
		assert_eq!((circuit.receives.len(), circuit.receives[0].len()), (1, 5));
	}

	#[test]
	fn a_signature_is_checked_by_all_the_tables() {
		// A transaction's signature: it holds, and with whoever asks for it,
		// what's sent is what's received, over all five tables.
		let all = [signed()];
		let tables = gathered(&all);
		assert_eq!(tables.held, [true]);
		let rows = rows_of(&tables);
		// The compression table's rows hold for any calls (its own tests show
		// it), and checking them is slow: what matters here is what's asked
		// of it, which `balanced` matches.
		let circuits = circuits();
		for (circuit, words) in circuits[..3].iter().zip(&rows) {
			assert_eq!(table(circuit, words).broken(), None);
		}
		let (sent, received) = table(&circuits[0], &rows[0]).traffic();
		assert_eq!(received, [said(&all[0].0, &all[0].1).to_vec()]);
		assert_eq!(sent.len(), circuits[0].sends.len());
		let asker = asker();
		let asking = asking(&asker, &all);
		let mut everything = vec![table(&asker, &asking)];
		everything.extend(
			circuits
				.iter()
				.zip(&rows)
				.map(|(circuit, words)| table(circuit, words)),
		);
		assert!(balanced(&everything));
		// Of the compressions it asks, each table's are its own: and no more
		// than the most a signature asks.
		assert!(tables.compressions.len() <= MOST);
		assert_eq!(tables.climbs.len(), LEVELS);
		assert_eq!(tables.keys.len(), KEYS * wots::ROWS);
	}

	/// The lists the row `row` sends and receives, all zeros or not.
	fn lists(table: &Table, row: usize) -> Vec<Vec<F>> {
		let word = table.at(row);
		let circuit = table.circuit;
		let all = circuit.sends.iter().chain(&circuit.receives);
		all.map(|list| list.iter().map(|sum| sum.value(&word)).collect())
			.collect()
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_proven_with_all_it_asks() {
		// A signature and whoever asks for it, and the three tables it asks
		// of, proven as one: and not with one hash said to be other than it
		// is.
		use crate::argument::{Proof, Prover, Stated, Verifier};
		use crate::commit::Params;
		use crate::transcript::Transcript;
		let all = [signed()];
		let tables = gathered(&all);
		let rows = rows_of(&tables);
		let asker = asker();
		let asking = asking(&asker, &all);
		let template = Params {
			variables: 0,
			log_rate: 1,
			arity: 2,
			last: 1,
			join: None,
			queries: 2,
			query_bits: 0,
			round_bits: 0,
		};
		let proven = |hashing: &[u32]| {
			let mut list = vec![table(&asker, &asking)];
			let others = circuits().iter().zip(&rows[..3]);
			list.extend(others.map(|(circuit, words)| table(circuit, words)));
			list.push(table(&circuits()[3], hashing));
			let stated: Vec<Stated> = list.iter().map(Stated::of).collect();
			let mut proof = Proof::shaped(&template, &stated);
			let mut transcript = Transcript::new(b"signed");
			Prover::new(&template, &stated).prove(&list, None, &mut transcript, &mut proof);
			let mut transcript = Transcript::new(b"signed");
			Verifier::new(&template, &stated).verify(&stated, None, &proof, &mut transcript)
		};
		assert!(proven(&rows[3]));
		let mut wrong = rows[3].clone();
		let given = circuits()[3].receives[0][7].elements[0].word;
		wrong[(1 << circuits()[3].log_cols) * 300 + given] ^= 1;
		assert!(!proven(&wrong));
	}

	#[test]
	fn a_signature_changed_is_none() {
		// A byte changed in each part of it, or another message or key: the
		// row doesn't hold.
		let (key, message, signature) = signed();
		let fors = (0..FORS_TREES).flat_map(|at| [N + at * FORS_TREE, 2 * N + at * FORS_TREE]);
		let layers = (0..LAYERS).map(|at| N + FORS_TREES * FORS_TREE + at * LAYER);
		let layers = layers.flat_map(|at| [at, at + 67 * N, at + N * wots::CHAINS]);
		for at in [0, SIGNATURE_SIZE - 1]
			.into_iter()
			.chain(fors)
			.chain(layers)
		{
			let mut bad = signature.clone();
			bad[at] ^= 0x10;
			let tables = gathered(&[(key, message, bad)]);
			assert_eq!(tables.held, [false], "byte {at}");
			assert!(signatures_broken(&tables), "byte {at}");
		}
		let mut other = message;
		other[31] ^= 1;
		let mut stranger = key;
		stranger[3] ^= 1;
		for (key, message) in [(key, other), (stranger, message)] {
			let tables = gathered(&[(key, message, signature.clone())]);
			assert_eq!(tables.held, [false]);
			assert!(signatures_broken(&tables));
		}
	}

	#[test]
	fn nothing_of_a_row_can_be_changed() {
		// A bit of any word the prover gives, changed, and the row made again:
		// it doesn't hold, or what it asks or says isn't what it was.
		let tables = gathered(&[signed()]);
		let circuit = &circuits()[0];
		let words = rows_of(&tables)[0].clone();
		let was = lists(&table(circuit, &words), 0);
		for word in 0..at::FREE {
			for bit in [0, 7, 13, 22, 31] {
				let mut free = tables.signatures.rows[0];
				free[word] ^= 1 << bit;
				let mut changed = vec![0; words.len()];
				let mut concrete = Concrete::new(&mut changed, &free, &[], &[], &[]);
				row(&mut concrete);
				concrete.finish();
				let changed = table(circuit, &changed);
				let held = changed.broken().is_none();
				assert!(
					!(held && lists(&changed, 0) == was),
					"word {word}, bit {bit}"
				);
			}
		}
	}

	#[test]
	fn what_the_digest_chooses_is_its_bits() {
		// Each field, at each bit, held to the digest's: and each of the
		// digest's bits that a field takes is that field's.
		let fields = fields();
		let mut taken = [0u32; 6];
		for (word, taken) in taken.iter_mut().enumerate() {
			for (_, start, len) in fields {
				if let Some((_, bits)) = piece(word, start, len) {
					assert_eq!(*taken & bits, 0);
					*taken |= bits;
				}
			}
		}
		// FORS's 140 bits, then two not taken, the tree's 22, five not taken,
		// the leaf's 11, and the last byte not taken.
		assert_eq!(taken, [!0, !0, !0, !0, 0xfff0_3fff, 0xff07_ff00]);
		assert_eq!(piece(0, 28, 14), Some((10, 0xf)));
		assert_eq!(piece(1, 28, 14), Some((10, 0xffc0_0000)));
		assert_eq!(piece(2, 28, 14), None);
	}

	#[test]
	fn a_row_not_in_use_says_nothing() {
		let mut tables = gathered(&[signed()]);
		tables.signatures.at_least(1);
		assert_eq!(tables.signatures.log_rows(), 1);
		let words = rows_of(&tables)[0].clone();
		let table = table(&circuits()[0], &words);
		assert_eq!(table.broken(), None);
		assert!(lists(&table, 1).iter().flatten().all(|e| *e == F::ZERO));
	}

	#[test]
	fn on_threads_the_rows_are_made() {
		crate::par::tests::started();
		let all: Vec<_> = (0..8).map(|_| signed()).collect();
		let tables = gathered(&all);
		assert_eq!(tables.held, [true; 8]);
		assert_eq!(
			(tables.signatures.len(), tables.signatures.is_empty()),
			(8, false)
		);
		let words = rows_of(&tables)[0].clone();
		let cols = 1 << circuits()[0].log_cols;
		for place in words.chunks_exact(cols) {
			assert_eq!(place, &words[..cols]);
		}
		assert_eq!(table(&circuits()[0], &words).broken(), None);
	}

	#[test]
	fn nothing_allocates() {
		let (key, message, signature) = signed();
		let signature: &[u8; SIGNATURE_SIZE] = signature[..].try_into().unwrap();
		let mut signatures = Signatures::with_room(1);
		let mut compressions = Compressions::with_room(MOST);
		let mut keys = Wots::with_room(KEYS);
		let mut climbs = Climbs::with_room(LEVELS);
		let mut words = vec![0; 1 << circuits()[0].log_cols];
		let n = allocations_during(|| {
			let asked = Asked {
				compressions: &mut compressions,
				keys: &mut keys,
				climbs: &mut climbs,
			};
			assert!(signatures.push(&key, &message, signature, asked));
			signatures.rows(&circuits()[0], &mut words);
			signatures.clear();
		});
		assert_eq!(n, 0);
		assert!(signatures.is_empty());
		assert_eq!(table(&circuits()[0], &words).traffic().1.len(), 1);
	}

	#[test]
	#[should_panic(expected = "more signatures than there's room for")]
	fn more_than_there_is_room_for() {
		let (key, message, signature) = signed();
		let mut compressions = Compressions::with_room(MOST);
		let (mut keys, mut climbs) = (Wots::with_room(KEYS), Climbs::with_room(LEVELS));
		let asked = Asked {
			compressions: &mut compressions,
			keys: &mut keys,
			climbs: &mut climbs,
		};
		let signature = signature[..].try_into().unwrap();
		Signatures::with_room(0).push(&key, &message, signature, asked);
	}

	#[test]
	#[should_panic(expected = "rows of another number")]
	fn rows_of_another_number() {
		let tables = gathered(&[signed()]);
		tables.signatures.rows(&circuits()[0], &mut [0; 256]);
	}
}
