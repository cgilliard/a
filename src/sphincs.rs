//! SPHINCS+ signatures, as standardized by NIST in FIPS 205 (SLH-DSA)
//! (<https://doi.org/10.6028/NIST.FIPS.205>): 128 bits of security, against
//! quantum computers too, resting on nothing but a hash function.
//!
//! Two parameter sets, each with its own hash ([`Params`]):
//!
//! - [`Blake3`], the default, is what the node uses: smaller signatures, and
//!   about a quarter of the hashing to check one, for up to 2^30 signatures a
//!   key. Each hash is BLAKE3, keyed with the public seed and a 16-byte label
//!   of where it is. It isn't SLH-DSA, and there are no official test vectors
//!   for it: it's checked by a second implementation, written apart from
//!   this one, in the tests (`src/sphincs_check.rs`).
//! - [`Shake`] is SLH-DSA-SHAKE-128s, and is tested against NIST's vectors.
//!   The two share every line but their sizes and the hash itself, so that
//!   tests what the node uses as well.
//!
//! | | `Blake3` | `Shake` |
//! |---|---|---|
//! | public key | 32 bytes | 32 bytes |
//! | secret key | 64 bytes | 64 bytes |
//! | signature | 6,208 bytes | 7,856 bytes |
//! | hashes to check one | about 549 | about 2,390 |
//! | signatures a key, at 128 bits | 2^30 | 2^64 |
//!
//! How it works, from the bottom up:
//!
//! - **WOTS+** signs one message, a node of a tree: it's cut in digits, each
//!   saying how far along a chain of hashes the signature reveals. The
//!   verifier walks the rest of each chain, and hashes the ends together.
//! - An **XMSS** tree has WOTS+ keys as its leaves, under one root. A
//!   signature has the path from its leaf to the root.
//! - The **hypertree** is layers of XMSS trees. Each signs the root of one
//!   below. Only the top root is in the public key, so none of the leaves at
//!   the bottom need storing: they all come from the seed.
//! - **FORS** signs the message, with a key that a bottom leaf signs. It's a
//!   few trees of secret values. A signature reveals one from each tree,
//!   chosen by the message's hash. The leaf is chosen at random, so nothing
//!   needs to be remembered between signatures. This is the only part that
//!   gets weaker as a key signs more.
//!
//! What's hashed, and when, never depends on a secret. Nothing is allocated,
//! and there's no `unsafe`. Secret keys aren't wiped from memory after use.
//!
//! FIPS 205's "pre-hash" variant, which signs a hash of the message instead,
//! isn't here.

use crate::rand::Rng;
use crate::{blake3, shake};
use std::marker::PhantomData;

/// Bytes in a hash, a seed, and each value in a signature: FIPS 205's `n`.
const N: usize = 16;

/// The most of each, in either set: for arrays that fit both.
const MAX_CHAINS: usize = 68;
const MAX_FORS_TREES: usize = 14;
const MAX_HEIGHT: usize = 14;

pub const PUBLIC_KEY_SIZE: usize = 2 * N;
pub const SECRET_KEY_SIZE: usize = 4 * N;
/// A signature of the node's own set, [`Blake3`].
pub const SIGNATURE_SIZE: usize = 6208;
/// The longest context string.
pub const MAX_CONTEXT: usize = 255;

type Node = [u8; N];

/// A parameter set, and the hash it's made of.
pub trait Params {
	/// The height of each XMSS tree (`h'`), and how many layers of them
	/// (`d`).
	const XMSS_HEIGHT: usize;
	const LAYERS: usize;
	/// The height of each FORS tree (`a`), and how many there are (`k`).
	const FORS_HEIGHT: usize;
	const FORS_TREES: usize;
	/// Bits in a WOTS+ digit (`lg_w`): 2 or 4.
	const DIGIT_BITS: usize;

	/// A signature's bytes: `[u8; SIGNATURE_SIZE]`.
	type Signature: AsRef<[u8]> + AsMut<[u8]> + Copy + PartialEq + std::fmt::Debug;
	const EMPTY: Self::Signature;

	/// Fills `out` with the hash of `parts`, one after the other: for the
	/// message, and the randomizer (FIPS 205's `H_msg` and `PRF_msg`).
	fn hash(parts: &[&[u8]], out: &mut [u8]);

	/// The hash of `input` at `address`, for the key with public seed
	/// `seed`: FIPS 205's `F`, `H`, `T` and `PRF`.
	fn hash_at(seed: &Node, address: &Address, input: &[u8]) -> Node;

	// What the sizes above make.

	/// The largest digit: the hashes in a whole chain.
	const CHAIN_END: u8 = (1 << Self::DIGIT_BITS) - 1;
	/// WOTS+ chains: a node's digits, then their checksum's (`len`).
	const DIGITS: usize = 8 * N / Self::DIGIT_BITS;
	const CHAINS: usize = Self::DIGITS
		+ (Self::DIGITS * Self::CHAIN_END as usize).ilog2() as usize / Self::DIGIT_BITS
		+ 1;

	/// Bytes of the message's hash that choose the FORS values, the XMSS
	/// tree and its leaf.
	const FORS_DIGEST: usize = (Self::FORS_TREES * Self::FORS_HEIGHT).div_ceil(8);
	const TREE_BITS: usize = Self::XMSS_HEIGHT * (Self::LAYERS - 1);
	const TREE_DIGEST: usize = Self::TREE_BITS.div_ceil(8);
	const LEAF_DIGEST: usize = Self::XMSS_HEIGHT.div_ceil(8);
	const DIGEST: usize = Self::FORS_DIGEST + Self::TREE_DIGEST + Self::LEAF_DIGEST;

	/// In a signature: the randomizer; for each FORS tree, a secret value
	/// and its path; for each layer, a WOTS+ signature and its path.
	const FORS_TREE_SIZE: usize = N * (1 + Self::FORS_HEIGHT);
	const FORS_SIZE: usize = Self::FORS_TREES * Self::FORS_TREE_SIZE;
	const WOTS_SIZE: usize = N * Self::CHAINS;
	const XMSS_SIZE: usize = Self::WOTS_SIZE + N * Self::XMSS_HEIGHT;
	const SIGNATURE_SIZE: usize = N + Self::FORS_SIZE + Self::LAYERS * Self::XMSS_SIZE;
}

/// The node's own set: BLAKE3, keyed, with 3 layers of trees 11 high, 10 FORS
/// trees of height 14, and digits of 2 bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Blake3;

impl Params for Blake3 {
	const XMSS_HEIGHT: usize = 11;
	const LAYERS: usize = 3;
	const FORS_HEIGHT: usize = 14;
	const FORS_TREES: usize = 10;
	const DIGIT_BITS: usize = 2;
	type Signature = [u8; SIGNATURE_SIZE];
	const EMPTY: Self::Signature = [0; SIGNATURE_SIZE];

	fn hash(parts: &[&[u8]], out: &mut [u8]) {
		blake3::hash_parts(parts, out);
	}

	fn hash_at(seed: &Node, address: &Address, input: &[u8]) -> Node {
		let mut key = [0; blake3::KEY_LEN];
		key[..N].copy_from_slice(seed);
		key[N..].copy_from_slice(&address.label());
		let mut out = [0; N];
		blake3::keyed_hash_into(&key, input, &mut out);
		out
	}
}

const _: () = {
	assert!(Blake3::CHAINS == 68 && Blake3::DIGEST == 23);
	assert!(Blake3::SIGNATURE_SIZE == SIGNATURE_SIZE);
	// Each field of an address fits where its label has it.
	assert!(Blake3::LAYERS <= 1 << 8 && Blake3::TREE_BITS <= 32);
	assert!(Blake3::XMSS_HEIGHT <= 16 && Blake3::CHAINS <= 1 << 8);
};

/// SLH-DSA-SHAKE-128s: SHAKE256, with 7 layers of trees 9 high, 14 FORS trees
/// of height 12, and digits of 4 bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shake;

const SHAKE_SIGNATURE_SIZE: usize = 7856;

impl Params for Shake {
	const XMSS_HEIGHT: usize = 9;
	const LAYERS: usize = 7;
	const FORS_HEIGHT: usize = 12;
	const FORS_TREES: usize = 14;
	const DIGIT_BITS: usize = 4;
	type Signature = [u8; SHAKE_SIGNATURE_SIZE];
	const EMPTY: Self::Signature = [0; SHAKE_SIGNATURE_SIZE];

	fn hash(parts: &[&[u8]], out: &mut [u8]) {
		shake::shake256(parts, out);
	}

	fn hash_at(seed: &Node, address: &Address, input: &[u8]) -> Node {
		let mut out = [0; N];
		shake::shake256(&[seed, &address.0, input], &mut out);
		out
	}
}

const _: () = assert!(
	Shake::CHAINS == 35 && Shake::DIGEST == 30 && Shake::SIGNATURE_SIZE == SHAKE_SIGNATURE_SIZE
);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PublicKey<H: Params = Blake3> {
	seed: Node,
	root: Node,
	hash: PhantomData<H>,
}

/// Deliberately not `Debug`.
#[derive(Clone)]
pub struct SecretKey<H: Params = Blake3> {
	/// Every secret value comes from this.
	seed: Node,
	/// Goes into each signature's randomizer.
	prf: Node,
	public: PublicKey<H>,
}

impl<H: Params> SecretKey<H> {
	/// A new key.
	pub fn generate(rng: &mut Rng) -> Self {
		Self::from_seeds(rng.bytes(), rng.bytes(), rng.bytes())
	}

	/// The key these three random values make: the first two secret, the last
	/// part of the public key. Takes about a quarter as long as signing.
	pub fn from_seeds(seed: [u8; N], prf: [u8; N], public_seed: [u8; N]) -> Self {
		let mut public = PublicKey {
			seed: public_seed,
			root: [0; N],
			hash: PhantomData,
		};
		// The one tree of the top layer. No leaf is to be signed with, so
		// its path isn't needed.
		let top = Address::new(H::LAYERS as u32 - 1, 0);
		public.root = xmss_tree(&public, &seed, top, 0, &mut [0; N * MAX_HEIGHT]);
		Self { seed, prf, public }
	}

	/// As FIPS 205 has it: the two secret seeds, then the public key.
	/// Whether they belong together isn't checked.
	pub fn from_bytes(bytes: &[u8; SECRET_KEY_SIZE]) -> Self {
		let (parts, _) = bytes.as_chunks::<N>();
		Self {
			seed: parts[0],
			prf: parts[1],
			public: PublicKey {
				seed: parts[2],
				root: parts[3],
				hash: PhantomData,
			},
		}
	}

	pub fn to_bytes(&self) -> [u8; SECRET_KEY_SIZE] {
		let mut out = [0; SECRET_KEY_SIZE];
		let parts = [&self.seed, &self.prf, &self.public.seed, &self.public.root];
		for (out, part) in out.chunks_mut(N).zip(parts) {
			out.copy_from_slice(part);
		}
		out
	}

	pub fn public_key(&self) -> &PublicKey<H> {
		&self.public
	}

	/// Signs `message`. `context` says what the signature is for, so one made
	/// for something else can't be passed off as this: `verify` needs the
	/// same. `None` if it's longer than `MAX_CONTEXT`.
	///
	/// `random` is optional: without it, signing the same message again gives
	/// the same signature. With it, an attacker who can disturb or listen in
	/// on the hardware has a harder time.
	pub fn sign(
		&self,
		message: &[u8],
		context: &[u8],
		random: Option<&[u8; N]>,
	) -> Option<H::Signature> {
		let header = header(context)?;
		Some(self.sign_parts([&header, context, message], random))
	}

	/// The same, with the randomizer `randomizer` makes of a salt, which is
	/// given back: so the signature vouches for whatever it was made of too,
	/// `to`, though a verifier that doesn't look sees one like any other.
	///
	/// Nobody else can change it: the rest of the signature is made over the
	/// randomizer. The salt is of the key's secret, `to` and the message, so
	/// a randomizer hashed from it can't be known before it's signed, as
	/// it mustn't be; and the same is signed the same way again.
	pub fn sign_to(
		&self,
		message: &[u8],
		context: &[u8],
		to: &[u8; 32],
		randomizer: impl FnOnce(&[u8; N]) -> [u8; N],
	) -> Option<(H::Signature, [u8; N])> {
		let header = header(context)?;
		let mut salt = [0; N];
		H::hash(&[&self.prf, to, &header, context, message], &mut salt);
		let message = [&header[..], context, message];
		Some((self.sign_with(message, &randomizer(&salt)), salt))
	}

	/// FIPS 205's `slh_sign_internal`.
	fn sign_parts(&self, message: [&[u8]; 3], random: Option<&Node>) -> H::Signature {
		let [a, b, c] = message;
		let random = random.unwrap_or(&self.public.seed);
		let mut randomizer = [0; N];
		H::hash(&[&self.prf, random, a, b, c], &mut randomizer);
		self.sign_with(message, &randomizer)
	}

	/// The rest of it, once there's a randomizer.
	fn sign_with(&self, message: [&[u8]; 3], randomizer: &Node) -> H::Signature {
		let public = &self.public;
		let mut signature = H::EMPTY;
		let (first, rest) = signature.as_mut().split_at_mut(N);
		first.copy_from_slice(randomizer);
		let (fors, hypertree) = rest.split_at_mut(H::FORS_SIZE);
		let digest = Digest::new(public, randomizer, message);

		// FORS signs the message's hash.
		let address = Address::new(0, digest.tree).with_key_pair(digest.leaf);
		let mut roots = [[0; N]; MAX_FORS_TREES];
		for (i, out) in fors.chunks_mut(H::FORS_TREE_SIZE).enumerate() {
			let (value, path) = out.split_at_mut(N);
			let first = (i << H::FORS_HEIGHT) as u32;
			let chosen = digest.fors[i];
			value.copy_from_slice(&fors_secret(public, &self.seed, address, first + chosen));
			let leaf = |leaf| {
				let secret = fors_secret(public, &self.seed, address, first + leaf);
				fors_leaf(public, address, first + leaf, &secret)
			};
			let nodes = address.of_type(Type::ForsTree);
			roots[i] = tree(public, nodes, H::FORS_HEIGHT, first, chosen, path, leaf);
		}
		let mut node = fors_public_key(public, address, &roots[..H::FORS_TREES]);

		// Each layer's tree signs the root of the one below.
		let (mut tree, mut leaf) = (digest.tree, digest.leaf);
		for (layer, out) in hypertree.chunks_mut(H::XMSS_SIZE).enumerate() {
			let address = Address::new(layer as u32, tree);
			let (wots, path) = out.split_at_mut(H::WOTS_SIZE);
			let key_pair = address.with_key_pair(leaf);
			let digits = digits::<H>(&node);
			for ((i, &digit), out) in (0..).zip(&digits[..H::CHAINS]).zip(wots.chunks_mut(N)) {
				let secret = wots_secret(public, &self.seed, key_pair, i);
				out.copy_from_slice(&chain(public, key_pair, i, secret, 0..digit));
			}
			node = xmss_tree(public, &self.seed, address, leaf, path);
			(tree, leaf) = parent::<H>(tree);
		}
		signature
	}
}

impl<H: Params> PublicKey<H> {
	pub fn from_bytes(bytes: &[u8; PUBLIC_KEY_SIZE]) -> Self {
		let (parts, _) = bytes.as_chunks::<N>();
		Self {
			seed: parts[0],
			root: parts[1],
			hash: PhantomData,
		}
	}

	pub fn to_bytes(&self) -> [u8; PUBLIC_KEY_SIZE] {
		let mut out = [0; PUBLIC_KEY_SIZE];
		out[..N].copy_from_slice(&self.seed);
		out[N..].copy_from_slice(&self.root);
		out
	}

	/// Whether `signature` is this key's, for `message` and `context`.
	pub fn verify(&self, message: &[u8], context: &[u8], signature: &[u8]) -> bool {
		header(context)
			.is_some_and(|header| self.verify_parts([&header, context, message], signature))
	}

	/// FIPS 205's `slh_verify_internal`.
	fn verify_parts(&self, message: [&[u8]; 3], signature: &[u8]) -> bool {
		if signature.len() != H::SIGNATURE_SIZE {
			return false;
		}
		let (randomizer, rest) = signature.split_at(N);
		let (fors, hypertree) = rest.split_at(H::FORS_SIZE);
		let digest = Digest::new(self, randomizer, message);

		let address = Address::new(0, digest.tree).with_key_pair(digest.leaf);
		let nodes = address.of_type(Type::ForsTree);
		let mut roots = [[0; N]; MAX_FORS_TREES];
		for (i, given) in fors.chunks(H::FORS_TREE_SIZE).enumerate() {
			let (value, path) = given.split_at(N);
			let index = (i << H::FORS_HEIGHT) as u32 + digest.fors[i];
			let leaf = fors_leaf(self, address, index, value);
			roots[i] = climb(self, nodes, index, leaf, path);
		}
		let mut node = fors_public_key(self, address, &roots[..H::FORS_TREES]);

		let (mut tree, mut leaf) = (digest.tree, digest.leaf);
		for (layer, given) in hypertree.chunks(H::XMSS_SIZE).enumerate() {
			let address = Address::new(layer as u32, tree);
			let (wots, path) = given.split_at(H::WOTS_SIZE);
			let (wots, _) = wots.as_chunks::<N>();
			let key = wots_key(self, address.with_key_pair(leaf), &node, wots);
			node = climb(self, address.of_type(Type::Tree), leaf, key, path);
			(tree, leaf) = parent::<H>(tree);
		}
		node == self.root
	}

	/// The hash of `input` at `address`.
	fn hash_at(&self, address: &Address, input: &[u8]) -> Node {
		H::hash_at(&self.seed, address, input)
	}
}

/// What comes before the message: this isn't the pre-hash variant, and how
/// long the context is.
fn header(context: &[u8]) -> Option<[u8; 2]> {
	Some([0, u8::try_from(context.len()).ok()?])
}

/// What a message's hash chooses.
struct Digest {
	/// One value in each FORS tree.
	fors: [u32; MAX_FORS_TREES],
	/// The bottom XMSS tree, and the leaf in it, whose key signs the FORS
	/// key.
	tree: u64,
	leaf: u32,
}

impl Digest {
	fn new<H: Params>(public: &PublicKey<H>, randomizer: &[u8], message: [&[u8]; 3]) -> Self {
		let [a, b, c] = message;
		let mut digest = [0; 30];
		let digest = &mut digest[..H::DIGEST];
		let parts = [randomizer, &public.seed, &public.root, a, b, c];
		H::hash(&parts, digest);
		Self::of::<H>(digest)
	}

	/// What the hash `digest` chooses.
	fn of<H: Params>(digest: &[u8]) -> Self {
		let number = |bytes: &[u8]| bytes.iter().fold(0, |n, &b| n << 8 | u64::from(b));
		let (fors_part, rest) = digest.split_at(H::FORS_DIGEST);
		let (tree, leaf) = rest.split_at(H::TREE_DIGEST);
		let mut fors = [0; MAX_FORS_TREES];
		for (i, value) in fors[..H::FORS_TREES].iter_mut().enumerate() {
			*value = bits(fors_part, i * H::FORS_HEIGHT, H::FORS_HEIGHT);
		}
		Self {
			fors,
			tree: number(tree) & ((1 << H::TREE_BITS) - 1),
			leaf: number(leaf) as u32 & ((1 << H::XMSS_HEIGHT) - 1),
		}
	}
}

/// The `count` bits of `bytes` from bit `at` on, the first bit of each byte
/// its highest: FIPS 205's `base_2b`, one value at a time.
fn bits(bytes: &[u8], at: usize, count: usize) -> u32 {
	(at..at + count).fold(0, |value, bit| {
		value << 1 | u32::from(bytes[bit / 8] >> (7 - bit % 8) & 1)
	})
}

/// What a hash is for, in an `Address`.
#[derive(Clone, Copy)]
enum Type {
	WotsHash = 0,
	WotsKey = 1,
	Tree = 2,
	ForsTree = 3,
	ForsRoots = 4,
	WotsSecret = 5,
	ForsSecret = 6,
}

/// Where in the whole structure a hash is, so no two hashes for different
/// places are ever the same function: FIPS 205's `ADRS`, big-endian. The
/// layer (4 bytes), the tree in it (12), the type (4), and for most types
/// the key pair (4). The last two words depend on the type: a chain and a
/// place in it, or a height and a node there.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Address([u8; 32]);

impl Address {
	fn new(layer: u32, tree: u64) -> Self {
		let mut address = Self([0; 32]);
		address.set(0, layer);
		address.0[8..16].copy_from_slice(&tree.to_be_bytes());
		address
	}

	fn set(&mut self, at: usize, value: u32) {
		self.0[at..at + 4].copy_from_slice(&value.to_be_bytes());
	}

	fn with_key_pair(mut self, key_pair: u32) -> Self {
		self.set(20, key_pair);
		self
	}

	fn of_type(mut self, kind: Type) -> Self {
		self.set(16, kind as u32);
		self
	}

	/// The last two words.
	fn at(mut self, a: u32, b: u32) -> Self {
		self.set(24, a);
		self.set(28, b);
		self
	}

	/// The same fields in 16 bytes, for [`Blake3`]: four words, each with its
	/// lowest byte first, as BLAKE3 reads its key. The first is the layer (its
	/// lowest byte), the type (the next) and the key pair (the two highest);
	/// then the tree, and the last two words. Its sizes keep each value small
	/// enough to fit, so two places never have the same label. Whole words,
	/// so a circuit that hashes at a place reads them as they are.
	fn label(&self) -> [u8; 16] {
		let a = &self.0;
		debug_assert!(a[..3] == [0; 3] && a[4..12] == [0; 8], "{self:?}");
		debug_assert!(a[16..19] == [0; 3] && a[20..22] == [0; 2], "{self:?}");
		let word = |at: usize| u32::from_be_bytes([a[at], a[at + 1], a[at + 2], a[at + 3]]);
		let first = word(0) | word(16) << 8 | word(20) << 16;
		let mut label = [0; 16];
		for (four, word) in
			label
				.as_chunks_mut::<4>()
				.0
				.iter_mut()
				.zip([first, word(12), word(24), word(28)])
		{
			*four = word.to_le_bytes();
		}
		label
	}
}

/// The WOTS+ key that `values` come to, as a signature of `node` by the
/// key pair at `key_pair`: each chain from where its digit says to its end,
/// and the ends hashed as one.
fn wots_key<H: Params>(
	public: &PublicKey<H>,
	key_pair: Address,
	node: &Node,
	values: &[Node],
) -> Node {
	let mut ends = [[0; N]; MAX_CHAINS];
	let digits = digits::<H>(node);
	for (i, &digit) in digits[..H::CHAINS].iter().enumerate() {
		ends[i] = chain(public, key_pair, i as u32, values[i], digit..H::CHAIN_END);
	}
	wots_public_key(public, key_pair, &ends[..H::CHAINS])
}

/// The same, for our set: of the key whose public seed is `seed`, at
/// `layer`, `tree` and `leaf`. For the tests of the proof's table of it
/// ([`crate::wots`]).
#[cfg(test)]
pub(crate) fn wots_key_of(
	seed: &Node,
	(layer, tree, leaf): (u32, u64, u32),
	node: &Node,
	values: &[Node],
) -> Node {
	let public = PublicKey::<Blake3> {
		seed: *seed,
		root: [0; N],
		hash: PhantomData,
	};
	wots_key(
		&public,
		Address::new(layer, tree).with_key_pair(leaf),
		node,
		values,
	)
}

/// A climb of our set, as signatures are verified: from `leaf` at `index`
/// up `path`, in a FORS tree (`fors`) of the key pair at `layer`, `tree`
/// and `key_pair`, or in that layer's XMSS tree. Gives the root, and the
/// first two words of the label each hash is at, as BLAKE3 reads them. For
/// the tests of the proof's table of climbs ([`crate::climb`]).
#[cfg(test)]
pub(crate) fn climb_of(
	seed: &Node,
	(layer, tree, key_pair): (u32, u64, u32),
	fors: bool,
	(index, leaf): (u32, &Node),
	path: &[u8],
) -> (Node, [u32; 2]) {
	let public = PublicKey::<Blake3> {
		seed: *seed,
		root: [0; N],
		hash: PhantomData,
	};
	let nodes = match fors {
		true => Address::new(layer, tree)
			.with_key_pair(key_pair)
			.of_type(Type::ForsTree),
		false => Address::new(layer, tree).of_type(Type::Tree),
	};
	let label = nodes.label();
	let word = |at: usize| u32::from_le_bytes(std::array::from_fn(|i| label[at + i]));
	(
		climb(&public, nodes, index, *leaf, path),
		[word(0), word(4)],
	)
}

/// The tree above, and the leaf there that signs tree `tree`'s root.
fn parent<H: Params>(tree: u64) -> (u64, u32) {
	let leaf = tree & ((1 << H::XMSS_HEIGHT) - 1);
	(tree >> H::XMSS_HEIGHT, leaf as u32)
}

/// The parent of two nodes.
fn join<H: Params>(public: &PublicKey<H>, address: &Address, left: &Node, right: &Node) -> Node {
	let mut both = [0; 2 * N];
	both[..N].copy_from_slice(left);
	both[N..].copy_from_slice(right);
	public.hash_at(address, &both)
}

/// Hashes a whole tree of 2^`height` leaves, and returns its root. `path` gets
/// the path from leaf `chosen` to the root: the sibling at each height.
/// `first` is the number of the tree's first leaf (FORS numbers those of all
/// its trees in one go).
fn tree<H: Params>(
	public: &PublicKey<H>,
	nodes: Address,
	height: usize,
	first: u32,
	chosen: u32,
	path: &mut [u8],
	leaf: impl Fn(u32) -> Node,
) -> Node {
	// At each height, the last left node, waiting for its sibling; and in
	// the end, the root.
	let mut waiting = [[0; N]; MAX_HEIGHT + 1];
	for i in 0..1 << height {
		let mut node = leaf(i);
		let (mut at, mut index) = (0, i);
		loop {
			if at < height && index == chosen >> at ^ 1 {
				path[N * at..][..N].copy_from_slice(&node);
			}
			if index & 1 == 0 {
				break;
			}
			// A right node: its sibling is waiting.
			let left = waiting[at];
			at += 1;
			index >>= 1;
			let address = nodes.at(at as u32, (first >> at) + index);
			node = join(public, &address, &left, &node);
		}
		waiting[at] = node;
	}
	waiting[height]
}

/// The root of the tree that has `node` as leaf number `index`, given the
/// path from there.
fn climb<H: Params>(
	public: &PublicKey<H>,
	nodes: Address,
	mut index: u32,
	mut node: Node,
	path: &[u8],
) -> Node {
	let (path, _) = path.as_chunks::<N>();
	for (height, sibling) in (1..).zip(path) {
		let (left, right) = match index & 1 {
			0 => (&node, sibling),
			_ => (sibling, &node),
		};
		index >>= 1;
		node = join(public, &nodes.at(height, index), left, right);
	}
	node
}

/// An XMSS tree's root, and the path from leaf `chosen`.
fn xmss_tree<H: Params>(
	public: &PublicKey<H>,
	seed: &Node,
	address: Address,
	chosen: u32,
	path: &mut [u8],
) -> Node {
	let leaf = |leaf| {
		let key_pair = address.with_key_pair(leaf);
		let mut ends = [[0; N]; MAX_CHAINS];
		for (i, end) in (0..).zip(&mut ends[..H::CHAINS]) {
			let secret = wots_secret(public, seed, key_pair, i);
			*end = chain(public, key_pair, i, secret, 0..H::CHAIN_END);
		}
		wots_public_key(public, key_pair, &ends[..H::CHAINS])
	};
	let nodes = address.of_type(Type::Tree);
	tree(public, nodes, H::XMSS_HEIGHT, 0, chosen, path, leaf)
}

/// The start of a WOTS+ key pair's chain number `i`.
fn wots_secret<H: Params>(public: &PublicKey<H>, seed: &Node, key_pair: Address, i: u32) -> Node {
	public.hash_at(&key_pair.of_type(Type::WotsSecret).at(i, 0), seed)
}

/// Takes `node` along chain number `i`, over `steps`.
fn chain<H: Params>(
	public: &PublicKey<H>,
	key_pair: Address,
	i: u32,
	mut node: Node,
	steps: std::ops::Range<u8>,
) -> Node {
	let mut address = key_pair.of_type(Type::WotsHash).at(i, 0);
	for step in steps {
		address.0[31] = step;
		node = public.hash_at(&address, &node);
	}
	node
}

/// A WOTS+ public key: the ends of its chains, hashed together.
fn wots_public_key<H: Params>(public: &PublicKey<H>, key_pair: Address, ends: &[Node]) -> Node {
	public.hash_at(&key_pair.of_type(Type::WotsKey), ends.as_flattened())
}

/// The digits WOTS+ signs for `node`: its own, then their checksum. Moving
/// along a chain is easy, but only one way: to forge a signature by raising
/// some digit, one of the checksum's would have to go down.
fn digits<H: Params>(node: &Node) -> [u8; MAX_CHAINS] {
	let mut digits = [0; MAX_CHAINS];
	for (i, digit) in digits[..H::DIGITS].iter_mut().enumerate() {
		*digit = bits(node, i * H::DIGIT_BITS, H::DIGIT_BITS) as u8;
	}
	let sum: u32 = digits[..H::DIGITS].iter().map(|&d| u32::from(d)).sum();
	let checksum = H::DIGITS as u32 * u32::from(H::CHAIN_END) - sum;
	// Its digits, the highest first.
	let (checksum_digits, _) = digits[H::DIGITS..].split_at_mut(H::CHAINS - H::DIGITS);
	for (i, digit) in checksum_digits.iter_mut().rev().enumerate() {
		*digit = (checksum >> (i * H::DIGIT_BITS)) as u8 & H::CHAIN_END;
	}
	digits
}

/// FORS's secret value number `index`, counting through all its trees.
fn fors_secret<H: Params>(public: &PublicKey<H>, seed: &Node, key: Address, index: u32) -> Node {
	public.hash_at(&key.of_type(Type::ForsSecret).at(0, index), seed)
}

/// The leaf that secret value is under.
fn fors_leaf<H: Params>(public: &PublicKey<H>, key: Address, index: u32, value: &[u8]) -> Node {
	public.hash_at(&key.of_type(Type::ForsTree).at(0, index), value)
}

/// A FORS public key: the roots of its trees, hashed together.
fn fors_public_key<H: Params>(public: &PublicKey<H>, key: Address, roots: &[Node]) -> Node {
	public.hash_at(&key.of_type(Type::ForsRoots), roots.as_flattened())
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::test_support::allocations_during;

	const VECTORS: &str = include_str!("sphincs/vectors.txt");

	fn hex(s: &str) -> Vec<u8> {
		let s = if s == "-" { "" } else { s };
		(0..s.len())
			.step_by(2)
			.map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
			.collect()
	}

	fn array<const L: usize>(s: &str) -> [u8; L] {
		hex(s).try_into().unwrap()
	}

	/// The fields of each line of `VECTORS` that starts with `kind`.
	fn cases(kind: &str) -> impl Iterator<Item = Vec<&'static str>> {
		let lines = VECTORS.lines().map(|l| l.split(' ').collect::<Vec<_>>());
		lines.filter(move |fields| fields[0] == kind)
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_nist_keys() {
		for f in cases("key") {
			let key = SecretKey::<Shake>::from_seeds(array(f[1]), array(f[2]), array(f[3]));
			assert_eq!(key.public_key().to_bytes(), array(f[4]));
		}
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_nist_signing() {
		std::thread::scope(|threads| {
			for f in cases("sign") {
				threads.spawn(move || {
					let key = SecretKey::<Shake>::from_bytes(&array(f[2]));
					let random = (f[3] != "-").then(|| array(f[3]));
					let (context, message) = (hex(f[4]), hex(f[5]));
					let signature = match f[1] {
						"external" => key.sign(&message, &context, random.as_ref()).unwrap(),
						_ => key.sign_parts([&message, &[], &[]], random.as_ref()),
					};
					let mut hash = [0; 32];
					shake::shake256(&[&signature], &mut hash);
					assert_eq!(hash, array(f[6]));
				});
			}
		});
	}

	#[test]
	fn nist_verifying() {
		std::thread::scope(|threads| {
			for f in cases("verify") {
				threads.spawn(move || {
					let key = PublicKey::<Shake>::from_bytes(&array(f[2]));
					let (context, message, signature) = (hex(f[3]), hex(f[4]), hex(f[5]));
					let good = match f[1] {
						"external" => key.verify(&message, &context, &signature),
						_ => key.verify_parts([&message, &[], &[]], &signature),
					};
					assert_eq!(good.to_string(), f[6], "{} {}", f[1], f[7]);
				});
			}
		});
	}

	/// Signing in a debug build is too slow to do here, so this only checks
	/// a signature made before.
	#[test]
	fn blake3_verifying() {
		let f = cases("blake3").next().unwrap();
		let key = PublicKey::<Blake3>::from_bytes(&array(f[4]));
		let (context, message, signature) = (hex(f[5]), hex(f[6]), hex(f[8]));
		assert!(key.verify(&message, &context, &signature));

		assert!(!key.verify(&message[1..], &context, &signature));
		assert!(!key.verify(&message, &[], &signature));
		// Moving bytes between the context and the message is no good either.
		let both = [&context[..], &message].concat();
		let (context_2, message_2) = both.split_at(context.len() - 1);
		assert!(!key.verify(message_2, context_2, &signature));
		assert!(!key.verify(&message, &[0; MAX_CONTEXT + 1], &signature));
		for len in [0, SIGNATURE_SIZE - 1] {
			assert!(!key.verify(&message, &context, &signature[..len]));
		}
		// A bit changed in any part: the randomizer, each FORS tree's value
		// and path, each layer's WOTS+ signature and path.
		type B = Blake3;
		let fors = (0..B::FORS_TREES).map(|i| N + i * B::FORS_TREE_SIZE);
		let layers = (0..B::LAYERS).map(|i| N + B::FORS_SIZE + i * B::XMSS_SIZE);
		let starts = fors.flat_map(|at| [at, at + N]);
		let starts = starts.chain(layers.flat_map(|at| [at, at + B::WOTS_SIZE]));
		for at in starts.chain([0, SIGNATURE_SIZE - 1]) {
			let mut bad = signature.clone();
			bad[at] ^= 0x80;
			assert!(!key.verify(&message, &context, &bad), "byte {at}");
		}
		for at in [0, N] {
			let mut bad = key.to_bytes();
			bad[at] ^= 1;
			assert!(!PublicKey::<Blake3>::from_bytes(&bad).verify(&message, &context, &signature));
		}
		// It isn't one with the other hash.
		let shake = PublicKey::<Shake>::from_bytes(&key.to_bytes());
		assert!(!shake.verify(&message, &context, &signature));
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_blake3_signing() {
		let mut signatures = Vec::new();
		for f in cases("blake3") {
			let key = SecretKey::<Blake3>::from_seeds(array(f[1]), array(f[2]), array(f[3]));
			let (context, message) = (hex(f[5]), hex(f[6]));
			assert_eq!(key.public_key().to_bytes(), array(f[4]));
			let random = (f[7] != "-").then(|| array(f[7]));
			let signature = key.sign(&message, &context, random.as_ref()).unwrap();
			assert_eq!(signature.as_slice(), hex(f[8]));
			signatures.push(signature);
		}
		// With randomness it's another signature, just as good.
		assert_eq!(signatures.len(), 2);
		assert_ne!(signatures[0], signatures[1]);
		for f in cases("blake3-key") {
			let key = SecretKey::<Blake3>::from_seeds(array(f[1]), array(f[2]), array(f[3]));
			assert_eq!(key.public_key().to_bytes(), array(f[4]));
		}
		// A transaction's, with its context.
		let f = cases("transaction").next().unwrap();
		let key = SecretKey::<Blake3>::from_seeds(array(f[1]), array(f[2]), array(f[3]));
		assert_eq!(key.public_key().to_bytes(), array(f[4]));
		assert_eq!(hex(f[5]), crate::transaction::CONTEXT);
		let signature = key.sign(&hex(f[6]), &hex(f[5]), None).unwrap();
		assert_eq!(signature.as_slice(), hex(f[7]));
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_generated_keys_sign() {
		let mut rng = Rng::new().unwrap();
		let key: SecretKey = SecretKey::generate(&mut rng);
		assert!(key.to_bytes() != SecretKey::<Blake3>::generate(&mut rng).to_bytes());
		// Saved and loaded.
		let key: SecretKey = SecretKey::from_bytes(&key.to_bytes());
		let public: PublicKey = PublicKey::from_bytes(&key.public_key().to_bytes());
		let mut signature = [0; SIGNATURE_SIZE];
		let allocations = allocations_during(|| {
			signature = key.sign(b"message", b"context", None).unwrap();
			assert!(public.verify(b"message", b"context", &signature));
		});
		assert_eq!(allocations, 0);
	}

	/// A hash that isn't one, but is quick, and trees so small that making
	/// a key and signing take next to nothing. Good enough to see that each
	/// part of a signature is where it should be. Its signatures are as long
	/// as [`Blake3`]'s: 5 layers of trees 1 high, and 6 FORS trees of
	/// height 6, are as many values.
	pub(crate) struct Quick;

	impl Params for Quick {
		const XMSS_HEIGHT: usize = 1;
		const LAYERS: usize = 5;
		const FORS_HEIGHT: usize = 6;
		const FORS_TREES: usize = 6;
		const DIGIT_BITS: usize = Blake3::DIGIT_BITS;
		type Signature = [u8; SIGNATURE_SIZE];
		const EMPTY: Self::Signature = [0; SIGNATURE_SIZE];

		fn hash(parts: &[&[u8]], out: &mut [u8]) {
			quick(parts, out);
		}

		fn hash_at(seed: &Node, address: &Address, input: &[u8]) -> Node {
			quick_at(seed, address, input)
		}
	}

	const _: () = assert!(Quick::SIGNATURE_SIZE == SIGNATURE_SIZE);

	/// 16 bytes at a time: every input at an address is a number of nodes.
	fn quick_at(seed: &Node, address: &Address, input: &[u8]) -> Node {
		let a = &address.0;
		let word = |bytes: &[u8]| u128::from_le_bytes(bytes.try_into().unwrap());
		let mut x = word(seed) ^ word(&a[..16]).rotate_left(17) ^ word(&a[16..]).rotate_left(71);
		let (nodes, _) = input.as_chunks::<N>();
		for node in nodes {
			x = (x ^ u128::from_le_bytes(*node))
				.wrapping_mul(0x9E37_79B9_7F4A_7C15_F39C_C060_5CED_C835);
			x ^= x >> 64;
		}
		x.to_le_bytes()
	}

	fn quick(parts: &[&[u8]], out: &mut [u8]) {
		let mut state = 7u64;
		for part in parts {
			let (words, rest) = part.as_chunks();
			for word in words {
				state = (state ^ u64::from_le_bytes(*word)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
				state ^= state >> 29;
			}
			for byte in rest {
				state = (state ^ u64::from(*byte)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
			}
		}
		for out in out.chunks_mut(8) {
			state = (state ^ state >> 32).wrapping_mul(0xD6E8_FEB8_6659_FD93);
			out.copy_from_slice(&state.to_le_bytes()[..out.len()]);
		}
	}

	/// [`Quick`]'s hash with [`Blake3`]'s sizes, keeping each address hashed
	/// at, with its label.
	#[cfg(not(coverage))]
	struct Recording;

	#[cfg(not(coverage))]
	thread_local! {
		static SEEN: std::cell::RefCell<Vec<([u8; 16], Address)>> = const {
			std::cell::RefCell::new(Vec::new())
		};
	}

	#[cfg(not(coverage))]
	impl Params for Recording {
		const XMSS_HEIGHT: usize = Blake3::XMSS_HEIGHT;
		const LAYERS: usize = Blake3::LAYERS;
		const FORS_HEIGHT: usize = Blake3::FORS_HEIGHT;
		const FORS_TREES: usize = Blake3::FORS_TREES;
		const DIGIT_BITS: usize = Blake3::DIGIT_BITS;
		type Signature = [u8; SIGNATURE_SIZE];
		const EMPTY: Self::Signature = [0; SIGNATURE_SIZE];

		fn hash(parts: &[&[u8]], out: &mut [u8]) {
			quick(parts, out);
		}

		fn hash_at(seed: &Node, address: &Address, input: &[u8]) -> Node {
			SEEN.with_borrow_mut(|seen| seen.push((address.label(), *address)));
			quick_at(seed, address, input)
		}
	}

	/// Of all the places a key and a few signatures hash at, no two have
	/// the same label. Making a key and signing goes through every kind of
	/// hash, and the largest values of nearly every field. (That each field
	/// fits its label is also checked as it's built, from the sizes.)
	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_labels_are_never_the_same_for_two_places() {
		let key = SecretKey::<Recording>::from_seeds([1; N], [2; N], [3; N]);
		for message in [&b"a"[..], b"b", b"c"] {
			let signature = key.sign(message, b"", None).unwrap();
			assert!(key.public_key().verify(message, b"", &signature));
		}
		let mut seen = SEEN.take();
		seen.sort_unstable();
		seen.dedup();
		let kinds: std::collections::BTreeSet<_> = seen.iter().map(|(label, _)| label[1]).collect();
		assert_eq!(kinds.len(), 7);
		assert!(seen.len() > 1_000_000);
		// What a label leaves out is always nothing.
		for (_, Address(a)) in &seen {
			let nothing = a[..3] == [0; 3] && a[4..12] == [0; 8];
			assert!(
				nothing && a[16..19] == [0; 3] && a[20..22] == [0; 2],
				"{a:?}"
			);
		}
		for pair in seen.windows(2) {
			assert_ne!(pair[0].0, pair[1].0, "{:?} and {:?}", pair[0].1, pair[1].1);
		}
	}

	#[test]
	fn a_label_has_each_field_of_its_address() {
		let address = Address::new(2, 0x3f_ffff)
			.with_key_pair(0x7ff)
			.of_type(Type::ForsSecret)
			.at(0x0102_0304, 0x0506_0708);
		let expected = [2, 6, 0xff, 7, 0xff, 0xff, 0x3f, 0, 4, 3, 2, 1, 8, 7, 6, 5];
		assert_eq!(address.label(), expected);
	}

	#[test]
	fn a_digest_chooses_from_all_there_is() {
		fn largest<H: Params>() {
			let digest = Digest::of::<H>(&[0xff; 30][..H::DIGEST]);
			let fors = [(1 << H::FORS_HEIGHT) - 1; MAX_FORS_TREES];
			assert_eq!(digest.fors[..H::FORS_TREES], fors[..H::FORS_TREES]);
			assert_eq!(digest.tree, (1 << H::TREE_BITS) - 1);
			assert_eq!(digest.leaf, (1 << H::XMSS_HEIGHT) - 1);
		}
		largest::<Blake3>();
		largest::<Shake>();
		// For FORS 18 bytes, of which 140 bits are used; then 3 for the
		// tree, of which 22 bits; then 2 for the leaf, of which 11 bits.
		let digest = Digest::of::<Blake3>(&[&[0; 17][..], &[0xf0; 6]].concat());
		assert_eq!(digest.fors[..10], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0b1111]);
		assert_eq!(digest.tree, 0x30_f0f0);
		assert_eq!(digest.leaf, 0x0f0);
	}

	/// FIPS 205's `base_2b`.
	#[test]
	fn bits_are_taken_highest_first() {
		let bytes = [0b1011_0010, 0b0111_1111];
		assert_eq!(bits(&bytes, 0, 4), 0b1011);
		assert_eq!(bits(&bytes, 4, 6), 0b00_1001);
		assert_eq!(bits(&bytes, 2, 14), 0b11_0010_0111_1111);
	}

	#[test]
	fn digits_end_with_their_checksum() {
		let node = [0xff; N];
		// All digits largest: a checksum of nothing.
		assert_eq!(
			digits::<Blake3>(&node)[..68],
			[&[3; 64][..], &[0; 4]].concat()[..]
		);
		assert_eq!(
			digits::<Shake>(&node)[..35],
			[&[15; 32][..], &[0; 3]].concat()[..]
		);
		// All smallest: the largest checksum, 64 × 3 = 192 = 3000 in base 4.
		let zero = digits::<Blake3>(&[0; N]);
		assert_eq!(zero[..68], [&[0; 64][..], &[3, 0, 0, 0]].concat()[..]);
		// 32 × 15 = 480 = 1e0 in base 16.
		assert_eq!(
			digits::<Shake>(&[0; N])[..35],
			[&[0; 32][..], &[1, 14, 0]].concat()[..]
		);
		let mut node = [0; N];
		node[0] = 0b1110_0100;
		assert_eq!(digits::<Blake3>(&node)[..4], [3, 2, 1, 0]);
		// 192 - 6 = 186 = 2322 in base 4.
		assert_eq!(digits::<Blake3>(&node)[64..68], [2, 3, 2, 2]);
	}

	/// All of signing, but for the hash function. (With the real ones it's
	/// tested by the slow tests.)
	#[test]
	fn signing_with_a_quick_hash() {
		let mut rng = Rng::new().unwrap();
		let key = SecretKey::<Quick>::generate(&mut rng);
		let public = key.public_key();
		let signature = key.sign(b"message", b"context", None).unwrap();
		assert!(public.verify(b"message", b"context", &signature));
		assert!(!public.verify(b"another", b"context", &signature));
		assert!(!public.verify(b"message", b"another", &signature));
		// Each part matters.
		type Q = Quick;
		let layers = (0..Q::LAYERS).map(|i| N + Q::FORS_SIZE + i * Q::XMSS_SIZE);
		for at in layers
			.flat_map(|at| [at, at + Q::WOTS_SIZE])
			.chain([0, N, 2 * N])
		{
			let mut bad = signature;
			bad[at + 1] ^= 1;
			assert!(!public.verify(b"message", b"context", &bad), "byte {at}");
		}
		let again = SecretKey::<Quick>::from_bytes(&key.to_bytes());
		assert_eq!(again.to_bytes(), key.to_bytes());
	}

	#[test]
	fn a_context_can_be_up_to_255_bytes() {
		let key = SecretKey::<Blake3>::from_bytes(&[1; SECRET_KEY_SIZE]);
		assert!(header(&[0; MAX_CONTEXT]).is_some());
		assert!(key.sign(&[], &[0; MAX_CONTEXT + 1], None).is_none());
	}
}
