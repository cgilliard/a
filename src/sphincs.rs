//! SPHINCS+ signatures, as standardized by NIST in FIPS 205 (SLH-DSA)
//! (<https://doi.org/10.6028/NIST.FIPS.205>), with the "128s" parameters: 128
//! bits of security, against quantum computers too, and small signatures.
//!
//! | | bytes |
//! |---|---|
//! | public key | 32 |
//! | secret key | 64 |
//! | signature | 7,856 |
//!
//! It rests on nothing but its hash function, which is a type parameter:
//!
//! - `Blake3`, the default, is what the node uses. It isn't one of FIPS 205's
//!   hashes, so signatures made with it aren't SLH-DSA, and there are no
//!   official test vectors for it.
//! - `Shake` is SLH-DSA-SHAKE-128s, and is tested against NIST's vectors.
//!   The two share every line but the hash itself, so that tests what the
//!   node uses as well.
//!
//! How it works, from the bottom up:
//!
//! - **WOTS+** signs one message, a node of a tree: it's cut in 4-bit digits,
//!   each saying how far along a chain of 15 hashes the signature reveals. The
//!   verifier walks the rest of each chain, and hashes the ends together.
//! - An **XMSS** tree has 512 WOTS+ keys as its leaves, under one root. A
//!   signature has the path from its leaf to the root.
//! - The **hypertree** is 7 layers of XMSS trees. Each signs the root of one
//!   below. Only the top root is in the public key, so there are 2^63 leaves
//!   at the bottom, none of which need storing: they all come from the seed.
//! - **FORS** signs the message, with a key that a bottom leaf signs. It's 14
//!   trees of 4,096 secret values. A signature reveals one from each tree,
//!   chosen by the message's hash. The leaf is chosen at random, so nothing
//!   needs to be remembered between signatures.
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
/// The height of each XMSS tree (`h'`), and how many layers of them (`d`).
const XMSS_HEIGHT: usize = 9;
const LAYERS: usize = 7;
/// The height of each FORS tree (`a`), and how many there are (`k`).
const FORS_HEIGHT: usize = 12;
const FORS_TREES: usize = 14;
/// WOTS+ chains: 32 digits of 4 bits, and 3 for their checksum (`len`).
const DIGITS: usize = 2 * N;
const CHAINS: usize = DIGITS + 3;
/// The largest digit: the hashes in a whole chain.
const CHAIN_END: u8 = 15;

/// Bytes of the message's hash that choose the FORS values, the XMSS tree
/// and its leaf.
const FORS_DIGEST: usize = FORS_TREES * FORS_HEIGHT / 8;
const TREE_BITS: usize = XMSS_HEIGHT * (LAYERS - 1);
const TREE_DIGEST: usize = TREE_BITS.div_ceil(8);
const LEAF_DIGEST: usize = XMSS_HEIGHT.div_ceil(8);
const DIGEST: usize = FORS_DIGEST + TREE_DIGEST + LEAF_DIGEST;

/// In a signature: the randomizer; for each FORS tree, a secret value and its
/// path; for each layer, a WOTS+ signature and its path.
const FORS_TREE_SIZE: usize = N * (1 + FORS_HEIGHT);
const FORS_SIZE: usize = FORS_TREES * FORS_TREE_SIZE;
const WOTS_SIZE: usize = N * CHAINS;
const XMSS_SIZE: usize = WOTS_SIZE + N * XMSS_HEIGHT;

pub const PUBLIC_KEY_SIZE: usize = 2 * N;
pub const SECRET_KEY_SIZE: usize = 4 * N;
pub const SIGNATURE_SIZE: usize = N + FORS_SIZE + LAYERS * XMSS_SIZE;
/// The longest context string.
pub const MAX_CONTEXT: usize = 255;

const _: () = assert!(DIGEST == 30 && SIGNATURE_SIZE == 7856);

type Node = [u8; N];

/// The hash function everything is made of.
pub trait Hash {
	/// Fills `out` with the hash of `parts`, one after the other.
	fn hash(parts: &[&[u8]], out: &mut [u8]);
}

/// BLAKE3, in place of SHAKE256.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Blake3;

impl Hash for Blake3 {
	fn hash(parts: &[&[u8]], out: &mut [u8]) {
		blake3::hash_parts(parts, out);
	}
}

/// SHAKE256: this is SLH-DSA-SHAKE-128s.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shake;

impl Hash for Shake {
	fn hash(parts: &[&[u8]], out: &mut [u8]) {
		shake::shake256(parts, out);
	}
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PublicKey<H: Hash = Blake3> {
	seed: Node,
	root: Node,
	hash: PhantomData<H>,
}

/// Deliberately not `Debug`.
#[derive(Clone)]
pub struct SecretKey<H: Hash = Blake3> {
	/// Every secret value comes from this.
	seed: Node,
	/// Goes into each signature's randomizer.
	prf: Node,
	public: PublicKey<H>,
}

impl<H: Hash> SecretKey<H> {
	/// A new key.
	pub fn generate(rng: &mut Rng) -> Self {
		Self::from_seeds(rng.bytes(), rng.bytes(), rng.bytes())
	}

	/// The key these three random values make: the first two secret, the last
	/// part of the public key. Takes about an eighth as long as signing.
	pub fn from_seeds(seed: [u8; N], prf: [u8; N], public_seed: [u8; N]) -> Self {
		let mut public = PublicKey {
			seed: public_seed,
			root: [0; N],
			hash: PhantomData,
		};
		// The one tree of the top layer. No leaf is to be signed with, so
		// its path isn't needed.
		let top = Address::new(LAYERS as u32 - 1, 0);
		public.root = xmss_tree(&public, &seed, top, 0, &mut [0; N * XMSS_HEIGHT]);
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
	) -> Option<[u8; SIGNATURE_SIZE]> {
		let header = header(context)?;
		Some(self.sign_parts([&header, context, message], random))
	}

	/// FIPS 205's `slh_sign_internal`.
	fn sign_parts(&self, message: [&[u8]; 3], random: Option<&Node>) -> [u8; SIGNATURE_SIZE] {
		let public = &self.public;
		let mut signature = [0; SIGNATURE_SIZE];
		let (randomizer, rest) = signature.split_at_mut(N);
		let (fors, hypertree) = rest.split_at_mut(FORS_SIZE);

		let [a, b, c] = message;
		let random = random.unwrap_or(&public.seed);
		H::hash(&[&self.prf, random, a, b, c], randomizer);
		let digest = Digest::new(public, randomizer, message);

		// FORS signs the message's hash.
		let address = Address::new(0, digest.tree).with_key_pair(digest.leaf);
		let mut roots = [[0; N]; FORS_TREES];
		for (i, out) in fors.chunks_mut(FORS_TREE_SIZE).enumerate() {
			let (value, path) = out.split_at_mut(N);
			let first = (i << FORS_HEIGHT) as u32;
			let chosen = digest.fors[i];
			value.copy_from_slice(&fors_secret(public, &self.seed, address, first + chosen));
			let leaf = |leaf| {
				let secret = fors_secret(public, &self.seed, address, first + leaf);
				fors_leaf(public, address, first + leaf, &secret)
			};
			let nodes = address.of_type(Type::ForsTree);
			roots[i] = tree(public, nodes, FORS_HEIGHT, first, chosen, path, leaf);
		}
		let mut node = fors_public_key(public, address, &roots);

		// Each layer's tree signs the root of the one below.
		let (mut tree, mut leaf) = (digest.tree, digest.leaf);
		for (layer, out) in hypertree.chunks_mut(XMSS_SIZE).enumerate() {
			let address = Address::new(layer as u32, tree);
			let (wots, path) = out.split_at_mut(WOTS_SIZE);
			let key_pair = address.with_key_pair(leaf);
			for ((i, digit), out) in (0..).zip(digits(&node)).zip(wots.chunks_mut(N)) {
				let secret = wots_secret(public, &self.seed, key_pair, i);
				out.copy_from_slice(&chain(public, key_pair, i, secret, 0..digit));
			}
			node = xmss_tree(public, &self.seed, address, leaf, path);
			(tree, leaf) = parent(tree);
		}
		signature
	}
}

impl<H: Hash> PublicKey<H> {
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
		if signature.len() != SIGNATURE_SIZE {
			return false;
		}
		let (randomizer, rest) = signature.split_at(N);
		let (fors, hypertree) = rest.split_at(FORS_SIZE);
		let digest = Digest::new(self, randomizer, message);

		let address = Address::new(0, digest.tree).with_key_pair(digest.leaf);
		let nodes = address.of_type(Type::ForsTree);
		let mut roots = [[0; N]; FORS_TREES];
		for (i, given) in fors.chunks(FORS_TREE_SIZE).enumerate() {
			let (value, path) = given.split_at(N);
			let index = (i << FORS_HEIGHT) as u32 + digest.fors[i];
			let leaf = fors_leaf(self, address, index, value);
			roots[i] = climb(self, nodes, index, leaf, path);
		}
		let mut node = fors_public_key(self, address, &roots);

		let (mut tree, mut leaf) = (digest.tree, digest.leaf);
		for (layer, given) in hypertree.chunks(XMSS_SIZE).enumerate() {
			let address = Address::new(layer as u32, tree);
			let (wots, path) = given.split_at(WOTS_SIZE);
			let (wots, _) = wots.as_chunks::<N>();
			let key_pair = address.with_key_pair(leaf);
			let mut ends = [[0; N]; CHAINS];
			for (i, digit) in digits(&node).into_iter().enumerate() {
				ends[i] = chain(self, key_pair, i as u32, wots[i], digit..CHAIN_END);
			}
			let key = wots_public_key(self, key_pair, &ends);
			node = climb(self, address.of_type(Type::Tree), leaf, key, path);
			(tree, leaf) = parent(tree);
		}
		node == self.root
	}

	/// The hash of `parts` at `address`: FIPS 205's `F`, `H`, `T` and `PRF`,
	/// which with these hashes are all the same.
	fn hash_at(&self, address: &Address, parts: &[u8]) -> Node {
		let mut out = [0; N];
		H::hash(&[&self.seed, &address.0, parts], &mut out);
		out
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
	fors: [u32; FORS_TREES],
	/// The bottom XMSS tree, and the leaf in it, whose key signs the FORS
	/// key.
	tree: u64,
	leaf: u32,
}

impl Digest {
	fn new<H: Hash>(public: &PublicKey<H>, randomizer: &[u8], message: [&[u8]; 3]) -> Self {
		let [a, b, c] = message;
		let mut digest = [0; DIGEST];
		let parts = [randomizer, &public.seed, &public.root, a, b, c];
		H::hash(&parts, &mut digest);

		let number = |bytes: &[u8]| bytes.iter().fold(0, |n, &b| n << 8 | u64::from(b));
		let (fors_part, rest) = digest.split_at(FORS_DIGEST);
		let (tree, leaf) = rest.split_at(TREE_DIGEST);
		let mut fors = [0; FORS_TREES];
		// 12 bits each: two in every 3 bytes.
		for (pair, bytes) in fors.chunks_mut(2).zip(fors_part.chunks(3)) {
			let both = number(bytes) as u32;
			pair.copy_from_slice(&[both >> FORS_HEIGHT, both & ((1 << FORS_HEIGHT) - 1)]);
		}
		Self {
			fors,
			tree: number(tree) & ((1 << TREE_BITS) - 1),
			leaf: number(leaf) as u32 & ((1 << XMSS_HEIGHT) - 1),
		}
	}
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
#[derive(Clone, Copy)]
struct Address([u8; 32]);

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
}

/// The tree above, and the leaf there that signs tree `tree`'s root.
fn parent(tree: u64) -> (u64, u32) {
	let leaf = tree & ((1 << XMSS_HEIGHT) - 1);
	(tree >> XMSS_HEIGHT, leaf as u32)
}

/// The parent of two nodes.
fn join<H: Hash>(public: &PublicKey<H>, address: &Address, left: &Node, right: &Node) -> Node {
	let mut both = [0; 2 * N];
	both[..N].copy_from_slice(left);
	both[N..].copy_from_slice(right);
	public.hash_at(address, &both)
}

/// Hashes a whole tree of 2^`height` leaves, and returns its root. `path` gets
/// the path from leaf `chosen` to the root: the sibling at each height.
/// `first` is the number of the tree's first leaf (FORS numbers those of all
/// its trees in one go).
fn tree<H: Hash>(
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
	let mut waiting = [[0; N]; FORS_HEIGHT + 1];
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
fn climb<H: Hash>(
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
fn xmss_tree<H: Hash>(
	public: &PublicKey<H>,
	seed: &Node,
	address: Address,
	chosen: u32,
	path: &mut [u8],
) -> Node {
	let leaf = |leaf| {
		let key_pair = address.with_key_pair(leaf);
		let mut ends = [[0; N]; CHAINS];
		for (i, end) in (0..).zip(&mut ends) {
			let secret = wots_secret(public, seed, key_pair, i);
			*end = chain(public, key_pair, i, secret, 0..CHAIN_END);
		}
		wots_public_key(public, key_pair, &ends)
	};
	let nodes = address.of_type(Type::Tree);
	tree(public, nodes, XMSS_HEIGHT, 0, chosen, path, leaf)
}

/// The start of a WOTS+ key pair's chain number `i`.
fn wots_secret<H: Hash>(public: &PublicKey<H>, seed: &Node, key_pair: Address, i: u32) -> Node {
	public.hash_at(&key_pair.of_type(Type::WotsSecret).at(i, 0), seed)
}

/// Takes `node` along chain number `i`, over `steps`.
fn chain<H: Hash>(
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
fn wots_public_key<H: Hash>(
	public: &PublicKey<H>,
	key_pair: Address,
	ends: &[Node; CHAINS],
) -> Node {
	public.hash_at(&key_pair.of_type(Type::WotsKey), ends.as_flattened())
}

/// The digits WOTS+ signs for `node`: its own, then their checksum. Moving
/// along a chain is easy, but only one way: to forge a signature by raising
/// some digit, one of the checksum's would have to go down.
fn digits(node: &Node) -> [u8; CHAINS] {
	let mut digits = [0; CHAINS];
	for (pair, byte) in digits.chunks_mut(2).zip(node) {
		pair.copy_from_slice(&[byte >> 4, byte & 15]);
	}
	let sum: u16 = digits[..DIGITS].iter().map(|&d| u16::from(d)).sum();
	let checksum = DIGITS as u16 * u16::from(CHAIN_END) - sum;
	for (digit, shift) in digits[DIGITS..].iter_mut().zip([8, 4, 0]) {
		*digit = (checksum >> shift & 15) as u8;
	}
	digits
}

/// FORS's secret value number `index`, counting through all its trees.
fn fors_secret<H: Hash>(public: &PublicKey<H>, seed: &Node, key: Address, index: u32) -> Node {
	public.hash_at(&key.of_type(Type::ForsSecret).at(0, index), seed)
}

/// The leaf that secret value is under.
fn fors_leaf<H: Hash>(public: &PublicKey<H>, key: Address, index: u32, value: &[u8]) -> Node {
	public.hash_at(&key.of_type(Type::ForsTree).at(0, index), value)
}

/// A FORS public key: the roots of its trees, hashed together.
fn fors_public_key<H: Hash>(
	public: &PublicKey<H>,
	key: Address,
	roots: &[Node; FORS_TREES],
) -> Node {
	public.hash_at(&key.of_type(Type::ForsRoots), roots.as_flattened())
}

#[cfg(test)]
mod tests {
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
		let fors = (0..FORS_TREES).map(|i| N + i * FORS_TREE_SIZE);
		let layers = (0..LAYERS).map(|i| N + FORS_SIZE + i * XMSS_SIZE);
		let starts = fors.flat_map(|at| [at, at + N]);
		let starts = starts.chain(layers.flat_map(|at| [at, at + WOTS_SIZE]));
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
		let f = cases("blake3").next().unwrap();
		let key = SecretKey::<Blake3>::from_seeds(array(f[1]), array(f[2]), array(f[3]));
		let (context, message) = (hex(f[5]), hex(f[6]));
		assert_eq!(key.public_key().to_bytes(), array(f[4]));
		let signature = key.sign(&message, &context, None).unwrap();
		assert_eq!(signature.as_slice(), hex(f[8]));
		// With randomness it's another signature, just as good.
		let random = key.sign(&message, &context, Some(&[7; N])).unwrap();
		assert_ne!(random, signature);
		assert!(key.public_key().verify(&message, &context, &random));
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

	/// Not a hash function, but quick: a signature takes 2 million hashes.
	/// Good enough to see that each part of one is where it should be.
	struct Quick;

	impl Hash for Quick {
		fn hash(parts: &[&[u8]], out: &mut [u8]) {
			// The steps along WOTS+ chains, nearly all there are. (They come
			// with an address of type 0.)
			if let [_, address, node] = parts
				&& address.len() == 32
				&& address[19] == Type::WotsHash as u8
			{
				out.copy_from_slice(node);
				out[0] = out[0].wrapping_add(address[31] + 1);
				return;
			}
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
		let layers = (0..LAYERS).map(|i| N + FORS_SIZE + i * XMSS_SIZE);
		for at in layers
			.flat_map(|at| [at, at + WOTS_SIZE])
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
