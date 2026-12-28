//! A second SPHINCS+ of our parameter set, for the tests alone: so that what
//! [`crate::sphincs`] makes of it is checked by something other than itself.
//!
//! NIST's vectors check what our set shares with SLH-DSA-SHAKE-128s, but
//! nothing checks our sizes and labels but a second implementation. This
//! one is written from FIPS 205's pseudocode and from the label in
//! `docs/protocol.md` (Signatures), not from `src/sphincs.rs`: being outside
//! that module, it can't use any of its parts. What it shares with it is
//! BLAKE3 ([`crate::blake3`]), which BLAKE3's own vectors test. It goes as
//! the pseudocode does, with no care for speed or allocation.
//!
//! It verifies the signatures of our set in `src/sphincs/vectors.txt`,
//! refuses them changed, finds their randomizers, and makes their public
//! keys from the seeds; and it verifies signatures the node's code makes.

use crate::blake3;

/// FIPS 205's sizes, for our set: `n`, `h`, `d`, `h'`, `a`, `k`, `lg_w`.
const N: usize = 16;
const H: usize = 33;
const D: usize = 3;
const HP: usize = 11;
const A: usize = 14;
const K: usize = 10;
const LG_W: usize = 2;
const W: u32 = 1 << LG_W;
const LEN1: usize = 8 * N / LG_W;
const LEN2: usize = 4;
const LEN: usize = LEN1 + LEN2;
/// The digest's parts: for FORS, the tree, and the leaf.
const MD: usize = (K * A).div_ceil(8);
const TREE: usize = (H - HP).div_ceil(8);
const LEAF: usize = HP.div_ceil(8);
const SIGNATURE: usize = (1 + K * (1 + A) + D * (LEN + HP)) * N;

/// FIPS 205's address types.
const WOTS_HASH: u8 = 0;
const WOTS_PK: u8 = 1;
const TREE_TYPE: u8 = 2;
const FORS_TREE: u8 = 3;
const FORS_ROOTS: u8 = 4;
const WOTS_PRF: u8 = 5;

/// An address: layer, tree, type, key pair, and the two words after.
#[derive(Clone, Copy)]
struct Adrs(u8, u32, u8, u16, u32, u32);

/// Its label, as the protocol has it: each field in the bytes its largest
/// value needs, the lowest byte first. The layer, the type, the key pair,
/// the tree, and the two words after.
fn label(a: Adrs) -> [u8; 16] {
	let mut label = [0; 16];
	label[0] = a.0;
	label[1] = a.2;
	label[2..4].copy_from_slice(&a.3.to_le_bytes());
	label[4..8].copy_from_slice(&a.1.to_le_bytes());
	label[8..12].copy_from_slice(&a.4.to_le_bytes());
	label[12..16].copy_from_slice(&a.5.to_le_bytes());
	label
}

/// The hash of `x` at `a`, for the public seed `seed`: BLAKE3 keyed with
/// the seed and the label, `n` bytes of it.
fn t(seed: &[u8], a: Adrs, x: &[u8]) -> Vec<u8> {
	let mut key = [0; 32];
	key[..N].copy_from_slice(seed);
	key[N..].copy_from_slice(&label(a));
	blake3::keyed_hash(&key, x)[..N].to_vec()
}

/// `outlen` numbers of `b` bits from `x`, its first bit highest.
fn base_2b(x: &[u8], b: usize, outlen: usize) -> Vec<u32> {
	let bit = |at: usize| u32::from(x[at / 8] >> (7 - at % 8) & 1);
	(0..outlen)
		.map(|i| (0..b).fold(0, |v, j| v << 1 | bit(i * b + j)))
		.collect()
}

/// What `x` is as a number, its first byte highest.
fn number(x: &[u8]) -> u64 {
	x.iter().fold(0, |v, byte| v << 8 | u64::from(*byte))
}

/// A WOTS+ message's digits, then its checksum's.
fn digits(m: &[u8]) -> Vec<u32> {
	let mut msg = base_2b(m, LG_W, LEN1);
	let c: u32 = msg.iter().map(|x| W - 1 - x).sum();
	let c = c << ((8 - (LEN2 * LG_W) % 8) % 8);
	let bytes = (LEN2 * LG_W).div_ceil(8);
	msg.extend(base_2b(&c.to_be_bytes()[4 - bytes..], LG_W, LEN2));
	msg
}

/// `s` steps of a chain from step `i`.
fn chain(x: &[u8], i: u32, s: u32, seed: &[u8], a: Adrs) -> Vec<u8> {
	(i..i + s).fold(x.to_vec(), |x, j| {
		t(seed, Adrs(a.0, a.1, a.2, a.3, a.4, j), &x)
	})
}

/// A node from below and the one beside it, on its side by `bit`.
fn pair(bit: u32, node: &[u8], beside: &[u8]) -> Vec<u8> {
	match bit {
		0 => [node, beside].concat(),
		_ => [beside, node].concat(),
	}
}

/// FIPS 205's `slh_verify_internal`, for the message `m` as it's signed.
fn verify(m: &[u8], sig: &[u8], pk: &[u8]) -> bool {
	if sig.len() != SIGNATURE || pk.len() != 2 * N {
		return false;
	}
	let (seed, root) = pk.split_at(N);
	let mut digest = [0; MD + TREE + LEAF];
	blake3::hash_parts(&[&sig[..N], seed, root, m], &mut digest);
	let tree_mask = (1u64 << (H - HP)) - 1;
	let mut tree = (number(&digest[MD..MD + TREE]) & tree_mask) as u32;
	let mut leaf = (number(&digest[MD + TREE..]) & ((1 << HP) - 1)) as u32;
	let mut at = N;
	let mut next = || {
		at += N;
		&sig[at - N..at]
	};
	// FORS.
	let mut roots = Vec::new();
	for (i, index) in base_2b(&digest[..MD], A, K).into_iter().enumerate() {
		let pair_of = leaf as u16;
		let mut place = (i as u32) << A | index;
		let mut node = t(seed, Adrs(0, tree, FORS_TREE, pair_of, 0, place), next());
		for j in 0..A {
			let beside = next();
			let x = pair(index >> j & 1, &node, beside);
			place >>= 1;
			node = t(
				seed,
				Adrs(0, tree, FORS_TREE, pair_of, j as u32 + 1, place),
				&x,
			);
		}
		roots.push(node);
	}
	let mut node = t(
		seed,
		Adrs(0, tree, FORS_ROOTS, leaf as u16, 0, 0),
		&roots.concat(),
	);
	// The hypertree.
	for layer in 0..D as u8 {
		let mut ends = Vec::new();
		for (i, digit) in digits(&node).into_iter().enumerate() {
			let a = Adrs(layer, tree, WOTS_HASH, leaf as u16, i as u32, 0);
			ends.push(chain(next(), digit, W - 1 - digit, seed, a));
		}
		node = t(
			seed,
			Adrs(layer, tree, WOTS_PK, leaf as u16, 0, 0),
			&ends.concat(),
		);
		let mut place = leaf;
		for j in 0..HP {
			let x = pair(leaf >> j & 1, &node, next());
			place >>= 1;
			node = t(
				seed,
				Adrs(layer, tree, TREE_TYPE, 0, j as u32 + 1, place),
				&x,
			);
		}
		leaf = tree & ((1 << HP) - 1);
		tree >>= HP;
	}
	node == root
}

/// The message as the external interface signs it: not pre-hashed, the
/// context's length, the context, the message.
fn external(context: &[u8], message: &[u8]) -> Vec<u8> {
	[&[0, context.len() as u8], context, message].concat()
}

/// The root of a key, from its secret seed and public seed: FIPS 205's
/// `xmss_node` for the top tree, at its top. Slow, so for a slow test.
#[cfg(not(coverage))]
fn root(secret: &[u8], seed: &[u8]) -> Vec<u8> {
	let layer = D as u8 - 1;
	let leaf = |i: u16| {
		let ends: Vec<Vec<u8>> = (0..LEN as u32)
			.map(|c| {
				let value = t(seed, Adrs(layer, 0, WOTS_PRF, i, c, 0), secret);
				chain(&value, 0, W - 1, seed, Adrs(layer, 0, WOTS_HASH, i, c, 0))
			})
			.collect();
		t(seed, Adrs(layer, 0, WOTS_PK, i, 0, 0), &ends.concat())
	};
	let mut nodes: Vec<Vec<u8>> = (0..1 << HP).map(leaf).collect();
	for z in 1..=HP as u32 {
		nodes = (0..nodes.len() / 2)
			.map(|i| {
				let x = [&nodes[2 * i][..], &nodes[2 * i + 1]].concat();
				t(seed, Adrs(layer, 0, TREE_TYPE, 0, z, i as u32), &x)
			})
			.collect();
	}
	nodes.swap_remove(0)
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::sphincs;

	const VECTORS: &str = include_str!("sphincs/vectors.txt");

	fn hex(s: &str) -> Vec<u8> {
		if s == "-" {
			return Vec::new();
		}
		(0..s.len() / 2)
			.map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
			.collect()
	}

	/// The lines of the vectors of one sort, each as its fields.
	fn cases(kind: &str) -> Vec<Vec<&'static str>> {
		let lines = VECTORS
			.lines()
			.map(|line| line.split(' ').collect::<Vec<_>>());
		lines.filter(|fields| fields[0] == kind).collect()
	}

	#[test]
	fn the_sizes_are_ours() {
		assert_eq!((LEN, MD + TREE + LEAF), (68, 23));
		assert_eq!(SIGNATURE, sphincs::SIGNATURE_SIZE);
		// The checksum: 64 digits short of 3 by at most 192, in four of 2
		// bits, no bits to spare.
		assert_eq!(digits(&[0; N])[LEN1..], [3, 0, 0, 0]);
		assert_eq!(digits(&[0xff; N])[LEN1..], [0, 0, 0, 0]);
	}

	#[test]
	fn our_signatures_are_checked_by_a_second_implementation() {
		let all = cases("blake3");
		assert_eq!(all.len(), 2);
		for f in all {
			let (seed, prf, public) = (hex(f[1]), hex(f[2]), hex(f[3]));
			let (pk, context, message) = (hex(f[4]), hex(f[5]), hex(f[6]));
			let (random, sig) = (hex(f[7]), hex(f[8]));
			assert_eq!((seed.len(), pk[..N] == public[..]), (N, true));
			let m = external(&context, &message);
			assert!(verify(&m, &sig, &pk));
			// The randomizer: of the secret one, and of the randomness given or
			// else the public seed.
			let mut randomizer = [0; N];
			let given = if random.is_empty() { &public } else { &random };
			blake3::hash_parts(&[&prf, given, &m], &mut randomizer);
			assert_eq!(randomizer, sig[..N]);
			// Not with a bit of it changed, anywhere: nor for another message,
			// or another key.
			for at in (0..SIGNATURE).step_by(97).chain([SIGNATURE - 1]) {
				let mut bad = sig.clone();
				bad[at] ^= 1 << (at % 8);
				assert!(!verify(&m, &bad, &pk), "byte {at}");
			}
			assert!(!verify(&[&m[..], b"x"].concat(), &sig, &pk));
			let mut other = pk.clone();
			other[N] ^= 1;
			assert!(!verify(&m, &sig, &other));
			assert!(!verify(&m, &sig[1..], &pk));
		}
	}

	#[test]
	fn a_transactions_signature_is_checked_by_a_second_implementation() {
		let all = cases("transaction");
		assert_eq!(all.len(), 1);
		let f = &all[0];
		let (pk, context, message, sig) = (hex(f[4]), hex(f[5]), hex(f[6]), hex(f[7]));
		assert_eq!(context, crate::transaction::CONTEXT);
		let m = external(&context, &message);
		assert!(verify(&m, &sig, &pk));
		// With no randomness: the randomizer is of the public seed.
		let mut randomizer = [0; N];
		blake3::hash_parts(&[&hex(f[2]), &hex(f[3]), &m], &mut randomizer);
		assert_eq!(randomizer, sig[..N]);
		let mut bad = sig.clone();
		bad[4000] ^= 4;
		assert!(!verify(&m, &bad, &pk));
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_keys_are_made_the_same() {
		// A public key from its seeds, made the long way: every leaf of the
		// top tree.
		for f in cases("blake3-key")
			.into_iter()
			.chain(cases("blake3").into_iter().take(1))
		{
			let (seed, public, pk) = (hex(f[1]), hex(f[3]), hex(f[4]));
			assert_eq!(root(&seed, &public), pk[N..]);
		}
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_new_signatures_are_checked_by_a_second_implementation() {
		// What the node's code signs, with a key of its own making, this one
		// verifies: for a few messages and contexts.
		let mut rng = crate::rand::Rng::new().unwrap();
		let key: sphincs::SecretKey = sphincs::SecretKey::generate(&mut rng);
		let pk = key.public_key().to_bytes();
		for (context, message) in [
			(&b""[..], &b""[..]),
			(b"tx", b"abc"),
			(&[7; 255][..], &[1; 2000][..]),
		] {
			let sig = key.sign(message, context, None).unwrap();
			assert!(verify(&external(context, message), sig.as_ref(), &pk));
			assert!(!verify(&external(context, b"abd"), sig.as_ref(), &pk));
		}
		// One to a stamp: the salt of the secret, the stamp and the message,
		// and the randomizer of those (`docs/stamps.md`).
		let (message, context, stamp) = ([3; 32], crate::transaction::CONTEXT, [4; 32]);
		let bind = |salt: &[u8; N]| {
			let mut key = [0; 32];
			key[0] = 49;
			let hash = blake3::keyed_hash_parts(&key, &[&stamp, salt]);
			*hash.first_chunk::<N>().unwrap()
		};
		let made = key.sign_to(&message, context, &stamp, bind);
		let (sig, salt) = made.unwrap();
		let m = external(context, &message);
		assert!(verify(&m, sig.as_ref(), &pk));
		let mut expected = [0; N];
		let prf = &key.to_bytes()[N..2 * N];
		blake3::hash_parts(&[prf, &stamp, &m], &mut expected);
		assert_eq!((salt, &sig[..N]), (expected, &bind(&salt)[..]));
	}
}
