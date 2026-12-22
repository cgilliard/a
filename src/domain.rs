//! Hashing for the chain: BLAKE3 with a key for each use, so that a hash made
//! for one use can never pass for another.
//!
//! The key is the use's number, 4 bytes little-endian, then zeros. It isn't a
//! secret. Being fixed, it costs a proof nothing to hash with.

use crate::blake3;

pub type Hash = [u8; 32];

/// What is hashed. A number is part of the protocol: it's never used for
/// anything else, nor is what it's used for changed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Domain {
	/// An output: a leaf of the state tree.
	Output = 1,
	/// A node of the state tree: the hashes of the two halves below it.
	StateNode = 2,
	/// What a transaction's signers sign starts from this: the network's
	/// nonce. Then each of the next three takes in one thing more: the hash so
	/// far, and what's added.
	Transaction = 3,
	/// A signer's public key.
	Signer = 4,
	/// An input of the signer before it: position, value and nonce.
	Input = 5,
	/// The hash of an output the transaction makes, as in the state tree.
	NewOutput = 6,
}

/// The hash of `parts`, one after the other: at most 1,024 bytes.
pub fn hash(domain: Domain, parts: &[&[u8]]) -> Hash {
	let mut key = [0; 32];
	key[..4].copy_from_slice(&(domain as u32).to_le_bytes());
	blake3::keyed_hash_parts(&key, parts)
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn each_use_has_its_own_hash() {
		let mut key = [0; 32];
		key[0] = 2;
		let expected = blake3::keyed_hash(&key, b"leftright");
		assert_eq!(hash(Domain::StateNode, &[b"left", b"right"]), expected);
		assert_ne!(hash(Domain::Output, &[b"leftright"]), expected);
	}
}
