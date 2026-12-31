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
	/// What a proof's transcript starts from: what it's a proof of.
	Transcript = 7,
	/// A part of what a transcript takes in, with more of it to come.
	AbsorbMore = 8,
	/// What a transcript takes in, or the last part of it.
	Absorb = 9,
	/// A challenge a transcript gives.
	Challenge = 10,
	/// A challenge given only for work: for a number found to make its hash
	/// end in zeros.
	Ground = 11,
	/// A leaf of a proof's tree of hashes: some entries of a word.
	Leaf = 12,
	/// A node of such a tree: the hashes of the two under it.
	MerkleNode = 13,
	/// An item of the table the work reads: how it begins, and its two
	/// halves at the end. The item's number, and which of those it is, are
	/// in the key after the domain.
	WorkItem = 14,
	/// What a header's work begins from: what the work is done on, and the
	/// nonce.
	WorkSeed = 15,
	/// What the work mixed, hashed: which the header holds.
	WorkMix = 16,
	/// What's held against the target: the mix's hash, and the seed.
	WorkResult = 17,
	/// The text, hashed: what the cache is made from.
	WorkCache = 18,
	/// A header's id: what the work is done on, the nonce and the mix.
	Header = 19,
	/// What a header's work is done on: the header before, what the chain's
	/// proof states, and the rest.
	HeaderWork = 20,
	/// The rest of a header: the height, the time, the body, the state and
	/// the miner's bytes.
	HeaderRest = 21,
	/// How far the chain has come ([`crate::reach`]): the height, the next
	/// position, the state's root and the id of the header before the last.
	Reach = 22,
	/// What tables that check a proof state ([`crate::recursion`]): the
	/// root of the programs it was checked against and its public values.
	Statement = 23,
	/// How far a block has come part way through it ([`crate::reach`]): the
	/// logic's registers, the height, how many changes the state has had,
	/// its root and the id of the header before the block's.
	Within = 24,
	/// What a block spends ([`crate::block_bytes`]): the hash so far, and a
	/// position spent, in six bytes.
	Spends = 25,
	/// What a block makes: the hash so far, and an output.
	Makes = 26,
	/// What a header says its block does: what it spends, and makes.
	Body = 27,
	/// Not the chain's: a section of a block's bytes, as a `TIP` lists them
	/// ([`crate::packet::section_hash`]), so a section can be checked as it
	/// comes.
	Section = 28,
	/// Not the chain's: the wallet's. The check of a phrase's entropy
	/// ([`crate::phrase`]).
	Phrase = 29,
	/// A wallet's seed: of its phrase's entropy, and the network's nonce.
	Seed = 30,
	/// What the key of a wallet's address is made from: the seed, and the
	/// address's number.
	WalletKey = 31,
	/// A name's characters ([`crate::name`]): what the chain knows it by.
	Name = 32,
	/// A name's record: the name's hash, the owner, the value and the data.
	/// The name's leaf in the tree of names.
	Record = 33,
	/// A commitment to a name: the salt, and the record's hash.
	NameCommit = 34,
	/// A node of the tree of names: the hashes of the two halves below it.
	NamesNode = 35,
	/// A block's slot ([`crate::slots`]): what it did, its first position and
	/// its height.
	Slot = 36,
	/// A node of the tree of slots.
	SlotsNode = 37,
	/// The names' part of the state: the roots of the names and the slots.
	NamesState = 38,
	/// An operation on names, its bytes ([`crate::name::Op`]).
	NameOp = 39,
	/// What a transaction's signers sign of a commit: the hash so far, and
	/// the commitment.
	Committed = 40,
	/// What a block makes, after its outputs: the hash so far, and an
	/// operation's hash ([`crate::block_bytes::body_of`]).
	MakesNamed = 41,
	/// What a transaction's signers sign of a reveal: the hash so far, the
	/// commitment it reveals and the height of its block; and of an update:
	/// the hash so far and the record's hash.
	Revealed = 42,
	Updated = 43,
	/// The state: the root of the tree of outputs, and the names' part
	/// ([`crate::state::State::hash`]).
	State = 44,
	/// A wallet's key to the salts of its commitments to names: of its seed
	/// ([`crate::wallet::names_key`]).
	NamesKey = 45,
	/// The salt of a wallet's commitment to a name: its names key, and the
	/// name.
	NameSalt = 46,
	/// A leaf of a header's aux tree: its value ([`crate::aux_tree`]). Not
	/// of the chain's rules: a convention of the nodes.
	AuxLeaf = 47,
	/// A node of a header's aux tree: the two under it.
	AuxNode = 48,
	/// Not of the chain's rules either: the randomizer of the first
	/// signature of a transaction with a stamp, of the stamp and its salt
	/// ([`crate::transaction::Transaction::stamp`]).
	Stamped = 49,
	/// A way to spend from a policy, a leaf of its tree
	/// ([`crate::policy::Way::hash`]): and a node of the tree, of the two
	/// under it.
	Way = 50,
	WayNode = 51,
	/// The keys a way lists: the hash so far, and the next.
	WayKeys = 52,
	/// Outputs a way holds a transaction to: an output's leaf in the state,
	/// and the hash of those after it ([`crate::policy::cover`]).
	Covered = 53,
	/// What a transaction's signers sign of a policy it spends from: the
	/// hash so far, and the policy's address. Then that, and the way's hash,
	/// with the number of a channel's state in the key after the domain.
	Policy = 54,
	WayShown = 55,
	/// What a channel's keys sign ([`crate::policy::state_signed`]): what a
	/// transaction's signers sign starts from, and the channel. Then that,
	/// and the hash of the outputs, with the state's number in the key.
	Channel = 56,
	ChannelState = 57,
	/// What a block did that its slot keeps ([`crate::slots::did`]): its
	/// commitment to a name, and the secrets shown in it.
	Did = 58,
	/// The secrets shown in a block: the hash so far, and the next.
	SecretShown = 59,
	/// What a block makes, after its operations on names: the hash so far,
	/// and a secret shown in it ([`crate::block_bytes::body_of`]).
	MakesShown = 60,
	/// The list of what some transactions do ([`crate::list`]): what its hash
	/// begins from.
	List = 61,
	/// How far some transactions proven ahead of their block have come
	/// ([`crate::ahead`]): the logic's registers, and their list's hash.
	Ahead = 62,
}

impl Domain {
	/// The key hashed under: the number, little-endian, then zeros.
	pub fn key(self) -> [u8; 32] {
		let mut key = [0; 32];
		key[..4].copy_from_slice(&(self as u32).to_le_bytes());
		key
	}
}

/// The hash of `parts`, as [`hash`], with `number` in the key after the
/// domain's.
pub fn hash_numbered(domain: Domain, number: u32, parts: &[&[u8]]) -> Hash {
	let mut key = domain.key();
	key[4..8].copy_from_slice(&number.to_le_bytes());
	blake3::keyed_hash_parts(&key, parts)
}

/// The hash of `parts`, one after the other: at most 1,024 bytes.
pub fn hash(domain: Domain, parts: &[&[u8]]) -> Hash {
	blake3::keyed_hash_parts(&domain.key(), parts)
}

/// The hash of the first `len` bytes of each of `blocks`, whose rest are zeros, to
/// `out`: as [`hash`] of each, but several side by side.
pub fn hash_blocks(domain: Domain, len: usize, blocks: &[[u8; 64]], out: &mut [Hash]) {
	blake3::keyed_hash_blocks(&domain.key(), len, blocks, out);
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
		// A number is the key's next four bytes: none is no number.
		assert_eq!(
			hash_numbered(Domain::StateNode, 0, &[b"leftright"]),
			expected
		);
		key[4..8].copy_from_slice(&[4, 3, 2, 1]);
		let expected = blake3::keyed_hash(&key, b"leftright");
		let numbered = hash_numbered(Domain::StateNode, 0x0102_0304, &[b"left", b"right"]);
		assert_eq!(numbered, expected);
	}
}
