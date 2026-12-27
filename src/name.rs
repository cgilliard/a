//! Names: what a name is, what it's registered as, and the operations a
//! transaction has on them, as their bytes (see "Names" in
//! `docs/transactions.md`). As the reference has them (`tmp/z/src/name.rs`),
//! but with no sweep: a commitment not revealed in time goes by itself.
//!
//! # Bytes
//!
//! ```text
//! record (128):
//!    0..32   the name: its characters, then zeros
//!   32..64   the owner: the address whose key may change the record
//!   64..96   the value: what the name stands for (to the wallet, the
//!            address it's paid at)
//!   96..128  the owner's to fill: the chain doesn't look at it
//! operation: its kind (1), then
//!   commit (1):  the commitment (32)
//!   reveal (2):  the record (128) | the salt (32) | the height of the
//!                commitment's block (4)
//!   update (3):  the record (128): the name's, after
//! ```
//!
//! # How many
//!
//! A block has one commit at the most, and five reveals: so names are
//! taken at a rate the chain sets, and not all at once by whoever comes
//! first. Updates are as many as the block's bytes hold.

use crate::domain::{self, Domain, Hash};
use crate::transaction::Address;
use std::fmt;

/// The most characters a name has.
pub const MOST: usize = 32;

/// How many levels the tree of names has: a name's place is so many bits of
/// its hash. (The reference has 128; 127 lets every place, and one past the
/// last, be a `u128`, as the tree's pages have it.)
pub const HEIGHT: u32 = 127;

/// How many blocks after its commitment's a name may be revealed from, and
/// until: then the commitment goes.
///
/// Not from the next block: a miner who saw a reveal waiting could commit to
/// its name in one block and reveal it in the next, leaving the reveal it saw
/// out of both. With blocks between, it has to make every one of them for
/// that, or the reveal it saw is in a block before its own can be.
pub const REVEAL_FROM: u32 = 6;
pub const REVEAL_UNTIL: u32 = 288;

/// How many commits a block may have, and how many reveals.
pub const COMMITS: usize = 1;
pub const REVEALS: usize = 5;

/// The commitments' slots: one for each height a commitment can still be
/// revealed at, and the one the block writes. The block at height `h`
/// writes slot `h % SLOTS`, which held the commitment of `h - SLOTS`, past
/// its time.
pub const SLOTS: u32 = REVEAL_UNTIL + 1;

/// The kinds of operation.
pub const COMMIT: u8 = 1;
pub const REVEAL: u8 = 2;
pub const UPDATE: u8 = 3;

/// The bytes of a record, and of each kind of operation.
pub const RECORD: usize = 4 * 32;
pub const COMMIT_BYTES: usize = 1 + 32;
pub const REVEAL_BYTES: usize = 1 + RECORD + 32 + 4;
pub const UPDATE_BYTES: usize = 1 + RECORD;

/// A name: one to thirty-two characters, each a small letter, a digit or
/// `_`. Held as thirty-two bytes, zeros after the last character; one that's
/// held is a name.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Name {
	chars: [u8; MOST],
}

/// Whether `byte` is a character a name may have.
fn is_char(byte: u8) -> bool {
	byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == b'_'
}

impl Name {
	/// The name `name`: none, if it isn't one.
	pub fn new(name: &str) -> Option<Self> {
		let bytes = name.as_bytes();
		if bytes.is_empty() || bytes.len() > MOST || !bytes.iter().all(|&b| is_char(b)) {
			return None;
		}
		let mut chars = [0; MOST];
		chars[..bytes.len()].copy_from_slice(bytes);
		Some(Self { chars })
	}

	/// The name whose thirty-two bytes are `chars`: none, if they aren't a
	/// name's, with zeros after its last character.
	pub fn from_bytes(chars: &[u8; MOST]) -> Option<Self> {
		let len = chars.iter().position(|&b| b == 0).unwrap_or(MOST);
		let named = chars[..len].iter().all(|&b| is_char(b));
		let ended = chars[len..].iter().all(|&b| b == 0);
		(len > 0 && named && ended).then_some(Self { chars: *chars })
	}

	/// The thirty-two bytes it's held and hashed as.
	pub fn bytes(&self) -> &[u8; MOST] {
		&self.chars
	}

	pub fn as_str(&self) -> &str {
		let len = self.chars.iter().position(|&b| b == 0).unwrap_or(MOST);
		// Only ASCII is ever held.
		std::str::from_utf8(&self.chars[..len]).unwrap()
	}

	/// The name's hash: what the chain knows it by.
	pub fn hash(&self) -> Hash {
		domain::hash(Domain::Name, &[&self.chars])
	}

	/// Its place in the tree of names.
	pub fn place(&self) -> u128 {
		place(&self.hash())
	}
}

impl fmt::Display for Name {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		f.write_str(self.as_str())
	}
}

impl fmt::Debug for Name {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		write!(f, "{:?}", self.as_str())
	}
}

/// The place in the tree of names of the name whose hash is `hash`: its first
/// sixteen bytes, as a number, the lowest first, but for the highest bit.
pub fn place(hash: &Hash) -> u128 {
	u128::from_le_bytes(*hash.first_chunk().unwrap()) & (u128::MAX >> 1)
}

/// What a name is registered as.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Record {
	pub name: Name,
	/// The address whose key may change the record: it signs the
	/// transaction that does.
	pub owner: Address,
	/// What the name stands for, to whoever looks it up.
	pub value: [u8; 32],
	/// The owner's to fill.
	pub data: [u8; 32],
}

impl Record {
	/// The record's hash, which is the name's leaf in the tree of names: of
	/// the name's hash, the owner, the value and the data.
	pub fn hash(&self) -> Hash {
		hash_of(&self.to_bytes())
	}

	/// The commitment a reveal of this record with `salt` is of.
	pub fn commit(&self, salt: &Hash) -> Hash {
		commit(&self.hash(), salt)
	}

	pub fn to_bytes(&self) -> [u8; RECORD] {
		let mut bytes = [0; RECORD];
		let parts = [self.name.bytes(), &self.owner, &self.value, &self.data];
		for (part, to) in parts.into_iter().zip(bytes.as_chunks_mut::<32>().0) {
			to.copy_from_slice(part);
		}
		bytes
	}

	/// The record `bytes` are: none, if the first 32 aren't a name.
	pub fn from_bytes(bytes: &[u8; RECORD]) -> Option<Self> {
		let parts = bytes.as_chunks::<32>().0;
		Some(Self {
			name: Name::from_bytes(&parts[0])?,
			owner: parts[1],
			value: parts[2],
			data: parts[3],
		})
	}
}

/// The hash of the record whose bytes are `bytes`: as [`Record::hash`].
pub fn hash_of(bytes: &[u8; RECORD]) -> Hash {
	let [name, owner, value, data] = bytes.as_chunks::<32>().0 else {
		unreachable!("four parts")
	};
	let name = domain::hash(Domain::Name, &[name]);
	domain::hash(Domain::Record, &[&name, owner, value, data])
}

/// The commitment to registering the record whose hash is `record`, with
/// `salt`. It's of the whole record: a reveal shows the record and the salt
/// to anyone, who could make another commitment of the same name, owner and
/// salt; were the value no part of it, theirs could have the name stand for
/// what they liked.
pub fn commit(record: &Hash, salt: &Hash) -> Hash {
	domain::hash(Domain::NameCommit, &[salt, record])
}

/// An operation on names, as a transaction has it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
	/// The commitment: kept in the block's slot until it's revealed or its
	/// time is past.
	Commit { commitment: Hash },
	/// The record and the salt of a commitment, and the height of the
	/// commitment's block: registers the name, if it has no record.
	Reveal {
		record: Record,
		salt: Hash,
		height: u32,
	},
	/// The record a registered name is to have. Its owner, as the name's
	/// record has it before, signs the transaction.
	Update { record: Record },
}

impl Op {
	pub fn kind(&self) -> u8 {
		match self {
			Op::Commit { .. } => COMMIT,
			Op::Reveal { .. } => REVEAL,
			Op::Update { .. } => UPDATE,
		}
	}

	/// How many bytes it is.
	pub fn len(&self) -> usize {
		len_of(self.kind()).unwrap()
	}

	/// An operation is never no bytes.
	pub fn is_empty(&self) -> bool {
		false
	}

	/// Its bytes, onto the end of `out`.
	pub fn write(&self, out: &mut Vec<u8>) {
		out.push(self.kind());
		match self {
			Op::Commit { commitment } => out.extend_from_slice(commitment),
			Op::Reveal {
				record,
				salt,
				height,
			} => {
				out.extend_from_slice(&record.to_bytes());
				out.extend_from_slice(salt);
				out.extend_from_slice(&height.to_le_bytes());
			}
			Op::Update { record } => out.extend_from_slice(&record.to_bytes()),
		}
	}

	/// The operation at the front of `bytes`, and the bytes after it: none,
	/// if there isn't one there.
	pub fn read(bytes: &[u8]) -> Option<(Self, &[u8])> {
		let (&kind, _) = bytes.split_first()?;
		let (op, rest) = bytes.split_at_checked(len_of(kind)?)?;
		let body = &op[1..];
		let record = || Record::from_bytes(body.first_chunk::<RECORD>().unwrap());
		let op = match kind {
			COMMIT => Op::Commit {
				commitment: *body.first_chunk().unwrap(),
			},
			REVEAL => Op::Reveal {
				record: record()?,
				salt: *body[RECORD..].first_chunk().unwrap(),
				height: u32::from_le_bytes(*body[RECORD + 32..].first_chunk().unwrap()),
			},
			_ => Op::Update { record: record()? },
		};
		Some((op, rest))
	}
}

/// Operations one after another, as their bytes: a transaction's, or a
/// block's. Each is whole, of a kind there is (`Ops::read` makes sure).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ops<'a>(&'a [u8]);

impl<'a> Ops<'a> {
	/// The `count` operations at the front of `bytes`, and the bytes after
	/// them: none, if they aren't there.
	pub fn read(bytes: &'a [u8], count: u64) -> Option<(Self, &'a [u8])> {
		let mut rest = bytes;
		for _ in 0..count {
			(_, rest) = Op::read(rest)?;
		}
		Some((Self(&bytes[..bytes.len() - rest.len()]), rest))
	}

	/// Each, in order.
	pub fn iter(&self) -> impl Iterator<Item = Op> + Clone + use<'a> {
		let mut rest = self.0;
		std::iter::from_fn(move || {
			let (op, after) = Op::read(rest)?;
			rest = after;
			Some(op)
		})
	}

	/// Each one's bytes, in order.
	pub fn each_bytes(&self) -> impl Iterator<Item = &'a [u8]> + use<'a> {
		let mut rest = self.0;
		std::iter::from_fn(move || {
			let (&kind, _) = rest.split_first()?;
			let (op, after) = rest.split_at(len_of(kind).expect("read"));
			rest = after;
			Some(op)
		})
	}

	/// All their bytes.
	pub fn bytes(&self) -> &'a [u8] {
		self.0
	}

	/// How many there are.
	pub fn count(&self) -> usize {
		self.each_bytes().count()
	}

	pub fn is_empty(&self) -> bool {
		self.0.is_empty()
	}
}

/// How many bytes an operation of `kind` is: none, for no kind.
pub fn len_of(kind: u8) -> Option<usize> {
	match kind {
		COMMIT => Some(COMMIT_BYTES),
		REVEAL => Some(REVEAL_BYTES),
		UPDATE => Some(UPDATE_BYTES),
		_ => None,
	}
}

/// Whether a reveal in the block at `height` may reveal the commitment of the
/// block at `committed`.
pub fn in_time(committed: u32, height: u32) -> bool {
	let after = height.checked_sub(committed);
	after.is_some_and(|after| (REVEAL_FROM..=REVEAL_UNTIL).contains(&after))
}

/// The slot the block at `height` writes, and a commitment of that height is
/// kept in.
pub fn slot(height: u32) -> u32 {
	height % SLOTS
}

#[cfg(test)]
mod tests {
	use super::*;

	fn record(name: &str) -> Record {
		Record {
			name: Name::new(name).unwrap(),
			owner: [1; 32],
			value: [2; 32],
			data: [3; 32],
		}
	}

	#[test]
	fn a_name_is_small_letters_digits_and_underscores() {
		for good in ["a", "alice", "a_1", "0", &"z".repeat(MOST)] {
			let name = Name::new(good).unwrap();
			assert_eq!(name.as_str(), good);
			assert_eq!(Name::from_bytes(name.bytes()), Some(name));
			assert_eq!(name.to_string(), good);
		}
		for bad in ["", "Alice", "a-b", "a b", "é", &"z".repeat(MOST + 1)] {
			assert_eq!(Name::new(bad), None, "{bad}");
		}
		// Held bytes: zeros after the name, and nothing else after them.
		let mut bytes = *Name::new("ab").unwrap().bytes();
		bytes[3] = b'c';
		assert_eq!(Name::from_bytes(&bytes), None);
		assert_eq!(Name::from_bytes(&[0; MOST]), None);
		// Its place is its hash's first 127 bits.
		let name = Name::new("alice").unwrap();
		let mut hash = name.hash();
		hash[15] &= 0x7f;
		assert_eq!(name.place().to_le_bytes(), hash[..16]);
		assert!(name.place() < 1 << HEIGHT);
		assert_ne!(Name::new("bob").unwrap().place(), name.place());
	}

	#[test]
	fn a_record_is_its_bytes_and_its_hash_takes_in_all_of_it() {
		let alice = record("alice");
		let bytes = alice.to_bytes();
		assert_eq!(Record::from_bytes(&bytes), Some(alice));
		assert_eq!(&bytes[..5], b"alice");
		assert_eq!((bytes[32], bytes[64], bytes[96]), (1, 2, 3));
		let mut bad = bytes;
		bad[0] = b'A';
		assert_eq!(Record::from_bytes(&bad), None);
		let changed = [
			Record {
				owner: [9; 32],
				..alice
			},
			Record {
				value: [9; 32],
				..alice
			},
			Record {
				data: [9; 32],
				..alice
			},
			record("bob"),
		];
		for other in changed {
			assert_ne!(other.hash(), alice.hash());
		}
		// The commitment takes in the salt and the whole record.
		let salt = [7; 32];
		assert_eq!(alice.commit(&salt), commit(&alice.hash(), &salt));
		assert_ne!(alice.commit(&salt), alice.commit(&[8; 32]));
		assert_ne!(alice.commit(&salt), changed[1].commit(&salt));
	}

	#[test]
	fn operations_are_their_bytes() {
		let ops = [
			Op::Commit {
				commitment: [4; 32],
			},
			Op::Reveal {
				record: record("alice"),
				salt: [5; 32],
				height: 0x0102_0304,
			},
			Op::Update {
				record: record("bob"),
			},
		];
		let mut bytes = Vec::new();
		for op in &ops {
			let at = bytes.len();
			op.write(&mut bytes);
			assert_eq!(bytes.len() - at, op.len());
			assert_eq!(bytes[at], op.kind());
		}
		assert_eq!(bytes.len(), COMMIT_BYTES + REVEAL_BYTES + UPDATE_BYTES);
		assert_eq!((COMMIT_BYTES, REVEAL_BYTES, UPDATE_BYTES), (33, 165, 129));
		assert_eq!(bytes[COMMIT_BYTES + REVEAL_BYTES - 4], 4);
		let mut rest = &bytes[..];
		for op in ops {
			let (read, after) = Op::read(rest).unwrap();
			assert_eq!(read, op);
			rest = after;
		}
		assert!(rest.is_empty());
		// Too short, of no kind, or with no name in its record.
		assert_eq!(Op::read(&[]), None);
		assert_eq!(Op::read(&bytes[..COMMIT_BYTES - 1]), None);
		for kind in [0, 4, 255] {
			assert_eq!(Op::read(&[kind; 200]), None);
		}
		let mut bad = bytes[COMMIT_BYTES..].to_vec();
		bad[1] = b'A';
		assert_eq!(Op::read(&bad), None);
	}

	#[test]
	fn a_commitment_is_revealed_in_its_time_from_its_slot() {
		assert!(!in_time(10, 10 + REVEAL_FROM - 1));
		assert!(in_time(10, 10 + REVEAL_FROM));
		assert!(in_time(10, 10 + REVEAL_UNTIL));
		assert!(!in_time(10, 10 + REVEAL_UNTIL + 1));
		assert!(!in_time(10, 5));
		assert!(!in_time(u32::MAX, 0));
		// The block at h writes the slot of h - SLOTS: past its time, and of
		// no other height that's still in time.
		for h in [SLOTS, 1000, 52_927_920] {
			assert_eq!(slot(h), slot(h - SLOTS));
			assert!(!in_time(h - SLOTS, h));
			for committed in h - REVEAL_UNTIL..h {
				assert_ne!(slot(committed), slot(h));
			}
		}
	}
}
