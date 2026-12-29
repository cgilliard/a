//! The slots: what the state keeps of each of the chain's last blocks, for
//! the transactions after it to be held to.
//!
//! There's one for each of the last [`SLOTS`] blocks, in a tree of its own of
//! 16 levels ([`Slots`]): the slot of the block at height `h` is `h % SLOTS`,
//! the lowest 16 bits of it ([`of`]). It keeps four things ([`Slot`]):
//!
//! - **the first position** of the block's outputs: so an output's age is
//!   known from its position, and a way to spend can ask that it's older than
//!   so many blocks ([`crate::policy::Way::older`]);
//! - **the block's height**;
//! - **its commitment to a name**, if it has one, until that's revealed
//!   ([`crate::name`]);
//! - **the secrets shown in it**, as a hash of one after another: so whoever
//!   makes the block can't leave one out of its list.
//!
//! A block writes its own slot as it begins, over what was there, of the
//! block `SLOTS` before it: so what's too old goes with nobody doing
//! anything. Its commitment and its secrets go into it as they come. After
//! that only a reveal changes it, which takes the commitment out.
//!
//! The slots are the state's, and in no block's bytes: each node writes them
//! from the blocks it applies, and a node that syncs is sent them as it is the
//! names ([`crate::state_unit`]).
//!
//! # A slot's leaf
//!
//! Two hashes, so that what a block did changes without its height and first
//! position being told of again:
//!
//! ```text
//! did:   H(Did, the commitment, or zeros (32) | the secrets (32))
//! leaf:  H(Slot, did (32) | the first position (8) | the height (4))
//! ```
//!
//! The secrets' hash begins as zeros, and is hashed with each ([`shown`]).
//! Numbers are written their lowest byte first.

use crate::domain::{self, Domain, Hash};
use crate::error::{Code, Error};
use crate::name;
use crate::state_tree::{RootOf, Shape, TreeOf};

/// How many slots there are: as many blocks as a way may ask an output to be
/// older than, and the block itself. More than a commitment may wait.
pub const SLOTS: u32 = 1 << SLOTS_HEIGHT;
/// Levels of the tree of slots.
pub const SLOTS_HEIGHT: u32 = 16;
const _: () = assert!(name::REVEAL_UNTIL < SLOTS);

/// The slot of the block at `height`.
pub fn of(height: u32) -> u32 {
	height % SLOTS
}

/// No commitment; and no secret shown.
pub const NOTHING: Hash = [0; 32];

/// The hash of the secrets shown up to `secret`, those before it being
/// `secrets`.
pub fn shown(secrets: &Hash, secret: &Hash) -> Hash {
	domain::hash(Domain::SecretShown, &[secrets, secret])
}

/// The hash of `secrets`, one shown after another.
pub fn all_shown(secrets: &[Hash]) -> Hash {
	secrets
		.iter()
		.fold(NOTHING, |all, secret| shown(&all, secret))
}

/// The hash of what a block did that its slot keeps.
pub fn did(commitment: &Hash, secrets: &Hash) -> Hash {
	domain::hash(Domain::Did, &[commitment, secrets])
}

/// What the state keeps of a block.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Slot {
	/// The first position of its outputs.
	pub first: u64,
	pub height: u32,
	/// Its commitment to a name, not yet revealed, or [`NOTHING`].
	pub commitment: Hash,
	/// The hash of the secrets shown in it ([`all_shown`]).
	pub secrets: Hash,
}

/// The bytes a slot is kept in: the first position, the height, the
/// commitment, and the secrets' hash.
pub const SLOT: usize = 8 + 4 + 32 + 32;

/// A slot, as the state's tree holds it.
pub type Kept = [u8; SLOT];

impl Slot {
	/// As the block at `height` writes it when it begins, its outputs from
	/// the position `first` on.
	pub fn begun(first: u64, height: u32) -> Self {
		Self {
			first,
			height,
			commitment: NOTHING,
			secrets: NOTHING,
		}
	}

	/// With `commitment`.
	pub fn committed(self, commitment: &Hash) -> Self {
		Self {
			commitment: *commitment,
			..self
		}
	}

	/// Once its commitment is revealed.
	pub fn revealed(self) -> Self {
		self.committed(&NOTHING)
	}

	/// With `secret` shown, after those before.
	pub fn showing(self, secret: &Hash) -> Self {
		Self {
			secrets: shown(&self.secrets, secret),
			..self
		}
	}

	/// Its leaf in the tree of slots.
	pub fn leaf(&self) -> Hash {
		domain::hash(
			Domain::Slot,
			&[
				&did(&self.commitment, &self.secrets),
				&self.first.to_le_bytes(),
				&self.height.to_le_bytes(),
			],
		)
	}

	pub fn to_bytes(&self) -> Kept {
		let mut bytes = [0; SLOT];
		bytes[..8].copy_from_slice(&self.first.to_le_bytes());
		bytes[8..12].copy_from_slice(&self.height.to_le_bytes());
		bytes[12..44].copy_from_slice(&self.commitment);
		bytes[44..].copy_from_slice(&self.secrets);
		bytes
	}

	pub fn from_bytes(bytes: &Kept) -> Self {
		Self {
			first: u64::from_le_bytes(bytes[..8].try_into().unwrap()),
			height: u32::from_le_bytes(bytes[8..12].try_into().unwrap()),
			commitment: bytes[12..44].try_into().unwrap(),
			secrets: bytes[44..].try_into().unwrap(),
		}
	}
}

/// The slots as a block on its way has them: its own, and those of the
/// commitments it has revealed. The rest are as the block before left them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct During {
	own: Slot,
	/// The heights of the blocks whose commitments it revealed: the first
	/// `reveals`.
	revealed: [u32; name::REVEALS],
	reveals: usize,
}

impl During {
	/// Those the block at `height` begins with, its outputs from `first` on.
	pub fn begin(first: u64, height: u32) -> Self {
		Self {
			own: Slot::begun(first, height),
			revealed: [0; name::REVEALS],
			reveals: 0,
		}
	}

	/// The block's own.
	pub fn own(&self) -> &Slot {
		&self.own
	}

	/// The one of the block at `height`, if it's still kept: `kept` gives
	/// what a slot kept before this block.
	pub fn at(&self, height: u32, kept: impl FnOnce(u32) -> Option<Slot>) -> Option<Slot> {
		if height == self.own.height {
			return Some(self.own);
		}
		let slot = kept(of(height)).filter(|slot| slot.height == height)?;
		let revealed = self.revealed[..self.reveals].contains(&height);
		Some(if revealed { slot.revealed() } else { slot })
	}

	/// `slot`, as an item of the block leaves it: its own, or one whose
	/// commitment it revealed.
	pub fn put(&mut self, slot: &Slot) {
		if slot.height == self.own.height {
			self.own = *slot;
			return;
		}
		assert!(slot.commitment == NOTHING, "one revealed");
		self.revealed[self.reveals] = slot.height;
		self.reveals += 1;
	}
}

/// The shape of the tree of slots.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Slots;

impl Shape for Slots {
	type Key = u64;
	type Value = Kept;
	const HEIGHT: u32 = SLOTS_HEIGHT;
	const ZERO: Kept = [0; SLOT];

	fn leaf(value: &Kept) -> Hash {
		Slot::from_bytes(value).leaf()
	}

	fn node(left: &Hash, right: &Hash) -> Hash {
		domain::hash(Domain::SlotsNode, &[left, right])
	}

	// Only a bug could take out what isn't there, or add what is.
	fn missing(_: u64) -> Error {
		Error::new(Code::CommitmentMissing)
	}

	fn exists(_: u64) -> Error {
		Error::new(Code::CommitmentMissing)
	}
}

/// What it takes to work with trees of slots.
pub type SlotsTree = TreeOf<Slots>;
/// The root of a tree of slots.
pub type SlotsRoot = RootOf<Slots>;

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::state_tree::RecordOf;

	/// The slots of a chain whose blocks did nothing but make outputs, the
	/// one at height `h` from the position `firsts[h - 1]` on: as its state
	/// keeps them.
	pub(crate) fn records_of(firsts: &[u64]) -> Vec<RecordOf<Slots>> {
		let mut slots = std::collections::BTreeMap::new();
		for (first, height) in firsts.iter().zip(1..) {
			slots.insert(
				u64::from(of(height)),
				Slot::begun(*first, height).to_bytes(),
			);
		}
		slots.into_iter().collect()
	}

	/// The root of those.
	pub(crate) fn root_of(firsts: &[u64]) -> Hash {
		SlotsTree::new().records_hash(0, SLOTS_HEIGHT, &records_of(firsts))
	}

	#[test]
	fn the_block_at_a_height_writes_the_slot_of_none_that_s_needed() {
		for height in [SLOTS, 100_000, 52_927_920, u32::MAX] {
			assert_eq!(of(height), of(height - SLOTS));
			assert_eq!(of(height), height & 0xffff);
			for before in height - (SLOTS - 1)..height {
				assert_ne!(of(before), of(height));
			}
			assert!(!name::in_time(height - SLOTS, height));
		}
	}

	#[test]
	fn a_slot_is_what_it_says() {
		let slot = Slot {
			first: 0x0102_0304_0506_0708,
			height: 0x090a_0b0c,
			commitment: [3; 32],
			secrets: [4; 32],
		};
		let bytes = slot.to_bytes();
		assert_eq!(&bytes[..12], &[8, 7, 6, 5, 4, 3, 2, 1, 12, 11, 10, 9]);
		assert_eq!((&bytes[12..44], &bytes[44..]), (&[3; 32][..], &[4; 32][..]));
		assert_eq!(Slot::from_bytes(&bytes), slot);
		assert_eq!(Slots::leaf(&bytes), slot.leaf());
		// Its leaf is of each thing in it.
		let others = [
			Slot { first: 1, ..slot },
			Slot { height: 1, ..slot },
			slot.committed(&[5; 32]),
			slot.revealed(),
			slot.showing(&[5; 32]),
		];
		for (at, other) in others.iter().enumerate() {
			assert_ne!(other.leaf(), slot.leaf());
			assert!(
				others[..at]
					.iter()
					.all(|before| before.leaf() != other.leaf())
			);
			assert_eq!(Slot::from_bytes(&other.to_bytes()), *other);
		}
		assert_eq!(slot.revealed().commitment, NOTHING);
		assert_eq!(slot.revealed().secrets, slot.secrets);
	}

	#[test]
	fn the_secrets_are_hashed_in_their_order() {
		let (a, b) = ([1; 32], [2; 32]);
		assert_eq!(all_shown(&[]), NOTHING);
		assert_eq!(all_shown(&[a, b]), shown(&shown(&NOTHING, &a), &b));
		assert_ne!(all_shown(&[a, b]), all_shown(&[b, a]));
		// One shown twice is there twice.
		assert_ne!(all_shown(&[a, a]), all_shown(&[a]));
		let slot = Slot::begun(1, 2).showing(&a).showing(&b);
		assert_eq!(slot.secrets, all_shown(&[a, b]));
	}

	#[test]
	fn the_slots_as_a_block_goes() {
		let earlier = Slot::begun(7, 20).committed(&[1; 32]).showing(&[2; 32]);
		let kept = |slot| (slot == 20).then_some(earlier);
		let mut during = During::begin(100, 30);
		assert_eq!(
			during.at(30, |_| unreachable!()),
			Some(Slot::begun(100, 30))
		);
		assert_eq!(during.at(20, kept), Some(earlier));
		// None of a block whose slot has another's, or nothing.
		assert_eq!(during.at(20 + SLOTS, kept), None);
		assert_eq!(during.at(21, kept), None);
		let own = during.own().committed(&[3; 32]).showing(&[4; 32]);
		during.put(&own);
		assert_eq!(during.at(30, |_| unreachable!()), Some(own));
		during.put(&earlier.revealed());
		assert_eq!(during.at(20, kept), Some(earlier.revealed()));
		assert_eq!(*during.own(), own);
	}
}
