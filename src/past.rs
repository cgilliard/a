//! The state as it was at a sync point, for serving it to a node that syncs
//! (see "State download" in `docs/protocol.md`).
//!
//! `state.dat` has only the state now, so for each sync point it serves, a
//! node keeps a past: what's changed since. With it, the state at the point
//! is known, and so are the hashes of its parts.
//!
//! - **Spent:** the outputs that were there at the point and are spent
//!   since, on the chain we're on, until the next past's point, by
//!   position. So a spend is kept once, by the latest past before its block.
//!   The outputs at the point are those there now below its next position,
//!   and those spent in this past and the later ones: a position is never
//!   used twice. Undoing a block takes what it spent out again.
//! - **Hashes:** the hash at the point of each part of the heights in
//!   `LEVELS` that a block after it changed, from the hash before the first
//!   that did. Any other part's hash is what it is now. These are of the
//!   point, so undoing a block leaves them.
//!
//! Both are trees as the state is (see `state_tree`), the hashes as if they
//! were outputs (`hash_output`), at places of their own (`key`). Undoing the
//! block at the point drops its past.
//!
//! Of the names and the slots (`Named`), kept in the names page, not the
//! root record:
//!
//! - **Their roots** at the point.
//! - **Names:** each name a block after the point changed, by place, with
//!   its record at the point; zeros if it had none (it was revealed
//!   since). Only in the latest past before the block, from what it had
//!   before the first that did: so the record at a point is the first of
//!   the pasts from its on, by height, that has the name; or if none
//!   does, the record now. Names are never taken out but by undoing the
//!   block that revealed them, so every name at the point is there now. An
//!   undone block's leave what they had: it's still what the point had.
//! - **Name hashes:** as the outputs' hashes, of the names' parts of the
//!   heights in `NAME_LEVELS`, in a tree of their own shape
//!   ([`NameHashes`]), at places of their own (`name_key`).
//! - **Slots** ([`crate::slots`]), as they're sent (see `state_unit`), each
//!   unit in a page of its own: their whole tree's at the point; and of the
//!   parts a block after the point changed, what they were there. A block
//!   changes few, its own slot and those of the names it reveals: over a
//!   past's life they're of one or two parts. The rest are now as they were.
//!
//! ```text
//! a past in the root record (zeros if there's none):
//!    0..8    its height: how many blocks the state had at it (never 0)
//!    8..40   its block's header's id
//!   40..48   the next position at it
//!   48..97   the root of the spent outputs
//!   97..146  the root of the hashes
//! ```

use crate::domain::{self, Domain, Hash};
use crate::error::{Code, Error};
use crate::name::{self, RECORD};
use crate::names::{Held, NamesRoot};
use crate::page_file::{Disk, MAX_PAGE, PageRef, Transaction};
use crate::state_tree::{HEIGHT, OUTPUT, Output, Pages, Root, RootOf, Shape, TreeOf};
use crate::state_unit::{LIST, Tree};

/// How far apart sync points are, in blocks: a day. Part of the protocol, so
/// that every node serves the same ones.
pub const SYNC_EVERY: u64 = 144;

/// The heights of the parts of the tree that are sent (see `state_unit`),
/// below the whole tree, six apart: a part of any of them, or the whole
/// tree, is a piece of the state if it has few enough outputs, and if not, a
/// list of the hashes of its parts of the next height down. So these are the
/// hashes a past keeps.
pub const LEVELS: [u32; 5] = [11, 17, 23, 29, 35];

/// The heights of the names' parts sent, below their whole tree, six apart
/// (see `state_unit`): the hashes a past keeps of the names.
pub const NAME_LEVELS: [u32; 20] = {
	let mut levels = [0; 20];
	let mut at = 0;
	while at < levels.len() {
		levels[at] = 7 + 6 * at as u32;
		at += 1;
	}
	levels
};
const _: () = assert!(NAME_LEVELS[19] + 6 == name::HEIGHT);

/// How many pasts are kept: the one served and the next.
pub const PASTS: usize = 2;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Past {
	pub height: u64,
	pub tip: Hash,
	pub next: u64,
	pub spent: Root,
	pub hashes: Root,
	/// What it has of the names and the slots: not in the root record.
	pub named: Named,
}

impl Past {
	pub const SIZE: usize = 8 + 32 + 8 + 2 * Root::SIZE;

	/// A past at a point the state is at: nothing's changed since.
	pub fn at(height: u64, tip: Hash, next: u64) -> Self {
		assert!(height > 0);
		Self {
			height,
			tip,
			next,
			spent: Root::default(),
			hashes: Root::default(),
			named: Named::default(),
		}
	}

	/// What the root record has of it: all but `named`.
	pub fn to_bytes(past: Option<&Self>) -> [u8; Self::SIZE] {
		let mut bytes = [0; Self::SIZE];
		if let Some(past) = past {
			bytes[..8].copy_from_slice(&past.height.to_le_bytes());
			bytes[8..40].copy_from_slice(&past.tip);
			bytes[40..48].copy_from_slice(&past.next.to_le_bytes());
			bytes[48..97].copy_from_slice(&past.spent.to_bytes());
			bytes[97..].copy_from_slice(&past.hashes.to_bytes());
		}
		bytes
	}

	pub fn from_bytes(bytes: &[u8; Self::SIZE]) -> Option<Self> {
		let height = u64::from_le_bytes(bytes[..8].try_into().unwrap());
		(height > 0).then(|| Self {
			height,
			tip: bytes[8..40].try_into().unwrap(),
			next: u64::from_le_bytes(bytes[40..48].try_into().unwrap()),
			spent: Root::from_bytes(bytes[48..97].try_into().unwrap()),
			hashes: Root::from_bytes(bytes[97..].try_into().unwrap()),
			named: Named::default(),
		})
	}
}

/// The shape of a past's tree of name hashes: a part's hash at each place.
/// It's never hashed itself (it's kept unhashed), but a shape has a way to
/// be.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NameHashes;

impl Shape for NameHashes {
	type Key = u128;
	type Value = Hash;
	const HEIGHT: u32 = name::HEIGHT;
	const ZERO: Hash = [0; 32];

	fn leaf(value: &Hash) -> Hash {
		*value
	}

	fn node(left: &Hash, right: &Hash) -> Hash {
		domain::hash(Domain::NamesNode, &[left, right])
	}

	// Only a bug could take out what isn't there, or add what is.
	fn missing(_: u128) -> Error {
		Error::new(Code::NameNotRegistered)
	}

	fn exists(_: u128) -> Error {
		Error::new(Code::NameTaken)
	}
}

/// What works with trees of name hashes, and their roots.
pub type NameHashesTree = TreeOf<NameHashes>;
pub type NameHashesRoot = RootOf<NameHashes>;

/// What a past keeps of the names and the slots (see the module's doc).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Named {
	/// The names' root at the point, and the slots'.
	pub names_at: Hash,
	pub slots_at: Hash,
	pub names: NamesRoot,
	pub hashes: NameHashesRoot,
	/// The slots' whole tree at the point; and the pieces of its parts that
	/// have changed since, if they have.
	pub slots: KeptUnit,
	pub slot_pieces: [KeptUnit; LIST],
}

/// How many pages a unit of the slots is kept in: one. (The unit tests'
/// pages are small, so a few there.)
const KEPT_PAGES: usize = Tree::Slots.piece_most().div_ceil(MAX_PAGE);

/// A unit of the slots, as it's sent, kept in the state's file; or none.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct KeptUnit([Option<PageRef>; KEPT_PAGES]);

impl KeptUnit {
	const SIZE: usize = KEPT_PAGES * PageRef::SIZE;

	/// Writes `unit`, a unit's bytes.
	pub fn write<D: Disk>(txn: &mut Transaction<'_, D>, unit: &[u8]) -> Result<Self, Error> {
		let mut kept = Self::default();
		for (page, bytes) in kept.0.iter_mut().zip(unit.chunks(MAX_PAGE)) {
			*page = Some(txn.write(bytes)?);
		}
		Ok(kept)
	}

	/// Whether there's one.
	pub fn is_some(&self) -> bool {
		self.0[0].is_some()
	}

	/// Its bytes into `out`: which allocates nothing if it has room for the
	/// most a unit has.
	pub(crate) fn read(&self, pages: &impl Pages, out: &mut Vec<u8>) -> Result<(), Error> {
		out.clear();
		for page in self.pages() {
			let from = out.len();
			if from + page.len() > Tree::Slots.piece_most() {
				return Err(pages.bad_page(page));
			}
			out.resize(from + page.len(), 0);
			pages.read(page, &mut out[from..])?;
		}
		Ok(())
	}

	/// The pages it's in.
	pub fn pages(&self) -> impl Iterator<Item = PageRef> {
		self.0.iter().flatten().copied()
	}

	fn to_bytes(self) -> [u8; Self::SIZE] {
		let mut bytes = [0; Self::SIZE];
		let (pages, _) = bytes.as_chunks_mut::<{ PageRef::SIZE }>();
		for (bytes, page) in pages.iter_mut().zip(self.pages()) {
			*bytes = page.to_bytes();
		}
		bytes
	}

	fn from_bytes(bytes: &[u8; Self::SIZE]) -> Self {
		let (pages, _) = bytes.as_chunks::<{ PageRef::SIZE }>();
		Self(std::array::from_fn(|at| {
			let page = PageRef::from_bytes(&pages[at]);
			(page.len() > 0).then_some(page)
		}))
	}
}

impl Default for Named {
	fn default() -> Self {
		Self {
			names_at: [0; 32],
			slots_at: [0; 32],
			names: NamesRoot::default(),
			hashes: NameHashesRoot::default(),
			slots: KeptUnit::default(),
			slot_pieces: [KeptUnit::default(); LIST],
		}
	}
}

impl Named {
	/// Before the pages of the slots.
	const ROOTS: usize = 2 * 32 + 2 * NamesRoot::SIZE;
	pub const SIZE: usize = Self::ROOTS + (1 + LIST) * KeptUnit::SIZE;

	/// The pages of the slots.
	pub fn slot_pages(&self) -> impl Iterator<Item = PageRef> {
		let units = std::iter::once(&self.slots).chain(&self.slot_pieces);
		units.flat_map(KeptUnit::pages)
	}

	pub fn to_bytes(&self) -> [u8; Self::SIZE] {
		let mut bytes = [0; Self::SIZE];
		let r = NamesRoot::SIZE;
		bytes[..32].copy_from_slice(&self.names_at);
		bytes[32..64].copy_from_slice(&self.slots_at);
		bytes[64..64 + r].copy_from_slice(&self.names.to_bytes());
		bytes[64 + r..Self::ROOTS].copy_from_slice(&self.hashes.to_bytes());
		let (units, _) = bytes[Self::ROOTS..].as_chunks_mut::<{ KeptUnit::SIZE }>();
		let all = std::iter::once(&self.slots).chain(&self.slot_pieces);
		for (bytes, unit) in units.iter_mut().zip(all) {
			*bytes = unit.to_bytes();
		}
		bytes
	}

	pub fn from_bytes(bytes: &[u8; Self::SIZE]) -> Self {
		let r = NamesRoot::SIZE;
		let (units, _) = bytes[Self::ROOTS..].as_chunks::<{ KeptUnit::SIZE }>();
		Self {
			names_at: bytes[..32].try_into().unwrap(),
			slots_at: bytes[32..64].try_into().unwrap(),
			names: NamesRoot::from_bytes(bytes[64..64 + r].try_into().unwrap()),
			hashes: NameHashesRoot::from_bytes(bytes[64 + r..Self::ROOTS].try_into().unwrap()),
			slots: KeptUnit::from_bytes(&units[0]),
			slot_pieces: std::array::from_fn(|at| KeptUnit::from_bytes(&units[1 + at])),
		}
	}
}

/// What a past keeps of a name revealed since its point: zeros, which no
/// record is (its first byte is a name's).
pub const NO_RECORD: Held = [0; RECORD];

/// Where the hash of the `index`th part of the names' level `level` (of
/// `NAME_LEVELS`) is in a past's tree of name hashes.
pub fn name_key(level: usize, index: u128) -> u128 {
	assert!(index < 1 << (name::HEIGHT - NAME_LEVELS[level]));
	((level as u128) << (name::HEIGHT - NAME_LEVELS[0])) | index
}

/// Where the hash of the `index`th part of `level` (one of `LEVELS`) is in a
/// past's tree of hashes: those of each level after those of the one below.
pub fn key(level: usize, index: u64) -> u64 {
	let below: u64 = LEVELS[..level]
		.iter()
		.map(|height| 1 << (HEIGHT - height))
		.sum();
	assert!(index < 1 << (HEIGHT - LEVELS[level]));
	below + index
}

/// A hash, kept as if it were an output.
pub fn hash_output(hash: &Hash) -> Output {
	let mut output = [0; OUTPUT];
	output[..32].copy_from_slice(hash);
	output
}

/// The hash kept as `output` (by `hash_output`).
pub fn kept_hash(output: &Output) -> Hash {
	output[..32].try_into().unwrap()
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn a_past_is_kept_as_it_is() {
		assert_eq!(Past::from_bytes(&Past::to_bytes(None)), None);
		let first = Past::at(1, [1; 32], 0);
		assert_eq!(Past::from_bytes(&Past::to_bytes(Some(&first))), Some(first));
		let mut past = Past::at(288, [7; 32], 1 << 40);
		assert_eq!(Past::from_bytes(&Past::to_bytes(Some(&past))), Some(past));
		past.spent = Root::from_bytes(&[3; Root::SIZE]);
		past.hashes = Root::from_bytes(&[4; Root::SIZE]);
		assert_eq!(Past::from_bytes(&Past::to_bytes(Some(&past))), Some(past));
		// What it has of the names isn't in the root record.
		let mut named = past;
		named.named.names_at = [5; 32];
		assert_eq!(Past::to_bytes(Some(&named)), Past::to_bytes(Some(&past)));
	}

	#[test]
	fn what_a_past_has_of_the_names_is_kept_as_it_is() {
		let none = Named::default();
		assert_eq!(Named::from_bytes(&none.to_bytes()), none);
		assert_eq!(none.to_bytes(), [0; Named::SIZE]);
		let named = Named {
			names_at: [1; 32],
			slots_at: [2; 32],
			names: NamesRoot::from_bytes(&[3; NamesRoot::SIZE]),
			hashes: NameHashesRoot::from_bytes(&[4; NamesRoot::SIZE]),
			slots: KeptUnit::from_bytes(&[5; KeptUnit::SIZE]),
			..none
		};
		assert_eq!(Named::from_bytes(&named.to_bytes()), named);
		// The pieces of the slots, each its own: and their pages, all of them.
		let mut pieces = named;
		for (at, piece) in [(0, 6), (7, 7), (LIST - 1, 8)] {
			pieces.slot_pieces[at] = KeptUnit::from_bytes(&[piece; KeptUnit::SIZE]);
			assert_eq!(Named::from_bytes(&pieces.to_bytes()), pieces);
		}
		let pages: Vec<PageRef> = pieces.slot_pages().collect();
		let of = |byte: u8| PageRef::from_bytes(&[byte; PageRef::SIZE]);
		assert_eq!(pages, [5, 6, 7, 8].map(|at| [of(at); KEPT_PAGES]).concat());
		assert!(pieces.slot_pieces[7].is_some() && !pieces.slot_pieces[8].is_some());
		assert_eq!(none.slot_pages().count(), 0);
	}

	/// Each level's name hashes have places of their own, all in the tree.
	#[test]
	fn name_hashes_have_places_of_their_own() {
		assert_eq!(NAME_LEVELS[0], 7);
		assert_eq!(NAME_LEVELS[19], 121);
		let mut seen = Vec::new();
		for (level, height) in NAME_LEVELS.into_iter().enumerate() {
			let last = (1u128 << (name::HEIGHT - height)) - 1;
			for index in [0, 1, last] {
				let key = name_key(level, index);
				assert!(key < 1 << name::HEIGHT);
				seen.push(key);
			}
		}
		let count = seen.len();
		seen.sort_unstable();
		seen.dedup();
		assert_eq!(seen.len(), count);
		assert!(name::Record::from_bytes(&NO_RECORD).is_none());
	}

	#[test]
	#[should_panic]
	fn a_name_hash_is_of_a_part_there_is() {
		name_key(19, 64);
	}

	#[test]
	fn a_hash_is_kept_as_an_output() {
		let hash = core::array::from_fn(|i| i as u8 + 1);
		let output = hash_output(&hash);
		assert_eq!(kept_hash(&output), hash);
		assert_eq!(output[32..], [0; OUTPUT - 32]);
	}

	#[test]
	#[should_panic]
	fn there_is_no_past_at_the_start() {
		Past::at(0, [0; 32], 0);
	}

	#[test]
	fn each_hash_has_a_place_of_its_own() {
		let lowest = 1 << 30;
		assert_eq!(key(0, 0), 0);
		assert_eq!(key(0, lowest - 1), lowest - 1);
		assert_eq!(key(1, 0), lowest);
		assert_eq!(key(1, (1 << 24) - 1), lowest + (1 << 24) - 1);
		assert_eq!(key(2, 0), lowest + (1 << 24));
		let below_top = lowest + (1 << 24) + (1 << 18) + (1 << 12);
		assert_eq!(key(4, 0), below_top);
		assert_eq!(key(4, 63), below_top + 63);
		assert!(key(4, 63) < 1 << HEIGHT);
	}

	#[test]
	#[should_panic]
	fn a_part_past_the_tree_has_no_place() {
		key(0, 1 << 30);
	}

	#[test]
	fn sync_points_are_a_day_apart() {
		let spacing = crate::genesis::genesis().schedule.spacing;
		assert_eq!(SYNC_EVERY * spacing, 24 * 3600);
	}
}
