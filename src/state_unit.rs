//! The units the state is sent in, at a sync point (see "State download" in
//! `docs/protocol.md`): parts of the tree at fixed heights, each checked on
//! its own against the hash its parent unit gave it, the top against the
//! header's state.
//!
//! A unit is the part of the tree of one of `HEIGHTS` at an index:
//!
//! - **A list** (heights 41, 34 and 22): the hashes of its parts of the next
//!   height down, from its first, of those that begin below the next position
//!   at the point. The rest are empty, so their hashes are known.
//! - **The top** (height 41) is a list, after the next position at the point:
//!   the receiver learns it from the top, and holds it to the point's
//!   header, whose `statement` is the hash of it with the header's height,
//!   state and header before (`Reach`). As the reference's roots are.
//! - **A piece** (height 10, `PIECE`): its outputs.
//!
//! ```text
//! top:   the next position (8), then the list
//! list:  each part's hash (32), in order
//! piece: how many outputs (2), then for each, by position:
//!          its position less the piece's first (2) | the output (56)
//! ```
//!
//! Numbers are little-endian. A unit is checked whole: only the one that's
//! right comes to the hash.
//!
//! The server reads a unit at a point with `State::unit`; the receiver checks
//! it with `take_top`, `take_list` or `take_piece`.

use crate::domain::Hash;
use crate::header::Header;
use crate::past::LEVELS;
use crate::reach::Reach;
use crate::state_tree::{HEIGHT, OUTPUT, Record, StateTree};
use crate::touch;
use std::ops::Range;

/// The heights of units, from the top down: the whole tree, then `LEVELS`.
pub const HEIGHTS: [u32; 4] = [HEIGHT, LEVELS[2], LEVELS[1], LEVELS[0]];
/// The height of a piece.
pub const PIECE: u32 = LEVELS[0];
/// The most outputs in a piece.
pub const PIECE_OUTPUTS: usize = 1 << PIECE;
/// The most parts in a list.
pub const LIST: usize = 1 << 12;
/// The longest a unit is: a whole list.
pub const MOST: usize = LIST * HASH;

const HASH: usize = 32;
/// The next position, before the top's list.
const NEXT: usize = 8;
/// The longest top.
const TOP_MOST: usize = NEXT + (1 << (HEIGHTS[0] - HEIGHTS[1])) * HASH;
const _: () = assert!(TOP_MOST == 4_104 && TOP_MOST <= MOST);
/// Where an output is in its piece.
const PLACE: usize = 2;
const COUNT: usize = 2;
/// The longest piece.
const PIECE_MOST: usize = COUNT + PIECE_OUTPUTS * (PLACE + OUTPUT);

const _: () = assert!(PIECE_MOST == 59_394 && PIECE_MOST <= MOST);
const _: () = assert!(PIECE_OUTPUTS <= 1 << (8 * PLACE) && PIECE_OUTPUTS < 1 << (8 * COUNT));
const _: () = assert!(
	1 << (HEIGHTS[0] - HEIGHTS[1]) <= LIST
		&& 1 << (HEIGHTS[1] - HEIGHTS[2]) == LIST
		&& 1 << (HEIGHTS[2] - HEIGHTS[3]) == LIST
);

/// A unit: the part of the tree of `height` at `index`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unit {
	height: u32,
	index: u64,
}

impl Unit {
	/// The whole tree.
	pub const TOP: Self = Self {
		height: HEIGHT,
		index: 0,
	};

	/// `None` if there's no such unit.
	pub fn new(height: u32, index: u64) -> Option<Self> {
		let is_one = HEIGHTS.contains(&height) && index < 1 << (HEIGHT - height);
		is_one.then_some(Self { height, index })
	}

	pub fn height(&self) -> u32 {
		self.height
	}

	pub fn index(&self) -> u64 {
		self.index
	}

	/// Its first position.
	pub fn base(&self) -> u64 {
		self.index << self.height
	}

	/// For a list, the height of the parts it has the hashes of; `None` for a
	/// piece.
	pub fn below(&self) -> Option<u32> {
		let at = HEIGHTS.iter().position(|height| *height == self.height);
		HEIGHTS.get(at.unwrap() + 1).copied()
	}

	/// The indexes of the parts a list has at a point with `next` as the
	/// next position: those that begin below it. None for a piece.
	pub fn parts(&self, next: u64) -> Range<u64> {
		let Some(below) = self.below() else {
			return 0..0;
		};
		let first = self.index << (self.height - below);
		let all = first + (1 << (self.height - below));
		first..all.min(next.div_ceil(1 << below)).max(first)
	}

	/// A list's part of this index, as a unit.
	pub fn part(&self, index: u64) -> Self {
		let below = self.below().expect("a list");
		assert_eq!(index >> (self.height - below), self.index);
		Self {
			height: below,
			index,
		}
	}
}

/// Room for reading units, made once.
pub struct UnitRoom {
	pub(crate) bases: Vec<u64>,
	pub(crate) hashes: Vec<Hash>,
	pub(crate) records: Vec<Record>,
}

impl Default for UnitRoom {
	fn default() -> Self {
		Self::new()
	}
}

impl UnitRoom {
	pub fn new() -> Self {
		let mut room = Self {
			bases: Vec::with_capacity(LIST),
			hashes: Vec::with_capacity(LIST),
			records: Vec::with_capacity(LIST),
		};
		touch::vec(&mut room.bases, 1);
		touch::vec(&mut room.hashes, [1; HASH]);
		touch::vec(&mut room.records, (1, [1; OUTPUT]));
		room
	}
}

/// Room for a unit's bytes, made once.
pub fn unit_room() -> Vec<u8> {
	let mut bytes = Vec::with_capacity(MOST);
	touch::vec(&mut bytes, 1);
	bytes
}

/// A list of `hashes`, to `out`.
pub fn put_list(hashes: &[Hash], out: &mut Vec<u8>) {
	assert!(hashes.len() <= LIST);
	out.clear();
	for hash in hashes {
		out.extend_from_slice(hash);
	}
}

/// The top, at a point with `next` as the next position, with `hashes` its
/// list, to `out`.
pub fn put_top(next: u64, hashes: &[Hash], out: &mut Vec<u8>) {
	assert!(hashes.len() as u64 == Unit::TOP.parts(next).end);
	out.clear();
	out.extend_from_slice(&next.to_le_bytes());
	for hash in hashes {
		out.extend_from_slice(hash);
	}
}

/// Of the top at the point whose header is `header`: the next position
/// there, and the top's parts' hashes, to `hashes`, if `bytes` are it: the
/// next position is the one the header states, and the list hashes to its
/// state. (If they aren't, what's in `hashes` is no use.) Allocates nothing
/// if `hashes` has room for `LIST`.
pub fn take_top(
	tree: &StateTree,
	header: &Header,
	bytes: &[u8],
	hashes: &mut Vec<Hash>,
) -> Option<u64> {
	hashes.clear();
	let (next, list) = bytes.split_first_chunk::<NEXT>()?;
	let next = u64::from_le_bytes(*next);
	let reach = Reach {
		height: header.height,
		next,
		state: header.state,
		tip: header.before,
	};
	if next > 1 << HEIGHT || reach.hash() != header.statement {
		return None;
	}
	take_list(tree, Unit::TOP, next, &header.state, list, hashes).then_some(next)
}

/// The piece `unit` with `records`, which are in it, by position, to `out`.
pub fn put_piece(unit: Unit, records: &[Record], out: &mut Vec<u8>) {
	assert!(unit.below().is_none() && records.len() <= PIECE_OUTPUTS);
	let base = unit.base();
	out.clear();
	out.extend_from_slice(&(records.len() as u16).to_le_bytes());
	let mut at = base;
	for (position, output) in records {
		assert!(*position >= at && *position - base < PIECE_OUTPUTS as u64);
		at = position + 1;
		out.extend_from_slice(&((position - base) as u16).to_le_bytes());
		out.extend_from_slice(output);
	}
}

/// Of the list `unit` at a point with `next` as the next position, and
/// `hash` as its hash: its parts' hashes, to `hashes`, if `bytes` are it.
/// (If they aren't, what's in `hashes` is no use.) Allocates nothing if
/// `hashes` has room for `LIST`.
pub fn take_list(
	tree: &StateTree,
	unit: Unit,
	next: u64,
	hash: &Hash,
	bytes: &[u8],
	hashes: &mut Vec<Hash>,
) -> bool {
	let below = unit.below().expect("a list");
	hashes.clear();
	let parts = unit.parts(next);
	let (each, rest) = bytes.as_chunks::<HASH>();
	if !rest.is_empty() || each.len() as u64 != parts.end - parts.start {
		return false;
	}
	hashes.extend_from_slice(each);
	tree.list_hash(below, unit.height, hashes) == *hash
}

/// Of the piece `unit` at a point with `next` as the next position, and
/// `hash` as its hash: its outputs, by position, to `records`, if `bytes`
/// are it. (If they aren't, what's in `records` is no use.) Allocates
/// nothing if `records` has room for `PIECE_OUTPUTS`.
pub fn take_piece(
	tree: &StateTree,
	unit: Unit,
	next: u64,
	hash: &Hash,
	bytes: &[u8],
	records: &mut Vec<Record>,
) -> bool {
	read_piece(unit, next, bytes, records) && piece_holds(tree, unit, hash, records)
}

/// The first half of `take_piece`: the outputs `bytes` say the piece `unit`
/// has, by position, to `records`, if they're laid out as a piece's are
/// (in order, below `next`). Whether they're its is `piece_holds`. Cheap:
/// the hashing is all in the second half.
pub fn read_piece(unit: Unit, next: u64, bytes: &[u8], records: &mut Vec<Record>) -> bool {
	assert!(unit.below().is_none(), "a piece");
	records.clear();
	let Some((count, rest)) = bytes.split_first_chunk::<COUNT>() else {
		return false;
	};
	let (each, rest) = rest.as_chunks::<{ PLACE + OUTPUT }>();
	if !rest.is_empty() || each.len() != usize::from(u16::from_le_bytes(*count)) {
		return false;
	}
	let base = unit.base();
	let end = next.min(base + PIECE_OUTPUTS as u64);
	for record in each {
		let (place, output) = record.split_first_chunk::<PLACE>().unwrap();
		let position = base + u64::from(u16::from_le_bytes(*place));
		// In order, and in the piece below `next`: so there are never more
		// than it has room for.
		if records.last().is_some_and(|r| r.0 >= position) || position >= end {
			return false;
		}
		records.push((position, output.try_into().unwrap()));
	}
	true
}

/// The second half of `take_piece`: whether `records`, as `read_piece`
/// read them, are the piece `unit` of hash `hash`.
pub fn piece_holds(tree: &StateTree, unit: Unit, hash: &Hash, records: &[Record]) -> bool {
	tree.records_hash(unit.base(), PIECE, records) == *hash
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::state_tree::tests::{Model, empty_hashes, output, simple_hash};
	use crate::test_support::{FuzzRng, allocations_during};

	#[test]
	fn units_are_parts_at_their_heights() {
		assert_eq!(Unit::new(HEIGHT, 0), Some(Unit::TOP));
		assert_eq!(Unit::new(HEIGHT, 1), None);
		for (height, count) in [(34, 1 << 7), (22, 1 << 19), (10, 1 << 31)] {
			let last = Unit::new(height, count - 1).unwrap();
			assert_eq!((last.height(), last.index()), (height, count - 1));
			assert_eq!(last.base(), (count - 1) << height);
			assert_eq!(Unit::new(height, count), None);
		}
		for height in [0, 9, 11, 21, 23, 33, 35, 40, 42] {
			assert_eq!(Unit::new(height, 0), None);
		}
		let mut unit = Unit::TOP;
		let mut belows = Vec::new();
		while let Some(below) = unit.below() {
			belows.push(below);
			unit = unit.part(unit.parts(1 << HEIGHT).end - 1);
		}
		assert_eq!(belows, [34, 22, 10]);
		assert_eq!(unit, Unit::new(10, (1 << 31) - 1).unwrap());
		assert_eq!(unit.parts(1 << HEIGHT), 0..0);
	}

	#[test]
	fn a_list_has_the_parts_that_begin_below_the_next_position() {
		assert_eq!(Unit::TOP.parts(0), 0..0);
		assert_eq!(Unit::TOP.parts(1), 0..1);
		assert_eq!(Unit::TOP.parts(1 << 34), 0..1);
		assert_eq!(Unit::TOP.parts((1 << 34) + 1), 0..2);
		assert_eq!(Unit::TOP.parts(1 << HEIGHT), 0..128);
		assert_eq!(Unit::TOP.parts(u64::MAX), 0..128);
		let list = Unit::new(22, 3).unwrap();
		let first = 3 << 12;
		assert_eq!(list.parts(list.base()), first..first);
		assert_eq!(list.parts(0), first..first);
		assert_eq!(list.parts(list.base() + 1), first..first + 1);
		assert_eq!(list.parts(list.base() + 1025), first..first + 2);
		assert_eq!(list.parts(list.base() + (1 << 22)), first..first + 4096);
		assert_eq!(list.parts(1 << 40), first..first + 4096);
		assert_eq!(
			list.part(first + 4095),
			Unit::new(10, first + 4095).unwrap()
		);
	}

	#[test]
	#[should_panic]
	fn a_part_is_in_its_list() {
		Unit::new(22, 3).unwrap().part(4 << 12);
	}

	/// A list of hashes of parts of `below` at `unit` (of which the first
	/// `parts`): its bytes, and its hash.
	fn list(unit: Unit, parts: u64, rng: &mut FuzzRng) -> (Vec<u8>, Hash) {
		let below = unit.below().unwrap();
		let mut model = Model::new();
		let first = unit.index << (unit.height - below);
		for i in first..first + parts {
			// Some parts empty, the last never.
			if i == first + parts - 1 || rng.one_in(2) {
				let position = (i << below) + rng.next() % (1 << below);
				model.insert(position, output(rng.next()));
			}
		}
		let empty = empty_hashes();
		let hashes: Vec<Hash> = (first..first + parts)
			.map(|i| simple_hash(i << below, below, &model, &empty))
			.collect();
		let mut bytes = unit_room();
		put_list(&hashes, &mut bytes);
		(bytes, simple_hash(unit.base(), unit.height, &model, &empty))
	}

	#[test]
	fn a_list_is_taken_only_as_it_is() {
		let tree = StateTree::new();
		let mut rng = FuzzRng::new(1);
		let mut hashes = Vec::with_capacity(LIST);
		for (unit, parts) in [
			(Unit::TOP, 1),
			(Unit::TOP, 128),
			(Unit::new(34, 5).unwrap(), 300),
			(Unit::new(22, 70).unwrap(), 4096),
			(Unit::new(22, 70).unwrap(), 2),
		] {
			let (bytes, hash) = list(unit, parts, &mut rng);
			assert_eq!(bytes.len() as u64, parts * 32);
			let below = unit.below().unwrap();
			// Any next position in its last part.
			let next =
				((unit.parts(0).start + parts - 1) << below) + 1 + rng.below(1 << below) as u64;
			let take = |bytes: &[u8], next, hash: &Hash, hashes: &mut Vec<Hash>| {
				let mut taken = false;
				let allocated = allocations_during(|| {
					taken = take_list(&tree, unit, next, hash, bytes, hashes);
				});
				assert_eq!(allocated, 0);
				taken
			};
			assert!(take(&bytes, next, &hash, &mut hashes));
			assert_eq!(hashes.len() as u64, parts);
			assert_eq!(hashes.as_flattened(), bytes);
			// Anything else isn't.
			assert!(!take(&bytes, next, &[7; 32], &mut hashes));
			let full = parts == unit.parts(u64::MAX).count() as u64;
			assert_eq!(take(&bytes, next + (1 << below), &hash, &mut hashes), full);
			assert!(!take(
				&bytes,
				next - 1 - (next - 1) % (1 << below),
				&hash,
				&mut hashes
			));
			assert!(!take(&bytes[..bytes.len() - 1], next, &hash, &mut hashes));
			assert!(!take(&bytes[..bytes.len() - 32], next, &hash, &mut hashes));
			let mut longer = bytes.clone();
			longer.push(0);
			assert!(!take(&longer, next, &hash, &mut hashes));
			for _ in 0..20 {
				let mut changed = bytes.clone();
				changed[rng.below(bytes.len())] ^= 1 << rng.below(8);
				assert!(!take(&changed, next, &hash, &mut hashes));
			}
		}
		// With nothing below the next position, it has nothing.
		let empty = tree.empty(34);
		let unit = Unit::new(34, 1).unwrap();
		assert!(take_list(&tree, unit, 7, &empty, &[], &mut hashes));
		assert!(!take_list(&tree, unit, 7, &empty, &[0; 32], &mut hashes));
	}

	/// The header of a point at `height` with `next` as its next position
	/// and `state` its state.
	pub(crate) fn point_header(height: u32, next: u64, state: Hash) -> Header {
		let before = [3; 32];
		let reach = Reach {
			height,
			next,
			state,
			tip: before,
		};
		Header {
			height,
			before,
			state,
			statement: reach.hash(),
			..Header::default()
		}
	}

	/// The top is its next position and its list, held to the point's
	/// header: only the next position it states, and only a list that comes
	/// to its state.
	#[test]
	fn a_top_is_taken_only_as_it_is() {
		let tree = StateTree::new();
		let mut rng = FuzzRng::new(4);
		let mut hashes = Vec::with_capacity(LIST);
		for parts in [1, 2, 128] {
			let (list, state) = list(Unit::TOP, parts, &mut rng);
			let next = ((parts - 1) << 34) + 1 + rng.below(1 << 34) as u64;
			let header = point_header(288, next, state);
			let each: Vec<Hash> = list.as_chunks::<HASH>().0.to_vec();
			let mut bytes = unit_room();
			put_top(next, &each, &mut bytes);
			assert_eq!(bytes.len() as u64, 8 + parts * 32);
			assert_eq!(bytes[..8], next.to_le_bytes());
			let mut taken = None;
			let allocated = allocations_during(|| {
				taken = take_top(&tree, &header, &bytes, &mut hashes);
			});
			assert_eq!((taken, allocated), (Some(next), 0));
			assert_eq!(hashes, each);
			// Another next position, though in the same last part, isn't the
			// one the header states.
			let mut other = bytes.clone();
			other[..8].copy_from_slice(&(next - 1).max(1).to_le_bytes());
			if next > 1 {
				assert_eq!(take_top(&tree, &header, &other, &mut hashes), None);
			}
			// Nor another header's, nor a list that isn't the state's.
			let wrong = [
				Header {
					height: 289,
					..header
				},
				Header {
					before: [4; 32],
					..header
				},
				point_header(288, next, [5; 32]),
			];
			for header in wrong {
				assert_eq!(take_top(&tree, &header, &bytes, &mut hashes), None);
			}
			assert_eq!(take_top(&tree, &header, &bytes[..7], &mut hashes), None);
			let short = &bytes[..bytes.len() - 32];
			assert_eq!(take_top(&tree, &header, short, &mut hashes), None);
		}
		// A next position past the tree's places isn't one, whatever its
		// header says: though its list is the state's.
		let past = (1 << HEIGHT) + 1;
		let header = point_header(5, past, tree.empty(HEIGHT));
		let mut bytes = past.to_le_bytes().to_vec();
		for _ in 0..128 {
			bytes.extend(tree.empty(34));
		}
		assert_eq!(take_top(&tree, &header, &bytes[..8], &mut hashes), None);
		assert_eq!(take_top(&tree, &header, &bytes, &mut hashes), None);
		// A state with no outputs: its next position alone.
		let header = point_header(5, 0, tree.empty(HEIGHT));
		let mut bytes = unit_room();
		put_top(0, &[], &mut bytes);
		assert_eq!(take_top(&tree, &header, &bytes, &mut hashes), Some(0));
	}

	/// The piece `unit` with outputs at `places` in it.
	fn piece(unit: Unit, places: &[u64]) -> (Vec<Record>, Hash) {
		let model: Model = places
			.iter()
			.map(|place| (unit.base() + place, output(*place)))
			.collect();
		let records = model.iter().map(|(p, o)| (*p, *o)).collect();
		let hash = simple_hash(unit.base(), PIECE, &model, &empty_hashes());
		(records, hash)
	}

	#[test]
	fn a_piece_is_taken_only_as_it_is() {
		let tree = StateTree::new();
		let mut rng = FuzzRng::new(2);
		let all: Vec<u64> = (0..1024).collect();
		let unit = Unit::new(10, 1 << 20).unwrap();
		let next = unit.base() + 1024;
		let mut records = Vec::with_capacity(PIECE_OUTPUTS);
		let mut bytes = unit_room();
		let take = |bytes: &[u8], next, hash: &Hash, records: &mut Vec<Record>| {
			let mut taken = false;
			let allocated = allocations_during(|| {
				taken = take_piece(&tree, unit, next, hash, bytes, records);
			});
			assert_eq!(allocated, 0);
			taken
		};
		for places in [&[][..], &[0], &[1023], &[5, 6, 900], &all] {
			let (expected, hash) = piece(unit, places);
			put_piece(unit, &expected, &mut bytes);
			assert_eq!(bytes.len(), 2 + 58 * places.len());
			assert!(take(&bytes, next, &hash, &mut records));
			assert!(records == expected);
			let last = places.last().map_or(0, |place| unit.base() + place + 1);
			assert!(take(&bytes, last.max(unit.base() + 1), &hash, &mut records));
			assert!(take(&bytes, u64::MAX, &hash, &mut records));
			// Anything else isn't.
			if let Some(place) = places.last() {
				assert!(!take(&bytes, unit.base() + place, &hash, &mut records));
			}
			assert!(!take(&bytes, next, &[7; 32], &mut records));
			assert!(!take(&bytes[..bytes.len() - 1], next, &hash, &mut records));
			let mut longer = bytes.clone();
			longer.push(0);
			assert!(!take(&longer, next, &hash, &mut records));
			for _ in 0..20 {
				let mut changed = bytes.clone();
				changed[rng.below(bytes.len())] ^= 1 << rng.below(8);
				assert!(!take(&changed, next, &hash, &mut records));
			}
		}
		assert_eq!(bytes.len(), 59_394);
		// Out of order, twice, or past the piece: never, and no panic.
		let (_, hash) = piece(unit, &[5, 6]);
		let put = |places: &[u16]| {
			let mut bytes = (places.len() as u16).to_le_bytes().to_vec();
			for place in places {
				bytes.extend_from_slice(&place.to_le_bytes());
				bytes.extend_from_slice(&output(u64::from(*place)));
			}
			bytes
		};
		assert!(take(&put(&[5, 6]), next, &hash, &mut records));
		for places in [
			&[6, 5][..],
			&[5, 5, 6],
			&[5, 6, 6],
			&[5, 6, 1024],
			&[5, 6, 65535],
		] {
			assert!(!take(&put(places), u64::MAX, &hash, &mut records));
		}
		assert!(!take(&[0], next, &hash, &mut records));
		assert!(!take(&[], next, &hash, &mut records));
	}

	#[test]
	#[should_panic]
	fn a_piece_is_put_in_order() {
		let unit = Unit::new(10, 3).unwrap();
		let (mut records, _) = piece(unit, &[1, 2]);
		records.reverse();
		put_piece(unit, &records, &mut Vec::new());
	}

	#[test]
	#[should_panic]
	fn a_piece_is_put_with_its_own() {
		let unit = Unit::new(10, 3).unwrap();
		let (records, _) = piece(Unit::new(10, 4).unwrap(), &[1]);
		put_piece(unit, &records, &mut Vec::new());
	}
}
