//! The units the state is sent in, at a sync point (see "State download" in
//! `docs/protocol.md`): parts of the tree at fixed heights, each checked on
//! its own against the hash its parent unit gave it, the top against the
//! header's state.
//!
//! A unit is the part of the tree of one of `HEIGHTS` at an index, six
//! levels apart, and is one of two things, by how many outputs the part has
//! at the point:
//!
//! - **A piece,** if it has at most `PIECE_OUTPUTS`: its outputs. A part of
//!   the lowest height has no more places than that, so it's always a piece.
//! - **A list,** if it has more: the hashes of its 64 parts of the next
//!   height down, from its first, of those that begin below the next
//!   position at the point. The rest are empty, so their hashes are known.
//!
//! So a unit has as many outputs as a piece can, however far apart they
//! are: what's sent goes by how many outputs there are, not by how many
//! positions the chain has used. Which it is follows from the state at the
//! point, so every node sends the same bytes for it.
//!
//! - **The top** (the whole tree) is the next position at the point, then
//!   its list or piece: the receiver learns the next position from the top,
//!   and holds it to the point's header, whose `statement` is the hash of it
//!   with the header's height, state and header before (`Reach`). As the
//!   reference's roots are.
//!
//! ```text
//! top:   the next position (8), then a list or a piece
//! list:  1, then each part's hash (32), in order
//! piece: 0, then how many outputs (2), then for each, by position:
//!          its position less the part's first (as many bytes as its
//!          height takes, `place_bytes`) | the output (44)
//! ```
//!
//! Numbers are little-endian. A unit is checked whole: only the one that's
//! right comes to the hash.
//!
//! The server reads a unit at a point with `State::unit`; the receiver
//! checks it with `take_top`, `take_list` or `take_piece`, or reads which it
//! is with `read_unit`.

use crate::domain::Hash;
use crate::header::Header;
use crate::past::LEVELS;
use crate::reach::Reach;
use crate::state_tree::{HEIGHT, OUTPUT, Record, StateTree};
use crate::touch;
use std::ops::Range;

/// The heights of units, from the top down: the whole tree, then `LEVELS`.
pub const HEIGHTS: [u32; 6] = [
	HEIGHT, LEVELS[4], LEVELS[3], LEVELS[2], LEVELS[1], LEVELS[0],
];
/// How many levels a list's parts are below it.
const STEP: u32 = 6;
/// The lowest height, whose units are always pieces.
pub const LOWEST: u32 = LEVELS[0];
/// The most outputs in a piece: as many as the lowest part has places.
pub const PIECE_OUTPUTS: usize = 1 << LOWEST;
/// The most parts in a list.
pub const LIST: usize = 1 << STEP;

const HASH: usize = 32;
/// The next position, before the top's list or piece.
const NEXT: usize = 8;
/// What a unit is, its first byte.
const PIECE: u8 = 0;
const LISTED: u8 = 1;
const COUNT: usize = 2;
/// The longest piece: of the top's height, whose places take the most.
const PIECE_MOST: usize = 1 + COUNT + PIECE_OUTPUTS * (place_bytes(HEIGHT) + OUTPUT);
/// The longest list.
const LIST_MOST: usize = 1 + LIST * HASH;
/// The longest a unit is: the top, as a piece.
pub const MOST: usize = NEXT + PIECE_MOST;

const _: () = assert!(PIECE_MOST == 102_403 && LIST_MOST <= PIECE_MOST && MOST == 102_411);
const _: () = assert!(PIECE_OUTPUTS < 1 << (8 * COUNT));
const _: () = {
	let mut at = 0;
	while at + 1 < HEIGHTS.len() {
		assert!(HEIGHTS[at] - HEIGHTS[at + 1] == STEP);
		at += 1;
	}
	assert!(HEIGHTS[0] == HEIGHT && LEVELS[0] + STEP == LEVELS[1]);
};

/// The bytes an output's place in a part of `height` takes.
pub const fn place_bytes(height: u32) -> usize {
	height.div_ceil(8) as usize
}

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

	/// Its positions.
	pub fn span(&self) -> Range<u64> {
		self.base()..self.base() + (1 << self.height)
	}

	/// If it's a list, the height of the parts it has the hashes of; `None`
	/// for one of the lowest height, always a piece.
	pub fn below(&self) -> Option<u32> {
		(self.height > LOWEST).then(|| self.height - STEP)
	}

	/// The indexes of the parts it has as a list at a point with `next` as
	/// the next position: those that begin below it. None for one of the
	/// lowest height.
	pub fn parts(&self, next: u64) -> Range<u64> {
		let Some(below) = self.below() else {
			return 0..0;
		};
		let first = self.index << STEP;
		let all = first + LIST as u64;
		first..all.min(next.div_ceil(1 << below)).max(first)
	}

	/// Its part of this index, as a list has it, as a unit.
	pub fn part(&self, index: u64) -> Self {
		let below = self.below().expect("one that can be a list");
		assert_eq!(index >> STEP, self.index);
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
	/// One more than a piece has: so a part with more is found to be.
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
			records: Vec::with_capacity(PIECE_OUTPUTS + 1),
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

/// What a unit is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
	List,
	Piece,
}

/// The list `hashes`, added to `out`.
fn list_to(hashes: &[Hash], out: &mut Vec<u8>) {
	assert!(hashes.len() <= LIST);
	out.push(LISTED);
	for hash in hashes {
		out.extend_from_slice(hash);
	}
}

/// The piece `unit` with `records`, which are in it, by position, added to
/// `out`.
fn piece_to(unit: Unit, records: &[Record], out: &mut Vec<u8>) {
	assert!(records.len() <= PIECE_OUTPUTS);
	let (span, place) = (unit.span(), place_bytes(unit.height));
	out.push(PIECE);
	out.extend_from_slice(&(records.len() as u16).to_le_bytes());
	let mut at = span.start;
	for (position, output) in records {
		assert!(*position >= at && span.contains(position));
		at = position + 1;
		out.extend_from_slice(&(position - span.start).to_le_bytes()[..place]);
		out.extend_from_slice(output);
	}
}

/// A list of `hashes`, to `out`.
pub fn put_list(hashes: &[Hash], out: &mut Vec<u8>) {
	out.clear();
	list_to(hashes, out);
}

/// The piece `unit` with `records`, which are in it, by position, to `out`.
pub fn put_piece(unit: Unit, records: &[Record], out: &mut Vec<u8>) {
	out.clear();
	piece_to(unit, records, out);
}

/// The top, at a point with `next` as the next position, as a list of
/// `hashes`, to `out`.
pub fn put_top_list(next: u64, hashes: &[Hash], out: &mut Vec<u8>) {
	assert!(hashes.len() as u64 == Unit::TOP.parts(next).end);
	out.clear();
	out.extend_from_slice(&next.to_le_bytes());
	list_to(hashes, out);
}

/// The top, at a point with `next` as the next position, as a piece of
/// `records`, to `out`.
pub fn put_top_piece(next: u64, records: &[Record], out: &mut Vec<u8>) {
	out.clear();
	out.extend_from_slice(&next.to_le_bytes());
	piece_to(Unit::TOP, records, out);
}

/// Of the top at the point whose header is `header`: the next position
/// there, and what the rest is, if the next position is the one the header
/// states and the rest is laid out as a list or a piece: a list's hashes to
/// `hashes`, held to the header's state; a piece's outputs to `records`,
/// read but not held to it (`piece_holds` does that). (If it isn't, what's
/// in them is no use.) Allocates nothing if `hashes` has room for `LIST` and
/// `records` for `PIECE_OUTPUTS`.
pub fn take_top(
	tree: &StateTree,
	header: &Header,
	bytes: &[u8],
	hashes: &mut Vec<Hash>,
	records: &mut Vec<Record>,
) -> Option<(u64, Form)> {
	hashes.clear();
	records.clear();
	let (next, rest) = bytes.split_first_chunk::<NEXT>()?;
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
	let state = &header.state;
	let form = read_unit(tree, Unit::TOP, next, state, rest, hashes, records)?;
	Some((next, form))
}

/// Of the unit `unit` at a point with `next` as the next position, and
/// `hash` as its hash: what it is, if `bytes` are laid out as one is, and
/// for a list, its hashes come to `hash`. A list's hashes go to `hashes`; a
/// piece's outputs, by position, to `records`, read but not held to `hash`
/// (`piece_holds` does that, the costly half). (If it isn't, what's in them
/// is no use.) Allocates nothing if `hashes` has room for `LIST` and
/// `records` for `PIECE_OUTPUTS`.
pub fn read_unit(
	tree: &StateTree,
	unit: Unit,
	next: u64,
	hash: &Hash,
	bytes: &[u8],
	hashes: &mut Vec<Hash>,
	records: &mut Vec<Record>,
) -> Option<Form> {
	match bytes.first() {
		Some(&LISTED) => take_list(tree, unit, next, hash, bytes, hashes).then_some(Form::List),
		Some(&PIECE) => read_piece(unit, next, bytes, records).then_some(Form::Piece),
		_ => None,
	}
}

/// What the unit `unit`, `bytes`, says it is, if it says, unchecked: by its
/// first byte (the top's after its next position).
pub fn form_of(unit: Unit, bytes: &[u8]) -> Option<Form> {
	let at = if unit == Unit::TOP { NEXT } else { 0 };
	match bytes.get(at) {
		Some(&LISTED) => Some(Form::List),
		Some(&PIECE) => Some(Form::Piece),
		_ => None,
	}
}

/// Of the list `unit` at a point with `next` as the next position, and
/// `hash` as its hash: its parts' hashes, to `hashes`, if `bytes` are it.
/// (If they aren't, what's in `hashes` is no use.) None of the lowest height
/// is a list. Allocates nothing if `hashes` has room for `LIST`.
pub fn take_list(
	tree: &StateTree,
	unit: Unit,
	next: u64,
	hash: &Hash,
	bytes: &[u8],
	hashes: &mut Vec<Hash>,
) -> bool {
	hashes.clear();
	let (Some(below), Some((&LISTED, list))) = (unit.below(), bytes.split_first()) else {
		return false;
	};
	let parts = unit.parts(next);
	let (each, rest) = list.as_chunks::<HASH>();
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
	records.clear();
	let Some((&PIECE, rest)) = bytes.split_first() else {
		return false;
	};
	let Some((count, rest)) = rest.split_first_chunk::<COUNT>() else {
		return false;
	};
	let count = usize::from(u16::from_le_bytes(*count));
	let place = place_bytes(unit.height);
	let each = place + OUTPUT;
	if count > PIECE_OUTPUTS || rest.len() != count * each {
		return false;
	}
	let span = unit.span();
	let end = next.min(span.end);
	for record in rest.chunks_exact(each) {
		let (at, output) = record.split_at(place);
		let mut wide = [0; 8];
		wide[..place].copy_from_slice(at);
		let position = span.start + u64::from_le_bytes(wide);
		// In order, and in the part below `next`: so there are never more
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
	tree.records_hash(unit.base(), unit.height, records) == *hash
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::state_tree::tests::{Model, empty_hashes, output, simple_hash};
	use crate::test_support::{FuzzRng, allocations_during};

	#[test]
	fn units_are_parts_at_their_heights() {
		assert_eq!(HEIGHTS, [41, 35, 29, 23, 17, 11]);
		assert_eq!(Unit::new(HEIGHT, 0), Some(Unit::TOP));
		assert_eq!(Unit::new(HEIGHT, 1), None);
		for height in [35, 29, 23, 17, 11] {
			let count = 1 << (HEIGHT - height);
			let last = Unit::new(height, count - 1).unwrap();
			assert_eq!((last.height(), last.index()), (height, count - 1));
			assert_eq!(last.base(), (count - 1) << height);
			assert_eq!(last.span(), last.base()..1 << HEIGHT);
			assert_eq!(Unit::new(height, count), None);
		}
		for height in [0, 10, 12, 16, 22, 34, 40, 42] {
			assert_eq!(Unit::new(height, 0), None);
		}
		let mut unit = Unit::TOP;
		let mut belows = Vec::new();
		while let Some(below) = unit.below() {
			belows.push(below);
			unit = unit.part(unit.parts(1 << HEIGHT).end - 1);
		}
		assert_eq!(belows, [35, 29, 23, 17, 11]);
		assert_eq!(unit, Unit::new(11, (1 << 30) - 1).unwrap());
		assert_eq!(unit.parts(1 << HEIGHT), 0..0);
		// A place takes as many bytes as the part's height needs.
		let places = HEIGHTS.map(place_bytes);
		assert_eq!(places, [6, 5, 4, 3, 3, 2]);
	}

	#[test]
	fn a_list_has_the_parts_that_begin_below_the_next_position() {
		assert_eq!(Unit::TOP.parts(0), 0..0);
		assert_eq!(Unit::TOP.parts(1), 0..1);
		assert_eq!(Unit::TOP.parts(1 << 35), 0..1);
		assert_eq!(Unit::TOP.parts((1 << 35) + 1), 0..2);
		assert_eq!(Unit::TOP.parts(1 << HEIGHT), 0..64);
		assert_eq!(Unit::TOP.parts(u64::MAX), 0..64);
		let list = Unit::new(23, 3).unwrap();
		let first = 3 << 6;
		assert_eq!(list.parts(list.base()), first..first);
		assert_eq!(list.parts(0), first..first);
		assert_eq!(list.parts(list.base() + 1), first..first + 1);
		assert_eq!(list.parts(list.base() + (1 << 17) + 1), first..first + 2);
		assert_eq!(list.parts(list.base() + (1 << 23)), first..first + 64);
		assert_eq!(list.parts(1 << 40), first..first + 64);
		assert_eq!(list.part(first + 63), Unit::new(17, first + 63).unwrap());
	}

	#[test]
	#[should_panic]
	fn a_part_is_in_its_list() {
		Unit::new(23, 3).unwrap().part(4 << 6);
	}

	#[test]
	#[should_panic]
	fn the_lowest_has_no_parts() {
		Unit::new(11, 3).unwrap().part(3 << 6);
	}

	/// A list of hashes of parts of `below` at `unit` (of which the first
	/// `parts`): its bytes, and its hash.
	fn list(unit: Unit, parts: u64, rng: &mut FuzzRng) -> (Vec<u8>, Hash) {
		let below = unit.below().unwrap();
		let mut model = Model::new();
		let first = unit.index << STEP;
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
		let mut records = Vec::with_capacity(PIECE_OUTPUTS);
		for (unit, parts) in [
			(Unit::TOP, 1),
			(Unit::TOP, 64),
			(Unit::new(35, 5).unwrap(), 30),
			(Unit::new(17, 70).unwrap(), 64),
			(Unit::new(17, 70).unwrap(), 2),
		] {
			let (bytes, hash) = list(unit, parts, &mut rng);
			assert_eq!(bytes.len() as u64, 1 + parts * 32);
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
			assert_eq!(hashes.as_flattened(), &bytes[1..]);
			let read = read_unit(&tree, unit, next, &hash, &bytes, &mut hashes, &mut records);
			assert_eq!(read, Some(Form::List));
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
			assert!(!take(&bytes[1..], next, &hash, &mut hashes));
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
		let empty = tree.empty(35);
		let unit = Unit::new(35, 1).unwrap();
		assert!(take_list(&tree, unit, 7, &empty, &[LISTED], &mut hashes));
		assert!(!take_list(&tree, unit, 7, &empty, &[], &mut hashes));
		let mut one = vec![LISTED];
		one.extend([0; 32]);
		assert!(!take_list(&tree, unit, 7, &empty, &one, &mut hashes));
		// One of the lowest height is never a list.
		let lowest = Unit::new(11, 1).unwrap();
		assert!(!take_list(
			&tree,
			lowest,
			7,
			&tree.empty(11),
			&[LISTED],
			&mut hashes
		));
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

	/// The top is its next position and its list or piece, held to the
	/// point's header: only the next position it states, and only a list
	/// that comes to its state.
	#[test]
	fn a_top_is_taken_only_as_it_is() {
		let tree = StateTree::new();
		let mut rng = FuzzRng::new(4);
		let mut hashes = Vec::with_capacity(LIST);
		let mut records = Vec::with_capacity(PIECE_OUTPUTS);
		for parts in [1, 2, 64] {
			let (list, state) = list(Unit::TOP, parts, &mut rng);
			let next = ((parts - 1) << 35) + 1 + rng.below(1 << 35) as u64;
			let header = point_header(288, next, state);
			let each: Vec<Hash> = list[1..].as_chunks::<HASH>().0.to_vec();
			let mut bytes = unit_room();
			put_top_list(next, &each, &mut bytes);
			assert_eq!(bytes.len() as u64, 8 + 1 + parts * 32);
			assert_eq!(bytes[..8], next.to_le_bytes());
			let mut taken = None;
			let allocated = allocations_during(|| {
				taken = take_top(&tree, &header, &bytes, &mut hashes, &mut records);
			});
			assert_eq!((taken, allocated), (Some((next, Form::List)), 0));
			assert_eq!(hashes, each);
			let mut take = |header: &Header, bytes: &[u8]| {
				take_top(&tree, header, bytes, &mut hashes, &mut records)
			};
			// Another next position, though in the same last part, isn't the
			// one the header states.
			let mut other = bytes.clone();
			other[..8].copy_from_slice(&(next - 1).max(1).to_le_bytes());
			if next > 1 {
				assert_eq!(take(&header, &other), None);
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
				assert_eq!(take(&header, &bytes), None);
			}
			assert_eq!(take(&header, &bytes[..7]), None);
			assert_eq!(take(&header, &bytes[..8]), None);
			assert_eq!(take(&header, &bytes[..bytes.len() - 32]), None);
		}
		// A next position past the tree's places isn't one, whatever its
		// header says: though its list is the state's.
		let past = (1 << HEIGHT) + 1;
		let header = point_header(5, past, tree.empty(HEIGHT));
		let mut bytes = past.to_le_bytes().to_vec();
		bytes.push(LISTED);
		for _ in 0..64 {
			bytes.extend(tree.empty(35));
		}
		assert_eq!(
			take_top(&tree, &header, &bytes[..9], &mut hashes, &mut records),
			None
		);
		assert_eq!(
			take_top(&tree, &header, &bytes, &mut hashes, &mut records),
			None
		);
		// A state with no outputs: its next position, and nothing.
		let header = point_header(5, 0, tree.empty(HEIGHT));
		let mut bytes = unit_room();
		put_top_list(0, &[], &mut bytes);
		let taken = take_top(&tree, &header, &bytes, &mut hashes, &mut records);
		assert_eq!(taken, Some((0, Form::List)));
		put_top_piece(0, &[], &mut bytes);
		let taken = take_top(&tree, &header, &bytes, &mut hashes, &mut records);
		assert_eq!(taken, Some((0, Form::Piece)));
		// A few outputs, far apart: a piece, read, then held to the state.
		let (expected, state) = piece(Unit::TOP, &[3, 1 << 30, (1 << 40) + 7]);
		let next = (1 << 40) + 8;
		let header = point_header(9, next, state);
		put_top_piece(next, &expected, &mut bytes);
		assert_eq!(bytes.len(), 8 + 3 + 3 * 50);
		let taken = take_top(&tree, &header, &bytes, &mut hashes, &mut records);
		assert_eq!(taken, Some((next, Form::Piece)));
		assert!(records == expected && piece_holds(&tree, Unit::TOP, &state, &records));
		assert!(!piece_holds(&tree, Unit::TOP, &[7; 32], &records));
	}

	/// The piece `unit` with outputs at `places` in it.
	fn piece(unit: Unit, places: &[u64]) -> (Vec<Record>, Hash) {
		let model: Model = places
			.iter()
			.map(|place| (unit.base() + place, output(*place)))
			.collect();
		let records = model.iter().map(|(p, o)| (*p, *o)).collect();
		let hash = simple_hash(unit.base(), unit.height, &model, &empty_hashes());
		(records, hash)
	}

	/// A piece of each height, its outputs packed or far apart.
	#[test]
	fn a_piece_is_taken_only_as_it_is() {
		let tree = StateTree::new();
		let mut rng = FuzzRng::new(2);
		let mut records = Vec::with_capacity(PIECE_OUTPUTS);
		let mut hashes = Vec::with_capacity(LIST);
		let mut bytes = unit_room();
		for unit in [
			Unit::new(11, 1 << 20).unwrap(),
			Unit::new(17, 5).unwrap(),
			Unit::new(29, 1).unwrap(),
			Unit::TOP,
		] {
			let size = 1u64 << unit.height;
			let all: Vec<u64> = (0..PIECE_OUTPUTS as u64).collect();
			let spread: Vec<u64> = (0..PIECE_OUTPUTS as u64)
				.map(|i| i * (size / PIECE_OUTPUTS as u64))
				.collect();
			let next = unit.base() + size;
			let take = |bytes: &[u8], next, hash: &Hash, records: &mut Vec<Record>| {
				let mut taken = false;
				let allocated = allocations_during(|| {
					taken = take_piece(&tree, unit, next, hash, bytes, records);
				});
				assert_eq!(allocated, 0);
				taken
			};
			let place = place_bytes(unit.height);
			for places in [&[][..], &[0], &[size - 1], &[5, 6, size / 2], &all, &spread] {
				let (expected, hash) = piece(unit, places);
				put_piece(unit, &expected, &mut bytes);
				assert_eq!(bytes.len(), 3 + (place + 44) * places.len());
				assert!(take(&bytes, next, &hash, &mut records));
				assert!(records == expected);
				let read = read_unit(&tree, unit, next, &hash, &bytes, &mut hashes, &mut records);
				assert_eq!(read, Some(Form::Piece));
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
			// Out of order, twice, or past the part: never, and no panic.
			let (_, hash) = piece(unit, &[5, 6]);
			let put = |places: &[u64]| {
				let mut bytes = vec![PIECE];
				bytes.extend((places.len() as u16).to_le_bytes());
				for at in places {
					bytes.extend_from_slice(&at.to_le_bytes()[..place]);
					bytes.extend_from_slice(&output(*at));
				}
				bytes
			};
			assert!(take(&put(&[5, 6]), next, &hash, &mut records));
			let most = (1 << (8 * place)) - 1;
			for places in [
				&[6, 5][..],
				&[5, 5, 6],
				&[5, 6, 6],
				&[5, 6, size],
				&[5, 6, most],
			] {
				assert!(!take(&put(places), u64::MAX, &hash, &mut records));
			}
			assert!(!take(&[PIECE], next, &hash, &mut records));
			assert!(!take(&[PIECE, 0], next, &hash, &mut records));
			assert!(!take(&[], next, &hash, &mut records));
			assert!(!take(&[LISTED, 0, 0], next, &hash, &mut records));
		}
		assert_eq!(bytes.len(), PIECE_MOST);
		// No more than a piece has room for.
		let unit = Unit::new(17, 0).unwrap();
		let mut over = vec![PIECE];
		over.extend(((PIECE_OUTPUTS + 1) as u16).to_le_bytes());
		for at in 0..=PIECE_OUTPUTS as u64 {
			over.extend_from_slice(&at.to_le_bytes()[..3]);
			over.extend_from_slice(&output(at));
		}
		assert!(!read_piece(unit, u64::MAX, &over, &mut records));
		// Nor what's neither a list nor a piece.
		let hash = tree.empty(17);
		let read = read_unit(&tree, unit, 9, &hash, &[2, 0, 0], &mut hashes, &mut records);
		assert_eq!(read, None);
		// What each says it is, by its first byte, or the top's ninth.
		assert_eq!(form_of(unit, &[PIECE, 9]), Some(Form::Piece));
		assert_eq!(form_of(unit, &[LISTED]), Some(Form::List));
		assert_eq!(form_of(unit, &[2]), None);
		assert_eq!(form_of(unit, &[]), None);
		let mut top = [0; 9];
		assert_eq!(form_of(Unit::TOP, &top), Some(Form::Piece));
		top[8] = LISTED;
		assert_eq!(form_of(Unit::TOP, &top), Some(Form::List));
		top[0] = LISTED;
		top[8] = 2;
		assert_eq!(form_of(Unit::TOP, &top), None);
		assert_eq!(form_of(Unit::TOP, &top[..8]), None);
	}

	#[test]
	#[should_panic]
	fn a_piece_is_put_in_order() {
		let unit = Unit::new(11, 3).unwrap();
		let (mut records, _) = piece(unit, &[1, 2]);
		records.reverse();
		put_piece(unit, &records, &mut Vec::new());
	}

	#[test]
	#[should_panic]
	fn a_piece_is_put_with_its_own() {
		let unit = Unit::new(11, 3).unwrap();
		let (records, _) = piece(Unit::new(11, 4).unwrap(), &[1]);
		put_piece(unit, &records, &mut Vec::new());
	}
}
