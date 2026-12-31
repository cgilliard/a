//! The units the state is sent in, at a sync point (see "State download" in
//! `docs/protocol.md`): parts of its trees at fixed heights, each checked on
//! its own against the hash its parent unit gave it, the outputs' top
//! against the header.
//!
//! The state is three trees ([`Tree`]): the outputs, the names, and the
//! blocks' slots. A unit is the part of one of them of one of its
//! heights at an index: the whole tree, then six levels down at a time, to
//! its lowest (`Tree::lowest`). It's one of two things, by how many records
//! the part has at the point:
//!
//! - **A piece,** if it has at most the tree's `Tree::piece`: its records.
//!   A part of the lowest height has no more places than that, so it's
//!   always a piece.
//! - **A list,** if it has more: the hashes of its 64 parts of the next
//!   height down, from its first. Of the outputs, only of those that begin
//!   below the next position at the point: the rest are empty, so their
//!   hashes are known.
//!
//! So a unit has as many records as a piece can, however far apart they
//! are: what's sent goes by how many records there are, not by how many
//! places are used. Which it is follows from the state at the point, so
//! every node sends the same bytes for it.
//!
//! - **The outputs' top** (their whole tree) is the next position at the
//!   point, and the roots of the names and the slots there, then its list
//!   or piece. The receiver holds the next position to the point's header,
//!   whose `statement` is the hash of it with the header's height, state
//!   and header before (`Reach`); and the three roots to the header's
//!   state (`reach::state_of`). So the names' and the slots' tops are
//!   checked against roots it holds.
//!
//! ```text
//! outputs' top: the next position (8) | the names' root (32) | the slots'
//!               root (32), then a list or a piece
//! list:  1, then each part's hash (32), in order
//! piece: 0, then how many records (2), then for each, by place:
//!          its place less the part's first (as many bytes as its
//!          height takes, `place_bytes`) | the record's value (an
//!          output 56, a name's record 128, a slot 76)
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
use crate::name;
use crate::names::Names;
use crate::reach::Reach;
use crate::slots::{SLOT, SLOTS_HEIGHT, Slots};
use crate::state_tree::{HEIGHT, Key, OUTPUT, Outputs, RecordOf, Shape, StateTree, TreeOf};
use crate::touch;
use std::ops::Range;

/// The state's trees, as a unit names them (its byte).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Tree {
	Outputs = 0,
	Names = 1,
	Slots = 2,
}

impl Tree {
	pub const ALL: [Self; 3] = [Self::Outputs, Self::Names, Self::Slots];

	/// The tree of the byte `byte`, if there's one.
	pub fn from_byte(byte: u8) -> Option<Self> {
		Self::ALL.get(usize::from(byte)).copied()
	}

	/// Its levels: the height of its top.
	pub const fn height(self) -> u32 {
		match self {
			Self::Outputs => HEIGHT,
			Self::Names => name::HEIGHT,
			Self::Slots => SLOTS_HEIGHT,
		}
	}

	/// The height of its lowest units, always pieces.
	pub const fn lowest(self) -> u32 {
		match self {
			Self::Outputs => OUTPUTS_LOWEST,
			Self::Names => NAMES_LOWEST,
			Self::Slots => SLOTS_LOWEST,
		}
	}

	/// The most records in a piece: at least as many as a part of the lowest
	/// height has places.
	pub const fn piece(self) -> usize {
		match self {
			Self::Outputs => PIECE_OUTPUTS,
			Self::Names => PIECE_NAMES,
			Self::Slots => PIECE_SLOTS,
		}
	}

	/// The bytes of a record's value.
	const fn value(self) -> usize {
		match self {
			Self::Outputs => OUTPUT,
			Self::Names => name::RECORD,
			Self::Slots => SLOT,
		}
	}

	/// The longest piece of it: of the top, whose places take the most.
	pub const fn piece_most(self) -> usize {
		1 + COUNT + self.piece() * (place_bytes(self.height()) + self.value())
	}

	/// How many heights its units are of.
	pub const fn heights(self) -> usize {
		((self.height() - self.lowest()) / STEP) as usize + 1
	}
}

/// A tree whose parts are sent: its records' shape, and which it is.
pub trait Sent: Shape {
	const TREE: Tree;
}

impl Sent for Outputs {
	const TREE: Tree = Tree::Outputs;
}

impl Sent for Names {
	const TREE: Tree = Tree::Names;
}

impl Sent for Slots {
	const TREE: Tree = Tree::Slots;
}

/// How many levels a list's parts are below it.
const STEP: u32 = 6;
/// The heights of the outputs' lowest units, the names' and the slots'.
const OUTPUTS_LOWEST: u32 = 11;
const NAMES_LOWEST: u32 = 7;
const SLOTS_LOWEST: u32 = SLOTS_HEIGHT - STEP;
/// The most outputs in a piece: as many as the lowest part has places.
pub const PIECE_OUTPUTS: usize = 1 << OUTPUTS_LOWEST;
/// The most names in a piece: a piece is about as long as the outputs'.
pub const PIECE_NAMES: usize = 512;
/// The most slots in one: as many as the lowest part has.
pub const PIECE_SLOTS: usize = 1 << SLOTS_LOWEST;
/// The most records in a piece of any tree.
pub const PIECE_MOST_RECORDS: usize = PIECE_OUTPUTS;
/// The most parts in a list.
pub const LIST: usize = 1 << STEP;
/// The most heights of a tree's units: the names'.
pub const MOST_HEIGHTS: usize = Tree::Names.heights();

const HASH: usize = 32;
/// The next position and the names' and slots' roots, before the outputs'
/// top's list or piece.
const TOP_HEAD: usize = 8 + 2 * HASH;
/// What a unit is, its first byte.
const PIECE: u8 = 0;
const LISTED: u8 = 1;
const COUNT: usize = 2;
/// The longest list.
const LIST_MOST: usize = 1 + LIST * HASH;
/// The longest a unit is: the outputs' top, as a piece.
pub const MOST: usize = TOP_HEAD + Tree::Outputs.piece_most();

const _: () = {
	assert!(Tree::Outputs.piece_most() == 126_979 && MOST == 127_051);
	assert!(Tree::Names.piece_most() == 73_731 && Tree::Slots.piece_most() == 79_875);
	assert!(LIST_MOST <= Tree::Slots.piece_most());
	assert!(PIECE_OUTPUTS < 1 << (8 * COUNT));
	let mut at = 0;
	while at < Tree::ALL.len() {
		let tree = Tree::ALL[at];
		assert!((tree.height() - tree.lowest()).is_multiple_of(STEP));
		assert!(1 << tree.lowest() <= tree.piece());
		assert!(tree.piece() <= PIECE_MOST_RECORDS);
		assert!(tree.piece_most() <= MOST - TOP_HEAD);
		at += 1;
	}
	assert!(Tree::Outputs.heights() == 6 && MOST_HEIGHTS == 21 && Tree::Slots.heights() == 2);
};

/// The bytes a record's place in a part of `height` takes.
pub const fn place_bytes(height: u32) -> usize {
	height.div_ceil(8) as usize
}

/// The place `index` is, of a tree of shape `S`: one below `2^S::HEIGHT`.
pub fn key<S: Shape>(index: u128) -> S::Key {
	S::Key::from_le(&index.to_le_bytes()[..size_of::<S::Key>()])
}

/// The place `key` as a number.
pub fn wide<S: Shape>(key: S::Key) -> u128 {
	let mut bytes = [0; 16];
	key.to_le(&mut bytes[..size_of::<S::Key>()]);
	u128::from_le_bytes(bytes)
}

/// A unit: the part of the tree `tree` of `height` at `index`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Unit {
	tree: Tree,
	height: u32,
	index: u128,
}

impl Unit {
	/// The outputs' whole tree.
	pub const TOP: Self = Self::top(Tree::Outputs);

	/// The whole tree `tree`.
	pub const fn top(tree: Tree) -> Self {
		Self {
			tree,
			height: tree.height(),
			index: 0,
		}
	}

	/// `None` if there's no such unit.
	pub fn new(tree: Tree, height: u32, index: u128) -> Option<Self> {
		let (top, lowest) = (tree.height(), tree.lowest());
		let is_one = (lowest..=top).contains(&height)
			&& (top - height).is_multiple_of(STEP)
			&& index < 1 << (top - height);
		is_one.then_some(Self {
			tree,
			height,
			index,
		})
	}

	pub fn tree(&self) -> Tree {
		self.tree
	}

	pub fn height(&self) -> u32 {
		self.height
	}

	pub fn index(&self) -> u128 {
		self.index
	}

	/// Whether it's a tree's top.
	pub fn is_top(&self) -> bool {
		self.height == self.tree.height()
	}

	/// Its first place.
	pub fn base(&self) -> u128 {
		self.index << self.height
	}

	/// Its places.
	pub fn span(&self) -> Range<u128> {
		self.base()..self.base() + (1 << self.height)
	}

	/// Its first place, and its places, in a tree of shape `S`, its own.
	pub fn base_of<S: Sent>(&self) -> S::Key {
		assert_eq!(self.tree, S::TREE, "a unit of the tree");
		key::<S>(self.base())
	}

	pub fn span_of<S: Sent>(&self) -> Range<S::Key> {
		let base = self.base_of::<S>();
		base..base + (S::Key::from(1) << self.height)
	}

	/// The most records a piece of it has.
	pub fn piece(&self) -> usize {
		self.tree.piece()
	}

	/// If it's a list, the height of the parts it has the hashes of; `None`
	/// for one of the lowest height, always a piece.
	pub fn below(&self) -> Option<u32> {
		(self.height > self.tree.lowest()).then(|| self.height - STEP)
	}

	/// The indexes of the parts it has as a list at a point with `next` as
	/// the outputs' next position: of the outputs, those that begin below
	/// it; of another tree, all. None for one of the lowest height.
	pub fn parts(&self, next: u64) -> Range<u128> {
		let Some(below) = self.below() else {
			return 0..0;
		};
		let first = self.index << STEP;
		let all = first + LIST as u128;
		if self.tree != Tree::Outputs {
			return first..all;
		}
		first..all.min(u128::from(next).div_ceil(1 << below)).max(first)
	}

	/// Its part of this index, as a list has it, as a unit.
	pub fn part(&self, index: u128) -> Self {
		let below = self.below().expect("one that can be a list");
		assert_eq!(index >> STEP, self.index);
		Self {
			tree: self.tree,
			height: below,
			index,
		}
	}
}

/// Room for reading units, made once.
pub struct UnitRoom {
	pub(crate) bases: Vec<u64>,
	pub(crate) name_bases: Vec<u128>,
	pub(crate) hashes: Vec<Hash>,
	/// One more than a piece has: so a part with more is found to be.
	pub(crate) records: Vec<RecordOf<Outputs>>,
	pub(crate) names: Vec<RecordOf<Names>>,
	pub(crate) slots: Vec<RecordOf<Slots>>,
	/// A list's hashes a past has.
	pub(crate) name_hashes: Vec<(u128, Hash)>,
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
			name_bases: Vec::with_capacity(LIST),
			hashes: Vec::with_capacity(LIST),
			records: Vec::with_capacity(PIECE_OUTPUTS + 1),
			names: Vec::with_capacity(PIECE_NAMES + 1),
			slots: Vec::with_capacity(PIECE_SLOTS + 1),
			name_hashes: Vec::with_capacity(LIST),
		};
		touch::vec(&mut room.bases, 1);
		touch::vec(&mut room.name_bases, 1);
		touch::vec(&mut room.hashes, [1; HASH]);
		touch::vec(&mut room.records, (1, [1; OUTPUT]));
		touch::vec(&mut room.names, (1, [1; name::RECORD]));
		touch::vec(&mut room.slots, (1, [1; SLOT]));
		touch::vec(&mut room.name_hashes, (1, [1; HASH]));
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

/// The piece `unit` with `records`, which are in it, by place, added to
/// `out`.
fn piece_to<S: Sent>(unit: Unit, records: &[RecordOf<S>], out: &mut Vec<u8>) {
	assert!(records.len() <= unit.piece());
	let (span, place) = (unit.span_of::<S>(), place_bytes(unit.height));
	out.push(PIECE);
	out.extend_from_slice(&(records.len() as u16).to_le_bytes());
	let mut at = span.start;
	let mut bytes = [0; 16];
	for (key, value) in records {
		assert!(*key >= at && span.contains(key));
		at = *key + S::Key::from(1);
		(*key - span.start).to_le(&mut bytes[..place]);
		out.extend_from_slice(&bytes[..place]);
		out.extend_from_slice(value.as_ref());
	}
}

/// A list of `hashes`, to `out`.
pub fn put_list(hashes: &[Hash], out: &mut Vec<u8>) {
	out.clear();
	list_to(hashes, out);
}

/// The piece `unit` with `records`, which are in it, by place, to `out`.
pub fn put_piece<S: Sent>(unit: Unit, records: &[RecordOf<S>], out: &mut Vec<u8>) {
	out.clear();
	piece_to::<S>(unit, records, out);
}

/// What the outputs' top has before its list or piece: the next position at
/// the point, and the roots of the names and the slots there.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TopHead {
	pub next: u64,
	pub names: Hash,
	pub slots: Hash,
}

impl TopHead {
	fn to(self, out: &mut Vec<u8>) {
		out.clear();
		out.extend_from_slice(&self.next.to_le_bytes());
		out.extend_from_slice(&self.names);
		out.extend_from_slice(&self.slots);
	}
}

/// The outputs' top, after `head`, as a list of `hashes`, to `out`.
pub fn put_top_list(head: TopHead, hashes: &[Hash], out: &mut Vec<u8>) {
	assert!(hashes.len() as u128 == Unit::TOP.parts(head.next).end);
	head.to(out);
	list_to(hashes, out);
}

/// The outputs' top, after `head`, as a piece of `records`, to `out`.
pub fn put_top_piece(head: TopHead, records: &[RecordOf<Outputs>], out: &mut Vec<u8>) {
	head.to(out);
	piece_to::<Outputs>(Unit::TOP, records, out);
}

/// The outputs' top, as `take_top` took it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Top {
	pub head: TopHead,
	pub form: Form,
	/// The outputs' root.
	pub outputs: Hash,
}

/// Of the outputs' top at the point whose header is `header`: what it has,
/// if the next position is the one the header states, the rest is laid out
/// as a list or a piece, and the three roots come to the header's state: a
/// list's hashes to `hashes`; a piece's outputs to `records`. (If it isn't,
/// what's in them is no use.) Allocates nothing if `hashes` has room for
/// `LIST` and `records` for `PIECE_OUTPUTS`.
pub fn take_top(
	tree: &StateTree,
	header: &Header,
	bytes: &[u8],
	hashes: &mut Vec<Hash>,
	records: &mut Vec<RecordOf<Outputs>>,
) -> Option<Top> {
	hashes.clear();
	records.clear();
	let (head, rest) = bytes.split_first_chunk::<TOP_HEAD>()?;
	let head = TopHead {
		next: u64::from_le_bytes(head[..8].try_into().unwrap()),
		names: head[8..40].try_into().unwrap(),
		slots: head[40..].try_into().unwrap(),
	};
	let reach = Reach {
		height: header.height,
		next: head.next,
		state: header.state,
		tip: header.before,
	};
	if head.next > 1 << HEIGHT || reach.hash() != header.statement {
		return None;
	}
	let unit = Unit::TOP;
	let (form, outputs) = match rest.first() {
		Some(&LISTED) => {
			list_of(unit, head.next, rest, hashes)?;
			(
				Form::List,
				tree.list_hash(unit.height - STEP, unit.height, hashes),
			)
		}
		Some(&PIECE) => {
			if !read_piece::<Outputs>(unit, head.next, rest, records) {
				return None;
			}
			(Form::Piece, tree.records_hash(0, unit.height, records))
		}
		_ => return None,
	};
	let state = crate::reach::state_of(&outputs, &head.names, &head.slots);
	(state == header.state).then_some(Top {
		head,
		form,
		outputs,
	})
}

/// Of the unit `unit` (not the outputs' top) of a tree of shape `S` at a
/// point with `next` as the outputs' next position, and `hash` as its hash:
/// what it is, if `bytes` are laid out as one is, and for a list, its hashes
/// come to `hash`. A list's hashes go to `hashes`; a piece's records, by
/// place, to `records`, read but not held to `hash` (`piece_holds` does
/// that, the costly half). (If it isn't, what's in them is no use.)
/// Allocates nothing if `hashes` has room for `LIST` and `records` for the
/// tree's piece.
pub fn read_unit<S: Sent>(
	tree: &TreeOf<S>,
	unit: Unit,
	next: u64,
	hash: &Hash,
	bytes: &[u8],
	hashes: &mut Vec<Hash>,
	records: &mut Vec<RecordOf<S>>,
) -> Option<Form> {
	assert!(unit != Unit::TOP, "the outputs' top is taken with take_top");
	match bytes.first() {
		Some(&LISTED) => take_list(tree, unit, next, hash, bytes, hashes).then_some(Form::List),
		Some(&PIECE) => read_piece::<S>(unit, next, bytes, records).then_some(Form::Piece),
		_ => None,
	}
}

/// What the unit `unit`, `bytes`, says it is, if it says, unchecked: by its
/// first byte (the outputs' top's after its head).
pub fn form_of(unit: Unit, bytes: &[u8]) -> Option<Form> {
	let at = if unit == Unit::TOP { TOP_HEAD } else { 0 };
	match bytes.get(at) {
		Some(&LISTED) => Some(Form::List),
		Some(&PIECE) => Some(Form::Piece),
		_ => None,
	}
}

/// The hashes the list `unit`, `bytes`, has, to `hashes`, if they're as
/// many as it has parts at a point with `next` as the next position.
fn list_of(unit: Unit, next: u64, bytes: &[u8], hashes: &mut Vec<Hash>) -> Option<()> {
	hashes.clear();
	let (Some(_), Some((&LISTED, list))) = (unit.below(), bytes.split_first()) else {
		return None;
	};
	let parts = unit.parts(next);
	let (each, rest) = list.as_chunks::<HASH>();
	if !rest.is_empty() || each.len() as u128 != parts.end - parts.start {
		return None;
	}
	hashes.extend_from_slice(each);
	Some(())
}

/// Of the list `unit` of a tree of shape `S` at a point with `next` as the
/// outputs' next position, and `hash` as its hash: its parts' hashes, to
/// `hashes`, if `bytes` are it. (If they aren't, what's in `hashes` is no
/// use.) None of the lowest height is a list. Allocates nothing if `hashes`
/// has room for `LIST`.
pub fn take_list<S: Sent>(
	tree: &TreeOf<S>,
	unit: Unit,
	next: u64,
	hash: &Hash,
	bytes: &[u8],
	hashes: &mut Vec<Hash>,
) -> bool {
	assert_eq!(unit.tree, S::TREE, "a unit of the tree");
	if list_of(unit, next, bytes, hashes).is_none() {
		return false;
	}
	tree.list_hash(unit.height - STEP, unit.height, hashes) == *hash
}

/// Of the piece `unit` of a tree of shape `S` at a point with `next` as the
/// outputs' next position, and `hash` as its hash: its records, by place,
/// to `records`, if `bytes` are it. (If they aren't, what's in `records` is
/// no use.) Allocates nothing if `records` has room for the tree's piece.
pub fn take_piece<S: Sent>(
	tree: &TreeOf<S>,
	unit: Unit,
	next: u64,
	hash: &Hash,
	bytes: &[u8],
	records: &mut Vec<RecordOf<S>>,
) -> bool {
	read_piece::<S>(unit, next, bytes, records) && piece_holds(tree, unit, hash, records)
}

/// The first half of `take_piece`: the records `bytes` say the piece `unit`
/// has, by place, to `records`, if they're laid out as a piece's are (in
/// order; of the outputs, below `next`). Whether they're its is
/// `piece_holds`. Cheap: the hashing is all in the second half.
pub fn read_piece<S: Sent>(
	unit: Unit,
	next: u64,
	bytes: &[u8],
	records: &mut Vec<RecordOf<S>>,
) -> bool {
	records.clear();
	let Some((&PIECE, rest)) = bytes.split_first() else {
		return false;
	};
	let Some((count, rest)) = rest.split_first_chunk::<COUNT>() else {
		return false;
	};
	let count = usize::from(u16::from_le_bytes(*count));
	let place = place_bytes(unit.height);
	let each = place + S::TREE.value();
	if count > unit.piece() || rest.len() != count * each {
		return false;
	}
	let span = unit.span();
	let end = match S::TREE {
		Tree::Outputs => u128::from(next).min(span.end),
		_ => span.end,
	};
	for record in rest.chunks_exact(each) {
		let (at, value) = record.split_at(place);
		let mut wide = [0; 16];
		wide[..place].copy_from_slice(at);
		let at = span.start + u128::from_le_bytes(wide);
		let last = records.last().map(|r| self::wide::<S>(r.0));
		// In order, and in the part (of the outputs, below `next`): so there
		// are never more than it has room for.
		if last.is_some_and(|last| last >= at) || at >= end {
			return false;
		}
		let Ok(value) = S::Value::try_from(value) else {
			unreachable!("as many bytes as a value");
		};
		records.push((key::<S>(at), value));
	}
	true
}

/// The second half of `take_piece`: whether `records`, as `read_piece`
/// read them, are the piece `unit` of hash `hash`.
pub fn piece_holds<S: Sent>(
	tree: &TreeOf<S>,
	unit: Unit,
	hash: &Hash,
	records: &[RecordOf<S>],
) -> bool {
	tree.records_hash(unit.base_of::<S>(), unit.height, records) == *hash
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::names::{Held, NamesTree};
	use crate::slots::{Kept, SlotsTree};
	use crate::state_tree::Record;
	use crate::state_tree::tests::{Model, empty_hashes, output, simple_hash};
	use crate::test_support::{FuzzRng, allocations_during};

	/// An output's unit.
	fn unit(height: u32, index: u128) -> Unit {
		Unit::new(Tree::Outputs, height, index).unwrap()
	}

	/// A name's unit.
	fn named(height: u32, index: u128) -> Unit {
		Unit::new(Tree::Names, height, index).unwrap()
	}

	#[test]
	fn units_are_parts_at_their_heights() {
		let heights = |tree: Tree| -> Vec<u32> {
			let mut unit = Unit::top(tree);
			let mut heights = vec![unit.height()];
			while unit.below().is_some() {
				unit = unit.part(unit.parts(u64::MAX).end - 1);
				heights.push(unit.height());
			}
			assert_eq!(unit.parts(u64::MAX), 0..0);
			assert_eq!(heights.len(), tree.heights());
			heights
		};
		assert_eq!(heights(Tree::Outputs), [41, 35, 29, 23, 17, 11]);
		let names: Vec<u32> = (0..21).map(|at| 127 - 6 * at).collect();
		assert_eq!(heights(Tree::Names), names);
		assert_eq!(heights(Tree::Slots), [16, 10]);
		assert_eq!(Unit::new(Tree::Outputs, HEIGHT, 0), Some(Unit::TOP));
		assert_eq!(Unit::new(Tree::Outputs, HEIGHT, 1), None);
		for tree in Tree::ALL {
			assert_eq!(Tree::from_byte(tree as u8), Some(tree));
			assert!(Unit::top(tree).is_top());
			let mut height = tree.height();
			while height >= tree.lowest() {
				let count = 1u128 << (tree.height() - height);
				let last = Unit::new(tree, height, count - 1).unwrap();
				assert_eq!(
					(last.tree(), last.height(), last.index()),
					(tree, height, count - 1)
				);
				assert_eq!(last.base(), (count - 1) << height);
				assert_eq!(last.span(), last.base()..1 << tree.height());
				assert_eq!(Unit::new(tree, height, count), None);
				assert_eq!(last.is_top(), height == tree.height());
				// Only every sixth height.
				for off in 1..6 {
					assert_eq!(Unit::new(tree, height - off, 0), None);
				}
				height -= 6;
			}
			assert_eq!(Unit::new(tree, tree.lowest() - 6, 0), None);
			assert_eq!(Unit::new(tree, tree.height() + 6, 0), None);
		}
		assert_eq!(Tree::from_byte(3), None);
		// A place takes as many bytes as the part's height needs.
		let places = [41, 35, 29, 23, 17, 11, 127, 7, 16, 10].map(place_bytes);
		assert_eq!(places, [6, 5, 4, 3, 3, 2, 16, 1, 2, 2]);
		// Each tree has heights of its own, and its units are its own.
		assert_eq!(Unit::new(Tree::Names, 11, 0), None);
		assert_eq!(Unit::new(Tree::Outputs, 13, 0), None);
		assert_ne!(Unit::top(Tree::Names), Unit::TOP);
		assert_eq!(unit(11, 3).span_of::<Outputs>(), 3 << 11..4 << 11);
		let last = named(7, (1 << 120) - 1);
		assert_eq!(last.span_of::<Names>(), ((1 << 120) - 1) << 7..1 << 127);
	}

	#[test]
	fn a_list_has_the_parts_that_begin_below_the_next_position() {
		assert_eq!(Unit::TOP.parts(0), 0..0);
		assert_eq!(Unit::TOP.parts(1), 0..1);
		assert_eq!(Unit::TOP.parts(1 << 35), 0..1);
		assert_eq!(Unit::TOP.parts((1 << 35) + 1), 0..2);
		assert_eq!(Unit::TOP.parts(1 << HEIGHT), 0..64);
		assert_eq!(Unit::TOP.parts(u64::MAX), 0..64);
		let list = unit(23, 3);
		let first = 3 << 6;
		let base = list.base() as u64;
		assert_eq!(list.parts(base), first..first);
		assert_eq!(list.parts(0), first..first);
		assert_eq!(list.parts(base + 1), first..first + 1);
		assert_eq!(list.parts(base + (1 << 17) + 1), first..first + 2);
		assert_eq!(list.parts(base + (1 << 23)), first..first + 64);
		assert_eq!(list.parts(1 << 40), first..first + 64);
		assert_eq!(list.part(first + 63), unit(17, first + 63));
		// The names have no next position: a list has all its parts.
		for next in [0, 1, u64::MAX] {
			assert_eq!(Unit::top(Tree::Names).parts(next), 0..64);
			assert_eq!(named(13, 5).parts(next), 5 << 6..6 << 6);
			assert_eq!(Unit::top(Tree::Slots).parts(next), 0..64);
		}
		assert_eq!(named(13, 5).part(5 << 6), named(7, 5 << 6));
	}

	#[test]
	#[should_panic]
	fn a_part_is_in_its_list() {
		unit(23, 3).part(4 << 6);
	}

	#[test]
	#[should_panic]
	fn the_lowest_has_no_parts() {
		unit(11, 3).part(3 << 6);
	}

	#[test]
	#[should_panic(expected = "a unit of the tree")]
	fn a_unit_is_of_its_tree() {
		named(13, 0).span_of::<Outputs>();
	}

	/// A list of hashes of parts of `below` at `unit` (of which the first
	/// `parts`): its bytes, and its hash.
	fn list(unit: Unit, parts: u128, rng: &mut FuzzRng) -> (Vec<u8>, Hash) {
		let below = unit.below().unwrap();
		let mut model = Model::new();
		let first = unit.index << STEP;
		for i in first..first + parts {
			// Some parts empty, the last never.
			if i == first + parts - 1 || rng.one_in(2) {
				let position = (i << below) as u64 + rng.next() % (1 << below);
				model.insert(position, output(rng.next()));
			}
		}
		let empty = empty_hashes();
		let hashes: Vec<Hash> = (first..first + parts)
			.map(|i| simple_hash((i << below) as u64, below, &model, &empty))
			.collect();
		let mut bytes = unit_room();
		put_list(&hashes, &mut bytes);
		(
			bytes,
			simple_hash(unit.base() as u64, unit.height, &model, &empty),
		)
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
			(unit(35, 5), 30),
			(unit(17, 70), 64),
			(unit(17, 70), 2),
		] {
			let (bytes, hash) = list(unit, parts, &mut rng);
			assert_eq!(bytes.len() as u128, 1 + parts * 32);
			let below = unit.below().unwrap();
			// Any next position in its last part.
			let last = (unit.parts(0).start + parts - 1) as u64;
			let next = (last << below) + 1 + rng.below(1 << below) as u64;
			let take = |bytes: &[u8], next, hash: &Hash, hashes: &mut Vec<Hash>| {
				let mut taken = false;
				let allocated = allocations_during(|| {
					taken = take_list(&tree, unit, next, hash, bytes, hashes);
				});
				assert_eq!(allocated, 0);
				taken
			};
			assert!(take(&bytes, next, &hash, &mut hashes));
			assert_eq!(hashes.len() as u128, parts);
			assert_eq!(hashes.as_flattened(), &bytes[1..]);
			if unit != Unit::TOP {
				let read = read_unit(&tree, unit, next, &hash, &bytes, &mut hashes, &mut records);
				assert_eq!(read, Some(Form::List));
			}
			// Anything else isn't.
			assert!(!take(&bytes, next, &[7; 32], &mut hashes));
			let full = parts == unit.parts(u64::MAX).count() as u128;
			assert_eq!(take(&bytes, next + (1 << below), &hash, &mut hashes), full);
			let before = next - 1 - (next - 1) % (1 << below);
			assert!(!take(&bytes, before, &hash, &mut hashes));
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
		let one_unit = unit(35, 1);
		assert!(take_list(
			&tree,
			one_unit,
			7,
			&empty,
			&[LISTED],
			&mut hashes
		));
		assert!(!take_list(&tree, one_unit, 7, &empty, &[], &mut hashes));
		let mut one = vec![LISTED];
		one.extend([0; 32]);
		assert!(!take_list(&tree, one_unit, 7, &empty, &one, &mut hashes));
		// One of the lowest height is never a list.
		let lowest = unit(11, 1);
		let empty = tree.empty(11);
		assert!(!take_list(&tree, lowest, 7, &empty, &[LISTED], &mut hashes));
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

	/// The outputs' top is its next position, the names' and the slots'
	/// roots, and its list or piece, held to the point's header: only the
	/// next position it states, and only roots that come to its state.
	#[test]
	fn a_top_is_taken_only_as_it_is() {
		let tree = StateTree::new();
		let mut rng = FuzzRng::new(4);
		let mut hashes = Vec::with_capacity(LIST);
		let mut records = Vec::with_capacity(PIECE_OUTPUTS);
		let (names, slots) = ([8; 32], [9; 32]);
		let state = |outputs: &Hash| crate::reach::state_of(outputs, &names, &slots);
		for parts in [1, 2, 64] {
			let (list, outputs) = list(Unit::TOP, parts, &mut rng);
			let next = (((parts - 1) << 35) + 1 + rng.below(1 << 35) as u128) as u64;
			let head = TopHead { next, names, slots };
			let header = point_header(288, next, state(&outputs));
			let each: Vec<Hash> = list[1..].as_chunks::<HASH>().0.to_vec();
			let mut bytes = unit_room();
			put_top_list(head, &each, &mut bytes);
			assert_eq!(bytes.len() as u128, 72 + 1 + parts * 32);
			assert_eq!(bytes[..8], next.to_le_bytes());
			assert_eq!((&bytes[8..40], &bytes[40..72]), (&names[..], &slots[..]));
			let mut taken = None;
			let allocated = allocations_during(|| {
				taken = take_top(&tree, &header, &bytes, &mut hashes, &mut records);
			});
			let top = Top {
				head,
				form: Form::List,
				outputs,
			};
			assert_eq!((taken, allocated), (Some(top), 0));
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
			// Nor other roots of the names or the slots.
			for at in [8, 39, 40, 71] {
				let mut other = bytes.clone();
				other[at] ^= 1;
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
				point_header(288, next, outputs),
			];
			for header in wrong {
				assert_eq!(take(&header, &bytes), None);
			}
			for len in [7, 8, 71, 72, bytes.len() - 32] {
				assert_eq!(take(&header, &bytes[..len]), None);
			}
		}
		// A next position past the tree's places isn't one, whatever its
		// header says: though its list is the state's.
		let past = (1 << HEIGHT) + 1;
		let header = point_header(5, past, state(&tree.empty(HEIGHT)));
		let mut bytes = past.to_le_bytes().to_vec();
		bytes.extend(names);
		bytes.extend(slots);
		bytes.push(LISTED);
		for _ in 0..64 {
			bytes.extend(tree.empty(35));
		}
		assert_eq!(
			take_top(&tree, &header, &bytes, &mut hashes, &mut records),
			None
		);
		// A state with no outputs: its next position, and nothing.
		let header = point_header(5, 0, state(&tree.empty(HEIGHT)));
		let head = TopHead {
			next: 0,
			names,
			slots,
		};
		let mut bytes = unit_room();
		put_top_list(head, &[], &mut bytes);
		let taken = take_top(&tree, &header, &bytes, &mut hashes, &mut records);
		assert_eq!(taken.map(|top| top.form), Some(Form::List));
		put_top_piece(head, &[], &mut bytes);
		let taken = take_top(&tree, &header, &bytes, &mut hashes, &mut records);
		assert_eq!(taken.map(|top| top.form), Some(Form::Piece));
		// A few outputs, far apart: a piece, read and held to the state.
		let (expected, outputs) = piece(Unit::TOP, &[3, 1 << 30, (1 << 40) + 7]);
		let next = (1 << 40) + 8;
		let header = point_header(9, next, state(&outputs));
		let head = TopHead { next, ..head };
		put_top_piece(head, &expected, &mut bytes);
		assert_eq!(bytes.len(), 72 + 3 + 3 * 62);
		let taken = take_top(&tree, &header, &bytes, &mut hashes, &mut records);
		let top = Top {
			head,
			form: Form::Piece,
			outputs,
		};
		assert_eq!(taken, Some(top));
		assert!(records == expected && piece_holds(&tree, Unit::TOP, &outputs, &records));
		assert!(!piece_holds(&tree, Unit::TOP, &[7; 32], &records));
		// A piece that isn't the state's isn't taken.
		let mut changed = bytes.clone();
		*changed.last_mut().unwrap() ^= 1;
		assert_eq!(
			take_top(&tree, &header, &changed, &mut hashes, &mut records),
			None
		);
		// Nor what's neither a list nor a piece.
		let mut neither = bytes.clone();
		neither[72] = 2;
		assert_eq!(
			take_top(&tree, &header, &neither, &mut hashes, &mut records),
			None
		);
	}

	/// The piece `unit` with outputs at `places` in it.
	fn piece(unit: Unit, places: &[u64]) -> (Vec<Record>, Hash) {
		let base = unit.base() as u64;
		let model: Model = places
			.iter()
			.map(|place| (base + place, output(*place)))
			.collect();
		let records = model.iter().map(|(p, o)| (*p, *o)).collect();
		let hash = simple_hash(base, unit.height, &model, &empty_hashes());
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
		for unit in [unit(11, 1 << 20), unit(17, 5), unit(29, 1), unit(35, 0)] {
			let size = 1u64 << unit.height;
			let all: Vec<u64> = (0..PIECE_OUTPUTS as u64).collect();
			let spread: Vec<u64> = (0..PIECE_OUTPUTS as u64)
				.map(|i| i * (size / PIECE_OUTPUTS as u64))
				.collect();
			let base = unit.base() as u64;
			let next = base + size;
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
				put_piece::<Outputs>(unit, &expected, &mut bytes);
				assert_eq!(bytes.len(), 3 + (place + OUTPUT) * places.len());
				assert!(take(&bytes, next, &hash, &mut records));
				assert!(records == expected);
				let read = read_unit(&tree, unit, next, &hash, &bytes, &mut hashes, &mut records);
				assert_eq!(read, Some(Form::Piece));
				let last = places.last().map_or(0, |place| base + place + 1);
				assert!(take(&bytes, last.max(base + 1), &hash, &mut records));
				assert!(take(&bytes, u64::MAX, &hash, &mut records));
				// Anything else isn't.
				if let Some(place) = places.last() {
					assert!(!take(&bytes, base + place, &hash, &mut records));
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
		// No more than a piece has room for.
		let at = unit(17, 0);
		let mut over = vec![PIECE];
		over.extend(((PIECE_OUTPUTS + 1) as u16).to_le_bytes());
		for place in 0..=PIECE_OUTPUTS as u64 {
			over.extend_from_slice(&place.to_le_bytes()[..3]);
			over.extend_from_slice(&output(place));
		}
		assert!(!read_piece::<Outputs>(at, u64::MAX, &over, &mut records));
		// Nor what's neither a list nor a piece.
		let hash = tree.empty(17);
		let read = read_unit(&tree, at, 9, &hash, &[2, 0, 0], &mut hashes, &mut records);
		assert_eq!(read, None);
		// What each says it is, by its first byte, or the outputs' top's after
		// its head.
		assert_eq!(form_of(at, &[PIECE, 9]), Some(Form::Piece));
		assert_eq!(form_of(at, &[LISTED]), Some(Form::List));
		assert_eq!(form_of(at, &[2]), None);
		assert_eq!(form_of(at, &[]), None);
		let mut top = [0; TOP_HEAD + 1];
		assert_eq!(form_of(Unit::TOP, &top), Some(Form::Piece));
		top[TOP_HEAD] = LISTED;
		assert_eq!(form_of(Unit::TOP, &top), Some(Form::List));
		top[0] = LISTED;
		top[TOP_HEAD] = 2;
		assert_eq!(form_of(Unit::TOP, &top), None);
		assert_eq!(form_of(Unit::TOP, &top[..TOP_HEAD]), None);
		assert_eq!(form_of(Unit::top(Tree::Names), &[LISTED]), Some(Form::List));
	}

	/// A name's record, of its place.
	fn record(place: u128) -> Held {
		let mut held = [0; crate::name::RECORD];
		held[0] = b'a';
		held[16..32].copy_from_slice(&place.to_le_bytes());
		held
	}

	/// The names' pieces: of any height, their places as many bytes as it
	/// takes, the top's sixteen; and their lists, of all their parts.
	#[test]
	fn the_names_are_sent_as_the_outputs_are() {
		let tree = NamesTree::new();
		let mut rng = FuzzRng::new(5);
		let mut records = Vec::with_capacity(PIECE_NAMES);
		let mut hashes = Vec::with_capacity(LIST);
		let mut bytes = unit_room();
		for unit in [
			Unit::top(Tree::Names),
			named(121, 1),
			named(13, 77),
			named(7, 9),
		] {
			let size: u128 = 1 << unit.height;
			let count = PIECE_NAMES.min(size as usize);
			let mut places: Vec<u128> = (0..count)
				.map(|i| match size > count as u128 {
					true => u128::from(rng.next()) % size,
					false => i as u128,
				})
				.collect();
			places.sort_unstable();
			places.dedup();
			let named: Vec<(u128, Held)> = places
				.iter()
				.map(|p| (unit.base() + p, record(*p)))
				.collect();
			let hash = tree.records_hash(unit.base(), unit.height, &named);
			put_piece::<Names>(unit, &named, &mut bytes);
			let each = place_bytes(unit.height) + crate::name::RECORD;
			assert_eq!(bytes.len(), 3 + each * named.len());
			let mut taken = false;
			let allocated = allocations_during(|| {
				taken = take_piece(&tree, unit, 0, &hash, &bytes, &mut records);
			});
			assert!(taken && records == named && allocated == 0);
			let read = read_unit(&tree, unit, 0, &hash, &bytes, &mut hashes, &mut records);
			assert_eq!(read, Some(Form::Piece));
			assert!(!take_piece(&tree, unit, 0, &[7; 32], &bytes, &mut records));
			for _ in 0..20 {
				let mut changed = bytes.clone();
				changed[rng.below(bytes.len())] ^= 1 << rng.below(8);
				assert!(!take_piece(&tree, unit, 0, &hash, &changed, &mut records));
			}
			// A list: of all its parts, whatever the outputs' next position.
			let Some(below) = unit.below() else {
				continue;
			};
			let parts: Vec<Hash> = unit
				.parts(0)
				.map(|index| {
					let base = index << below;
					let one = [(base + u128::from(rng.next()) % (1 << below), record(index))];
					tree.records_hash(base, below, &one)
				})
				.collect();
			assert_eq!(parts.len(), LIST);
			let hash = tree.list_hash(below, unit.height, &parts);
			put_list(&parts, &mut bytes);
			for next in [0, 1, u64::MAX] {
				assert!(take_list(&tree, unit, next, &hash, &bytes, &mut hashes));
				assert_eq!(hashes, parts);
			}
			assert!(!take_list(
				&tree,
				unit,
				0,
				&hash,
				&bytes[..bytes.len() - 32],
				&mut hashes
			));
			assert!(!take_list(&tree, unit, 0, &[7; 32], &bytes, &mut hashes));
		}
		// No more than a piece of the names has room for, though the part
		// has more places.
		let at = named(13, 0);
		let over: Vec<(u128, Held)> = (0..=PIECE_NAMES as u128).map(|p| (p, record(p))).collect();
		put_piece::<Names>(at, &over[..PIECE_NAMES], &mut bytes);
		assert!(read_piece::<Names>(at, 0, &bytes, &mut records));
		let mut longer = vec![PIECE];
		longer.extend(((PIECE_NAMES + 1) as u16).to_le_bytes());
		for (place, held) in &over {
			longer.extend_from_slice(&place.to_le_bytes()[..2]);
			longer.extend_from_slice(held);
		}
		assert!(!read_piece::<Names>(at, 0, &longer, &mut records));
		// Nor a place past the part, which its bytes could say.
		let mut past = vec![PIECE, 1, 0];
		past.extend_from_slice(&(1u16 << 13).to_le_bytes());
		past.extend_from_slice(&record(0));
		assert!(!read_piece::<Names>(at, 0, &past, &mut records));
	}

	#[test]
	#[should_panic]
	fn a_piece_of_the_names_has_no_more_than_one_can() {
		let at = named(13, 0);
		let over: Vec<(u128, Held)> = (0..=PIECE_NAMES as u128).map(|p| (p, record(p))).collect();
		put_piece::<Names>(at, &over, &mut Vec::new());
	}

	/// The slots are one piece while there are no more than a part has places,
	/// and then a list of 64 parts, each a piece: full, as many as a part has.
	#[test]
	fn the_slots_are_a_piece_or_a_list_of_them() {
		let tree = SlotsTree::new();
		let top = Unit::top(Tree::Slots);
		assert_eq!(top.below(), Some(10));
		assert_eq!(top.parts(0), 0..64);
		let mut records = Vec::with_capacity(PIECE_SLOTS);
		let mut hashes = Vec::with_capacity(LIST);
		let kept = |slot: u64| -> Kept { core::array::from_fn(|i| (slot as u8) ^ (i as u8)) };
		let mut bytes = unit_room();
		for (unit, places) in [(top, 0..3000), (top.part(63), 64_512..65_536)] {
			let all: Vec<(u64, Kept)> = places.map(|slot| (slot, kept(slot))).collect();
			for slots in [&all[..0], &all[..1], &all[3..9], &all[..PIECE_SLOTS]] {
				let hash = tree.records_hash(unit.base() as u64, unit.height(), slots);
				put_piece::<Slots>(unit, slots, &mut bytes);
				assert_eq!(bytes.len(), 3 + 78 * slots.len());
				let read = read_unit(&tree, unit, 0, &hash, &bytes, &mut hashes, &mut records);
				assert_eq!(read, Some(Form::Piece));
				assert_eq!(records, slots);
				assert!(piece_holds(&tree, unit, &hash, &records));
				assert!(!piece_holds(&tree, unit, &[7; 32], &records));
			}
			assert_eq!(bytes.len(), Tree::Slots.piece_most());
		}
		// More than a piece has, though there'd be places for them.
		let mut more = vec![PIECE];
		more.extend((PIECE_SLOTS as u16 + 1).to_le_bytes());
		for slot in 0..=PIECE_SLOTS as u64 {
			more.extend_from_slice(&slot.to_le_bytes()[..2]);
			more.extend_from_slice(&kept(slot));
		}
		assert!(!read_piece::<Slots>(top, 0, &more, &mut records));
		// A list, of all 64 parts: whatever the outputs' next position.
		let parts: Vec<Hash> = (0..64).map(|part| [part; 32]).collect();
		put_list(&parts, &mut bytes);
		let hash = (0..6).fold(parts.clone(), |hashes, _| {
			let (pairs, _) = hashes.as_chunks::<2>();
			pairs.iter().map(|[a, b]| Slots::node(a, b)).collect()
		})[0];
		let read = read_unit(&tree, top, 0, &hash, &bytes, &mut hashes, &mut records);
		assert_eq!((read, &hashes), (Some(Form::List), &parts));
		assert!(!take_list(&tree, top, 0, &[7; 32], &bytes, &mut hashes));
		assert!(!take_list(
			&tree,
			top,
			0,
			&hash,
			&bytes[..bytes.len() - 32],
			&mut hashes
		));
		// The lowest part is never one.
		let empty = tree.empty(10);
		assert!(!take_list(
			&tree,
			top.part(0),
			0,
			&empty,
			&[LISTED],
			&mut hashes
		));
	}

	#[test]
	#[should_panic]
	fn a_piece_is_put_in_order() {
		let at = unit(11, 3);
		let (mut records, _) = piece(at, &[1, 2]);
		records.reverse();
		put_piece::<Outputs>(at, &records, &mut Vec::new());
	}

	#[test]
	#[should_panic]
	fn a_piece_is_put_with_its_own() {
		let (records, _) = piece(unit(11, 4), &[1]);
		put_piece::<Outputs>(unit(11, 3), &records, &mut Vec::new());
	}

	#[test]
	#[should_panic(expected = "a unit of the tree")]
	fn a_piece_is_put_in_its_tree() {
		put_piece::<Outputs>(named(13, 0), &[], &mut Vec::new());
	}
}
