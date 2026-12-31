//! Taking the state at a sync point, beside the live one (see "State
//! download" in `docs/protocol.md`).
//!
//! The state being taken is a second set of trees in the same file. They
//! begin as the live ones, with the same roots, so every page is shared and
//! nothing is copied. Checked pieces are put in it a batch a commit, and the live chain goes on meanwhile: neither tree
//! frees a page the other has (see `state_tree::Beside`). What's left to
//! take is where its hashes differ from the lists'.
//!
//! When it's whole, one commit swaps it in: then it's the state, at the
//! point, with no undo records and a past there. What the live state had
//! goes aside: its trees (but for the pages the new ones share), its undo
//! records and its pasts. They're freed a batch at a time by `State::tidy`,
//! never all at once, as is a state given up. No commit does more than a
//! bounded amount, so taking a state never holds up the live chain for long.
//!
//! ```text
//! aside page:
//!    0..8    the point's height, or zeros if no state is being taken
//!    8..40   its block's header's id
//!   40..48   its next position
//!   48..195  the roots of the trees taken: outputs, names, slots (49 each)
//!  195..     `GOING` trees being freed, each (or zeros):
//!              its kind (1: outputs, 2: names, 3: slots, 4: a past's name
//!              hashes) | root (49) | how far it's freed (16) | 1 if it
//!              may share pages with the live tree, or 0 (1)
//!   then     the undo records being freed: their list (16), or zeros |
//!            how many of them are (8)
//! ```

use super::{MAX_CHANGES, MAX_NAMED, Naming, Now, State, read_undo, to_page, write_named};
use crate::domain::Hash;
use crate::error::Error;
use crate::names::{Names, NamesRoot};
use crate::page_file::{Check, Disk, PageFile, PageRef, Transaction};
use crate::past::{NameHashesRoot, PASTS, Past};
use crate::slots::{SLOT, SLOTS_HEIGHT, Slots, SlotsRoot};
use crate::state_tree::{
	Beside, BesideOf, Change, EditOf, FREE_MOST, OUTPUT, Output, Pages, Record, RecordOf, Root,
	RootOf, StateTree, TreeOf, free_most,
};
use crate::state_unit::{
	self, PIECE_NAMES, PIECE_OUTPUTS, PIECE_SLOTS, Sent, Tree, Unit, UnitRoom,
};
use crate::touch;
use std::ops::Range;

/// Trees that can be going at once: the live ones, and their pasts', after a
/// swap.
const GOING: usize = 3 + 4 * PASTS;
const POINT: usize = 8 + 32 + 8 + 3 * Root::SIZE;
const GONE: usize = 1 + Root::SIZE + 16 + 1;
const SIZE: usize = POINT + GOING * GONE + PageRef::SIZE + 8;
/// The most pages a batch of `State::tidy` frees: or as few as a tree's
/// batch may be, if that's more (`free_most`: a names tree, deeper, may
/// need more in the tests).
const TIDY: usize = if cfg!(test) { FREE_MOST } else { 4096 };
const _: () = assert!(cfg!(test) || TIDY >= free_most(crate::name::HEIGHT));
/// The most records `State::clear` takes out at once. (Few in the tests, so
/// that it takes several.)
const CLEAR: usize = if cfg!(test) { 7 } else { MAX_CHANGES };

/// A sync point the state is taken at.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Point {
	/// How many blocks the state has there (never 0).
	pub height: u64,
	/// Its block's header's id.
	pub tip: Hash,
	/// The next position there.
	pub next: u64,
}

/// The state being taken: its point, and its trees so far.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Taken {
	point: Point,
	outputs: Root,
	names: NamesRoot,
	slots: SlotsRoot,
}

/// The root of a tree being freed: of the state's trees, or a past's name
/// hashes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Gone {
	Outputs(Root),
	Names(NamesRoot),
	Slots(SlotsRoot),
	NameHashes(NameHashesRoot),
}

impl Gone {
	/// Its kind, as the aside page has it.
	fn kind(&self) -> u8 {
		match self {
			Self::Outputs(_) => 1,
			Self::Names(_) => 2,
			Self::Slots(_) => 3,
			Self::NameHashes(_) => 4,
		}
	}

	/// Whether it's of the state's tree `tree`.
	fn is_of(&self, tree: Tree) -> bool {
		self.kind() == tree as u8 + 1
	}

	fn root_bytes(&self) -> [u8; Root::SIZE] {
		match self {
			Self::Outputs(root) => root.to_bytes(),
			Self::Names(root) => root.to_bytes(),
			Self::Slots(root) => root.to_bytes(),
			Self::NameHashes(root) => root.to_bytes(),
		}
	}

	/// `None` if there's no such kind.
	fn from_bytes(kind: u8, bytes: &[u8; Root::SIZE]) -> Option<Self> {
		Some(match kind {
			1 => Self::Outputs(Root::from_bytes(bytes)),
			2 => Self::Names(NamesRoot::from_bytes(bytes)),
			3 => Self::Slots(SlotsRoot::from_bytes(bytes)),
			4 => Self::NameHashes(NameHashesRoot::from_bytes(bytes)),
			_ => return None,
		})
	}

	/// Whether there's nothing in it.
	fn is_empty(&self) -> bool {
		self.root_bytes() == [0; Root::SIZE]
	}
}

/// A tree being freed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Going {
	root: Gone,
	/// The parts wholly below it are freed.
	from: u128,
	/// Whether it may share pages with the live tree.
	shared: bool,
}

/// What's aside: a state being taken, and what's being freed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Aside {
	taking: Option<Taken>,
	going: [Option<Going>; GOING],
	/// A list of undo records, and how many of them are freed.
	records: Option<(PageRef, u64)>,
}

impl Aside {
	fn to_bytes(self) -> [u8; SIZE] {
		let mut bytes = [0; SIZE];
		let (point, rest) = bytes.split_at_mut(POINT);
		if let Some(taken) = self.taking {
			let at = taken.point;
			point[..8].copy_from_slice(&at.height.to_le_bytes());
			point[8..40].copy_from_slice(&at.tip);
			point[40..48].copy_from_slice(&at.next.to_le_bytes());
			let (roots, _) = point[48..].as_chunks_mut::<{ Root::SIZE }>();
			roots[0] = taken.outputs.to_bytes();
			roots[1] = taken.names.to_bytes();
			roots[2] = taken.slots.to_bytes();
		}
		let (going, records) = rest.as_chunks_mut::<GONE>();
		for (bytes, going) in going.iter_mut().zip(&self.going) {
			if let Some(going) = going {
				bytes[0] = going.root.kind();
				bytes[1..=Root::SIZE].copy_from_slice(&going.root.root_bytes());
				bytes[1 + Root::SIZE..GONE - 1].copy_from_slice(&going.from.to_le_bytes());
				bytes[GONE - 1] = u8::from(going.shared);
			}
		}
		if let Some((list, done)) = self.records {
			records[..PageRef::SIZE].copy_from_slice(&list.to_bytes());
			records[PageRef::SIZE..].copy_from_slice(&done.to_le_bytes());
		}
		bytes
	}

	/// `None` if it can't be one.
	fn from_bytes(bytes: &[u8]) -> Option<Self> {
		let bytes: &[u8; SIZE] = bytes.try_into().ok()?;
		let (point, rest) = bytes.split_at(POINT);
		let height = u64::from_le_bytes(point[..8].try_into().unwrap());
		let (roots, _) = point[48..].as_chunks::<{ Root::SIZE }>();
		let taking = (height > 0).then(|| Taken {
			point: Point {
				height,
				tip: point[8..40].try_into().unwrap(),
				next: u64::from_le_bytes(point[40..48].try_into().unwrap()),
			},
			outputs: Root::from_bytes(&roots[0]),
			names: NamesRoot::from_bytes(&roots[1]),
			slots: SlotsRoot::from_bytes(&roots[2]),
		});
		let mut aside = Self {
			taking,
			..Self::default()
		};
		let (going, records) = rest.as_chunks::<GONE>();
		for (going, bytes) in aside.going.iter_mut().zip(going) {
			if bytes.iter().all(|b| *b == 0) {
				continue;
			}
			*going = Some(Going {
				root: Gone::from_bytes(bytes[0], bytes[1..=Root::SIZE].try_into().unwrap())?,
				from: u128::from_le_bytes(bytes[1 + Root::SIZE..GONE - 1].try_into().unwrap()),
				shared: bytes[GONE - 1] == 1,
			});
		}
		aside.records = to_page(&records[..PageRef::SIZE]).map(|list| {
			let done = u64::from_le_bytes(records[PageRef::SIZE..].try_into().unwrap());
			(list, done)
		});
		Some(aside)
	}

	/// The aside page at `page`, read with `buf`.
	pub(super) fn read(
		pages: &impl Pages,
		page: PageRef,
		buf: &mut Vec<u8>,
	) -> Result<Self, Error> {
		if page.len() != SIZE {
			return Err(pages.bad_page(page));
		}
		buf.resize(SIZE, 0);
		let bytes = pages.read(page, buf)?;
		Self::from_bytes(bytes).ok_or_else(|| pages.bad_page(page))
	}

	/// Whether anything is being freed.
	fn is_going(&self) -> bool {
		self.going.iter().any(Option::is_some) || self.records.is_some()
	}

	/// The one of `tree` being freed that may share pages with the live one.
	fn shared(&self, tree: Tree) -> Option<&Going> {
		let mut going = self.going.iter().flatten();
		going.find(|going| going.shared && going.root.is_of(tree))
	}
}

/// The outputs' tree beside the live one, that may share its pages: the one
/// being taken, or one being freed.
pub(super) fn beside(aside: &Aside) -> Option<Beside<'_>> {
	if let Some(taken) = &aside.taking {
		return Some(Beside {
			root: &taken.outputs,
			from: 0,
		});
	}
	match aside.shared(Tree::Outputs)? {
		Going {
			root: Gone::Outputs(root),
			from,
			..
		} => Some(Beside {
			root,
			from: *from as u64,
		}),
		_ => unreachable!("of the outputs"),
	}
}

/// The same of the names.
pub(super) fn names_beside(aside: &Aside) -> Option<BesideOf<'_, Names>> {
	if let Some(taken) = &aside.taking {
		return Some(BesideOf {
			root: &taken.names,
			from: 0,
		});
	}
	match aside.shared(Tree::Names)? {
		Going {
			root: Gone::Names(root),
			from,
			..
		} => Some(BesideOf { root, from: *from }),
		_ => unreachable!("of the names"),
	}
}

/// The same of the slots.
pub(super) fn slots_beside(aside: &Aside) -> Option<BesideOf<'_, Slots>> {
	if let Some(taken) = &aside.taking {
		return Some(BesideOf {
			root: &taken.slots,
			from: 0,
		});
	}
	match aside.shared(Tree::Slots)? {
		Going {
			root: Gone::Slots(root),
			from,
			..
		} => Some(BesideOf {
			root,
			from: *from as u64,
		}),
		_ => unreachable!("of the slots"),
	}
}

/// The live tree `root`, beside the one taken.
fn live<S: Sent>(root: &RootOf<S>) -> BesideOf<'_, S> {
	BesideOf {
		root,
		from: S::Key::default(),
	}
}

/// Puts `aside` in place of what's in `now`.
fn put<D: Disk>(txn: &mut Transaction<'_, D>, now: &mut Now, aside: &Aside) -> Result<(), Error> {
	if let Some(page) = now.aside.take() {
		txn.free(page)?;
	}
	if *aside != Aside::default() {
		now.aside = Some(txn.write(&aside.to_bytes())?);
	}
	Ok(())
}

/// Room for taking a state: what the tree taken has in a piece, of the
/// outputs, the names and the slots; and the outputs a piece puts. (The edits
/// are in the state's room, and the names' in its `Naming`, as what a piece
/// puts of the names and the slots is.)
pub(super) struct Room {
	unit: UnitRoom,
	held: Vec<Record>,
	outputs: Vec<Output>,
	held_names: Vec<RecordOf<Names>>,
	held_slots: Vec<RecordOf<Slots>>,
}

impl Room {
	pub(super) fn new() -> Self {
		let mut room = Self {
			unit: UnitRoom::new(),
			held: Vec::with_capacity(PIECE_OUTPUTS + 1),
			outputs: Vec::with_capacity(PIECE_OUTPUTS),
			held_names: Vec::with_capacity(PIECE_NAMES + 1),
			held_slots: Vec::with_capacity(PIECE_SLOTS + 1),
		};
		touch::vec(&mut room.held, (1, [1; OUTPUT]));
		touch::vec(&mut room.outputs, [1; OUTPUT]);
		touch::vec(&mut room.held_names, (1, [1; crate::name::RECORD]));
		touch::vec(&mut room.held_slots, (1, [1; SLOT]));
		room
	}
}

/// The indexes of the parts of the list `unit` in which the tree at `root`
/// differs from `hashes` (as `state_unit::take_list` checked them), to
/// `out`: of all its parts, those past the ones it lists empty at the
/// point. Allocates nothing if `bases`, `ours` and `out` have room for
/// `state_unit::LIST`.
fn differs_in<S: Sent>(
	(tree, file, root): (&TreeOf<S>, &impl Pages, &RootOf<S>),
	unit: Unit,
	hashes: &[Hash],
	(bases, ours): (&mut Vec<S::Key>, &mut Vec<Hash>),
	out: &mut Vec<u128>,
) -> Result<(), Error> {
	let below = unit.below().expect("a list");
	let all = unit.parts(u64::MAX);
	bases.clear();
	bases.extend(
		all.clone()
			.map(|index| state_unit::key::<S>(index << below)),
	);
	ours.clear();
	tree.part_hashes(file, root, below, bases, ours)?;
	let empty = tree.empty(below);
	out.clear();
	for ((index, ours), i) in all.zip(ours.iter()).zip(0..) {
		if *ours != *hashes.get(i).unwrap_or(&empty) {
			out.push(index);
		}
	}
	Ok(())
}

/// Whether the tree at `root` has more records in the part of `unit` than a
/// piece can. Reads no more than that many.
fn crowded_in<S: Sent>(
	(tree, file, root): (&TreeOf<S>, &impl Pages, &RootOf<S>),
	unit: Unit,
) -> Result<bool, Error> {
	let mut count = 0;
	tree.range_with(file, root, unit.span_of::<S>(), &mut |_| {
		count += 1;
		count <= unit.piece()
	})?;
	Ok(count > unit.piece())
}

/// Puts the piece `unit` with `records` in the tree taken at `root`, beside
/// the live one `live`, in place of what it has there: its root after. What
/// it has there is no more than a piece can (`crowded_in`).
#[allow(clippy::type_complexity)]
fn put_in<D: Disk, S: Sent>(
	(tree, txn): (&TreeOf<S>, &mut Transaction<'_, D>),
	(root, live): (RootOf<S>, BesideOf<'_, S>),
	(unit, records): (Unit, &[RecordOf<S>]),
	(held, edits, values): (
		&mut Vec<RecordOf<S>>,
		&mut Vec<EditOf<S::Key>>,
		&mut Vec<S::Value>,
	),
) -> Result<RootOf<S>, Error> {
	let mut root = root;
	held.clear();
	// What the batch put before it is seen: but it's of other places.
	tree.range_with(txn, &root, unit.span_of::<S>(), &mut |record| {
		held.push(*record);
		held.len() <= unit.piece()
	})?;
	assert!(held.len() <= unit.piece(), "not crowded");
	let mut ignore = |_: &mut Transaction<D>, _, _: &S::Value| Ok(());
	// What it has that isn't so goes, and then what it hasn't comes.
	let held = held.as_slice();
	for (from, to, add) in [(held, records, false), (records, held, true)] {
		edits.clear();
		values.clear();
		for record in from {
			if to
				.binary_search_by_key(&record.0, |r| r.0)
				.is_ok_and(|i| to[i] == *record)
			{
				continue;
			}
			let change = match add {
				true => Change::Add(values.len() as u32),
				false => Change::Remove,
			};
			edits.push(EditOf {
				position: record.0,
				change,
			});
			values.push(record.1);
		}
		if !edits.is_empty() {
			root = tree.update_beside(txn, (&root, live), edits, values, &mut ignore)?;
		}
	}
	Ok(root)
}

/// Empties a batch of the part of `unit` in the tree taken at `root`,
/// beside the live one `live`, at most `most` records (and `edits` has room
/// for as many): its root after, and whether it's empty now.
fn clear_in<D: Disk, S: Sent>(
	(tree, txn): (&TreeOf<S>, &mut Transaction<'_, D>),
	(root, live): (RootOf<S>, BesideOf<'_, S>),
	unit: Unit,
	(edits, most): (&mut Vec<EditOf<S::Key>>, usize),
) -> Result<(RootOf<S>, bool), Error> {
	edits.clear();
	tree.range_with(txn, &root, unit.span_of::<S>(), &mut |record| {
		edits.push(EditOf {
			position: record.0,
			change: Change::Remove,
		});
		edits.len() < most
	})?;
	if edits.is_empty() {
		return Ok((root, true));
	}
	let mut ignore = |_: &mut Transaction<D>, _, _: &S::Value| Ok(());
	let root = tree.update_beside(txn, (&root, live), edits, &[], &mut ignore)?;
	Ok((root, edits.len() < most))
}

impl<D: Disk> State<D> {
	/// Whether a state can be taken: when nothing is being freed (see
	/// `tidy`). (Nothing is while one's being taken: one's begun only then,
	/// and what goes, goes when it's swapped in or given up.)
	pub fn can_take(&self) -> bool {
		!self.aside.is_going()
	}

	/// The point a state is being taken at, if one is, and the hash of what's
	/// taken so far (of its three trees, as a header's state is).
	pub fn taking(&self) -> Option<(Point, Hash)> {
		let taken = self.aside.taking?;
		Some((taken.point, self.taken_hash(&taken)))
	}

	/// The hash of the state `taken`.
	fn taken_hash(&self, taken: &Taken) -> Hash {
		let naming = &self.naming;
		crate::reach::state_of(
			&self.tree.hash(&taken.outputs),
			&naming.names_tree.hash(&taken.names),
			&naming.slots_tree.hash(&taken.slots),
		)
	}

	/// Takes the state at `point`, beside the live one: from what the live
	/// state has, or what's taken so far, for another point. Only when
	/// `can_take`.
	pub fn take(&mut self, point: Point) -> Result<(), Error> {
		assert!(point.height > 0 && self.can_take());
		let taken = self.aside.taking.unwrap_or(Taken {
			point,
			outputs: self.now.tree,
			names: self.now.names,
			slots: self.now.slots,
		});
		let mut aside = self.aside;
		aside.taking = Some(Taken { point, ..taken });
		self.commit_aside(aside)
	}

	/// Of the parts of the list `unit` at the point being taken (with
	/// `hashes`, as `state_unit::take_list` checked them), the indexes of
	/// those in which the state taken differs, to `out`: of all its parts,
	/// those past the ones it lists empty at the point. Allocates nothing if
	/// `out` has room for `state_unit::LIST`.
	pub fn differs(
		&mut self,
		unit: Unit,
		hashes: &[Hash],
		out: &mut Vec<u128>,
	) -> Result<(), Error> {
		let taken = self.aside.taking.expect("a state being taken");
		let file = &self.file;
		let UnitRoom {
			bases,
			name_bases,
			hashes: ours,
			..
		} = &mut self.taking.unit;
		match unit.tree() {
			Tree::Outputs => {
				let tree = (&self.tree, file, &taken.outputs);
				differs_in(tree, unit, hashes, (bases, ours), out)
			}
			Tree::Names => {
				let tree = (&self.naming.names_tree, file, &taken.names);
				differs_in(tree, unit, hashes, (name_bases, ours), out)
			}
			Tree::Slots => {
				let tree = (&self.naming.slots_tree, file, &taken.slots);
				differs_in(tree, unit, hashes, (bases, ours), out)
			}
		}
	}

	/// Whether the state taken has more records in the part of `unit` than a
	/// piece can: then it's emptied (`clear`) before the piece is put, as
	/// `put_pieces` reads what's there. Reads no more than that many.
	pub fn crowded(&self, unit: Unit) -> Result<bool, Error> {
		let taken = self.aside.taking.expect("a state being taken");
		let file = &self.file;
		match unit.tree() {
			Tree::Outputs => crowded_in((&self.tree, file, &taken.outputs), unit),
			Tree::Names => crowded_in((&self.naming.names_tree, file, &taken.names), unit),
			Tree::Slots => crowded_in((&self.naming.slots_tree, file, &taken.slots), unit),
		}
	}

	/// How many outputs the state taken has in the part of `unit`, of their tree.
	#[cfg(test)]
	pub(crate) fn taken_in(&self, unit: Unit) -> usize {
		let taken = self.aside.taking.expect("a state being taken");
		let mut count = 0;
		let mut add = |_: &Record| {
			count += 1;
			true
		};
		let span = unit.span_of::<crate::state_tree::Outputs>();
		(self.tree)
			.range_with(&self.file, &taken.outputs, span, &mut add)
			.unwrap();
		count
	}

	/// Puts the piece `unit`, with `records` (as `state_unit::take_piece`
	/// checked them), in the state taken, in place of what it has there. In a
	/// commit of its own. Allocates nothing.
	pub fn put_piece(&mut self, unit: Unit, records: &[Record]) -> Result<(), Error> {
		self.put_pieces(&[(unit, 0..records.len())], (records, &[], &[]))
	}

	/// Puts each piece of `pieces`, its records the range it gives of
	/// `records` if it's of the outputs, of `names` if it's of the names, of
	/// `slots` if of the slots (as `state_unit::take_piece` checked them), in
	/// the state taken, in place of what it has there: all in one commit, so a
	/// disk's syncs are a batch's, not a piece's. No piece twice, and none
	/// where the state taken is `crowded`. Allocates nothing.
	pub fn put_pieces(
		&mut self,
		pieces: &[(Unit, Range<usize>)],
		(records, names, slots): (&[Record], &[RecordOf<Names>], &[RecordOf<Slots>]),
	) -> Result<(), Error> {
		let mut taken = self.aside.taking.expect("a state being taken");
		let mut now = self.now;
		let mut txn = self.file.begin()?;
		let room = &mut self.taking;
		let naming = &mut self.naming;
		for (k, (unit, range)) in pieces.iter().enumerate() {
			assert!(pieces[..k].iter().all(|(u, _)| u != unit), "once");
			match unit.tree() {
				Tree::Outputs => {
					taken.outputs = put_in(
						(&self.tree, &mut txn),
						(taken.outputs, live(&now.tree)),
						(*unit, &records[range.clone()]),
						(&mut room.held, &mut self.edits, &mut room.outputs),
					)?;
				}
				Tree::Names => {
					taken.names = put_in(
						(&naming.names_tree, &mut txn),
						(taken.names, live(&now.names)),
						(*unit, &names[range.clone()]),
						(&mut room.held_names, &mut naming.edits, &mut naming.records),
					)?;
				}
				Tree::Slots => {
					taken.slots = put_in(
						(&naming.slots_tree, &mut txn),
						(taken.slots, live(&now.slots)),
						(*unit, &slots[range.clone()]),
						(&mut room.held_slots, &mut self.edits, &mut naming.kept),
					)?;
				}
			}
		}
		let mut aside = self.aside;
		aside.taking = Some(taken);
		put(&mut txn, &mut now, &aside)?;
		txn.commit(&now.to_bytes())?;
		self.now = now;
		self.aside = aside;
		Ok(())
	}

	/// Empties the part of `unit` in the state taken, as it is at the point: a
	/// batch of records, in a commit of its own. Whether it's empty now.
	/// Allocates nothing.
	pub fn clear(&mut self, unit: Unit) -> Result<bool, Error> {
		let mut taken = self.aside.taking.expect("a state being taken");
		let mut now = self.now;
		let mut txn = self.file.begin()?;
		let cleared = match unit.tree() {
			Tree::Outputs => {
				let tree = (&self.tree, &mut txn);
				let edits = (&mut self.edits, CLEAR);
				let (root, cleared) =
					clear_in(tree, (taken.outputs, live(&now.tree)), unit, edits)?;
				let changed = root != taken.outputs;
				taken.outputs = root;
				(cleared, changed)
			}
			Tree::Slots => {
				let tree = (&self.naming.slots_tree, &mut txn);
				let edits = (&mut self.edits, CLEAR);
				let (root, cleared) = clear_in(tree, (taken.slots, live(&now.slots)), unit, edits)?;
				let changed = root != taken.slots;
				taken.slots = root;
				(cleared, changed)
			}
			Tree::Names => {
				let naming = &mut self.naming;
				let tree = (&naming.names_tree, &mut txn);
				let edits = (&mut naming.edits, CLEAR.min(MAX_NAMED));
				let (root, cleared) = clear_in(tree, (taken.names, live(&now.names)), unit, edits)?;
				let changed = root != taken.names;
				taken.names = root;
				(cleared, changed)
			}
		};
		if let (true, false) = cleared {
			// Nothing to commit.
			return Ok(true);
		}
		let mut aside = self.aside;
		aside.taking = Some(taken);
		put(&mut txn, &mut now, &aside)?;
		txn.commit(&now.to_bytes())?;
		self.now = now;
		self.aside = aside;
		Ok(cleared.0)
	}

	/// Swaps in the state taken, if it's whole: if its hash is `state`, the
	/// one the point's header has. Then it's the state, at the point, with no
	/// undo records and a past there; what the state had goes aside, to be
	/// freed (see `tidy`). One commit. Whether it was whole.
	pub fn swap(&mut self, state: &Hash) -> Result<bool, Error> {
		let taken = self.aside.taking.expect("a state being taken");
		if self.taken_hash(&taken) != *state {
			return Ok(false);
		}
		// Nothing was going when the state began to be taken, and nothing
		// went since.
		assert!(!self.aside.is_going());
		let before = self.now;
		let mut now = before;
		let mut aside = Aside {
			records: now.list.map(|list| (list, 0)),
			..Aside::default()
		};
		let going = |root: Gone, shared: bool| Going {
			root,
			from: 0,
			shared,
		};
		let live = [
			going(Gone::Outputs(now.tree), true),
			going(Gone::Names(now.names), true),
			going(Gone::Slots(now.slots), true),
		];
		let mut txn = self.file.begin()?;
		let pasts = now.pasts.iter().flatten();
		let kept = pasts.flat_map(|past| {
			[
				going(Gone::Outputs(past.spent), false),
				going(Gone::Outputs(past.hashes), false),
				going(Gone::Names(past.named.names), false),
				going(Gone::NameHashes(past.named.hashes), false),
			]
		});
		let all = live
			.into_iter()
			.chain(kept)
			.filter(|going| !going.root.is_empty());
		let mut slots = aside.going.iter_mut();
		for going in all {
			*slots.next().expect("room for each") = Some(going);
		}
		for past in now.pasts.iter().flatten() {
			for page in past.named.slot_pages() {
				txn.free(page)?;
			}
		}
		let point = taken.point;
		now.tree = taken.outputs;
		now.names = taken.names;
		now.slots = taken.slots;
		now.next = point.next;
		now.blocks = point.height;
		now.tip = point.tip;
		now.list = None;
		now.pasts = [None; PASTS];
		let mut past = Past::at(point.height, point.tip, point.next);
		past.named = self.naming.named_at(&mut txn, &now.names, &now.slots)?;
		now.pasts[0] = Some(past);
		write_named(&mut txn, &before, &mut now)?;
		put(&mut txn, &mut now, &aside)?;
		txn.commit(&now.to_bytes())?;
		self.now = now;
		self.aside = aside;
		self.records.clear();
		Ok(true)
	}

	/// Gives up the state being taken: it goes, a batch at a time (see
	/// `tidy`).
	pub fn give_up(&mut self) -> Result<(), Error> {
		let taken = self.aside.taking.expect("a state being taken");
		let mut aside = self.aside;
		aside.taking = None;
		let gone = [
			(Gone::Outputs(taken.outputs), true),
			(Gone::Names(taken.names), true),
			(Gone::Slots(taken.slots), true),
		];
		let mut slots = aside.going.iter_mut();
		for (root, shared) in gone.into_iter().filter(|(root, _)| !root.is_empty()) {
			*slots.next().expect("room") = Some(Going {
				root,
				from: 0,
				shared,
			});
		}
		self.commit_aside(aside)
	}

	/// Frees a batch of what's going, in a commit of its own: at most a few
	/// thousand pages, or one block's undo record. Whether there's more.
	pub fn tidy(&mut self) -> Result<bool, Error> {
		if !self.aside.is_going() {
			return Ok(false);
		}
		let mut now = self.now;
		let mut aside = self.aside;
		let mut txn = self.file.begin()?;
		if let Some((list, done)) = &mut aside.records {
			// A record at a time: each is a block's, and is read to be freed.
			self.page.resize(list.len(), 0);
			let records = txn.read(*list, &mut self.page)?;
			let (records, _) = records.as_chunks::<{ PageRef::SIZE }>();
			let count = records.len() as u64;
			let Some(first) = records.get(*done as usize) else {
				return Err(txn.bad_page(*list));
			};
			let mut next = Some(PageRef::from_bytes(first));
			while let Some(page) = next {
				let undo = read_undo(&txn, page, &mut self.page)?;
				next = undo.before;
				if let Some(names) = undo.names {
					txn.free(names)?;
				}
				txn.free(page)?;
			}
			*done += 1;
			if *done >= count {
				txn.free(*list)?;
				aside.records = None;
			}
		} else {
			let slot = aside.going.iter_mut().find(|slot| slot.is_some()).unwrap();
			let going = slot.as_mut().unwrap();
			let height = match going.root {
				Gone::Outputs(_) => crate::state_tree::HEIGHT,
				Gone::Slots(_) => SLOTS_HEIGHT,
				Gone::Names(_) | Gone::NameHashes(_) => crate::name::HEIGHT,
			};
			let mut budget = TIDY.max(free_most(height));
			let shared = going.shared;
			let done = match going.root {
				Gone::Outputs(root) => {
					let beside = shared.then(|| live(&now.tree));
					let mut from = going.from as u64;
					let done =
						(self.tree).free_some(&mut txn, (&root, beside), &mut from, &mut budget)?;
					going.from = u128::from(from);
					done
				}
				Gone::Names(root) => {
					let beside = shared.then(|| live(&now.names));
					let tree = &self.naming.names_tree;
					tree.free_some(&mut txn, (&root, beside), &mut going.from, &mut budget)?
				}
				Gone::Slots(root) => {
					let beside = shared.then(|| live(&now.slots));
					let tree = &self.naming.slots_tree;
					let mut from = going.from as u64;
					let done = tree.free_some(&mut txn, (&root, beside), &mut from, &mut budget)?;
					going.from = u128::from(from);
					done
				}
				Gone::NameHashes(root) => {
					assert!(!shared, "a past's");
					let tree = &self.naming.hashes_tree;
					tree.free_some(&mut txn, (&root, None), &mut going.from, &mut budget)?
				}
			};
			if done {
				*slot = None;
			}
		}
		put(&mut txn, &mut now, &aside)?;
		txn.commit(&now.to_bytes())?;
		self.now = now;
		self.aside = aside;
		Ok(aside.is_going())
	}

	/// Commits `aside`, with nothing else changed.
	fn commit_aside(&mut self, aside: Aside) -> Result<(), Error> {
		let mut now = self.now;
		let mut txn = self.file.begin()?;
		put(&mut txn, &mut now, &aside)?;
		txn.commit(&now.to_bytes())?;
		self.now = now;
		self.aside = aside;
		Ok(())
	}
}

/// Marks what's aside for a check of the page file, as `State::check` does
/// the rest, and checks the trees taken as it does the live ones.
pub(super) fn check<D: Disk>(
	(tree, naming, file): (&StateTree, &Naming, &PageFile<D>),
	(now, aside): (&Now, &Aside),
	check: &mut Check<'_, D>,
	buf: &mut Vec<u8>,
	all: bool,
) -> Result<(), Error> {
	if let Some(page) = now.aside {
		check.mark(page)?;
	}
	let (names, slots) = (&naming.names_tree, &naming.slots_tree);
	if let Some(taken) = &aside.taking {
		tree.check_beside(file, (&taken.outputs, live(&now.tree)), check, all)?;
		names.check_beside(file, (&taken.names, live(&now.names)), check, all)?;
		slots.check_beside(file, (&taken.slots, live(&now.slots)), check, all)?;
	}
	for going in aside.going.iter().flatten() {
		match going.root {
			Gone::Outputs(root) => {
				let beside = going.shared.then(|| live(&now.tree));
				tree.mark_left(file, (&root, beside), going.from as u64, check)?;
			}
			Gone::Names(root) => {
				let beside = going.shared.then(|| live(&now.names));
				names.mark_left(file, (&root, beside), going.from, check)?;
			}
			Gone::Slots(root) => {
				let beside = going.shared.then(|| live(&now.slots));
				slots.mark_left(file, (&root, beside), going.from as u64, check)?;
			}
			Gone::NameHashes(root) => {
				let hashes = &naming.hashes_tree;
				hashes.mark_left(file, (&root, None), going.from, check)?;
			}
		}
	}
	if let Some((list, done)) = aside.records {
		check.mark(list)?;
		let count = (list.len() / PageRef::SIZE) as u64;
		for i in done..count {
			// (The list is read again for each, since its room is the
			// records'.)
			buf.resize(list.len(), 0);
			let (records, _) = file.read(list, buf)?.as_chunks::<{ PageRef::SIZE }>();
			let mut next = Some(PageRef::from_bytes(&records[i as usize]));
			while let Some(page) = next {
				check.mark(page)?;
				let undo = read_undo(file, page, buf)?;
				if let Some(names) = undo.names {
					check.mark(names)?;
				}
				next = undo.before;
			}
		}
	}
	Ok(())
}

#[cfg(test)]
mod tests {
	use super::super::tests::{Expected, assert_is, load};
	use super::*;
	use crate::error::Code;
	use crate::page_file::tests::{Fault, SimDisk};
	use crate::slots::SlotsTree;
	use crate::state_tree::Outputs;
	use crate::state_tree::tests::{Model, empty_hashes, output, simple_hash};
	use crate::state_unit::LIST;
	use crate::test_support::{FuzzRng, allocations_during, temp_dir};
	use std::fs;

	/// The point of a test chain's state: as a test block's, its id is its
	/// state's hash.
	fn point_of(expected: &Expected, height: u64) -> Point {
		Point {
			height,
			tip: expected.hash(),
			next: expected.next,
		}
	}

	/// Puts the slots `at` the point in the state being taken: few enough for
	/// one piece.
	fn take_slots<D: Disk>(
		state: &mut State<D>,
		at: &Expected,
		between: &mut dyn FnMut(&mut State<D>),
		allocated: &mut usize,
	) {
		let slots = crate::slots::tests::records_of(&at.firsts);
		let piece = [(Unit::top(Tree::Slots), 0..slots.len())];
		*allocated += allocations_during(|| {
			state.put_pieces(&piece, (&[], &[], &slots)).unwrap();
		});
		between(state);
	}

	/// Takes the state `at` the point being taken, from the top down, as a
	/// node does: each unit as it's sent, a piece if it has no more outputs
	/// than one can, else a list (from `at`) compared with what's taken, and
	/// each part that differs fetched or emptied. A piece where what's taken
	/// has more than one can is emptied first. `between` is called after
	/// each commit. How many pieces it put. `allocated` counts what the
	/// state's calls allocate.
	fn take_from<D: Disk>(
		state: &mut State<D>,
		at: &Expected,
		between: &mut dyn FnMut(&mut State<D>),
		allocated: &mut usize,
	) -> usize {
		take_slots(state, at, between, allocated);
		let empty = empty_hashes();
		let top = simple_hash(0, Unit::TOP.height(), &at.model, &empty);
		let mut units = vec![(Unit::TOP, top)];
		let mut pieces = 0;
		let mut differ = Vec::with_capacity(LIST);
		let clear = |state: &mut State<D>, unit, between: &mut dyn FnMut(&mut State<D>)| {
			let mut allocated = 0;
			let mut cleared = false;
			while !cleared {
				allocated += allocations_during(|| cleared = state.clear(unit).unwrap());
				between(state);
			}
			allocated
		};
		while let Some((unit, hash)) = units.pop() {
			if hash == empty[unit.height() as usize] {
				*allocated += clear(state, unit, between);
				continue;
			}
			let count = at.model.range(unit.span_of::<Outputs>()).count();
			let Some(below) = unit.below().filter(|_| count > PIECE_OUTPUTS) else {
				let mut crowded = false;
				*allocated += allocations_during(|| crowded = state.crowded(unit).unwrap());
				if crowded {
					*allocated += clear(state, unit, between);
				}
				let records: Vec<Record> = at
					.model
					.range(unit.span_of::<Outputs>())
					.map(|(p, o)| (*p, *o))
					.collect();
				*allocated += allocations_during(|| state.put_piece(unit, &records).unwrap());
				pieces += 1;
				between(state);
				continue;
			};
			let parts = unit.parts(at.next);
			let hashes: Vec<Hash> = parts
				.clone()
				.map(|i| simple_hash((i << below) as u64, below, &at.model, &empty))
				.collect();
			*allocated += allocations_during(|| {
				state.differs(unit, &hashes, &mut differ).unwrap();
			});
			for index in differ.clone() {
				let i = (index - parts.start) as usize;
				let hash = hashes.get(i).copied().unwrap_or(empty[below as usize]);
				units.push((unit.part(index), hash));
			}
		}
		pieces
	}

	/// A chain of `blocks` blocks after `from`, by `rng`.
	fn chain(
		from: &Expected,
		blocks: usize,
		rng: &mut FuzzRng,
	) -> Vec<(super::super::tests::Block, Expected)> {
		let mut chain = Vec::new();
		let mut at = from.clone();
		for _ in 0..blocks {
			let (block, after) = at.block(rng);
			chain.push((block, after.clone()));
			at = after;
		}
		chain
	}

	/// The state at another chain's point is taken while the live chain goes
	/// on, blocks applied and undone; each tree
	/// stays as it should be. Then it's swapped in, and what went is freed a
	/// batch at a time, with blocks applied between.
	#[test]
	fn a_state_is_taken_beside_the_live_one() {
		for seed in 0..3 {
			let mut rng = FuzzRng::new(seed);
			let mut state = load(SimDisk::new(), 4);
			let start = Expected::default();
			let ours = chain(&start, 8, &mut rng);
			for (block, _) in &ours[..6] {
				state.apply(block.verified()).unwrap();
			}
			// Another chain, from our second block, with outputs.
			let at = loop {
				let theirs = chain(&ours[1].1, 4, &mut rng);
				if !theirs[3].1.model.is_empty() {
					break theirs[3].1.clone();
				}
			};
			let point = point_of(&at, 6);
			state.take(point).unwrap();
			let mut blocks = 6;
			let mut between = |state: &mut State<SimDisk>| {
				match rng.below(6) {
					0 if blocks < 8 => {
						state.apply(ours[blocks].0.verified()).unwrap();
						blocks += 1;
					}
					1 if blocks > 4 => {
						state.undo().unwrap();
						blocks -= 1;
					}
					_ => {}
				}
				let live = &ours[blocks - 1].1;
				assert_is(state, live, blocks as u64);
				assert_eq!(state.taking().unwrap().0, point);
			};
			let pieces = take_from(&mut state, &at, &mut between, &mut 0);
			assert!(pieces > 0);
			assert_eq!(state.taking().unwrap().1, at.hash());
			// Taken: nothing more differs, but the top, if a piece, is put
			// again as it is.
			let small = at.model.len() <= PIECE_OUTPUTS;
			let again = take_from(&mut state, &at, &mut |_| {}, &mut 0);
			assert_eq!(again, usize::from(small));
			assert_eq!(state.taking().unwrap().1, at.hash());
			assert!(!state.swap(&[3; 32]).unwrap());
			assert!(state.swap(&at.hash()).unwrap());
			assert!(state.taking().is_none());
			assert_is(&mut state, &at, 6);
			assert_eq!(state.undoable(), 0);
			assert_eq!(*state.undo().unwrap_err().code(), Code::NothingToUndo);
			let pasts: Vec<_> = state.pasts().map(|past| (past.height, past.tip)).collect();
			assert_eq!(pasts, [(6, point.tip)]);
			assert!(!state.can_take());
			// What went is freed, with the chain going on between.
			let mut after = at.clone();
			let mut tidied = 0;
			while state.tidy().unwrap() {
				tidied += 1;
				if rng.one_in(3) {
					let (block, next) = after.block(&mut rng);
					state.apply(block.verified()).unwrap();
					after = next;
				}
				if rng.one_in(4) {
					state = load(state.into_disk(), 4);
				}
				state.check(true).unwrap();
			}
			assert!(tidied >= 2, "{tidied}");
			assert!(state.can_take());
			assert_eq!(state.hash(), after.hash());
			state.check(true).unwrap();
		}
	}

	/// A state being taken goes on toward a new point: what's there that's
	/// the same stays.
	#[test]
	fn a_state_taken_can_be_for_another_point() {
		let mut rng = FuzzRng::new(4);
		let mut state = load(SimDisk::new(), 4);
		let ours = chain(&Expected::default(), 3, &mut rng);
		for (block, _) in &ours {
			state.apply(block.verified()).unwrap();
		}
		let theirs = chain(&ours[0].1, 6, &mut rng);
		let first = theirs[2].1.clone();
		state.take(point_of(&first, 4)).unwrap();
		take_from(&mut state, &first, &mut |_| {}, &mut 0);
		assert_eq!(state.taking().unwrap().1, first.hash());
		let mut state = load(state.into_disk(), 4);
		assert_eq!(state.taking().unwrap(), (point_of(&first, 4), first.hash()));
		// The next point, further on.
		let later = theirs[5].1.clone();
		state.take(point_of(&later, 7)).unwrap();
		take_from(&mut state, &later, &mut |_| {}, &mut 0);
		assert_eq!(state.taking().unwrap().1, later.hash());
		assert!(state.swap(&later.hash()).unwrap());
		assert_is(&mut state, &later, 7);
		while state.tidy().unwrap() {}
		state.check(true).unwrap();
	}

	/// A state given up goes, a batch at a time, and the live one is as it
	/// was.
	#[test]
	fn a_state_given_up_goes() {
		let mut rng = FuzzRng::new(5);
		let mut state = load(SimDisk::new(), 4);
		let ours = chain(&Expected::default(), 4, &mut rng);
		for (block, _) in &ours {
			state.apply(block.verified()).unwrap();
		}
		let theirs = chain(&ours[0].1, 5, &mut rng);
		let at = theirs[4].1.clone();
		state.take(point_of(&at, 6)).unwrap();
		take_from(&mut state, &at, &mut |_| {}, &mut 0);
		state.give_up().unwrap();
		assert!(state.taking().is_none() && !state.can_take());
		while state.tidy().unwrap() {
			assert_is(&mut state, &ours[3].1, 4);
		}
		assert!(state.can_take());
		assert_is(&mut state, &ours[3].1, 4);
		// And can be taken again.
		state.take(point_of(&at, 6)).unwrap();
		take_from(&mut state, &at, &mut |_| {}, &mut 0);
		assert!(state.swap(&at.hash()).unwrap());
		assert_is(&mut state, &at, 6);
	}

	/// `count` outputs, the `i`th at `i`, filled in at once.
	fn filled(state: &mut State<SimDisk>, count: u64) -> Expected {
		let outputs: Vec<Output> = (0..count).map(output).collect();
		state
			.fill(count, |i| i, |i| outputs[i as usize % outputs.len()])
			.unwrap();
		Expected {
			next: count,
			model: (0..count).map(|i| (i, output(i))).collect(),
			firsts: vec![],
		}
	}

	/// A point with fewer outputs than the live state: what the live state
	/// has past the point's last goes, whole parts at a time.
	#[test]
	fn a_point_behind_the_live_state_is_taken() {
		let mut rng = FuzzRng::new(8);
		let mut state = load(SimDisk::new(), 4);
		let at = filled(&mut state, PIECE_OUTPUTS as u64);
		let mut live = at.clone();
		while live.next < 2 * PIECE_OUTPUTS as u64 + 10 {
			let (block, after) = live.block(&mut rng);
			state.apply(block.verified()).unwrap();
			live = after;
		}
		state.take(point_of(&at, 1)).unwrap();
		take_from(&mut state, &at, &mut |_| {}, &mut 0);
		assert!(state.swap(&at.hash()).unwrap());
		assert_is(&mut state, &at, 1);
		while state.tidy().unwrap() {}
		state.check(true).unwrap();
	}

	/// A point whose top is a piece, where what's taken has more than one
	/// can: emptied first, allocating nothing. As many as a piece can have
	/// isn't more.
	#[test]
	fn a_piece_where_more_is_taken_is_emptied_first() {
		let dir = temp_dir("state_crowded");
		let path = dir.join("state.dat");
		super::super::create(&path).unwrap();
		let mut state = super::super::open(&path).unwrap();
		let count = PIECE_OUTPUTS as u64 + 1;
		let outputs: Vec<Output> = (0..count).map(output).collect();
		state.fill(count, |i| i, |i| outputs[i as usize]).unwrap();
		let live = Expected {
			next: count,
			model: (0..count).map(|i| (i, output(i))).collect(),
			firsts: vec![],
		};
		let mut at = live.clone();
		at.model.pop_last();
		at.next -= 1;
		state.take(point_of(&at, 1)).unwrap();
		assert!(state.crowded(Unit::TOP).unwrap());
		assert!(
			state
				.crowded(Unit::new(Tree::Outputs, 17, 0).unwrap())
				.unwrap()
		);
		assert!(
			!state
				.crowded(Unit::new(Tree::Outputs, 11, 0).unwrap())
				.unwrap()
		);
		assert!(
			!state
				.crowded(Unit::new(Tree::Outputs, 11, 1).unwrap())
				.unwrap()
		);
		let mut allocated = 0;
		assert_eq!(take_from(&mut state, &at, &mut |_| {}, &mut allocated), 1);
		assert_eq!(allocated, 0);
		assert!(state.swap(&at.hash()).unwrap());
		assert_eq!(state.hash(), at.hash());
		assert_eq!(state.check(true).unwrap(), PIECE_OUTPUTS as u64);
		while state.tidy().unwrap() {}
		state.take(point_of(&at, 1)).unwrap();
		assert!(!state.crowded(Unit::TOP).unwrap());
		drop(state);
		fs::remove_dir_all(&dir).unwrap();
	}

	/// The block after `at`, spending a few of its outputs.
	fn spending_few(at: &Expected, rng: &mut FuzzRng) -> (super::super::tests::Block, Expected) {
		let positions: Vec<u64> = at.model.keys().copied().collect();
		let mut spent: Vec<u64> = (0..3)
			.map(|_| positions[rng.below(positions.len())])
			.collect();
		spent.sort_unstable();
		spent.dedup();
		at.block_spending(spent, rng)
	}

	/// A large state, and another chain's that differs from it in a few
	/// outputs: few pieces are fetched, and the trees share the rest of their
	/// pages. Each lets go of a page only when the other doesn't have it,
	/// with the live chain going on as the state is taken and as the old one
	/// is freed.
	#[test]
	fn a_large_state_shares_its_pages() {
		shares_its_pages(8);
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_store_a_larger_state_shares_its_pages() {
		shares_its_pages(40);
	}

	/// With a state of `size` pieces.
	fn shares_its_pages(size: u64) {
		let mut rng = FuzzRng::new(9);
		let mut state = load(SimDisk::new(), 4);
		let start = filled(&mut state, size * PIECE_OUTPUTS as u64);
		let mut ours = vec![spending_few(&start, &mut rng)];
		while ours.len() < 8 {
			ours.push(spending_few(&ours.last().unwrap().1, &mut rng));
		}
		for (block, _) in &ours[..4] {
			state.apply(block.verified()).unwrap();
		}
		let mut at = start.clone();
		for _ in 0..3 {
			at = spending_few(&at, &mut rng).1;
		}
		state.take(point_of(&at, 3)).unwrap();
		let mut blocks = 4;
		let mut between = |state: &mut State<SimDisk>| {
			if blocks < 8 {
				state.apply(ours[blocks].0.verified()).unwrap();
				blocks += 1;
			}
		};
		let pieces = take_from(&mut state, &at, &mut between, &mut 0);
		// Each block between the two spends in 3 pieces, at most.
		assert!((1..25).contains(&pieces), "{pieces}");
		assert_is(&mut state, &ours[blocks - 1].1, blocks as u64);
		state.check(true).unwrap();
		assert!(state.swap(&at.hash()).unwrap());
		let mut after = at.clone();
		let mut tidied = 0;
		while state.tidy().unwrap() {
			tidied += 1;
			let (block, next) = spending_few(&after, &mut rng);
			state.apply(block.verified()).unwrap();
			after = next;
			state.check(false).unwrap();
		}
		assert!(tidied >= 10, "{tidied}");
		assert_is(&mut state, &after, 3 + tidied);
		state.check(true).unwrap();
	}

	/// A new node takes a large state, spread over many lists and pieces:
	/// packed, so lists go down to the lowest pieces; far apart, so pieces
	/// are high; and a few close together where there's nothing else, so a
	/// piece is just below the top.
	#[test]
	fn a_new_node_takes_the_whole_state() {
		let mut state = load(SimDisk::new(), 4);
		let position = |i: u64| match i {
			0..5000 => i,
			5000..8000 => (1 << 35) + (i - 5000) * (1 << 22),
			_ => (1 << 36) + (i - 8000) * (1 << 11),
		};
		let model: Model = (0..10_000).map(|i| (position(i), output(i))).collect();
		let at = Expected {
			next: position(9999) + 1,
			model,
			firsts: vec![],
		};
		state.take(point_of(&at, 300)).unwrap();
		let pieces = take_from(&mut state, &at, &mut |_| {}, &mut 0);
		// 3 of the lowest, 24 of 128 outputs of 29, and one of 35.
		assert_eq!(pieces, 3 + 24 + 1);
		assert!(state.swap(&at.hash()).unwrap());
		assert_is(&mut state, &at, 300);
		// It has nothing to free but the empty tree it had.
		assert!(!state.tidy().unwrap());
	}

	/// Taking a state, swapping it in and freeing what went allocate
	/// nothing. (On a file: the simulated disk grows.)
	#[test]
	fn taking_does_not_allocate() {
		let dir = temp_dir("state_take");
		let path = dir.join("state.dat");
		super::super::create(&path).unwrap();
		let mut state = super::super::open(&path).unwrap();
		let mut rng = FuzzRng::new(8);
		let ours = chain(&Expected::default(), 4, &mut rng);
		for (block, _) in &ours {
			state.apply(block.verified()).unwrap();
		}
		let theirs = chain(&ours[0].1, 5, &mut rng);
		let at = theirs[4].1.clone();
		let mut allocated = 0;
		let (point, want) = (point_of(&at, 6), at.hash());
		allocated += allocations_during(|| state.take(point).unwrap());
		// A batch of the first pieces, in one commit, as a node puts them.
		let (mut records, mut batch) = (Vec::new(), Vec::new());
		for index in 0..3 {
			let unit = Unit::new(Tree::Outputs, 11, index).unwrap();
			let from = records.len();
			let piece = unit.span_of::<Outputs>();
			records.extend(at.model.range(piece).map(|(p, o)| (*p, *o)));
			batch.push((unit, from..records.len()));
		}
		assert!(!records.is_empty());
		allocated += allocations_during(|| state.put_pieces(&batch, (&records, &[], &[])).unwrap());
		take_from(&mut state, &at, &mut |_| {}, &mut allocated);
		allocated += allocations_during(|| assert!(state.swap(&want).unwrap()));
		allocated += allocations_during(|| while state.tidy().unwrap() {});
		assert_eq!(allocated, 0);
		assert_eq!(state.hash(), want);
		fs::remove_dir_all(&dir).unwrap();
	}

	/// The power is cut at every write and sync of putting a piece, emptying
	/// a part, swapping and freeing: the state is as before or after, and
	/// goes on from there.
	#[test]
	fn a_power_cut_while_taking_leaves_a_whole_state() {
		let mut rng = FuzzRng::new(6);
		let mut state = load(SimDisk::new(), 4);
		let ours = chain(&Expected::default(), 4, &mut rng);
		for (block, _) in &ours {
			state.apply(block.verified()).unwrap();
		}
		let theirs = chain(&ours[0].1, 5, &mut rng);
		let at = theirs[4].1.clone();
		let point = point_of(&at, 6);
		state.take(point).unwrap();
		let want = at.hash();
		let live = ours[3].1.clone();
		// Each step of taking, one at a time, with a cut at each moment of it.
		let mut steps = 0;
		loop {
			let disk = state.into_disk();
			let mut cut = 0;
			let done;
			(state, done) = loop {
				let mut cut_state = load(disk.clone().with(Fault::PowerCut(cut)), 4);
				cut += 1;
				let result = step(&mut cut_state, &at, &want);
				if let Ok(finished) = result {
					break (cut_state, finished);
				}
				let mut again = load(cut_state.into_disk().after_power_cut(&mut rng, 2, true), 4);
				again.check(true).unwrap();
				let blocks = again.blocks();
				if again.taking().is_some() {
					assert_is(&mut again, &live, 4);
					assert!(again.taking().unwrap().0 == point);
				} else {
					assert_eq!(blocks, 6);
					assert_is(&mut again, &at, 6);
				}
				// And on from there.
				step(&mut again, &at, &want).unwrap();
				again.check(true).unwrap();
			};
			steps += 1;
			if done {
				break;
			}
		}
		assert!(steps > 3, "{steps}");
		assert_is(&mut state, &at, 6);
		state.check(true).unwrap();
	}

	/// Pieces put in one commit come to what each put in its own does; and
	/// a power cut at any moment of that commit leaves
	/// all of them or none.
	#[test]
	fn pieces_put_together_are_as_each_alone_and_all_or_none() {
		let mut rng = FuzzRng::new(8);
		let mut state = load(SimDisk::new(), 4);
		let ours = chain(&Expected::default(), 2, &mut rng);
		for (block, _) in &ours {
			state.apply(block.verified()).unwrap();
		}
		state.take(point_of(&ours[1].1, 2)).unwrap();
		// Three pieces, the first where the state has outputs.
		let (mut records, mut batch) = (Vec::new(), Vec::new());
		for (k, index) in [0u128, 2, 5].into_iter().enumerate() {
			let unit = Unit::new(Tree::Outputs, 11, index).unwrap();
			let from = records.len();
			for j in 0..3 + 7 * k as u64 {
				records.push((unit.base() as u64 + 5 * j, [rng.next() as u8; OUTPUT]));
			}
			batch.push((unit, from..records.len()));
		}
		let before = state.taking().unwrap().1;
		let disk = state.into_disk();
		let mut alone = load(disk.clone(), 4);
		for (unit, range) in &batch {
			alone.put_piece(*unit, &records[range.clone()]).unwrap();
		}
		let after = alone.taking().unwrap().1;
		assert_ne!(before, after);
		let mut together = load(disk.clone(), 4);
		together.put_pieces(&batch, (&records, &[], &[])).unwrap();
		assert_eq!(together.taking().unwrap().1, after);
		together.check(true).unwrap();
		for cut in 0.. {
			let mut cut_state = load(disk.clone().with(Fault::PowerCut(cut)), 4);
			if cut_state.put_pieces(&batch, (&records, &[], &[])).is_ok() {
				assert!(cut > 2, "{cut}");
				break;
			}
			let mut again = load(cut_state.into_disk().after_power_cut(&mut rng, 2, true), 4);
			again.check(true).unwrap();
			let root = again.taking().unwrap().1;
			assert!(root == before || root == after, "{cut}");
		}
	}

	#[test]
	#[should_panic = "once"]
	fn a_piece_is_put_once_a_commit() {
		let mut rng = FuzzRng::new(9);
		let mut state = load(SimDisk::new(), 4);
		let ours = chain(&Expected::default(), 2, &mut rng);
		for (block, _) in &ours {
			state.apply(block.verified()).unwrap();
		}
		state.take(point_of(&ours[1].1, 2)).unwrap();
		let unit = Unit::new(Tree::Outputs, 11, 1).unwrap();
		let records = [(unit.base() as u64, [1; OUTPUT])];
		state
			.put_pieces(&[(unit, 0..1), (unit, 0..1)], (&records, &[], &[]))
			.unwrap();
	}

	/// One step of taking `at`, or of freeing after: whether all's done.
	fn step(state: &mut State<SimDisk>, at: &Expected, want: &Hash) -> Result<bool, Error> {
		if state.taking().is_none() {
			return Ok(!state.tidy()?);
		}
		if state.taking().unwrap().1 == *want {
			state.swap(want)?;
			return Ok(false);
		}
		// The slots, if they differ; or the first piece that does, or part to
		// empty.
		let slots = crate::slots::tests::records_of(&at.firsts);
		let taken = state.aside.taking.unwrap().slots;
		if state.naming.slots_tree.hash(&taken) != crate::slots::tests::root_of(&at.firsts) {
			let piece = [(Unit::top(Tree::Slots), 0..slots.len())];
			state.put_pieces(&piece, (&[], &[], &slots))?;
			return Ok(false);
		}
		let empty = empty_hashes();
		let mut unit = Unit::TOP;
		let mut differ = Vec::with_capacity(LIST);
		loop {
			let below = unit.below().unwrap();
			let hashes: Vec<Hash> = unit
				.parts(at.next)
				.map(|i| simple_hash((i << below) as u64, below, &at.model, &empty))
				.collect();
			state.differs(unit, &hashes, &mut differ)?;
			let index = differ[0];
			let part = unit.part(index);
			let i = (index - unit.parts(at.next).start) as usize;
			if hashes
				.get(i)
				.is_none_or(|hash| *hash == empty[below as usize])
			{
				state.clear(part)?;
				return Ok(false);
			}
			if part.below().is_none() {
				let piece = part.span_of::<Outputs>();
				let records: Vec<Record> = at.model.range(piece).map(|(p, o)| (*p, *o)).collect();
				state.put_piece(part, &records)?;
				return Ok(false);
			}
			unit = part;
		}
	}

	/// The empty hash of the part of `unit`.
	fn empty_of(unit: Unit) -> Hash {
		match unit.tree() {
			Tree::Outputs => StateTree::new().empty(unit.height()),
			Tree::Names => crate::names::NamesTree::new().empty(unit.height()),
			Tree::Slots => SlotsTree::new().empty(unit.height()),
		}
	}

	/// Takes into `state` the state at `past`'s point as `from` serves it,
	/// unit by unit, as a node does, the point's state `point`: the outputs'
	/// top first, then each part that differs, a list or a piece, of the
	/// outputs, the names and the slots. `between` is called after each
	/// commit. How many bytes its calls allocated.
	fn take_served<D: Disk>(
		state: &mut State<D>,
		(from, past, point): (&State<SimDisk>, &Past, Hash),
		between: &mut dyn FnMut(&mut State<D>),
	) -> usize {
		use crate::state_unit::{self, Form, unit_room};
		let (names_tree, slots_tree) = (crate::names::NamesTree::new(), SlotsTree::new());
		let tree = StateTree::new();
		let (mut room, mut out) = (UnitRoom::new(), unit_room());
		let (mut hashes, mut records) = (Vec::with_capacity(LIST), Vec::new());
		let (mut names, mut slots) = (Vec::new(), Vec::new());
		let mut differ = Vec::with_capacity(LIST);
		let mut allocated = 0;
		let header = state_unit::tests::point_header(past.height as u32, past.next, point);
		assert!(
			from.unit(&past.tip, Unit::TOP, &mut room, &mut out)
				.unwrap()
		);
		let top = state_unit::take_top(&tree, &header, &out, &mut hashes, &mut records).unwrap();
		let at = Point {
			height: past.height,
			tip: past.tip,
			next: past.next,
		};
		state.take(at).unwrap();
		let mut todo = vec![
			(Unit::top(Tree::Slots), top.head.slots),
			(Unit::top(Tree::Names), top.head.names),
		];
		let mut first = Some(top);
		loop {
			let (unit, hash, form) = match first.take() {
				Some(top) => (Unit::TOP, top.outputs, Some(top.form)),
				None => match todo.pop() {
					Some((unit, hash)) => (unit, hash, None),
					None => break,
				},
			};
			if hash == empty_of(unit) {
				let mut cleared = false;
				while !cleared {
					allocated += allocations_during(|| cleared = state.clear(unit).unwrap());
					between(state);
				}
				continue;
			}
			let form = match form {
				Some(form) => form,
				None => {
					assert!(from.unit(&past.tip, unit, &mut room, &mut out).unwrap());
					let next = past.next;
					let read = match unit.tree() {
						Tree::Outputs => state_unit::read_unit(
							&tree,
							unit,
							next,
							&hash,
							&out,
							&mut hashes,
							&mut records,
						),
						Tree::Names => state_unit::read_unit(
							&names_tree,
							unit,
							next,
							&hash,
							&out,
							&mut hashes,
							&mut names,
						),
						Tree::Slots => state_unit::read_unit(
							&slots_tree,
							unit,
							next,
							&hash,
							&out,
							&mut hashes,
							&mut slots,
						),
					};
					read.unwrap()
				}
			};
			if form == Form::List {
				allocated +=
					allocations_during(|| state.differs(unit, &hashes, &mut differ).unwrap());
				let first = unit.parts(past.next).start;
				for &index in &differ {
					let hash = hashes.get((index - first) as usize).copied();
					let part = unit.part(index);
					todo.push((part, hash.unwrap_or_else(|| empty_of(part))));
				}
				continue;
			}
			let mut crowded = false;
			allocated += allocations_during(|| crowded = state.crowded(unit).unwrap());
			if crowded {
				todo.push((unit, hash));
				todo.push((unit, empty_of(unit)));
				continue;
			}
			let put = match unit.tree() {
				Tree::Outputs => {
					assert!(state_unit::piece_holds(&tree, unit, &hash, &records));
					[(unit, 0..records.len())]
				}
				Tree::Names => {
					assert!(state_unit::piece_holds(&names_tree, unit, &hash, &names));
					[(unit, 0..names.len())]
				}
				Tree::Slots => {
					assert!(state_unit::piece_holds(&slots_tree, unit, &hash, &slots));
					[(unit, 0..slots.len())]
				}
			};
			let all = (&records[..], &names[..], &slots[..]);
			allocated += allocations_during(|| state.put_pieces(&put, all).unwrap());
			between(state);
		}
		allocated
	}

	/// The names and the slots at a point are taken beside the live ones,
	/// while the live chain goes on, with its own names: each tree stays as
	/// it should be, and what's taken shares the live names' pages. Swapped
	/// in, it's the point's state: it serves what the server did, and the
	/// chain goes on from it as it did there.
	#[test]
	fn names_and_slots_are_taken_beside_the_live_ones() {
		names_taken_beside("state_take_names", 0);
	}

	/// And with as many slots as a week and more of blocks, which are a list
	/// and its pieces; and with all there can be, which go round.
	#[test]
	fn many_slots_are_taken_beside_the_live_ones() {
		names_taken_beside("state_take_slots", 1500);
		names_taken_beside("state_take_all_slots", crate::slots::SLOTS - 4);
	}

	/// With names, of blocks from after the height `from`, a sync point; in
	/// a directory by `name`.
	fn names_taken_beside(name: &str, from: u32) {
		use super::super::tests::{NameChain, fill_names, fill_slots, some_names};
		let mut rng = FuzzRng::new(12);
		// The server's chain: from names of its own, a past every 4 blocks.
		let mut server = load(SimDisk::new(), 64).with_sync_points(4);
		// (The top is a list, its first part too, and the others pieces.)
		let records = some_names(300, crate::state_unit::PIECE_NAMES + 20);
		fill_names(&mut server, &records);
		let mut chain = NameChain::of(&records);
		chain.slots = fill_slots(&mut server, from);
		let (mut blocks, mut forked) = (Vec::new(), None);
		// Its disk after each block.
		let mut disks = Vec::new();
		for _ in 0..10 {
			// Past where ours forks, few names change a block: so most
			// pages are shared when it swaps.
			if blocks.len() == 7 {
				chain.updates = 3;
				forked = Some(chain.clone());
			}
			let block = chain.block(server.blocks() as u32 + 1, &mut rng);
			block.apply(&mut server).unwrap();
			blocks.push(block);
			disks.push(server.file.disk().clone());
		}
		let past = *server.pasts().max_by_key(|past| past.height).unwrap();
		assert_eq!(past.height, u64::from(from) + 8);
		let point = 8;
		// Its state at the point, as it was there.
		let at = load(disks[point - 1].clone(), 64).with_sync_points(4);
		assert_eq!(at.blocks(), past.height);
		let want = at.hash();
		// Ours: the server's chain to just below the point, so most pages
		// are the point's too, and shared; then a fork of its own, going on
		// as it takes the point's. In a file, so what it allocates is its
		// own.
		let dir = temp_dir(name);
		let path = dir.join("state.dat");
		fs::write(&path, disks[7 - 1].bytes()).unwrap();
		let file = crate::page_file::tests::open_file(&path).unwrap();
		let mut state = State::load(file, 64).unwrap().with_sync_points(4);
		assert_eq!(state.blocks(), past.height - 1);
		let mut live = forked.unwrap();
		let mut commits = 0;
		let mut between = |state: &mut State<std::fs::File>| {
			commits += 1;
			if commits % 3 == 0 {
				let block = live.block(state.blocks() as u32 + 1, &mut FuzzRng::new(commits));
				block.apply(state).unwrap();
			}
			if commits % 7 == 0 {
				state.check(true).unwrap();
			}
		};
		let allocated = take_served(&mut state, (&server, &past, want), &mut between);
		assert_eq!(allocated, 0);
		// (Little differs, so few commits: a block of ours among them.)
		assert!(commits >= 3, "{commits}");
		state.check(true).unwrap();
		assert_eq!(state.taking().unwrap().1, want);
		assert!(state.swap(&want).unwrap());
		assert_eq!(state.hash(), want);
		assert_eq!(state.roots(), at.roots());
		state.check(true).unwrap();
		// It serves what the server did there.
		let (mut room, mut out) = (UnitRoom::new(), crate::state_unit::unit_room());
		let mut theirs = crate::state_unit::unit_room();
		for unit in [
			Unit::TOP,
			Unit::top(Tree::Names),
			Unit::new(Tree::Names, 121, 0).unwrap(),
			Unit::new(Tree::Names, 121, 63).unwrap(),
			Unit::top(Tree::Slots),
			Unit::new(Tree::Slots, 10, 0).unwrap(),
			Unit::new(Tree::Slots, 10, 1).unwrap(),
			Unit::new(Tree::Slots, 10, 63).unwrap(),
		] {
			assert!(state.unit(&past.tip, unit, &mut room, &mut out).unwrap());
			assert!(
				server
					.unit(&past.tip, unit, &mut room, &mut theirs)
					.unwrap()
			);
			assert!(out == theirs, "{unit:?}");
		}
		// What went is freed a batch at a time, the chain going on between.
		let mut tidied = 0;
		while state.tidy().unwrap() {
			tidied += 1;
			if tidied % 5 == 0 {
				state.check(true).unwrap();
			}
		}
		state.check(true).unwrap();
		// And the chain goes on from the point as it did there.
		for block in &blocks[point..] {
			block.apply(&mut state).unwrap();
		}
		assert_eq!(state.hash(), server.hash());
		state.check(true).unwrap();
		drop(state);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	#[should_panic]
	fn no_state_is_taken_while_one_goes() {
		let mut rng = FuzzRng::new(7);
		let mut state = load(SimDisk::new(), 4);
		let ours = chain(&Expected::default(), 2, &mut rng);
		for (block, _) in &ours {
			state.apply(block.verified()).unwrap();
		}
		state.take(point_of(&ours[0].1, 1)).unwrap();
		// Something taken, to go.
		let unit = Unit::new(Tree::Outputs, 11, 1).unwrap();
		state.put_piece(unit, &[(1 << 11, [1; OUTPUT])]).unwrap();
		state.give_up().unwrap();
		state.take(point_of(&ours[0].1, 1)).unwrap();
	}

	/// What's taken, which begins as what's live, is emptied, and nothing of
	/// the live one.
	#[test]
	fn what_is_taken_of_the_slots_is_emptied_beside_the_live_ones() {
		let mut rng = FuzzRng::new(13);
		let mut state = load(SimDisk::new(), 4);
		let ours = chain(&Expected::default(), 3, &mut rng);
		for (block, _) in &ours {
			state.apply(block.verified()).unwrap();
		}
		let hash = state.hash();
		state.take(point_of(&ours[1].1, 2)).unwrap();
		let all = Unit::top(Tree::Slots);
		let slots = |state: &State<SimDisk>| {
			let taken = state.aside.taking.unwrap();
			state.naming.slots_tree.hash(&taken.slots)
		};
		let root_of = crate::slots::tests::root_of;
		assert_eq!(slots(&state), root_of(&ours[2].1.firsts));
		assert!(state.clear(all).unwrap());
		assert_eq!(slots(&state), empty_of(all));
		assert_eq!(state.hash(), hash);
		// Nothing there: nothing to commit.
		assert!(state.clear(all).unwrap());
		take_slots(&mut state, &ours[1].1, &mut |_| {}, &mut 0);
		assert_eq!(slots(&state), root_of(&ours[1].1.firsts));
		assert_eq!(state.hash(), hash);
		state.check(true).unwrap();
	}

	/// A state given up with nothing in it leaves nothing to free: another
	/// can be taken at once.
	#[test]
	fn an_empty_state_given_up_leaves_nothing_going() {
		let mut state = load(SimDisk::new(), 4);
		let point = point_of(&Expected::default(), 1);
		state.take(point).unwrap();
		state.give_up().unwrap();
		assert!(state.can_take());
		state.take(point).unwrap();
		state.check(true).unwrap();
	}

	/// What's aside is kept as it is.
	#[test]
	fn what_is_aside_is_kept_as_it_is() {
		let none = Aside::default();
		assert_eq!(Aside::from_bytes(&none.to_bytes()), Some(none));
		let bytes = |n| [n; Root::SIZE];
		let point = Point {
			height: 7,
			tip: [8; 32],
			next: 9,
		};
		let mut aside = Aside {
			taking: Some(Taken {
				point,
				outputs: Root::from_bytes(&bytes(1)),
				names: NamesRoot::from_bytes(&bytes(2)),
				slots: SlotsRoot::from_bytes(&bytes(3)),
			}),
			records: Some((PageRef::from_bytes(&[5; 16]), 3)),
			..none
		};
		let roots = [
			Gone::Outputs(Root::from_bytes(&bytes(4))),
			Gone::Names(NamesRoot::from_bytes(&bytes(5))),
			Gone::Slots(SlotsRoot::from_bytes(&bytes(6))),
			Gone::NameHashes(NameHashesRoot::from_bytes(&bytes(7))),
		];
		for (at, root) in [0, 5, 6, GOING - 1].into_iter().zip(roots) {
			aside.going[at] = Some(Going {
				root,
				from: (1 << 100) + at as u128,
				shared: at == 0,
			});
		}
		assert_eq!(Aside::from_bytes(&aside.to_bytes()), Some(aside));
		assert_eq!(Aside::from_bytes(&[0; SIZE - 1]), None);
		// Nor a tree there isn't.
		let mut wrong = aside.to_bytes();
		wrong[POINT] = 5;
		assert_eq!(Aside::from_bytes(&wrong), None);
		wrong[POINT] = 0;
		assert_eq!(Aside::from_bytes(&wrong), None);
	}
}
