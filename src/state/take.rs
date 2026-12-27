//! Taking the state at a sync point, beside the live one (see "State
//! download" in `docs/protocol.md`).
//!
//! The state being taken is a second tree in the same file. It begins as the
//! live tree, with the same root, so every page is shared and nothing is
//! copied. Checked pieces are put in it a batch a commit, and the
//! live chain goes on meanwhile: neither tree frees a page the other has
//! (see `state_tree::Beside`). What's left to take is where its hashes
//! differ from the lists'.
//!
//! When it's whole, one commit swaps it in: then it's the state, at the
//! point, with no undo records and a past there. What the live state had
//! goes aside: its tree (but for the pages the new one shares), its undo
//! records and its pasts. They're freed a batch at a time by `State::tidy`,
//! never all at once, as is a state given up. No commit does more than a
//! bounded amount, so taking a state never holds up the live chain for long.
//!
//! ```text
//! aside page:
//!    0..8    the point's height, or zeros if no state is being taken
//!    8..40   its block's header's id
//!   40..48   its next position
//!   48..97   the root of the tree taken
//!   97..     `GOING` trees being freed, each (or zeros):
//!              root (49) | how far it's freed (8) | 1 if it may share pages
//!              with the live tree, or 0 (1)
//!   then     the undo records being freed: their list (16), or zeros |
//!            how many of them are (8)
//! ```

use super::{MAX_CHANGES, Now, State, read_undo, to_page};
use crate::domain::Hash;
use crate::error::Error;
use crate::page_file::{Check, Disk, PageFile, PageRef, Transaction};
use crate::past::{PASTS, Past};
use crate::state_tree::{
	Beside, Change, Edit, FREE_MOST, OUTPUT, Output, Pages, Record, Root, StateTree,
};
use crate::state_unit::{PIECE_OUTPUTS, Unit, UnitRoom};
use crate::touch;
use std::ops::Range;

/// Trees that can be going at once: a live one and its pasts' after a swap.
const GOING: usize = 1 + 2 * PASTS;
const POINT: usize = 8 + 32 + 8 + Root::SIZE;
const GONE: usize = Root::SIZE + 8 + 1;
const SIZE: usize = POINT + GOING * GONE + PageRef::SIZE + 8;
/// The most pages a batch of `State::tidy` frees.
const TIDY: usize = if cfg!(test) { FREE_MOST } else { 4096 };
/// The most outputs `State::clear` takes out at once. (Few in the tests, so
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

/// A tree being freed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Going {
	root: Root,
	/// The parts wholly below it are freed.
	from: u64,
	/// Whether it may share pages with the live tree.
	shared: bool,
}

/// What's aside: a state being taken, and what's being freed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Aside {
	taking: Option<(Point, Root)>,
	going: [Option<Going>; GOING],
	/// A list of undo records, and how many of them are freed.
	records: Option<(PageRef, u64)>,
}

impl Aside {
	fn to_bytes(self) -> [u8; SIZE] {
		let mut bytes = [0; SIZE];
		let (point, rest) = bytes.split_at_mut(POINT);
		if let Some((at, root)) = self.taking {
			point[..8].copy_from_slice(&at.height.to_le_bytes());
			point[8..40].copy_from_slice(&at.tip);
			point[40..48].copy_from_slice(&at.next.to_le_bytes());
			point[48..].copy_from_slice(&root.to_bytes());
		}
		let (going, records) = rest.as_chunks_mut::<GONE>();
		for (bytes, going) in going.iter_mut().zip(&self.going) {
			if let Some(going) = going {
				bytes[..Root::SIZE].copy_from_slice(&going.root.to_bytes());
				bytes[Root::SIZE..GONE - 1].copy_from_slice(&going.from.to_le_bytes());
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
		let taking = (height > 0).then(|| {
			let at = Point {
				height,
				tip: point[8..40].try_into().unwrap(),
				next: u64::from_le_bytes(point[40..48].try_into().unwrap()),
			};
			(at, Root::from_bytes(point[48..].try_into().unwrap()))
		});
		let mut aside = Self {
			taking,
			..Self::default()
		};
		let (going, records) = rest.as_chunks::<GONE>();
		for (going, bytes) in aside.going.iter_mut().zip(going) {
			if bytes.iter().any(|b| *b != 0) {
				*going = Some(Going {
					root: Root::from_bytes(bytes[..Root::SIZE].try_into().unwrap()),
					from: u64::from_le_bytes(bytes[Root::SIZE..GONE - 1].try_into().unwrap()),
					shared: bytes[GONE - 1] == 1,
				});
			}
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
}

/// The tree beside the live one, that may share its pages: the one being
/// taken, or one being freed.
pub(super) fn beside(aside: &Aside) -> Option<Beside<'_>> {
	if let Some((_, root)) = &aside.taking {
		return Some(Beside { root, from: 0 });
	}
	let mut going = aside.going.iter().flatten();
	let shared = going.find(|going| going.shared)?;
	Some(Beside {
		root: &shared.root,
		from: shared.from,
	})
}

/// The live tree, beside the one taken.
fn live(now: &Now) -> Beside<'_> {
	Beside {
		root: &now.tree,
		from: 0,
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

/// Room for taking a state.
pub(super) struct Room {
	unit: UnitRoom,
	/// What the tree taken has in a piece.
	held: Vec<Record>,
	outputs: Vec<Output>,
}

impl Room {
	pub(super) fn new() -> Self {
		let mut room = Self {
			unit: UnitRoom::new(),
			held: Vec::with_capacity(PIECE_OUTPUTS + 1),
			outputs: Vec::with_capacity(PIECE_OUTPUTS),
		};
		touch::vec(&mut room.held, (1, [1; OUTPUT]));
		touch::vec(&mut room.outputs, [1; OUTPUT]);
		room
	}
}

impl<D: Disk> State<D> {
	/// Whether a state can be taken: when nothing is being freed (see
	/// `tidy`). (Nothing is while one's being taken: one's begun only then,
	/// and what goes, goes when it's swapped in or given up.)
	pub fn can_take(&self) -> bool {
		!self.aside.is_going()
	}

	/// The point a state is being taken at, if one is, and the hash of what's
	/// taken so far.
	pub fn taking(&self) -> Option<(Point, Hash)> {
		let (point, root) = self.aside.taking?;
		Some((point, self.tree.hash(&root)))
	}

	/// Takes the state at `point`, beside the live one: from what the live
	/// state has, or what's taken so far, for another point. Only when
	/// `can_take`.
	pub fn take(&mut self, point: Point) -> Result<(), Error> {
		assert!(point.height > 0 && self.can_take());
		let root = self.aside.taking.map_or(self.now.tree, |(_, root)| root);
		let mut aside = self.aside;
		aside.taking = Some((point, root));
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
		out: &mut Vec<u64>,
	) -> Result<(), Error> {
		let (_, root) = self.aside.taking.expect("a state being taken");
		let below = unit.below().expect("a list");
		let all = unit.parts(u64::MAX);
		let UnitRoom {
			bases,
			hashes: ours,
			..
		} = &mut self.taking.unit;
		bases.clear();
		bases.extend(all.clone().map(|index| index << below));
		ours.clear();
		self.tree
			.part_hashes(&self.file, &root, below, bases, ours)?;
		let empty = self.tree.empty(below);
		out.clear();
		for ((index, ours), i) in all.zip(ours.iter()).zip(0..) {
			if *ours != *hashes.get(i).unwrap_or(&empty) {
				out.push(index);
			}
		}
		Ok(())
	}

	/// Whether the state taken has more outputs in the part of `unit` than a
	/// piece can: then it's emptied (`clear`) before the piece is put, as
	/// `put_pieces` reads what's there. Reads no more than that many.
	pub fn crowded(&self, unit: Unit) -> Result<bool, Error> {
		let (_, root) = self.aside.taking.expect("a state being taken");
		let mut count = 0;
		self.tree
			.range_with(&self.file, &root, unit.span(), &mut |_| {
				count += 1;
				count <= PIECE_OUTPUTS
			})?;
		Ok(count > PIECE_OUTPUTS)
	}

	/// Puts the piece `unit`, with `records` (as `state_unit::take_piece`
	/// checked them), in the state taken, in place of what it has there. In a
	/// commit of its own. Allocates nothing.
	pub fn put_piece(&mut self, unit: Unit, records: &[Record]) -> Result<(), Error> {
		self.put_pieces(&[(unit, 0..records.len())], records)
	}

	/// Puts each piece of `pieces`, its records the range of `records` it
	/// gives (as `state_unit::take_piece` checked them), in the state taken,
	/// in place of what it has there: all in one commit, so a disk's syncs
	/// are a batch's, not a piece's. No piece twice, and none where the state
	/// taken is `crowded`. Allocates nothing.
	pub fn put_pieces(
		&mut self,
		pieces: &[(Unit, Range<usize>)],
		records: &[Record],
	) -> Result<(), Error> {
		let (point, mut root) = self.aside.taking.expect("a state being taken");
		let mut now = self.now;
		let mut txn = self.file.begin()?;
		let mut ignore = |_: &mut Transaction<D>, _, _: &Output| Ok(());
		for (k, (unit, range)) in pieces.iter().enumerate() {
			assert!(pieces[..k].iter().all(|(u, _)| u != unit), "once");
			let records = &records[range.clone()];
			let held = &mut self.taking.held;
			held.clear();
			// What the batch put before it is seen: but it's of other places.
			self.tree
				.range_with(&txn, &root, unit.span(), &mut |record| {
					held.push(*record);
					held.len() <= PIECE_OUTPUTS
				})?;
			assert!(held.len() <= PIECE_OUTPUTS, "not crowded");
			// What it has that isn't so goes, and then what it hasn't comes.
			let held = self.taking.held.as_slice();
			for (from, to, add) in [(held, records, false), (records, held, true)] {
				self.edits.clear();
				self.taking.outputs.clear();
				for record in from {
					if to
						.binary_search_by_key(&record.0, |r| r.0)
						.is_ok_and(|i| to[i] == *record)
					{
						continue;
					}
					let change = match add {
						true => Change::Add(self.taking.outputs.len() as u32),
						false => Change::Remove,
					};
					self.edits.push(Edit {
						position: record.0,
						change,
					});
					self.taking.outputs.push(record.1);
				}
				if !self.edits.is_empty() {
					let outputs = &self.taking.outputs;
					root = self.tree.update_beside(
						&mut txn,
						(&root, live(&now)),
						&self.edits,
						outputs,
						&mut ignore,
					)?;
				}
			}
		}
		let mut aside = self.aside;
		aside.taking = Some((point, root));
		put(&mut txn, &mut now, &aside)?;
		txn.commit(&now.to_bytes())?;
		self.now = now;
		self.aside = aside;
		Ok(())
	}

	/// Empties the part of `unit` in the state taken, as it is at the point: a
	/// batch of outputs, in a commit of its own. Whether it's empty now.
	/// Allocates nothing.
	pub fn clear(&mut self, unit: Unit) -> Result<bool, Error> {
		let (point, root) = self.aside.taking.expect("a state being taken");
		let part = unit.span();
		self.edits.clear();
		let edits = &mut self.edits;
		self.tree
			.range_with(&self.file, &root, part, &mut |record| {
				edits.push(Edit {
					position: record.0,
					change: Change::Remove,
				});
				edits.len() < CLEAR
			})?;
		if self.edits.is_empty() {
			return Ok(true);
		}
		let mut now = self.now;
		let mut txn = self.file.begin()?;
		let mut ignore = |_: &mut Transaction<D>, _, _: &Output| Ok(());
		let beside = (&root, live(&now));
		let root = self
			.tree
			.update_beside(&mut txn, beside, &self.edits, &[], &mut ignore)?;
		let mut aside = self.aside;
		aside.taking = Some((point, root));
		put(&mut txn, &mut now, &aside)?;
		txn.commit(&now.to_bytes())?;
		self.now = now;
		self.aside = aside;
		Ok(self.edits.len() < CLEAR)
	}

	/// Swaps in the state taken, if it's whole: if its hash is `state`, the
	/// one the point's header has. Then it's the state, at the point, with no
	/// undo records and a past there; what the state had goes aside, to be
	/// freed (see `tidy`). One commit. Whether it was whole.
	pub fn swap(&mut self, state: &Hash) -> Result<bool, Error> {
		let (point, root) = self.aside.taking.expect("a state being taken");
		if self.tree.hash(&root) != *state {
			return Ok(false);
		}
		// Nothing was going when the state began to be taken, and nothing
		// went since.
		assert!(!self.aside.is_going());
		let mut now = self.now;
		let mut aside = Aside {
			records: now.list.map(|list| (list, 0)),
			..Aside::default()
		};
		let shared = Going {
			root: now.tree,
			from: 0,
			shared: true,
		};
		let pasts = now.pasts.iter().flatten();
		let trees = pasts.flat_map(|past| [past.spent, past.hashes]);
		let unshared = trees.map(|root| Going {
			root,
			from: 0,
			shared: false,
		});
		for (slot, going) in aside
			.going
			.iter_mut()
			.zip([shared].into_iter().chain(unshared))
		{
			*slot = Some(going);
		}
		now.tree = root;
		now.next = point.next;
		now.blocks = point.height;
		now.tip = point.tip;
		now.list = None;
		now.pasts = [None; PASTS];
		now.pasts[0] = Some(Past::at(point.height, point.tip, point.next));
		let mut txn = self.file.begin()?;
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
		let (_, root) = self.aside.taking.expect("a state being taken");
		let mut aside = self.aside;
		aside.taking = None;
		aside.going[0] = Some(Going {
			root,
			from: 0,
			shared: true,
		});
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
				next = read_undo(&txn, page, &mut self.page)?.before;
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
			let beside = going.shared.then(|| live(&now));
			let mut budget = TIDY;
			let (root, from) = (going.root, &mut going.from);
			if self
				.tree
				.free_some(&mut txn, (&root, beside), from, &mut budget)?
			{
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
/// the rest, and checks the tree taken as it does the live one.
pub(super) fn check<D: Disk>(
	(tree, file): (&StateTree, &PageFile<D>),
	(now, aside): (&Now, &Aside),
	check: &mut Check<'_, D>,
	buf: &mut Vec<u8>,
	all: bool,
) -> Result<(), Error> {
	if let Some(page) = now.aside {
		check.mark(page)?;
	}
	if let Some((_, root)) = &aside.taking {
		tree.check_beside(file, (root, live(now)), check, all)?;
	}
	for going in aside.going.iter().flatten() {
		let beside = going.shared.then(|| live(now));
		tree.mark_left(file, (&going.root, beside), going.from, check)?;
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
				next = read_undo(file, page, buf)?.before;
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
	use crate::state_tree::tests::{Model, empty_hashes, hash_of, output, simple_hash};
	use crate::state_unit::LIST;
	use crate::test_support::{FuzzRng, allocations_during, temp_dir};
	use std::fs;

	/// The point of a test chain's state: as a test block's, its id is its
	/// state's hash.
	fn point_of(expected: &Expected, height: u64) -> Point {
		Point {
			height,
			tip: hash_of(&expected.model),
			next: expected.next,
		}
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
			let count = at.model.range(unit.span()).count();
			let Some(below) = unit.below().filter(|_| count > PIECE_OUTPUTS) else {
				let mut crowded = false;
				*allocated += allocations_during(|| crowded = state.crowded(unit).unwrap());
				if crowded {
					*allocated += clear(state, unit, between);
				}
				let records: Vec<Record> =
					at.model.range(unit.span()).map(|(p, o)| (*p, *o)).collect();
				*allocated += allocations_during(|| state.put_piece(unit, &records).unwrap());
				pieces += 1;
				between(state);
				continue;
			};
			let parts = unit.parts(at.next);
			let hashes: Vec<Hash> = parts
				.clone()
				.map(|i| simple_hash(i << below, below, &at.model, &empty))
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
			assert_eq!(state.taking().unwrap().1, hash_of(&at.model));
			// Taken: nothing more differs, but the top, if a piece, is put
			// again as it is.
			let small = at.model.len() <= PIECE_OUTPUTS;
			let again = take_from(&mut state, &at, &mut |_| {}, &mut 0);
			assert_eq!(again, usize::from(small));
			assert_eq!(state.taking().unwrap().1, hash_of(&at.model));
			assert!(!state.swap(&[3; 32]).unwrap());
			assert!(state.swap(&hash_of(&at.model)).unwrap());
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
			assert_eq!(state.hash(), hash_of(&after.model));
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
		assert_eq!(state.taking().unwrap().1, hash_of(&first.model));
		let mut state = load(state.into_disk(), 4);
		assert_eq!(
			state.taking().unwrap(),
			(point_of(&first, 4), hash_of(&first.model))
		);
		// The next point, further on.
		let later = theirs[5].1.clone();
		state.take(point_of(&later, 7)).unwrap();
		take_from(&mut state, &later, &mut |_| {}, &mut 0);
		assert_eq!(state.taking().unwrap().1, hash_of(&later.model));
		assert!(state.swap(&hash_of(&later.model)).unwrap());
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
		assert!(state.swap(&hash_of(&at.model)).unwrap());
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
		assert!(state.swap(&hash_of(&at.model)).unwrap());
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
		};
		let mut at = live.clone();
		at.model.pop_last();
		at.next -= 1;
		state.take(point_of(&at, 1)).unwrap();
		assert!(state.crowded(Unit::TOP).unwrap());
		assert!(state.crowded(Unit::new(17, 0).unwrap()).unwrap());
		assert!(!state.crowded(Unit::new(11, 0).unwrap()).unwrap());
		assert!(!state.crowded(Unit::new(11, 1).unwrap()).unwrap());
		let mut allocated = 0;
		assert_eq!(take_from(&mut state, &at, &mut |_| {}, &mut allocated), 1);
		assert_eq!(allocated, 0);
		assert!(state.swap(&hash_of(&at.model)).unwrap());
		assert_eq!(state.hash(), hash_of(&at.model));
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
		assert!(state.swap(&hash_of(&at.model)).unwrap());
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
		};
		state.take(point_of(&at, 300)).unwrap();
		let pieces = take_from(&mut state, &at, &mut |_| {}, &mut 0);
		// 3 of the lowest, 24 of 128 outputs of 29, and one of 35.
		assert_eq!(pieces, 3 + 24 + 1);
		assert!(state.swap(&hash_of(&at.model)).unwrap());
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
		let (point, want) = (point_of(&at, 6), hash_of(&at.model));
		allocated += allocations_during(|| state.take(point).unwrap());
		// A batch of the first pieces, in one commit, as a node puts them.
		let (mut records, mut batch) = (Vec::new(), Vec::new());
		for index in 0..3 {
			let unit = Unit::new(11, index).unwrap();
			let from = records.len();
			let piece = unit.base()..unit.base() + PIECE_OUTPUTS as u64;
			records.extend(at.model.range(piece).map(|(p, o)| (*p, *o)));
			batch.push((unit, from..records.len()));
		}
		assert!(!records.is_empty());
		allocated += allocations_during(|| state.put_pieces(&batch, &records).unwrap());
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
		let want = hash_of(&at.model);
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
		for (k, index) in [0u64, 2, 5].into_iter().enumerate() {
			let unit = Unit::new(11, index).unwrap();
			let from = records.len();
			for j in 0..3 + 7 * k as u64 {
				records.push((unit.base() + 5 * j, [rng.next() as u8; OUTPUT]));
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
		together.put_pieces(&batch, &records).unwrap();
		assert_eq!(together.taking().unwrap().1, after);
		together.check(true).unwrap();
		for cut in 0.. {
			let mut cut_state = load(disk.clone().with(Fault::PowerCut(cut)), 4);
			if cut_state.put_pieces(&batch, &records).is_ok() {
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
		let unit = Unit::new(11, 1).unwrap();
		let records = [(unit.base(), [1; OUTPUT])];
		state
			.put_pieces(&[(unit, 0..1), (unit, 0..1)], &records)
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
		// The first piece that differs, or part to empty.
		let empty = empty_hashes();
		let mut unit = Unit::TOP;
		let mut differ = Vec::with_capacity(LIST);
		loop {
			let below = unit.below().unwrap();
			let hashes: Vec<Hash> = unit
				.parts(at.next)
				.map(|i| simple_hash(i << below, below, &at.model, &empty))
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
				let base = part.base();
				let piece = base..base + PIECE_OUTPUTS as u64;
				let records: Vec<Record> = at.model.range(piece).map(|(p, o)| (*p, *o)).collect();
				state.put_piece(part, &records)?;
				return Ok(false);
			}
			unit = part;
		}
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
		state.give_up().unwrap();
		state.take(point_of(&ours[0].1, 1)).unwrap();
	}

	/// What's aside is kept as it is.
	#[test]
	fn what_is_aside_is_kept_as_it_is() {
		let none = Aside::default();
		assert_eq!(Aside::from_bytes(&none.to_bytes()), Some(none));
		let root = |n| Root::from_bytes(&[n; Root::SIZE]);
		let point = Point {
			height: 7,
			tip: [8; 32],
			next: 9,
		};
		let mut aside = Aside {
			taking: Some((point, root(1))),
			records: Some((PageRef::from_bytes(&[5; 16]), 3)),
			..none
		};
		aside.going[0] = Some(Going {
			root: root(2),
			from: 1 << 40,
			shared: true,
		});
		aside.going[GOING - 1] = Some(Going {
			root: root(3),
			from: 0,
			shared: false,
		});
		assert_eq!(Aside::from_bytes(&aside.to_bytes()), Some(aside));
		assert_eq!(Aside::from_bytes(&[0; SIZE - 1]), None);
	}
}
