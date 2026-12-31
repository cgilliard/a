//! A lot: units of the state at a sync point that have come, for the chain thread to put
//! in the state being taken (see "State download" in `docs/protocol.md`).
//!
//! The network thread ([`crate::keeper`]) fetches the units, and reads each as it comes:
//! that it's laid out as one, and that a list's hashes come to its own. All else is in
//! the chain's files, or is as long a job as that, so it's the chain thread's
//! ([`crate::chain`]), a lot at a time ([`Lot::put_in`]):
//!
//! - **A list** is held to what's taken: the parts where that differs are yet to fetch
//!   ([`Lot::parts`]).
//! - **A part the point has nothing in** is emptied; and so is one where what's taken has
//!   more than a piece can, before its piece is put.
//! - **The pieces' hashes** are checked, at once on the prover's threads (`par`). Those
//!   that aren't what they were to be are given back ([`Lot::wrong`]), and the rest put
//!   in, all in one commit: so the disk's syncs are a lot's, not a piece's.
//!
//! There are two, so one is filled while the other is put in. If much is to be emptied,
//! a lot isn't done at once ([`Lot::is_done`]): the network thread sends it again, or
//! lets it go if that state is no longer wanted.
//!
//! Nothing is allocated after they're made.

use crate::domain::Hash;
use crate::error::Error;
use crate::fetch::Who;
use crate::names::{Names, NamesTree};
use crate::page_file::Disk;
use crate::par;
use crate::slots::{SLOT, Slots, SlotsTree};
use crate::state::{Point, State};
use crate::state_tree::{OUTPUT, Record, RecordOf, StateTree};
use crate::state_unit::{self, LIST, PIECE_NAMES, PIECE_OUTPUTS, PIECE_SLOTS, Tree, Unit};
use crate::touch;
use std::ops::Range;

/// The most pieces in a lot. (A few in the tests.)
pub const PIECES: usize = if cfg!(test) { 3 } else { 32 };
/// The most lists in one: as many as are asked for at once.
pub const LISTS: usize = 16;
/// The most parts the point has nothing in.
pub const EMPTIES: usize = LIST;
/// Commits that empty parts, at most, before it's given back.
pub(crate) const CLEARS: usize = 4;

/// What it takes to work with each of the state's trees.
pub struct Trees {
	pub outputs: StateTree,
	pub names: NamesTree,
	pub slots: SlotsTree,
}

impl Trees {
	#[allow(clippy::new_without_default)]
	pub fn new() -> Self {
		Self {
			outputs: StateTree::new(),
			names: NamesTree::new(),
			slots: SlotsTree::new(),
		}
	}

	/// The hash of the part of `unit`, empty.
	pub fn empty(&self, unit: Unit) -> Hash {
		match unit.tree() {
			Tree::Outputs => self.outputs.empty(unit.height()),
			Tree::Names => self.names.empty(unit.height()),
			Tree::Slots => self.slots.empty(unit.height()),
		}
	}
}

/// What was read of a unit: a list's hashes, or a piece's records, of its tree.
pub struct Read {
	pub hashes: Vec<Hash>,
	pub outputs: Vec<Record>,
	pub names: Vec<RecordOf<Names>>,
	pub slots: Vec<RecordOf<Slots>>,
}

impl Read {
	/// Room for any unit's. Allocates: made once.
	#[allow(clippy::new_without_default)]
	pub fn new() -> Self {
		let mut read = Self {
			hashes: Vec::with_capacity(LIST),
			outputs: Vec::with_capacity(PIECE_OUTPUTS),
			names: Vec::with_capacity(PIECE_NAMES),
			slots: Vec::with_capacity(PIECE_SLOTS),
		};
		touch::vec(&mut read.hashes, [1; 32]);
		touch::vec(&mut read.outputs, (1, [1; OUTPUT]));
		touch::vec(&mut read.names, (1, [1; crate::name::RECORD]));
		touch::vec(&mut read.slots, (1, [1; SLOT]));
		read
	}
}

/// Units to put in, and then what came of it.
#[derive(Debug, PartialEq, Eq)]
pub struct Lot {
	/// The point they're of.
	point: Point,
	/// The lists, each with where in `hashes` its own are.
	lists: Vec<(Unit, Range<usize>)>,
	hashes: Vec<Hash>,
	/// Parts to be emptied.
	clears: Vec<Unit>,
	/// The pieces, each with where its records are in those of its tree; and for each,
	/// the hash it's to have, and who sent it, if one did. Whether they've been checked.
	pieces: Vec<(Unit, Range<usize>)>,
	checks: Vec<(Hash, Option<Who>)>,
	checked: bool,
	outputs: Vec<Record>,
	names: Vec<RecordOf<Names>>,
	slots: Vec<RecordOf<Slots>>,
	/// Which of a list's parts differ.
	differ: Vec<u128>,
	/// Parts of its lists where what's taken differs, yet to fetch or to empty, each with
	/// its hash at the point: those of the last list last.
	pub parts: Vec<(Unit, Hash)>,
	/// Pieces that aren't of the hash they were to have, and who sent each.
	pub wrong: Vec<(Unit, Hash, Option<Who>)>,
	/// How many pieces were put in.
	pub put: usize,
}

impl Lot {
	/// An empty one. Allocates: made once.
	#[allow(clippy::new_without_default)]
	pub fn new() -> Self {
		let mut lot = Self {
			point: Point::default(),
			lists: Vec::with_capacity(LISTS),
			hashes: Vec::with_capacity(LISTS * LIST),
			clears: Vec::with_capacity(EMPTIES + PIECES),
			pieces: Vec::with_capacity(PIECES),
			checks: Vec::with_capacity(PIECES),
			checked: false,
			outputs: Vec::with_capacity(PIECES * PIECE_OUTPUTS),
			names: Vec::with_capacity(PIECES * PIECE_NAMES),
			slots: Vec::with_capacity(PIECES * PIECE_SLOTS),
			differ: Vec::with_capacity(LIST),
			parts: Vec::with_capacity(LISTS * LIST),
			wrong: Vec::with_capacity(PIECES),
			put: 0,
		};
		touch::vec(&mut lot.lists, (Unit::TOP, 1..1));
		touch::vec(&mut lot.hashes, [1; 32]);
		touch::vec(&mut lot.clears, Unit::TOP);
		touch::vec(&mut lot.pieces, (Unit::TOP, 1..1));
		touch::vec(&mut lot.checks, ([1; 32], None));
		touch::vec(&mut lot.outputs, (1, [1; OUTPUT]));
		touch::vec(&mut lot.names, (1, [1; crate::name::RECORD]));
		touch::vec(&mut lot.slots, (1, [1; SLOT]));
		touch::vec(&mut lot.differ, 1);
		touch::vec(&mut lot.parts, (Unit::TOP, [1; 32]));
		touch::vec(&mut lot.wrong, (Unit::TOP, [1; 32], None));
		lot
	}

	/// Nothing's in it.
	pub fn clear(&mut self) {
		self.point = Point::default();
		self.lists.clear();
		self.hashes.clear();
		self.clears.clear();
		self.differ.clear();
		self.parts.clear();
		self.wrong.clear();
		self.put = 0;
		self.no_pieces();
	}

	fn no_pieces(&mut self) {
		self.pieces.clear();
		self.checks.clear();
		self.checked = false;
		self.outputs.clear();
		self.names.clear();
		self.slots.clear();
	}

	/// How many lists are in it.
	pub fn lists(&self) -> usize {
		self.lists.len()
	}

	/// How many pieces are in it.
	pub fn pieces(&self) -> usize {
		self.pieces.len()
	}

	/// Whether there's nothing in it to be done: all of it is, or nothing came.
	pub fn is_done(&self) -> bool {
		self.lists.is_empty() && self.clears.is_empty() && self.pieces.is_empty()
	}

	/// The list `unit` came, of `hashes`, which come to its own. (There's room: no more
	/// are asked for than there is.)
	pub fn list(&mut self, unit: Unit, hashes: &[Hash]) {
		assert!(self.lists.len() < LISTS, "room for a list");
		let start = self.hashes.len();
		self.hashes.extend_from_slice(hashes);
		self.lists.push((unit, start..self.hashes.len()));
	}

	/// The point has nothing in the part of `unit`: so it's to be emptied. False if
	/// there's no room.
	pub fn empty(&mut self, unit: Unit) -> bool {
		let room = self.clears.len() < EMPTIES;
		if room {
			self.clears.push(unit);
		}
		room
	}

	/// The piece `unit` came from `from`, its records as `read` has them, which are to
	/// come to `hash`. For when there's room ([`Lot::pieces`]).
	pub fn piece(&mut self, (unit, hash): (Unit, Hash), read: &Read, from: Option<Who>) {
		assert!(self.pieces.len() < PIECES, "room for a piece");
		fn add<T: Copy>(to: &mut Vec<T>, records: &[T]) -> Range<usize> {
			let start = to.len();
			to.extend_from_slice(records);
			start..to.len()
		}
		let range = match unit.tree() {
			Tree::Outputs => add(&mut self.outputs, &read.outputs),
			Tree::Names => add(&mut self.names, &read.names),
			Tree::Slots => add(&mut self.slots, &read.slots),
		};
		self.pieces.push((unit, range));
		self.checks.push((hash, from));
	}

	/// It's of the state at `point`, and goes to the chain thread.
	pub fn is_of(&mut self, point: Point) {
		self.point = point;
	}

	/// Does what's to be done with it to `state`, which takes the state at its point from
	/// now on: or what of that is done at once ([`Lot::is_done`]). Allocates nothing.
	pub fn put_in<D: Disk>(&mut self, trees: &Trees, state: &mut State<D>) -> Result<(), Error> {
		if state.taking().map(|(at, _)| at) != Some(self.point) {
			state.take(self.point)?;
		}
		for (unit, hashes) in &self.lists {
			let hashes = &self.hashes[hashes.clone()];
			state.differs(*unit, hashes, &mut self.differ)?;
			let first = unit.parts(self.point.next).start;
			let empty = trees.empty(unit.part(first));
			for &index in &self.differ {
				let hash = hashes.get((index - first) as usize);
				let hash = hash.copied().unwrap_or(empty);
				self.parts.push((unit.part(index), hash));
			}
		}
		self.lists.clear();
		self.hashes.clear();
		if !std::mem::replace(&mut self.checked, true) {
			self.check(trees);
			for (unit, _) in &self.pieces {
				// (One of the lowest height has no more places than a piece can.)
				if unit.below().is_some() && state.crowded(*unit)? {
					self.clears.push(*unit);
				}
			}
		}
		for _ in 0..CLEARS {
			let Some(&unit) = self.clears.last() else {
				break;
			};
			if state.clear(unit)? {
				self.clears.pop();
			}
		}
		if self.clears.is_empty() {
			if !self.pieces.is_empty() {
				let records = (&self.outputs[..], &self.names[..], &self.slots[..]);
				state.put_pieces(&self.pieces, records)?;
				self.put += self.pieces.len();
			}
			self.no_pieces();
		}
		Ok(())
	}

	/// Checks the pieces, at once on the prover's threads: those that aren't of the hash
	/// they were to have go to `wrong`.
	fn check(&mut self, trees: &Trees) {
		let mut holds = [false; PIECES];
		let (pieces, checks) = (&self.pieces, &self.checks);
		let (outputs, names, slots) = (&self.outputs, &self.names, &self.slots);
		par::fill(&mut holds[..pieces.len()], 1, |k| {
			let ((unit, records), (hash, _)) = (&pieces[k], &checks[k]);
			let (unit, at) = (*unit, records.clone());
			match unit.tree() {
				Tree::Outputs => state_unit::piece_holds(&trees.outputs, unit, hash, &outputs[at]),
				Tree::Names => state_unit::piece_holds(&trees.names, unit, hash, &names[at]),
				Tree::Slots => state_unit::piece_holds(&trees.slots, unit, hash, &slots[at]),
			}
		});
		for k in (0..self.pieces.len()).rev().filter(|&k| !holds[k]) {
			let (unit, _) = self.pieces.swap_remove(k);
			let (hash, from) = self.checks.swap_remove(k);
			self.wrong.push((unit, hash, from));
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::header::Header;
	use crate::name::Ops;
	use crate::page_file::tests::SimDisk;
	use crate::reach::Reach;
	use crate::state::tests::load;
	use crate::state::{StateChange, Verified};
	use crate::state_unit::{Form, UnitRoom};
	use crate::test_support::{allocations_during, temp_dir};

	/// A state with a point, where it is: what a node takes, and one that serves it.
	struct Served {
		state: State<SimDisk>,
		point: Point,
	}

	impl Served {
		/// Of `count` outputs, `apart` places apart, and two blocks after them.
		fn new(count: u64, apart: u64) -> Self {
			let mut state = load(SimDisk::new(), 4);
			let output = |k: u64| [k as u8; OUTPUT];
			state.fill(count, |k| k * apart, output).unwrap();
			for block in 1..=2 {
				let change = StateChange {
					spent: &[],
					outputs: &[[block; OUTPUT]],
					hash: [0; 32],
					tip: [block; 32],
					ops: Ops::default(),
					secrets: &[],
				};
				state.apply(Verified::without_a_hash(change)).unwrap();
			}
			let point = Point {
				height: 2,
				tip: [2; 32],
				next: state.next_position(),
			};
			Self { state, point }
		}

		fn unit(&self, unit: Unit) -> Vec<u8> {
			let mut bytes = state_unit::unit_room();
			let room = &mut UnitRoom::default();
			let served = (self.state)
				.unit(&self.point.tip, unit, room, &mut bytes)
				.unwrap();
			assert!(served);
			bytes
		}

		/// The top's in `lot`, and the other trees' are yet to fetch.
		fn begin(&self, trees: &Trees, read: &mut Read, lot: &mut Lot) -> Vec<(Unit, Hash)> {
			let reach = Reach {
				height: 2,
				next: self.point.next,
				state: self.state.hash(),
				tip: [1; 32],
			};
			let header = Header {
				height: 2,
				before: [1; 32],
				state: reach.state,
				statement: reach.hash(),
				..Header::default()
			};
			let bytes = self.unit(Unit::TOP);
			let (hashes, records) = (&mut read.hashes, &mut read.outputs);
			let top = state_unit::take_top(&trees.outputs, &header, &bytes, hashes, records);
			let top = top.unwrap();
			assert_eq!(top.head.next, self.point.next);
			match top.form {
				Form::List => lot.list(Unit::TOP, &read.hashes),
				Form::Piece => lot.piece((Unit::TOP, top.outputs), read, None),
			}
			let tops = [Tree::Slots, Tree::Names].map(Unit::top);
			tops.into_iter()
				.zip([top.head.slots, top.head.names])
				.collect()
		}

		/// The unit `asked` is in `lot`, as it's served.
		fn give(&self, trees: &Trees, asked: (Unit, Hash), read: &mut Read, lot: &mut Lot) {
			let ((unit, hash), next) = (asked, self.point.next);
			let bytes = self.unit(unit);
			let hashes = &mut read.hashes;
			let form = match unit.tree() {
				Tree::Outputs => {
					let (tree, records) = (&trees.outputs, &mut read.outputs);
					state_unit::read_unit(tree, unit, next, &hash, &bytes, hashes, records)
				}
				Tree::Names => {
					let (tree, records) = (&trees.names, &mut read.names);
					state_unit::read_unit(tree, unit, next, &hash, &bytes, hashes, records)
				}
				Tree::Slots => {
					let (tree, records) = (&trees.slots, &mut read.slots);
					state_unit::read_unit(tree, unit, next, &hash, &bytes, hashes, records)
				}
			};
			match form.unwrap() {
				Form::List => lot.list(unit, &read.hashes),
				Form::Piece => lot.piece((unit, hash), read, None),
			}
		}
	}

	/// Has `state` take that of `served`, a lot at a time: units go in till there's no more
	/// room, and their lists say what's left. How many lots it took, and pieces; and what
	/// was allocated as they were put in.
	fn take<D: Disk>(served: &Served, trees: &Trees, state: &mut State<D>) -> [usize; 3] {
		let (mut read, mut lot) = (Read::new(), Lot::new());
		let mut todo = served.begin(trees, &mut read, &mut lot);
		let (mut lots, mut put, mut allocated) = (0, 0, 0);
		loop {
			while let Some(&(unit, hash)) = todo.last() {
				if hash == trees.empty(unit) {
					if !lot.empty(unit) {
						break;
					}
				} else if lot.pieces() == PIECES || lot.lists() == LISTS {
					break;
				} else {
					served.give(trees, (unit, hash), &mut read, &mut lot);
				}
				todo.pop();
			}
			if lot.is_done() {
				break;
			}
			lot.is_of(served.point);
			while !lot.is_done() {
				let pieces = lot.pieces();
				allocated += allocations_during(|| lot.put_in(trees, state).unwrap());
				assert_eq!(lot.put, if lot.is_done() { pieces } else { 0 });
			}
			assert_eq!(state.taking().unwrap().0, served.point);
			todo.append(&mut lot.parts);
			assert_eq!(lot.wrong, []);
			put += lot.put;
			lots += 1;
			lot.clear();
			assert_eq!(lot, Lot::new());
		}
		assert_eq!(state.taking().unwrap(), (served.point, served.state.hash()));
		[lots, put, allocated]
	}

	/// A state is taken over others there were of it: some of what's there is the same,
	/// some isn't, and some is where the point has nothing. Nothing's allocated.
	#[test]
	fn a_state_is_taken_a_lot_at_a_time() {
		let trees = Trees::new();
		let theirs = Served::new(20_000, 3);
		let before = Served::new(30_000, 3);
		let other = Served::new(9_000, 5);
		let dir = temp_dir("lot-state");
		let path = dir.join("state.dat");
		crate::state::create(&path).unwrap();
		let mut state = crate::state::open(&path).unwrap();
		for served in [&before, &other, &theirs] {
			let [lots, put, allocated] = take(served, &trees, &mut state);
			assert_eq!(allocated, 0);
			let outputs = served.point.next as usize / 5;
			assert!(put > outputs / PIECE_OUTPUTS, "{put}");
			assert!((put / PIECES..=put + 3).contains(&lots), "{lots} {put}");
		}
		// As it's there now, no list differs; the slots' top, a piece, is put in again.
		assert_eq!(take(&theirs, &trees, &mut state), [1, 1, 0]);
		assert!(state.swap(&theirs.state.hash()).unwrap());
		while state.tidy().unwrap() {}
		state.check(true).unwrap();
		drop(state);
		std::fs::remove_dir_all(&dir).unwrap();
	}

	/// Pieces that aren't what they were to be are given back, with who sent each; and
	/// the rest of the lot is put in.
	#[test]
	fn false_pieces_are_given_back_and_the_rest_put_in() {
		let trees = Trees::new();
		let (mut read, mut lot) = (Read::new(), Lot::new());
		let point = Point {
			height: 4,
			tip: [4; 32],
			next: 1 << 20,
		};
		let who = |peer| Some(crate::fetch::Who::of_test(peer));
		let piece = |k: u64| Unit::new(Tree::Outputs, 11, k.into()).unwrap();
		let mut root = [0; 32];
		for wrong in [vec![], vec![0], vec![1], vec![0, 2], vec![0, 1, 2]] {
			let mut state = load(SimDisk::new(), 4);
			lot.is_of(point);
			let mut expected = Vec::new();
			let mut good = Vec::new();
			for k in 0..PIECES {
				let unit = piece(k as u64);
				read.outputs.clear();
				read.outputs
					.push((unit.base() as u64 + 5, [k as u8; OUTPUT]));
				let mut hash = (trees.outputs).records_hash(unit.base() as u64, 11, &read.outputs);
				match wrong.contains(&k) {
					true => {
						hash[31] ^= 1;
						expected.push((unit, hash, who(k)));
					}
					false => good.extend_from_slice(&read.outputs),
				}
				lot.piece((unit, hash), &read, who(k));
			}
			lot.put_in(&trees, &mut state).unwrap();
			lot.wrong.sort_by_key(|(unit, ..)| unit.base());
			assert_eq!(lot.wrong, expected);
			assert!(lot.is_done());
			assert_eq!(lot.put, good.len());
			let (at, hash) = state.taking().unwrap();
			let tree = &trees.outputs;
			let outputs = tree.records_hash(0, crate::state_tree::HEIGHT, &good);
			assert_eq!((at, hash), (point, crate::state::of_outputs(&outputs)));
			assert_ne!(std::mem::replace(&mut root, hash), hash);
			lot.clear();
		}
	}

	/// There's room for so many parts to empty, and no more, and a few are emptied each go.
	#[test]
	fn a_lot_has_room_for_so_many_parts_to_empty() {
		let (trees, mut lot) = (Trees::new(), Lot::new());
		let mut state = load(SimDisk::new(), 4);
		let part = |k: usize| Unit::new(Tree::Outputs, 11, k as u128).unwrap();
		assert!((0..EMPTIES).all(|k| lot.empty(part(k))));
		assert!(!lot.empty(part(EMPTIES)));
		lot.is_of(Point {
			height: 4,
			tip: [4; 32],
			next: 1 << 20,
		});
		for go in 1..=EMPTIES / CLEARS {
			assert!(!lot.is_done());
			lot.put_in(&trees, &mut state).unwrap();
			assert_eq!(lot.is_done(), go == EMPTIES / CLEARS);
		}
		assert!(lot.empty(part(EMPTIES)));
	}

	/// A lot whose parts take more than one go to empty has what's left, its pieces too;
	/// and one let go then is as good as new.
	#[test]
	fn a_lot_with_much_to_empty_is_put_in_over_several_goes() {
		let trees = Trees::new();
		let (mut read, mut lot) = (Read::new(), Lot::new());
		let mut state = load(SimDisk::new(), 4);
		take(&Served::new(6_000, 1), &trees, &mut state);
		// Of the next point, in its place: nothing in one part, and one output in the other.
		let point = Point {
			height: 4,
			tip: [4; 32],
			next: 1 << 20,
		};
		let [low, high] = [0, 1].map(|k| Unit::new(Tree::Outputs, 17, k).unwrap());
		for finish in [false, true] {
			read.outputs.clear();
			read.outputs.push((7, [7; OUTPUT]));
			let hash = trees.outputs.records_hash(0, 17, &read.outputs);
			lot.is_of(point);
			lot.piece((low, hash), &read, None);
			assert!(lot.empty(high));
			lot.put_in(&trees, &mut state).unwrap();
			assert!(!lot.is_done() && lot.put == 0 && lot.pieces() == 1);
			let left = state.taken_in(low);
			assert!(left > 0 && left < 6_002, "{left}");
			let mut goes = 1;
			while finish && !lot.is_done() {
				lot.put_in(&trees, &mut state).unwrap();
				// (Looked at once: each part's there once.)
				assert!(lot.clears.len() <= 2);
				goes += 1;
			}
			lot.clear();
			assert_eq!(lot, Lot::new());
			if finish {
				// (7 outputs a commit.)
				assert!(goes > 6_000 / (7 * CLEARS) / 2, "{goes}");
				assert_eq!(state.taken_in(low), 1);
			}
		}
		state.give_up().unwrap();
		while state.tidy().unwrap() {}
		state.check(true).unwrap();
	}
}
