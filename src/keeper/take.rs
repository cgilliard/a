//! Taking the state at a sync point (see "State download" in
//! `docs/protocol.md`): when, at which point, and the units, top-down.
//!
//! - **When:** a chain is synced (`sync.dat`), and either its best header
//!   is at least two sync points' spacing (288) above our tip, or it parts
//!   from ours below the oldest block we can undo. A chain that parts from
//!   ours more than the horizon below our tip is refused: neither its
//!   blocks nor its state are taken.
//! - **The point:** the highest multiple of the spacing at least one
//!   spacing below the best header; or, if that isn't above where the
//!   chains part, the highest at all (a fork below a point taken lately).
//!   As the best header goes on, so does the point: what's taken goes on
//!   toward the new one.
//! - **The units:** the outputs' top first, which says the next position
//!   and the roots of the names and the slots, and is held to the point's
//!   header; then, depth-first, each part where what's taken differs from
//!   what its list says, of the outputs and of the names; and the slots,
//!   whole, put in a commit of their own. Any but one of the lowest height may
//!   come as a list, and several are asked at once: each only if what's yet
//!   to fetch has room for the parts of every list that may come
//!   (`LISTED`), or if none is asked. So what's yet to fetch stays bounded
//!   (`TODO`). Pieces are put a batch a commit (`BATCH`). A part empty at
//!   the point is emptied, a batch a commit; so is one where what's taken
//!   has more outputs than a piece can, before its piece is put (it's asked
//!   again). Each list is checked as it comes, and each piece read; the
//!   pieces' hashes are checked a batch at once, on the prover's threads
//!   (`par`), as it's put. One that isn't bans its sender, and is asked
//!   again.
//! - **The swap,** when nothing's left and what's taken is the point's
//!   state: then block sync goes on from the point.
//!
//! Nothing is allocated after it's made.

use super::{Out, World};
use crate::domain::Hash;
use crate::error::Error;
use crate::fetch::{Batch, Fetch, MILLI, Micros, Who};
use crate::header::Header;
use crate::mining::Hex;
use crate::names::{Names, NamesTree};
use crate::par;
use crate::slots::{SLOT, Slots, SlotsTree};
use crate::state::Point;
use crate::state_tree::{Record, RecordOf, StateTree};
use crate::state_unit::{
	self, Form, LIST, MOST_HEIGHTS, PIECE_NAMES, PIECE_OUTPUTS, PIECE_SLOTS, Tree, Unit,
};
use crate::store::Store;
use crate::touch;
use std::fs::File;

/// What's yet to fetch has room, before another unit that may be a list is
/// asked beside others, for this and the parts of every one asked that may
/// be.
const LISTED: usize = 16 * LIST;
/// Parts yet to fetch, at the most: `LISTED`; then, when one list is asked
/// at a time, those of a list of each height, depth-first, of the tree with
/// the most; a batch's pieces, found false, to fetch again; and the names'
/// and the slots' tops.
const TODO: usize = LISTED + (MOST_HEIGHTS - 1) * LIST + BATCH + 2;
/// Commits emptying parts, at most, each time it's polled.
pub(super) const CLEARS: usize = 4;
/// Pieces checked are put in the state a batch a commit, so the disk syncs
/// a batch's, not each piece's: at most this many. (A few in the tests.)
pub(super) const BATCH: usize = if cfg!(test) { 3 } else { 32 };
/// How long the first piece of a batch waits, at most, for the rest to
/// come: on a slow way the state goes on meanwhile.
pub(super) const BATCH_WAIT: Micros = 100 * MILLI;

/// The store: it's here while a state is taken, as no block is applied then.
fn here(store: &mut Option<Box<Store<File>>>) -> &mut Store<File> {
	store.as_deref_mut().expect("the store is here")
}

/// Whether a chain that's ours below `from` parts from ours below the
/// horizon (`Store::horizon`): then it's refused.
fn too_deep(from: u32, horizon: u32) -> bool {
	from - 1 < horizon
}

/// The heights the point is chosen by.
#[derive(Clone, Copy, Debug)]
struct Heights {
	/// The best header's, of the chain synced.
	best: u32,
	/// The lowest of that chain's not the store's: it parts from ours below.
	from: u32,
	/// The store's tip's; how many of its blocks aren't the chain's, and
	/// how many can be undone.
	tip: u32,
	undo: u32,
	undoable: u32,
}

/// The height of the sync point whose state is to be taken, sync points
/// `every` blocks apart, if one is: if the best header is two spacings above
/// our tip, or the chains part below what we can undo (see the module's
/// doc). Not for a chain that parts too deep (`parts_too_deep`).
fn point_of(at: Heights, every: u32) -> Option<u32> {
	let behind = at.best >= at.tip + 2 * every;
	let below = at.undo > at.undoable;
	if !behind && !below {
		return None;
	}
	let deep = at.best.saturating_sub(every) / every * every;
	let point = match deep >= at.from {
		true => deep,
		false => at.best / every * every,
	};
	(point >= at.from && point > 0).then_some(point)
}

/// What's being taken.
pub(super) struct Taking {
	/// The header of the point, and its next position once the top has
	/// come.
	point: Option<(Header, Option<u64>)>,
	/// Parts yet to fetch or empty, with their hashes at the point: the
	/// last pushed first.
	todo: Vec<(Unit, Hash)>,
	/// Units asked of fetching, with their hashes.
	asked: Vec<(Unit, Hash)>,
	/// Units asked at once, at the most.
	most: usize,
	/// How many pieces have been put in.
	pieces: u64,
	/// Pieces read, to check and put in the next commit: each its unit and
	/// its records' range in `batched` (of the outputs), `batched_names` or
	/// `batched_slots`; and in `checks`, the hash they must have, and who
	/// sent it if one did.
	batch: Vec<(Unit, std::ops::Range<usize>)>,
	checks: Vec<(Hash, Option<Who>)>,
	batched: Vec<Record>,
	batched_names: Vec<RecordOf<Names>>,
	batched_slots: Vec<RecordOf<Slots>>,
	/// When the batch's first came.
	batch_since: Option<Micros>,
	tree: StateTree,
	names_tree: NamesTree,
	slots_tree: SlotsTree,
	hashes: Vec<Hash>,
	differ: Vec<u128>,
	/// A piece's records, as read: of the outputs, the names, the slots.
	records: Vec<Record>,
	names: Vec<RecordOf<Names>>,
	slots: Vec<RecordOf<Slots>>,
}

impl Taking {
	/// Room to take a state, `most` units asked at once.
	pub(super) fn new(most: usize) -> Self {
		let mut taking = Self {
			point: None,
			todo: Vec::with_capacity(TODO),
			asked: Vec::with_capacity(most),
			most,
			pieces: 0,
			batch: Vec::with_capacity(BATCH),
			checks: Vec::with_capacity(BATCH),
			batched: Vec::with_capacity(BATCH * PIECE_OUTPUTS),
			batched_names: Vec::with_capacity(BATCH * PIECE_NAMES),
			batched_slots: Vec::with_capacity(BATCH * PIECE_SLOTS),
			batch_since: None,
			tree: StateTree::new(),
			names_tree: NamesTree::new(),
			slots_tree: SlotsTree::new(),
			hashes: Vec::with_capacity(LIST),
			differ: Vec::with_capacity(LIST),
			records: Vec::with_capacity(PIECE_OUTPUTS),
			names: Vec::with_capacity(PIECE_NAMES),
			slots: Vec::with_capacity(PIECE_SLOTS),
		};
		touch::vec(&mut taking.todo, (Unit::TOP, [1; 32]));
		touch::vec(&mut taking.asked, (Unit::TOP, [1; 32]));
		touch::vec(&mut taking.hashes, [1; 32]);
		touch::vec(&mut taking.differ, 1);
		touch::vec(&mut taking.records, (1, [1; crate::state_tree::OUTPUT]));
		touch::vec(&mut taking.batch, (Unit::TOP, 1..1));
		touch::vec(&mut taking.batched, (1, [1; crate::state_tree::OUTPUT]));
		touch::vec(&mut taking.batched_names, (1, [1; crate::name::RECORD]));
		touch::vec(&mut taking.batched_slots, (1, [1; SLOT]));
		touch::vec(&mut taking.names, (1, [1; crate::name::RECORD]));
		touch::vec(&mut taking.slots, (1, [1; SLOT]));
		taking
	}

	/// The hash of the part of `unit`, empty.
	fn empty(&self, unit: Unit) -> Hash {
		match unit.tree() {
			Tree::Outputs => self.tree.empty(unit.height()),
			Tree::Names => self.names_tree.empty(unit.height()),
			Tree::Slots => self.slots_tree.empty(unit.height()),
		}
	}

	/// Whether a state is being taken.
	pub(super) fn is_on(&self) -> bool {
		self.point.is_some()
	}

	/// The units asked for, with their hashes.
	#[cfg(test)]
	pub(super) fn asked(&self) -> &[(Unit, Hash)] {
		&self.asked
	}

	/// Pieces waiting in the batch, and how many have been put in.
	#[cfg(test)]
	pub(super) fn batched(&self) -> (usize, u64) {
		(self.batch.len(), self.pieces)
	}

	/// Nothing's asked.
	#[cfg(test)]
	pub(super) fn forget_asked(&mut self) {
		self.asked.clear();
	}

	/// `unit` is asked, of hash `hash`.
	#[cfg(test)]
	pub(super) fn ask(&mut self, unit: Unit, hash: Hash) {
		self.asked.push((unit, hash));
	}

	#[cfg(test)]
	pub(super) fn tree(&self) -> &StateTree {
		&self.tree
	}

	/// The point's header, once taking it has begun.
	#[cfg(test)]
	pub(super) fn point(&self) -> Option<Header> {
		self.point.map(|(header, _)| header)
	}

	/// The point's next position, once its top is taken.
	#[cfg(test)]
	pub(super) fn next(&self) -> Option<u64> {
		self.point.and_then(|(_, next)| next)
	}

	/// The parts yet to fetch or empty, the last first.
	#[cfg(test)]
	pub(super) fn todo(&mut self) -> &mut Vec<(Unit, Hash)> {
		&mut self.todo
	}

	/// Nothing's being taken: what was asked is forgotten.
	pub(super) fn stop(&mut self, fetch: &mut Fetch) {
		if let Some((header, _)) = self.point.take() {
			fetch.forget_units(&header.id());
		}
		self.todo.clear();
		self.asked.clear();
		self.pieces = 0;
		self.batch.clear();
		self.checks.clear();
		self.batched.clear();
		self.batched_names.clear();
		self.batch_since = None;
	}
}

impl<P: FnMut(&[u8], &Hash, &Hash) -> bool> World<P> {
	/// Whether the chain synced parts from ours more than the horizon below
	/// our tip: it's refused.
	pub(super) fn parts_too_deep(&mut self) -> bool {
		let base = self.base();
		// (Not while it goes on from our tip.)
		base < self.known.tip().height && too_deep(base + 1, self.known.horizon())
	}

	/// The header of the sync point whose state is to be taken now, if one
	/// is (see the module's doc).
	fn sync_point(&mut self, out: &mut impl Out) -> Option<Header> {
		let best = self.sync.tip()?;
		if self.parts_too_deep() {
			// Not to be: `SyncFile::check` lets a chain go once our tip moves
			// off it, and header sync refuses one that parts too deep. If it
			// did, it goes.
			let tip = self.sync.header(best);
			if let Some(tip) = self.kept(tip, None) {
				self.headers.refuse(&tip);
				self.log_refused(out);
			}
			let forgot = self.sync.forget();
			self.kept(forgot, ());
			return None;
		}
		let (tip, base) = (self.known.tip().height, self.base());
		let every = self.store().state().sync_every() as u32;
		let heights = Heights {
			best,
			from: base + 1,
			tip,
			undo: tip - base,
			undoable: self.known.state().undoable as u32,
		};
		let point = point_of(heights, every)?;
		self.ours(point)
	}

	/// Does what's due in taking a state: begins, goes on toward another
	/// point, gives up, asks for units, empties parts, swaps; and frees what
	/// went, a batch at a time. Whether there's more to do at once.
	pub(super) fn take_state(&mut self, fetch: &mut Fetch, out: &mut impl Out) -> bool {
		// (Once a block that's being applied has been.)
		if self.store.is_none() {
			return false;
		}
		let wanted = self.sync_point(out);
		let Some(header) = wanted else {
			self.taking.stop(fetch);
			if let Some((point, _)) = self.store().state().taking() {
				out.log(format_args!(
					"Gave up the state at {}: it's no longer wanted",
					point.height
				));
				let given = here(&mut self.store).state_mut().give_up();
				self.kept(given, ());
			}
			return self.tidy();
		};
		if self.taking.point.map(|(at, _)| at) != Some(header) {
			self.taking.stop(fetch);
			// Blocks aren't fetched meanwhile.
			for &(id, _) in &self.asked {
				fetch.forget(&id);
			}
			self.asked.clear();
			for held in &mut self.held {
				held.live = false;
			}
			self.ahead.clear();
			// If the node stops as it's taken, it goes on with it from there.
			let written = self.sync.write();
			self.kept(written, ());
			out.log(format_args!(
				"Taking the state at {} {}",
				header.height,
				Hex(&header.id())
			));
			// Its pieces are checked on the prover's threads.
			par::start_all();
			self.taking.point = Some((header, None));
		}
		let id = header.id();
		let Some((_, Some(next))) = self.taking.point else {
			// The top first, once what went before is freed.
			let more = self.tidy();
			if self.store().state().can_take()
				&& self.taking.asked.is_empty()
				&& fetch.want_unit(&id, Unit::TOP)
			{
				self.taking.asked.push((Unit::TOP, header.state));
			}
			return more;
		};
		let t = &self.taking;
		let due = t
			.batch_since
			.is_some_and(|since| self.now >= since + BATCH_WAIT);
		let full = t.batch.len() == BATCH;
		if !t.batch.is_empty() && (t.asked.is_empty() || due || full) {
			let put = self.put_batch(fetch, out);
			self.kept(put, ());
		}
		let mut clears = 0;
		let mut more = !self.taking.batch.is_empty();
		while let Some(&(unit, hash)) = self.taking.todo.last() {
			if hash == self.taking.empty(unit) {
				// Emptied here, nothing fetched: as many rooms or none.
				let cleared = here(&mut self.store).state_mut().clear(unit);
				clears += 1;
				if !self.kept(cleared, true) {
					more = true;
					break;
				}
				self.taking.todo.pop();
				if clears == CLEARS {
					more = true;
					break;
				}
				continue;
			}
			// What may come as a list, only with room for its parts and those
			// of all that may come so: or alone.
			let t = &self.taking;
			let lists = t.asked.iter().filter(|(u, _)| u.below().is_some()).count();
			let room = t.todo.len() + (lists + 1) * LIST <= LISTED;
			let list = unit.below().is_some() && lists > 0 && !room;
			let full = t.asked.len() == t.most;
			if full || list || !fetch.want_unit(&id, unit) {
				break;
			}
			self.taking.todo.pop();
			self.taking.asked.push((unit, hash));
		}
		let t = &self.taking;
		if t.todo.is_empty() && t.asked.is_empty() && t.batch.is_empty() {
			self.swap(&header, next, fetch, out);
			return true;
		}
		more
	}

	/// Frees a batch of what went, if anything is going and no state is
	/// being taken. Whether there's more.
	fn tidy(&mut self) -> bool {
		let state = self.store().state();
		if state.can_take() || state.taking().is_some() {
			return false;
		}
		let tidied = here(&mut self.store).state_mut().tidy();
		self.kept(tidied, false)
	}

	/// Nothing's left of the state at the point `header`: swapped in if it's
	/// the point's, else the top is asked for again.
	fn swap(&mut self, header: &Header, next: u64, fetch: &mut Fetch, out: &mut impl Out) {
		let pieces = self.taking.pieces;
		// If the power goes as it's swapped in, the rest is made from there: it's in
		// its file, which is made to stay as it's swapped.
		if let Err(error) = self.sync.write() {
			self.failed.get_or_insert(error);
			return;
		}
		let store = here(&mut self.store);
		let swapped = store.swap(&self.sync);
		store.tell_known(&mut self.known);
		if !self.kept(swapped, true) {
			// What's taken differs, though no list said so: from the top
			// again.
			out.log(format_args!(
				"The state taken at {} isn't the point's: again from the top",
				header.height
			));
			self.taking.point = Some((*header, None));
			return;
		}
		self.taking.stop(fetch);
		// (The wallet reads what it holds of this one, and the mempool lets go of all it
		// held, which was held to the state before: each once it sees that the chain's
		// there, by no blocks of its own.)
		out.log(format_args!(
			"Took the state at {} {}: {} outputs placed, {} pieces fetched",
			header.height,
			Hex(&header.id()),
			next,
			pieces
		));
		let after = (self.sync.check(&self.known)).and_then(|()| self.read_tip());
		self.kept(after, ());
		self.moves += 1;
		self.told_at = None;
	}

	/// The unit `unit` of the state at `point` came whole, `bytes`: whether
	/// it's the one. One no longer asked for is let go.
	pub(super) fn unit_came(
		&mut self,
		point: &Hash,
		unit: Unit,
		bytes: &[u8],
		from: Option<Who>,
	) -> Batch {
		let Some((header, next)) = self.taking.point else {
			return Batch::Held;
		};
		let asked = self.taking.asked.iter().position(|(u, _)| *u == unit);
		let (Some(at), true) = (asked, header.id() == *point) else {
			return Batch::Held;
		};
		let piece = state_unit::form_of(unit, bytes) == Some(Form::Piece);
		if piece && self.taking.batch.len() == BATCH {
			// Told again once the batch is put.
			return Batch::Wait;
		}
		let hash = self.taking.asked[at].1;
		let taken = match next {
			_ if unit == Unit::TOP => self.took_top(&header, bytes, from),
			Some(next) => {
				let t = &mut self.taking;
				let hashes = &mut t.hashes;
				let read = match unit.tree() {
					Tree::Outputs => {
						let records = &mut t.records;
						state_unit::read_unit(&t.tree, unit, next, &hash, bytes, hashes, records)
					}
					Tree::Names => {
						let names = &mut t.names;
						state_unit::read_unit(
							&t.names_tree,
							unit,
							next,
							&hash,
							bytes,
							hashes,
							names,
						)
					}
					Tree::Slots => {
						let slots = &mut t.slots;
						state_unit::read_unit(
							&t.slots_tree,
							unit,
							next,
							&hash,
							bytes,
							hashes,
							slots,
						)
					}
				};
				read.map(|form| self.took(unit, hash, form, next, from))
			}
			None => unreachable!("a part before the top"),
		};
		let Some(result) = taken else {
			return Batch::False(0);
		};
		self.taking.asked.swap_remove(at);
		self.kept(result, ());
		Batch::Held
	}

	/// The unit `unit` of hash `hash` came from `from`, as `form`, read (a
	/// list's hashes in `self.taking.hashes`, a piece's records in
	/// `self.taking.records`): a list's parts that differ are yet to fetch; a
	/// piece is batched, or if what's taken has more outputs there than a
	/// piece can, emptied there first and asked again.
	fn took(
		&mut self,
		unit: Unit,
		hash: Hash,
		form: Form,
		next: u64,
		from: Option<Who>,
	) -> Result<(), Error> {
		if form == Form::List {
			return self.parts_of(unit, next);
		}
		if unit.below().is_some() && self.store().state().crowded(unit)? {
			// The last pushed is first: emptied, then asked again. (Room: it
			// was asked as one that may be a list.)
			let t = &mut self.taking;
			let empty = t.empty(unit);
			t.todo.push((unit, hash));
			t.todo.push((unit, empty));
			return Ok(());
		}
		self.batch(unit, hash, from)
	}

	/// The piece `unit` came, its records read (in `self.taking.records`),
	/// from `from`: it's checked and put with the next batch, which has room
	/// for it (see `unit_came`).
	fn batch(&mut self, unit: Unit, hash: Hash, from: Option<Who>) -> Result<(), Error> {
		let t = &mut self.taking;
		assert!(t.batch.len() < BATCH, "room in the batch");
		let range = match unit.tree() {
			Tree::Outputs => {
				let start = t.batched.len();
				t.batched.extend_from_slice(&t.records);
				start..t.batched.len()
			}
			Tree::Names => {
				let start = t.batched_names.len();
				t.batched_names.extend_from_slice(&t.names);
				start..t.batched_names.len()
			}
			Tree::Slots => {
				let start = t.batched_slots.len();
				t.batched_slots.extend_from_slice(&t.slots);
				start..t.batched_slots.len()
			}
		};
		t.batch.push((unit, range));
		t.checks.push((hash, from));
		t.batch_since.get_or_insert(self.now);
		Ok(())
	}

	/// The piece `unit` came from nobody in particular, `records` as read:
	/// batched as one that came.
	#[cfg(test)]
	pub(super) fn piece_came(&mut self, unit: Unit, records: &[Record]) -> Result<(), Error> {
		let hash = (self.taking.tree).records_hash(unit.base() as u64, unit.height(), records);
		self.taking.records.clear();
		self.taking.records.extend_from_slice(records);
		self.batch(unit, hash, None)
	}

	/// The pieces of the batch are checked, at once on the prover's threads
	/// (`par`), and those that hold put in the state, in one commit. One
	/// that doesn't is fetched again, and whoever sent it banned.
	fn put_batch(&mut self, fetch: &mut Fetch, out: &mut impl Out) -> Result<(), Error> {
		let t = &mut self.taking;
		let mut holds = [false; BATCH];
		let (batch, checks) = (&t.batch, &t.checks);
		let (tree, names_tree, slots_tree) = (&t.tree, &t.names_tree, &t.slots_tree);
		let (batched, batched_names) = (&t.batched, &t.batched_names);
		let batched_slots = &t.batched_slots;
		par::fill(&mut holds[..batch.len()], 1, |k| {
			let ((unit, records), (hash, _)) = (&batch[k], &checks[k]);
			match unit.tree() {
				Tree::Outputs => {
					state_unit::piece_holds(tree, *unit, hash, &batched[records.clone()])
				}
				Tree::Names => {
					let names = &batched_names[records.clone()];
					state_unit::piece_holds(names_tree, *unit, hash, names)
				}
				Tree::Slots => {
					let slots = &batched_slots[records.clone()];
					state_unit::piece_holds(slots_tree, *unit, hash, slots)
				}
			}
		});
		// Those that don't hold: fetched again, their senders banned.
		let mut banned = [0; BATCH];
		let mut bans = 0;
		for k in (0..t.batch.len()).rev() {
			if holds[k] {
				continue;
			}
			let (unit, _) = t.batch.swap_remove(k);
			let (hash, from) = t.checks.swap_remove(k);
			if t.todo.len() < t.todo.capacity() {
				t.todo.push((unit, hash));
			}
			if let Some(peer) = from.and_then(|from| fetch.ban_sender(from)) {
				banned[bans] = peer;
				bans += 1;
			}
		}
		let state = here(&mut self.store).state_mut();
		state.put_pieces(&t.batch, (&t.batched, &t.batched_names, &t.batched_slots))?;
		t.pieces += t.batch.len() as u64;
		t.batch.clear();
		t.checks.clear();
		t.batched.clear();
		t.batched_names.clear();
		t.batched_slots.clear();
		t.batch_since = None;
		for &peer in &banned[..bans] {
			self.ban(peer, out);
		}
		Ok(())
	}

	/// The outputs' top came, from `from`: its next position, the names' and
	/// the slots' roots, and its list or piece, if they're the point's
	/// header's; the state taken goes toward the point; the names' and the
	/// slots' tops are yet to fetch; and it's taken as another unit is
	/// (`took`).
	fn took_top(
		&mut self,
		header: &Header,
		bytes: &[u8],
		from: Option<Who>,
	) -> Option<Result<(), Error>> {
		let t = &mut self.taking;
		let top = state_unit::take_top(&t.tree, header, bytes, &mut t.hashes, &mut t.records)?;
		let next = top.head.next;
		t.point = Some((*header, Some(next)));
		// (Room: it was asked as one that may be a list.)
		t.todo.push((Unit::top(Tree::Slots), top.head.slots));
		t.todo.push((Unit::top(Tree::Names), top.head.names));
		let point = Point {
			height: u64::from(header.height),
			tip: header.id(),
			next,
		};
		let state = here(&mut self.store).state_mut();
		if state.taking().map(|(at, _)| at) != Some(point)
			&& let Err(e) = state.take(point)
		{
			return Some(Err(e));
		}
		Some(self.took(Unit::TOP, top.outputs, top.form, next, from))
	}

	/// The parts of the list `unit` (its hashes in `self.taking.hashes`) in
	/// which what's taken differs, yet to fetch: depth-first, so what's yet
	/// to fetch is at most `TODO`.
	fn parts_of(&mut self, unit: Unit, next: u64) -> Result<(), Error> {
		let t = &mut self.taking;
		let state = here(&mut self.store).state_mut();
		state.differs(unit, &t.hashes, &mut t.differ)?;
		let first = unit.parts(next).start;
		let empty = t.empty(unit.part(first));
		for &index in &t.differ {
			let hash = t.hashes.get((index - first) as usize).copied();
			t.todo.push((unit.part(index), hash.unwrap_or(empty)));
		}
		Ok(())
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	/// Of a chain that parts from ours below `from`.
	fn at(best: u32, from: u32, tip: u32, undoable: u32) -> Option<u32> {
		let heights = Heights {
			best,
			from,
			tip,
			undo: tip - (from - 1),
			undoable,
		};
		point_of(heights, 144)
	}

	/// Two spacings behind: the point at least one spacing below the best,
	/// on the grid.
	#[test]
	fn a_node_behind_takes_the_point_a_spacing_below_the_best() {
		// A new node.
		assert_eq!(at(288, 1, 0, 0), Some(144));
		assert_eq!(at(431, 1, 0, 0), Some(144));
		assert_eq!(at(432, 1, 0, 0), Some(288));
		assert_eq!(at(1_000_000, 1, 0, 0), Some(999_792));
		// Less behind: the blocks are fetched.
		assert_eq!(at(287, 1, 0, 0), None);
		assert_eq!(at(1_287, 1_001, 1_000, 1_000), None);
		// Behind on our chain, with every block undoable.
		assert_eq!(at(1_288, 1_001, 1_000, 1_000), Some(1_008));
		assert_eq!(at(1_431, 1_001, 1_000, 1_000), Some(1_152));
	}

	/// A chain that parts from ours below what we can undo: its point,
	/// though that's less than a spacing below the best header when the
	/// first a spacing below isn't on it.
	#[test]
	fn a_fork_below_what_we_can_undo_takes_a_point_on_it() {
		// Took the state at 1,008, and has 10 blocks since; a chain parts
		// at 1,000 (from 1,001), its best header at 1,020.
		assert_eq!(at(1_020, 1_001, 1_018, 10), Some(1_008));
		// A spacing below the best is on it.
		assert_eq!(at(1_200, 1_001, 1_018, 10), Some(1_008));
		assert_eq!(at(1_300, 1_001, 1_018, 10), Some(1_152));
		// Within what we can undo: the blocks are fetched.
		assert_eq!(at(1_020, 1_009, 1_018, 10), None);
		assert_eq!(at(1_020, 1_008, 1_018, 10), Some(1_008));
		// No point on it yet: none.
		assert_eq!(at(1_007, 1_001, 1_005, 0), None);
		// Never the first header.
		assert_eq!(at(100, 1, 50, 0), None);
	}

	/// A chain is refused if it parts more than the horizon below our tip.
	#[test]
	fn a_chain_that_parts_too_deep_is_refused() {
		// Our tip at 0, 1,008, 1,009 and 2,000: the horizon 1,008 below.
		assert!(!too_deep(1, 0));
		assert!(!too_deep(1, 0));
		assert!(too_deep(1, 1));
		assert!(!too_deep(993, 992));
		assert!(too_deep(992, 992));
	}

	/// Points every 4 blocks, as the keeper's tests have them.
	#[test]
	fn points_as_far_apart_as_the_state_has_them() {
		let heights = Heights {
			best: 22,
			from: 1,
			tip: 0,
			undo: 0,
			undoable: 0,
		};
		assert_eq!(point_of(heights, 4), Some(16));
		assert_eq!(point_of(Heights { best: 7, ..heights }, 4), None);
		assert_eq!(point_of(Heights { best: 8, ..heights }, 4), Some(4));
		// Once it's taken, our tip on the chain: the blocks after it.
		let after = Heights { tip: 16, ..heights };
		assert_eq!(point_of(after, 4), None);
	}
}
