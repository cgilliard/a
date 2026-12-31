//! Taking the state at a sync point (see "State download" in
//! `docs/protocol.md`): when, at which point, and the units, top-down. This is the
//! network thread's part, which fetches them; the chain thread's, which puts them in
//! the chain's files, is a [`Lot`]'s.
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
//!   whole. Any but one of the lowest height may come as a list, and several
//!   are asked at once: each only if what's yet to fetch has room for the
//!   parts of every list that may come (`LISTED`), or if none is asked. So
//!   what's yet to fetch stays bounded (`TODO`).
//! - **What comes** is read, and a list held to its hash: one that isn't it
//!   bans its sender, and is asked again. Then it goes in the lot that's
//!   being filled, and that to the chain thread: at once if there's a list
//!   in it, whose parts are to fetch then; else once it's full, or its first
//!   has waited `LOT_WAIT`, or nothing more is asked. There's one lot more,
//!   so the next is filled as one is put in. While that's full, what comes
//!   waits in fetching's rooms.
//! - **The swap,** when nothing's left: if what's taken is the point's
//!   state, block sync goes on from there, and if not, it's from the top
//!   again. The chain thread swaps it in, and makes the rest of the store
//!   from `sync.dat`, where nothing may be written meanwhile. So headers
//!   that come then wait, and who tells of a tip isn't heard: they tell of
//!   it again.
//! - **What went** is freed a batch at a time, by the chain thread too: a
//!   batch, a block, and so on, if there are blocks to apply.
//!
//! Nothing is allocated after it's made.

use super::{Out, World};
use crate::chain::{Order, Task};
use crate::domain::Hash;
use crate::fetch::{Fetch, MILLI, Micros, Who};
use crate::header::Header;
use crate::lot::{LISTS, Lot, PIECES, Read, Trees};
use crate::mining::Hex;
use crate::par;
use crate::state::Point;
use crate::state_unit::{self, Form, LIST, MOST_HEIGHTS, Tree, Unit};
use crate::touch;

/// What's yet to fetch has room, before another unit that may be a list is
/// asked beside others, for this and the parts of every one asked that may
/// be.
const LISTED: usize = LISTS * LIST;
/// Parts yet to fetch, at the most: `LISTED`; then, when one list is asked
/// at a time, those of a list of each height, depth-first, of the tree with
/// the most; the pieces of both lots, found false, to fetch again; and the
/// names' and the slots' tops.
const TODO: usize = LISTED + (MOST_HEIGHTS - 1) * LIST + 2 * PIECES + 2;
/// How long the first piece of a lot waits, at most, for the rest to
/// come: on a slow way the state goes on meanwhile.
pub(super) const LOT_WAIT: Micros = 100 * MILLI;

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
	/// How many blocks sync points are apart.
	every: u32,
	/// How many pieces have been put in.
	pieces: u64,
	/// The lot being filled, and when its first came. And the other: free; or done in part,
	/// and to go to the chain thread again; or neither, while that has it, and then how
	/// many lists are in it.
	filling: Box<Lot>,
	since: Option<Micros>,
	free: Option<Box<Lot>>,
	rest: Option<Box<Lot>>,
	away: usize,
	/// The chain thread is swapping it in.
	swapping: bool,
	trees: Trees,
	/// What came last, as read.
	read: Read,
}

impl Taking {
	/// Room to take a state, `most` units asked at once, with sync points `every` blocks
	/// apart.
	pub(super) fn new(most: usize, every: u32) -> Self {
		let mut taking = Self {
			point: None,
			todo: Vec::with_capacity(TODO),
			asked: Vec::with_capacity(most),
			most,
			every,
			pieces: 0,
			filling: Box::new(Lot::new()),
			since: None,
			free: Some(Box::new(Lot::new())),
			rest: None,
			away: 0,
			swapping: false,
			trees: Trees::new(),
			read: Read::new(),
		};
		touch::vec(&mut taking.todo, (Unit::TOP, [1; 32]));
		touch::vec(&mut taking.asked, (Unit::TOP, [1; 32]));
		taking
	}

	/// Whether a state is being taken.
	pub(super) fn is_on(&self) -> bool {
		self.point.is_some()
	}

	/// Whether the chain thread is swapping it in: then nothing may be written to
	/// `sync.dat`.
	pub(super) fn is_swapping(&self) -> bool {
		self.swapping
	}

	/// The units asked for, with their hashes.
	#[cfg(test)]
	pub(super) fn asked(&self) -> &[(Unit, Hash)] {
		&self.asked
	}

	/// Pieces waiting in the lot that's being filled, and how many have been put in.
	#[cfg(test)]
	pub(super) fn waiting(&self) -> (usize, u64) {
		(self.filling.pieces(), self.pieces)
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

	/// The chain thread has a lot with `lists` lists.
	#[cfg(test)]
	pub(super) fn has_away(&mut self, lists: usize) {
		self.away = lists;
	}

	#[cfg(test)]
	pub(super) fn tree(&self) -> &crate::state_tree::StateTree {
		&self.trees.outputs
	}

	/// The point's header, once taking it has begun.
	#[cfg(test)]
	pub(super) fn point(&self) -> Option<Header> {
		self.point.map(|(header, _)| header)
	}

	/// The point's next position is `next`.
	#[cfg(test)]
	pub(super) fn is_at(&mut self, next: u64) {
		self.point = self.point.map(|(header, _)| (header, Some(next)));
	}

	/// The parts yet to fetch or empty, the last first.
	#[cfg(test)]
	pub(super) fn todo(&mut self) -> &mut Vec<(Unit, Hash)> {
		&mut self.todo
	}

	/// Nothing's being taken: what was asked is forgotten, and what came. (What the chain
	/// thread has is let go once it's back.)
	pub(super) fn stop(&mut self, fetch: &mut Fetch) {
		if let Some((header, _)) = self.point.take() {
			fetch.forget_units(&header.id());
		}
		self.todo.clear();
		self.asked.clear();
		self.pieces = 0;
		self.filling.clear();
		self.since = None;
		if let Some(mut lot) = self.rest.take() {
			lot.clear();
			self.free = Some(lot);
		}
	}

	/// Whether there's room in the lot for the unit `unit`, which begins with `head`: a list
	/// isn't asked for unless there is.
	pub(super) fn has_room(&self, unit: Unit, head: &[u8]) -> bool {
		self.filling.pieces() < PIECES || state_unit::form_of(unit, head) != Some(Form::Piece)
	}

	/// The first parts yet to fetch are asked of `fetch`, as many as there's room for;
	/// those that the point, whose id is `id`, has nothing in go in the lot, to be
	/// emptied.
	fn ask_more(&mut self, id: &Hash, now: Micros, fetch: &mut Fetch) {
		while let Some(&(unit, hash)) = self.todo.last() {
			if hash == self.trees.empty(unit) {
				// Nothing's fetched for it.
				if !self.filling.empty(unit) {
					break;
				}
				self.since.get_or_insert(now);
				self.todo.pop();
				continue;
			}
			// What may come as a list, only with room for its parts and those
			// of all that came or may come so: or alone.
			let asked = self.asked.iter().filter(|(u, _)| u.below().is_some());
			let lists = asked.count() + self.filling.lists() + self.away;
			let room = self.todo.len() + (lists + 1) * LIST <= LISTED;
			let list = unit.below().is_some() && lists > 0 && !room;
			let full = self.asked.len() == self.most;
			if full || list || !fetch.want_unit(id, unit) {
				break;
			}
			self.todo.pop();
			self.asked.push((unit, hash));
		}
	}

	/// The unit `unit` of hash `hash` came from `from`, as `form`, read (`self.read`): it
	/// goes in the lot.
	fn took(&mut self, (unit, hash): (Unit, Hash), form: Form, from: Option<Who>, now: Micros) {
		match form {
			Form::List => self.filling.list(unit, &self.read.hashes),
			Form::Piece => self.filling.piece((unit, hash), &self.read, from),
		}
		self.since.get_or_insert(now);
	}

	/// The piece `unit` came from nobody in particular, `records` as read, as one that was
	/// asked for.
	#[cfg(test)]
	pub(super) fn piece_came(
		&mut self,
		unit: Unit,
		records: &[crate::state_tree::Record],
		now: Micros,
	) {
		let hash = (self.trees.outputs).records_hash(unit.base() as u64, unit.height(), records);
		self.read.outputs.clear();
		self.read.outputs.extend_from_slice(records);
		self.took((unit, hash), Form::Piece, None, now);
	}

	/// The outputs' top came, from `from`: its next position, the names' and
	/// the slots' roots, and its list or piece, if they're those of the point, whose header
	/// is `header`. Then the names' and the slots' tops are yet to fetch, and it's taken as
	/// another unit is ([`Taking::took`]). Whether it's the one.
	fn took_top(&mut self, header: &Header, bytes: &[u8], from: Option<Who>, now: Micros) -> bool {
		let (hashes, records) = (&mut self.read.hashes, &mut self.read.outputs);
		let top = state_unit::take_top(&self.trees.outputs, header, bytes, hashes, records);
		let Some(top) = top else {
			return false;
		};
		self.point = Some((*header, Some(top.head.next)));
		// (Room: it was asked as one that may be a list.)
		(self.todo).push((Unit::top(Tree::Slots), top.head.slots));
		(self.todo).push((Unit::top(Tree::Names), top.head.names));
		self.took((Unit::TOP, top.outputs), top.form, from, now);
		true
	}

	/// The unit `unit` came, `bytes`, which isn't the outputs' top: whether it's laid out as
	/// one at a point whose next position is `next`, and if it's a list, of the hash `hash`.
	/// Which it is.
	fn read(&mut self, unit: Unit, next: u64, hash: &Hash, bytes: &[u8]) -> Option<Form> {
		let (trees, hashes) = (&self.trees, &mut self.read.hashes);
		match unit.tree() {
			Tree::Outputs => {
				let records = &mut self.read.outputs;
				state_unit::read_unit(&trees.outputs, unit, next, hash, bytes, hashes, records)
			}
			Tree::Names => {
				let records = &mut self.read.names;
				state_unit::read_unit(&trees.names, unit, next, hash, bytes, hashes, records)
			}
			Tree::Slots => {
				let records = &mut self.read.slots;
				state_unit::read_unit(&trees.slots, unit, next, hash, bytes, hashes, records)
			}
		}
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
		let heights = Heights {
			best,
			from: base + 1,
			tip,
			undo: tip - base,
			undoable: self.known.state().undoable as u32,
		};
		let point = point_of(heights, self.taking.every)?;
		self.ours(point)
	}

	/// Does what's due in taking a state: begins, goes on toward another
	/// point, stops, asks for units, and has the chain thread do its part. When it's to be
	/// called again, if nothing comes by then.
	pub(super) fn take_state(&mut self, fetch: &mut Fetch, out: &mut impl Out) -> Option<Micros> {
		// (One's begun once a block that's being applied has been.)
		if self.taking.swapping || (self.store.is_none() && !self.taking.is_on()) {
			return None;
		}
		let Some(header) = self.sync_point(out) else {
			// (What's taken of it goes as it's tidied.)
			self.taking.stop(fetch);
			return None;
		};
		if self.taking.point.map(|(at, _)| at) != Some(header) {
			// (Another, once what was handed in of the one before is back.)
			self.store.as_ref()?;
			self.begin(&header, fetch, out);
		}
		let id = header.id();
		let Some((_, Some(next))) = self.taking.point else {
			// The top first, once what went before is freed.
			let store = self.store.as_deref()?;
			if !store.state().can_take() {
				self.tidy(out);
			} else if self.taking.asked.is_empty() && fetch.want_unit(&id, Unit::TOP) {
				self.taking.asked.push((Unit::TOP, header.state));
			}
			return None;
		};
		self.taking.ask_more(&id, self.now, fetch);
		let point = Point {
			height: u64::from(header.height),
			tip: id,
			next,
		};
		self.hand_over(point, out)
	}

	/// The state at the point whose header is `header` is to be taken, from now on.
	fn begin(&mut self, header: &Header, fetch: &mut Fetch, out: &mut impl Out) {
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
		self.taking.point = Some((*header, None));
	}

	/// Has the chain thread go on, if it has nothing to do: with what's left of the last
	/// lot, or the next, if it's time (see the module's doc); or with the swap, if that was
	/// all. When it's time for the next, if it isn't.
	fn hand_over(&mut self, point: Point, out: &mut impl Out) -> Option<Micros> {
		self.store.as_ref()?;
		let t = &mut self.taking;
		if let Some(lot) = t.rest.take() {
			self.order(Task::Put(lot), out);
			return None;
		}
		if t.filling.is_done() {
			if t.todo.is_empty() && t.asked.is_empty() {
				self.order_swap(out);
			}
			return None;
		}
		let due = t.since.map_or(0, |since| since + LOT_WAIT);
		let full = t.filling.pieces() == PIECES;
		if t.filling.lists() == 0 && !full && !t.asked.is_empty() && self.now < due {
			return Some(due);
		}
		let next = t.free.take().expect("it's here, as the store is");
		let mut lot = std::mem::replace(&mut t.filling, next);
		(t.since, t.away) = (None, lot.lists());
		lot.is_of(point);
		self.order(Task::Put(lot), out);
		None
	}

	/// Has the chain thread do `task`: it has nothing to do.
	pub(super) fn order(&mut self, task: Task, out: &mut impl Out) {
		let store = self.store.take().expect("the store is here");
		out.order(Order { store, task });
	}

	/// The chain thread has put in `lot`, or a part of it: its lists' parts that differ are
	/// yet to fetch; and so are its pieces that weren't what they were to be, whose senders
	/// are banned. (If it isn't wanted any more, all of that goes as the next is begun, or
	/// as it's seen that none is to be.)
	pub(super) fn lot_came(&mut self, mut lot: Box<Lot>, fetch: &mut Fetch, out: &mut impl Out) {
		let t = &mut self.taking;
		t.away = 0;
		t.pieces += std::mem::take(&mut lot.put) as u64;
		t.todo.append(&mut lot.parts);
		for (unit, hash, from) in lot.wrong.drain(..) {
			self.taking.todo.push((unit, hash));
			if let Some(peer) = from.and_then(|from| fetch.ban_sender(from)) {
				self.ban(peer, out);
			}
		}
		if !lot.is_done() {
			self.taking.rest = Some(lot);
			return;
		}
		lot.clear();
		self.taking.free = Some(lot);
	}

	/// Nothing's left of the state at the point: it's to be swapped in.
	fn order_swap(&mut self, out: &mut impl Out) {
		// If the power goes as it's swapped in, the rest is made from there: it's in
		// its file, which is made to stay as it's swapped.
		let along = self.sync.write().and_then(|()| self.sync.reader());
		if let Some(along) = self.kept(along, None) {
			self.taking.swapping = true;
			self.order(Task::Swap(along), out);
		}
	}

	/// The chain thread has swapped in the state taken, if it's `whole`: else it's not the
	/// point's, though no list said so, and the top is asked for again.
	pub(super) fn swapped(&mut self, whole: bool, fetch: &mut Fetch, out: &mut impl Out) {
		self.taking.swapping = false;
		let Some((header, next)) = self.taking.point else {
			unreachable!("it isn't stopped as it's swapped in");
		};
		if !whole {
			out.log(format_args!(
				"The state taken at {} isn't the point's: again from the top",
				header.height
			));
			self.taking.point = Some((header, None));
			return;
		}
		let pieces = self.taking.pieces;
		self.taking.stop(fetch);
		// (The wallet reads what it holds of this one, and the mempool lets go of all it
		// held, which was held to the state before: each once it sees that the chain's
		// there, by no blocks of its own.)
		out.log(format_args!(
			"Took the state at {} {}: {} outputs placed, {} pieces fetched",
			header.height,
			Hex(&header.id()),
			next.unwrap_or_default(),
			pieces
		));
		let after = (self.sync.check(&self.known)).and_then(|()| self.read_tip());
		self.kept(after, ());
		self.moved();
		self.told_at = None;
	}

	/// Has the chain thread free some of what went, if it has nothing to do, and no state is
	/// being taken; or give up one that isn't wanted.
	pub(super) fn tidy(&mut self, out: &mut impl Out) {
		let Some(store) = self.store.as_deref() else {
			return;
		};
		let taking = store.state().taking();
		if let Some((point, _)) = taking.filter(|_| !self.taking.is_on()) {
			out.log(format_args!(
				"Gave up the state at {}: it's no longer wanted",
				point.height
			));
		} else if store.state().can_take() {
			return;
		}
		self.tidying = true;
		self.order(Task::Tidy, out);
	}

	/// The unit `unit` of the state at `point` came whole, `bytes`, and there's room for it
	/// ([`Taking::has_room`]): whether it's the one. One no longer asked for is let go.
	pub(super) fn unit_came(
		&mut self,
		point: &Hash,
		unit: Unit,
		bytes: &[u8],
		from: Option<Who>,
	) -> bool {
		let (t, now) = (&mut self.taking, self.now);
		let Some((header, next)) = t.point else {
			return true;
		};
		let asked = t.asked.iter().position(|(u, _)| *u == unit);
		let (Some(at), true) = (asked, header.id() == *point) else {
			return true;
		};
		let hash = t.asked[at].1;
		let is_it = match next {
			_ if unit == Unit::TOP => t.took_top(&header, bytes, from, now),
			Some(next) => match t.read(unit, next, &hash, bytes) {
				Some(form) => {
					t.took((unit, hash), form, from, now);
					true
				}
				None => false,
			},
			None => unreachable!("a part before the top"),
		};
		if is_it {
			t.asked.swap_remove(at);
		}
		is_it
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
