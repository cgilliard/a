//! What can be read of a state: as it is, or by another thread in a view of
//! it, while blocks are applied (see `page_file`).
//!
//! A [`Reader`] is a thread's own. It has what a state's trees take, and the
//! root record of the version it read last, so a view of the same one again
//! reads nothing. Its memory is taken when it's made.

use super::{Now, State};
use crate::domain::Hash;
use crate::error::Error;
use crate::name;
use crate::names::{self, Held, Names, NamesTree};
use crate::page_file::{self, Disk, View};
use crate::past::{self, LEVELS, NAME_LEVELS, NO_RECORD, NameHashesTree, PASTS, Past};
use crate::slots::{self, SLOTS_HEIGHT, Slot, Slots, SlotsTree};
use crate::state_tree::{HEIGHT, Output, Outputs, Pages, Record, StateTree};
use crate::state_unit::{self, PIECE_NAMES, PIECE_OUTPUTS, TopHead, Tree, Unit, UnitRoom};
use std::fs::File;

/// A state to be read, on the pages `P`.
pub struct Reading<'a, P> {
	pub(super) pages: &'a P,
	pub(super) now: &'a Now,
	pub(super) outputs: &'a StateTree,
	pub(super) names: &'a NamesTree,
	pub(super) slots: &'a SlotsTree,
	pub(super) hashes: &'a NameHashesTree,
}

impl<'a, P: Pages> Reading<'a, P> {
	/// The hash of the state: of its trees' roots ([`crate::reach::state_of`]),
	/// as a header names it.
	pub fn hash(&self) -> Hash {
		let [outputs, names, slots] = self.roots();
		crate::reach::state_of(&outputs, &names, &slots)
	}

	/// The roots of its trees: of the outputs, the names and the slots.
	pub fn roots(&self) -> [Hash; 3] {
		[
			self.outputs.hash(&self.now.tree),
			self.names.hash(&self.now.names),
			self.slots.hash(&self.now.slots),
		]
	}

	/// The hashes beside the way up from the name at `place`. Allocates
	/// nothing.
	pub fn name_path(&self, place: u128) -> Result<[Hash; name::HEIGHT as usize], Error> {
		let mut path = [[0; 32]; name::HEIGHT as usize];
		(self.names).path_into(self.pages, &self.now.names, place, &mut path)?;
		Ok(path)
	}

	/// Those from slot `slot`. Allocates nothing.
	pub fn slot_path(&self, slot: u32) -> Result<[Hash; SLOTS_HEIGHT as usize], Error> {
		let mut path = [[0; 32]; SLOTS_HEIGHT as usize];
		let slot = u64::from(slot);
		(self.slots).path_into(self.pages, &self.now.slots, slot, &mut path)?;
		Ok(path)
	}

	/// The names' part of the state: of the roots of the names and of the
	/// blocks' slots ([`names::digest`]).
	pub fn names_digest(&self) -> Hash {
		let [_, names, slots] = self.roots();
		names::digest(&names, &slots)
	}

	/// The record of the name at `place`, if one is registered there.
	pub fn name(&self, place: u128) -> Result<Option<Held>, Error> {
		(self.names).get(self.pages, &self.now.names, place)
	}

	/// What the slot `slot` keeps, if a block has written it.
	pub fn slot(&self, slot: u32) -> Result<Option<Slot>, Error> {
		let kept = (self.slots).get(self.pages, &self.now.slots, u64::from(slot))?;
		Ok(kept.map(|kept| Slot::from_bytes(&kept)))
	}

	/// The slot of the block at `height`, if it's kept still.
	pub fn slot_of(&self, height: u32) -> Result<Option<Slot>, Error> {
		let kept = self.slot(slots::of(height))?;
		Ok(kept.filter(|slot| slot.height == height))
	}

	/// The position the next new output takes: how many there have ever been.
	pub fn next_position(&self) -> u64 {
		self.now.next
	}

	/// The chain's tip: the id of the last block's header, or zeros before
	/// the first.
	pub fn tip(&self) -> Hash {
		self.now.tip
	}

	/// How many blocks have been applied, less those undone.
	pub fn blocks(&self) -> u64 {
		self.now.blocks
	}

	/// The pasts kept, of sync points (see `past`), in no order.
	pub fn pasts(&self) -> impl Iterator<Item = &'a Past> + use<'a, P> {
		self.now.pasts.iter().flatten()
	}

	/// The unit `unit` of the state at the sync point whose block's header
	/// is `tip` (see `state_unit`), to `out`: a piece if the part has at most
	/// as many records as a piece of its tree can at the point, else a list.
	/// `false` if there's no past of it here, so it isn't served. Allocates
	/// nothing if `out` has room for `state_unit::MOST`. Reads no more than a
	/// piece's records, however many the part has (and of the names, those
	/// revealed since the point).
	pub fn unit(
		&self,
		tip: &Hash,
		unit: Unit,
		room: &mut UnitRoom,
		out: &mut Vec<u8>,
	) -> Result<bool, Error> {
		let Some(past) = self.pasts().find(|past| past.tip == *tip) else {
			return Ok(false);
		};
		match unit.tree() {
			Tree::Outputs => self.outputs_unit(past, unit, room, out)?,
			Tree::Names => self.names_unit(past, unit, room, out)?,
			Tree::Slots => self.slots_unit(past, unit, room, out)?,
		}
		Ok(true)
	}

	/// `unit`, of the slots, at `past`'s point: as it was kept, or a piece
	/// that hasn't changed since.
	fn slots_unit(
		&self,
		past: &Past,
		unit: Unit,
		room: &mut UnitRoom,
		out: &mut Vec<u8>,
	) -> Result<(), Error> {
		let kept = match unit.is_top() {
			true => past.named.slots,
			false => past.named.slot_pieces[unit.index() as usize],
		};
		if kept.is_some() {
			return kept.read(self.pages, out);
		}
		let (tree, slots) = (self.slots, &mut room.slots);
		slots.clear();
		tree.range(self.pages, &self.now.slots, unit.span_of::<Slots>(), slots)?;
		state_unit::put_piece::<Slots>(unit, slots, out);
		Ok(())
	}

	/// `unit`, of the outputs, at `past`'s point.
	fn outputs_unit(
		&self,
		past: &Past,
		unit: Unit,
		room: &mut UnitRoom,
		out: &mut Vec<u8>,
	) -> Result<(), Error> {
		let (file, tree) = (self.pages, self.outputs);
		let UnitRoom {
			bases,
			hashes,
			records,
			..
		} = room;
		records.clear();
		let head = TopHead {
			next: past.next,
			names: past.named.names_at,
			slots: past.named.slots_at,
		};
		// The outputs there at the point: those there now, and those spent
		// since. One more than a piece has, at most: then it's a list.
		let span = unit.span_of::<Outputs>();
		let there = span.start..past.next.clamp(span.start, span.end);
		let later = self.pasts().filter(|later| later.height >= past.height);
		for root in std::iter::once(&self.now.tree).chain(later.map(|later| &later.spent)) {
			if records.len() > PIECE_OUTPUTS {
				break;
			}
			tree.range_with(file, root, there.clone(), &mut |record| {
				records.push(*record);
				records.len() <= PIECE_OUTPUTS
			})?;
		}
		let below = match unit.below() {
			Some(below) if records.len() > PIECE_OUTPUTS => below,
			_ => {
				assert!(records.len() <= PIECE_OUTPUTS, "a part with no more places");
				records.sort_unstable_by_key(|record| record.0);
				match unit == Unit::TOP {
					true => state_unit::put_top_piece(head, records, out),
					false => state_unit::put_piece::<Outputs>(unit, records, out),
				}
				return Ok(());
			}
		};
		records.clear();
		// The parts' hashes now, but for those it has, which have changed.
		let parts = unit.parts(past.next);
		let parts = parts.start as u64..parts.end as u64;
		bases.clear();
		bases.extend(parts.clone().map(|index| index << below));
		hashes.clear();
		tree.part_hashes(file, &self.now.tree, below, bases, hashes)?;
		let level = LEVELS.iter().position(|height| *height == below).unwrap();
		let first = past::key(level, parts.start);
		let kept = first..first + (parts.end - parts.start);
		tree.range(file, &past.hashes, kept, records)?;
		for (key, output) in records.iter() {
			hashes[(key - first) as usize] = past::kept_hash(output);
		}
		match unit == Unit::TOP {
			true => state_unit::put_top_list(head, hashes, out),
			false => state_unit::put_list(hashes, out),
		}
		Ok(())
	}

	/// `unit`, of the names, at `past`'s point.
	fn names_unit(
		&self,
		past: &Past,
		unit: Unit,
		room: &mut UnitRoom,
		out: &mut Vec<u8>,
	) -> Result<(), Error> {
		let (file, tree) = (self.pages, self.names);
		let UnitRoom {
			name_bases: bases,
			hashes,
			names: records,
			name_hashes: kept_hashes,
			..
		} = room;
		// The pasts from its on, by height: the record of a name at the point
		// is the first's that has it.
		let mut later: [Option<&Past>; PASTS] = [None; PASTS];
		for (slot, kept) in later.iter_mut().zip(self.pasts()) {
			*slot = (kept.height >= past.height).then_some(kept);
		}
		later.sort_unstable_by_key(|kept| kept.map_or(u64::MAX, |kept| kept.height));
		let was = |place: u128| -> Result<Option<Held>, Error> {
			for kept in later.iter().flatten() {
				if let Some(had) = tree.get(file, &kept.named.names, place)? {
					return Ok(Some(had));
				}
			}
			Ok(None)
		};
		// The names there at the point: those there now but those revealed
		// since, as they were. One more than a piece has, at most: then it's
		// a list.
		records.clear();
		let span = unit.span_of::<Names>();
		let mut from = span.start;
		loop {
			let start = records.len();
			let mut full = false;
			tree.range_with(file, &self.now.names, from..span.end, &mut |record| {
				records.push(*record);
				full = records.len() > PIECE_NAMES;
				!full
			})?;
			let last = records.last().map(|record| record.0);
			let mut kept = start;
			for at in start..records.len() {
				let (place, now) = records[at];
				let record = match was(place)? {
					Some(NO_RECORD) => continue,
					Some(had) => had,
					None => now,
				};
				records[kept] = (place, record);
				kept += 1;
			}
			records.truncate(kept);
			match (full, last) {
				(true, Some(last)) if records.len() <= PIECE_NAMES => from = last + 1,
				_ => break,
			}
		}
		let below = match unit.below() {
			Some(below) if records.len() > PIECE_NAMES => below,
			_ => {
				assert!(records.len() <= PIECE_NAMES, "a part with no more places");
				state_unit::put_piece::<Names>(unit, records, out);
				return Ok(());
			}
		};
		// The parts' hashes now, but for those it has, which have changed.
		let parts = unit.parts(0);
		bases.clear();
		bases.extend(parts.clone().map(|index| index << below));
		hashes.clear();
		tree.part_hashes(file, &self.now.names, below, bases, hashes)?;
		let level = NAME_LEVELS
			.iter()
			.position(|height| *height == below)
			.unwrap();
		let first = past::name_key(level, parts.start);
		let kept = first..first + (parts.end - parts.start);
		kept_hashes.clear();
		(self.hashes).range(file, &past.named.hashes, kept, kept_hashes)?;
		for (key, hash) in kept_hashes.iter() {
			hashes[(key - first) as usize] = *hash;
		}
		state_unit::put_list(hashes, out);
		Ok(())
	}

	/// Each output from the position `from` on that isn't spent, with its position, in
	/// order, until `each` says to stop: as a wallet reads what it holds.
	pub fn each(&self, from: u64, each: &mut impl FnMut(&Record) -> bool) -> Result<(), Error> {
		let all = from..self.next_position();
		self.outputs
			.range_with(self.pages, &self.now.tree, all, each)
	}

	/// The record of each registered name from the place `from` on, in order of place,
	/// until `each` says to stop: as a wallet reads which are its.
	pub fn each_name(
		&self,
		from: u128,
		each: &mut impl FnMut(&name::Record) -> bool,
	) -> Result<(), Error> {
		let all = from..1 << name::HEIGHT;
		(self.names).range_with(self.pages, &self.now.names, all, &mut |(_, held)| {
			name::Record::from_bytes(held).is_none_or(|record| each(&record))
		})
	}

	/// The output at `position`, if there's one that isn't spent.
	pub fn get(&self, position: u64) -> Result<Option<Output>, Error> {
		self.outputs.get(self.pages, &self.now.tree, position)
	}

	/// The hashes beside the way up from `position` to the state's hash
	/// ([`StateTree::path`]). Allocates nothing.
	pub fn path(&self, position: u64) -> Result<[Hash; HEIGHT as usize], Error> {
		self.outputs.path(self.pages, &self.now.tree, position)
	}
}

/// Reads a state while another thread applies blocks to it.
pub struct Reader<D> {
	file: page_file::Reader<D>,
	outputs: StateTree,
	names: NamesTree,
	slots: SlotsTree,
	hashes: NameHashesTree,
	/// The state of the last view, and which commit's that was.
	now: Now,
	of: Option<u64>,
}

impl<D: Disk> State<D> {
	/// What another thread reads this state by. `disk` is its file, opened
	/// once more. There can be `views::READERS`.
	pub fn reader<R: Disk>(&self, disk: R) -> Reader<R> {
		Reader::new(self.file.reader(disk))
	}
}

impl State<File> {
	/// The same, of a file.
	pub fn file_reader(&self) -> Result<Reader<File>, Error> {
		Ok(Reader::new(self.file.file_reader()?))
	}
}

impl<D: Disk> Reader<D> {
	fn new(file: page_file::Reader<D>) -> Self {
		Self {
			file,
			outputs: StateTree::new(),
			names: NamesTree::new(),
			slots: SlotsTree::new(),
			hashes: NameHashesTree::new(),
			now: Now::default(),
			of: None,
		}
	}

	/// The state after the last block applied, as it is until the view is
	/// dropped. It's for one piece of work: see `page_file::Reader::view`.
	pub fn view(&mut self) -> Result<StateView<'_, D>, Error> {
		let view = self.file.view();
		if self.of != Some(view.sequence()) {
			self.of = None;
			self.now = Now::read(&view, view.root())?;
			self.of = Some(view.sequence());
		}
		Ok(StateView {
			view,
			now: &self.now,
			trees: (&self.outputs, &self.names, &self.slots, &self.hashes),
		})
	}
}

type Trees<'a> = (
	&'a StateTree,
	&'a NamesTree,
	&'a SlotsTree,
	&'a NameHashesTree,
);

/// A state as it was after some block, whatever is applied or undone since.
pub struct StateView<'a, D: Disk> {
	view: View<'a, D>,
	now: &'a Now,
	trees: Trees<'a>,
}

impl<'a, D: Disk> StateView<'a, D> {
	/// What can be read of it.
	pub fn reading(&self) -> Reading<'_, View<'a, D>> {
		let (outputs, names, slots, hashes) = self.trees;
		Reading {
			pages: &self.view,
			now: self.now,
			outputs,
			names,
			slots,
			hashes,
		}
	}
}
