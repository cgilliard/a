//! The state of the chain on disk: applying blocks to it, and undoing them.
//!
//! The file (`state.dat`, see `page_file`) has the unspent outputs (see
//! `state_tree`), and for each of the last blocks a record of what undoing it
//! takes. Applying or undoing a block is one transaction, so after a power cut
//! the state is as before it or after it.
//!
//! # The undo records
//!
//! A block spends outputs and adds new ones, at the next positions. To undo
//! it, the outputs it spent have to be known, and the next position before
//! it. Then the hash of the state shows whether all is as it was.
//!
//! ```text
//! undo page:
//!    0..8   the next position before the block
//!    8..40  the hash of the state before the block
//!   40..56  reference to the page before this one, or zeros
//!   56..88  the chain's tip before the block: its header's id
//!   88..104 reference to the page of what it did to the names, or zeros:
//!           only in a block's last undo page
//!  104..    outputs it spent: position (6) | output (44)
//! names undo page: for each thing done, in the order it's undone:
//!           what (1) | where (16) | what was there (128)
//!           (a name registered, a record replaced; a slot written where
//!           none was, a slot written over)
//! list page: a reference to the last undo page of each block, oldest first
//! root record's payload:
//!    0..49  the state tree's root (see `Root`)
//!   49..57  the next position
//!   57..65  how many blocks have been applied
//!   65..81  reference to the list page, or zeros
//!   81..113 the chain's tip: the id of the last block's header, or zeros
//!           before the first
//!  113..405 the pasts, `past::PASTS` of them (see `Past`)
//!  405..421 reference to the page of what's aside (see `take`), or zeros
//!  421..437 reference to the names page, or zeros if there's no name or
//!           slot: before the first block
//! names page: the root of the names (see `names`) | the root of the
//!           blocks' slots (see `slots`) | for each past, in the root
//!           record's order, what it has of them (see `past::Named`), or
//!           zeros
//! ```
//!
//! # Pasts
//!
//! For serving the state as it was at a sync point (see `past`). When the
//! state reaches a multiple of `SYNC_EVERY` blocks, a past begins there, and
//! the oldest of `PASTS` goes. A block adds to each the hashes of the parts
//! it's the first to change, of the outputs and of the names, and the
//! slots' pieces it's the first to change, and to the latest what it spends
//! and the records of the names it's the first to change; undoing it takes
//! out what it spent, and undoing the block at a past's point drops the
//! past.
//!
//! A record is written while the block is applied, a page at a time, so a
//! block that spends hundreds of thousands of outputs takes no more memory
//! than another. It's read back the same way.
//!
//! # Taking a state
//!
//! A state at a sync point can be taken beside the live one, sharing its
//! pages, a piece at a time, and swapped in when it's whole (see `take`).
//!
//! # Memory
//!
//! All of it is taken when the file is opened (see `touch`), for the largest
//! block there can be: about 20 MB, besides the page file's. Most of that is
//! for reading pages ahead.

use crate::domain::Hash;
use crate::error::{Code, Error, StoreFileProblem};
use crate::name::{self, Op, Ops};
use crate::names::{self, Held, Names, NamesRoot, NamesTree};
use crate::page_file::{self, Disk, PageFile, PageRef, Transaction};
use crate::past::{
	self, KeptUnit, LEVELS, NAME_LEVELS, NO_RECORD, NameHashesTree, Named, PASTS, Past, SYNC_EVERY,
};
use crate::read_ahead::ReadAhead;
use crate::slots::{self, Kept, SLOT, SLOTS_HEIGHT, Slot, Slots, SlotsRoot, SlotsTree};
use crate::state_tree::{
	Ahead, BesideOf, Change, Edit, EditOf, HEIGHT, OUTPUT, Output, Outputs, Pages, Record,
	RecordOf, RemovedOf, Root, RootOf, Shape, StateTree, TreeOf,
};
use crate::state_unit::{
	self, LIST, PIECE_NAMES, PIECE_OUTPUTS, PIECE_SLOTS, TopHead, Tree, Unit, UnitRoom,
};
use crate::touch;
use std::fs::File;
use std::ops::Range;
use std::path::Path;

mod take;

pub use take::Point;

const MAGIC: &[u8; 8] = b"TABSTATE";

/// The deepest reorg there can be, in blocks: a week. One number for three
/// things that must agree. It's how many blocks can be undone, so a branch
/// that forks deeper below the tip is refused: the state can't go back that
/// far. And it's the horizon: a header this far below the tip is final, so
/// it goes to `headers.dat`, and that height's blocks go from `blocks.dat`.
pub const MAX_REORG: usize = 1008;
/// The most bytes a block's inputs and outputs are: what it spends, and the
/// outputs it makes. Its header and its proof are besides: the proof is as
/// long as it is, and never longer than its shape lets it be
/// ([`crate::chained::PROOF_MOST`]).
pub const MAX_BODY: usize = 1_575_000;
/// The most outputs a block can spend or add: a spend takes 6 bytes.
pub const MAX_CHANGES: usize = MAX_BODY / 6;
/// The most names a block can register or update: an update takes the
/// fewest bytes.
pub const MAX_NAMED: usize = MAX_BODY / name::UPDATE_BYTES;
/// The most slots a block writes: its own, and those whose commitments it
/// reveals.
const MAX_SLOTS: usize = 1 + name::REVEALS;

/// How many threads read pages ahead. More are no faster on an SSD, and on a
/// hard disk it's the order that matters.
pub const READERS: usize = 16;

/// Before the outputs in an undo page.
const UNDO_HEAD: usize = 104;
/// Where in it the reference to the names' undo page is.
const NAMES_UNDO: std::ops::Range<usize> = 88..104;
/// A thing done to the names, as their undo page has it: what, where, and
/// what was there.
const NAMED: usize = 1 + 16 + name::RECORD;
/// The kinds of thing done.
const REGISTERED: u8 = 1;
const REPLACED: u8 = 2;
const SLOT_WRITTEN: u8 = 3;
const SLOT_REPLACED: u8 = 4;
/// The most bytes of a names undo page.
const NAMES_UNDO_PAGE: usize = (MAX_NAMED + MAX_SLOTS) * NAMED;
// A block's is one page. (The unit tests' pages are small.)
const _: () = assert!(cfg!(test) || NAMES_UNDO_PAGE <= page_file::MAX_PAGE);
const POSITION: usize = 6;
const SPENT: usize = POSITION + OUTPUT;
/// The most outputs in an undo page. (Few in the unit tests, so that small
/// blocks have several pages.)
const UNDO_OUTPUTS: usize = if cfg!(test) { 5 } else { 4096 };
const UNDO_PAGE: usize = UNDO_HEAD + UNDO_OUTPUTS * SPENT;

/// What a block does to the state.
#[derive(Clone, Copy, Debug)]
pub struct StateChange<'a> {
	/// The positions of the outputs it spends, in order.
	pub spent: &'a [u64],
	/// The outputs it adds.
	pub outputs: &'a [Output],
	/// The hash of the state after it, from its header.
	pub hash: Hash,
	/// Its header's id: the chain's tip after it.
	pub tip: Hash,
	/// Its operations on names, in its order.
	pub ops: Ops<'a>,
	/// The secrets shown in it, in the order they were.
	pub secrets: &'a [Hash],
}

/// What a valid block does: its proof was checked, and so was that this is
/// what its header says. Only that shows that whoever spends an output may.
#[derive(Clone, Copy, Debug)]
pub struct Verified<'a> {
	change: StateChange<'a>,
	/// Whether the state has to have the hash the block says.
	hash_matters: bool,
}

impl<'a> Verified<'a> {
	/// Of a block that [`crate::block_check::check`] found to be one: what
	/// nothing else makes, but for tests and benchmarks.
	pub(crate) fn checked(change: StateChange<'a>) -> Self {
		Self {
			change,
			hash_matters: true,
		}
	}

	/// For tests, benchmarks, and until there are proofs. Never for a block
	/// that came from someone else.
	pub fn without_checking(change: StateChange<'a>) -> Self {
		Self {
			change,
			hash_matters: true,
		}
	}

	/// The chain's tip after the block: its header's id.
	pub fn tip(&self) -> Hash {
		self.change.tip
	}

	/// For benchmarks: `change.hash` isn't compared, since working it out
	/// would bring the pages into memory.
	pub fn without_a_hash(change: StateChange<'a>) -> Self {
		Self {
			change,
			hash_matters: false,
		}
	}
}

/// The state after some block, as the root record has it.
#[derive(Clone, Copy, Default)]
struct Now {
	tree: Root,
	/// Of the names page: kept here, and written there when they change.
	names: NamesRoot,
	slots: SlotsRoot,
	/// The names page, if there's one.
	named: Option<PageRef>,
	next: u64,
	blocks: u64,
	list: Option<PageRef>,
	tip: Hash,
	pasts: [Option<Past>; PASTS],
	/// The page of what's aside (see `take`), if there's any.
	aside: Option<PageRef>,
}

impl Now {
	/// The root record: up to the pasts, and all of it.
	const TO_PASTS: usize = Root::SIZE + 8 + 8 + PageRef::SIZE + 32;
	const SIZE: usize = Self::TO_PASTS + PASTS * Past::SIZE + 2 * PageRef::SIZE;
	/// The names page.
	const NAMES_PAGE: usize = 2 * Root::SIZE + PASTS * Named::SIZE;

	/// What its names page has: all zeros if it needs none.
	fn named_bytes(&self) -> [u8; Self::NAMES_PAGE] {
		let mut page = [0; Self::NAMES_PAGE];
		page[..Root::SIZE].copy_from_slice(&self.names.to_bytes());
		page[Root::SIZE..2 * Root::SIZE].copy_from_slice(&self.slots.to_bytes());
		let (pasts, _) = page[2 * Root::SIZE..].as_chunks_mut::<{ Named::SIZE }>();
		for (bytes, past) in pasts.iter_mut().zip(&self.pasts) {
			if let Some(past) = past {
				*bytes = past.named.to_bytes();
			}
		}
		page
	}

	fn to_bytes(self) -> [u8; Self::SIZE] {
		let mut bytes = [0; Self::SIZE];
		let (tree, rest) = bytes.split_at_mut(Root::SIZE);
		tree.copy_from_slice(&self.tree.to_bytes());
		rest[..8].copy_from_slice(&self.next.to_le_bytes());
		rest[8..16].copy_from_slice(&self.blocks.to_le_bytes());
		rest[16..32].copy_from_slice(&to_bytes(self.list));
		rest[32..64].copy_from_slice(&self.tip);
		let (pasts, rest) = rest[64..].split_at_mut(PASTS * Past::SIZE);
		let (pasts, _) = pasts.as_chunks_mut::<{ Past::SIZE }>();
		for (bytes, past) in pasts.iter_mut().zip(&self.pasts) {
			*bytes = Past::to_bytes(past.as_ref());
		}
		let (aside, named) = rest.split_at_mut(PageRef::SIZE);
		aside.copy_from_slice(&to_bytes(self.aside));
		named.copy_from_slice(&to_bytes(self.named));
		bytes
	}

	/// `None` if it can't be one.
	fn from_bytes(bytes: &[u8]) -> Option<Self> {
		let bytes: &[u8; Self::SIZE] = bytes.try_into().ok()?;
		let (tree, rest) = bytes.split_at(Root::SIZE);
		let (rest, pasts) = rest.split_at(Self::TO_PASTS - Root::SIZE);
		let (pasts, pages) = pasts.split_at(PASTS * Past::SIZE);
		let (pasts, _) = pasts.as_chunks::<{ Past::SIZE }>();
		let pasts = std::array::from_fn(|at| Past::from_bytes(&pasts[at]));
		let (aside, named) = pages.split_at(PageRef::SIZE);
		Some(Self {
			// Read from the names page once this is.
			names: NamesRoot::default(),
			slots: SlotsRoot::default(),
			named: to_page(named),
			tree: Root::from_bytes(tree.try_into().unwrap()),
			next: u64::from_le_bytes(rest[..8].try_into().unwrap()),
			blocks: u64::from_le_bytes(rest[8..16].try_into().unwrap()),
			list: to_page(&rest[16..32]),
			tip: rest[32..64].try_into().unwrap(),
			pasts,
			aside: to_page(aside),
		})
	}
}

/// A reference, or zeros.
fn to_bytes(page: Option<PageRef>) -> [u8; PageRef::SIZE] {
	page.map_or([0; PageRef::SIZE], |page| page.to_bytes())
}

fn to_page(bytes: &[u8]) -> Option<PageRef> {
	let page = PageRef::from_bytes(bytes.try_into().unwrap());
	(page.len() > 0).then_some(page)
}

/// An undo page.
struct UndoPage<'a> {
	next: u64,
	hash: Hash,
	before: Option<PageRef>,
	/// The chain's tip before the block.
	tip: Hash,
	/// What it did to the names, in its last page.
	names: Option<PageRef>,
	/// `SPENT` bytes each.
	spent: &'a [u8],
}

impl<'a> UndoPage<'a> {
	/// `None` if it can't be one.
	fn read(bytes: &'a [u8]) -> Option<Self> {
		let (head, spent) = bytes.split_at_checked(UNDO_HEAD)?;
		if !spent.len().is_multiple_of(SPENT) {
			return None;
		}
		Some(Self {
			next: u64::from_le_bytes(head[..8].try_into().unwrap()),
			hash: head[8..40].try_into().unwrap(),
			before: to_page(&head[40..56]),
			tip: head[56..88].try_into().unwrap(),
			names: to_page(&head[NAMES_UNDO]),
			spent,
		})
	}
}

/// The hash of a state of the outputs whose root is `outputs`, and no names
/// or slots: as the chain's first header has it.
pub fn of_outputs(outputs: &Hash) -> Hash {
	let [names, slots] = names::empty_roots();
	crate::reach::state_of(outputs, &names, &slots)
}

/// Creates a state with no outputs at `path`, where there's no file yet.
pub fn create(path: &Path) -> Result<(), Error> {
	page_file::create(path, MAGIC)
}

/// Opens the state at `path`, as of the last block applied.
pub fn open(path: &Path) -> Result<State<File>, Error> {
	open_with(path, MAX_REORG)
}

/// The same, able to undo `reorg` blocks: `MAX_REORG` but in tests.
pub(crate) fn open_with(path: &Path, reorg: usize) -> Result<State<File>, Error> {
	let state = State::load(page_file::open(path, MAGIC)?, reorg)?;
	state.with_readers(path, READERS)
}

/// The same with the state on `disk`, which is the file at `path`, and
/// `readers` threads to read ahead.
pub fn open_on<D: Disk>(disk: D, path: &Path, readers: usize) -> Result<State<D>, Error> {
	let state = State::load(page_file::open_on(disk, path, MAGIC)?, MAX_REORG)?;
	state.with_readers(path, readers)
}

pub struct State<D: Disk> {
	file: PageFile<D>,
	tree: StateTree,
	/// The names and the slots, and room for what a block does to them.
	naming: Naming,
	/// How many blocks can be undone, at most.
	window: usize,
	/// How far apart sync points are (`SYNC_EVERY`, but in tests).
	every: u64,
	now: Now,
	/// The last undo page of each block that can be undone, oldest first.
	records: Vec<PageRef>,
	/// `None` if nothing is read ahead.
	ahead: Option<Ahead>,

	// Room for what applying or undoing a block takes.
	edits: Vec<Edit>,
	outputs: Vec<Output>,
	/// The undo page being filled.
	undo: Vec<u8>,
	/// A page read, or the list of records.
	page: Vec<u8>,
	/// For the pasts.
	parts: Room,
	/// What's aside: a state being taken, and what's being freed.
	aside: take::Aside,
	/// For taking a state.
	taking: take::Room,
}

/// What works with the names and the slots: their trees, and room for what a
/// block does to them, the edits of the names and the records they put;
/// those of the slots and what they keep (or a piece of a state taken does);
/// and the names undo page. Then room for what a block adds to a past: places
/// in its trees, those absent, parts' first places and their hashes, and
/// edits with what they put; and a part of the slots, as records and as it's
/// sent.
struct Naming {
	names_tree: NamesTree,
	slots_tree: SlotsTree,
	/// Of the pasts' name hashes.
	hashes_tree: NameHashesTree,
	named: Vec<EditOf<u128>>,
	held: Vec<Held>,
	slotted: Vec<EditOf<u64>>,
	kept: Vec<Kept>,
	names_undo: Vec<u8>,
	keys: Vec<u128>,
	absent: Vec<u128>,
	bases: Vec<u128>,
	hashes: Vec<Hash>,
	had: Vec<RecordOf<Names>>,
	edits: Vec<EditOf<u128>>,
	records: Vec<Held>,
	slot_bases: Vec<u64>,
	slot_records: Vec<RecordOf<Slots>>,
	slot_piece: Vec<u8>,
}

/// An empty list with room for `len`, in memory that's really there.
fn room<T: Clone>(len: usize, filler: T) -> Vec<T> {
	let mut list = Vec::with_capacity(len);
	touch::vec(&mut list, filler);
	list
}

impl<D: Disk> State<D> {
	pub(crate) fn load(file: PageFile<D>, window: usize) -> Result<Self, Error> {
		assert!(window > 0);
		let now = match file.root() {
			// Just created.
			[] => Now::default(),
			root => {
				Now::from_bytes(root).ok_or_else(|| file.problem(StoreFileProblem::WrongKind))?
			}
		};
		let nothing = PageRef::from_bytes(&[0; PageRef::SIZE]);
		let edit = Edit {
			position: 0,
			change: Change::Remove,
		};
		let named = EditOf {
			position: 0,
			change: Change::Remove,
		};
		let slotted = EditOf {
			position: 0,
			change: Change::Remove,
		};
		let mut state = Self {
			file,
			tree: StateTree::new(),
			naming: Naming {
				names_tree: NamesTree::new(),
				slots_tree: SlotsTree::new(),
				hashes_tree: NameHashesTree::new(),
				named: room(MAX_NAMED, named),
				held: room(MAX_NAMED, [1; name::RECORD]),
				slotted: room(MAX_SLOTS, slotted),
				kept: room(PIECE_SLOTS.max(MAX_SLOTS), [1; SLOT]),
				names_undo: room(NAMES_UNDO_PAGE, 1),
				keys: room(MAX_NAMED, 1),
				absent: room(MAX_NAMED, 1),
				bases: room(MAX_NAMED, 1),
				hashes: room(MAX_NAMED, [1; 32]),
				had: room(MAX_NAMED, (1, [1; name::RECORD])),
				edits: room(MAX_NAMED, named),
				records: room(MAX_NAMED, [1; name::RECORD]),
				slot_bases: room(LIST, 1),
				slot_records: room(PIECE_SLOTS + 1, (1, [1; SLOT])),
				slot_piece: state_unit::unit_room(),
			},
			window,
			every: SYNC_EVERY,
			now,
			records: room(window, nothing),
			ahead: None,
			edits: room(MAX_CHANGES, edit),
			outputs: room(UNDO_OUTPUTS, [1; OUTPUT]),
			undo: room(UNDO_PAGE, 1),
			page: room(UNDO_PAGE.max(window * PageRef::SIZE), 1),
			parts: Room::new(),
			aside: take::Aside::default(),
			taking: take::Room::new(),
		};
		if let Some(list) = now.list {
			let size = window * PageRef::SIZE;
			if list.len() > size || !list.len().is_multiple_of(PageRef::SIZE) {
				return Err(state.file.bad_page(list));
			}
			state.page.resize(list.len(), 0);
			let (records, _) = state.file.read(list, &mut state.page)?.as_chunks();
			state
				.records
				.extend(records.iter().map(PageRef::from_bytes));
		}
		if let Some(page) = now.aside {
			state.aside = take::Aside::read(&state.file, page, &mut state.page)?;
		}
		if let Some(page) = now.named {
			if page.len() != Now::NAMES_PAGE {
				return Err(state.file.bad_page(page));
			}
			let mut bytes = [0; Now::NAMES_PAGE];
			let named = state.file.read(page, &mut bytes)?;
			let (roots, pasts) = named.split_at(2 * Root::SIZE);
			let (names, slots) = roots.split_at(Root::SIZE);
			state.now.names = NamesRoot::from_bytes(names.try_into().unwrap());
			state.now.slots = SlotsRoot::from_bytes(slots.try_into().unwrap());
			let (pasts, _) = pasts.as_chunks::<{ Named::SIZE }>();
			for (past, bytes) in state.now.pasts.iter_mut().zip(pasts) {
				if let Some(past) = past {
					past.named = Named::from_bytes(bytes);
				}
			}
		}
		Ok(state)
	}

	fn with_readers(mut self, path: &Path, readers: usize) -> Result<Self, Error> {
		if readers > 0 {
			let reads = ReadAhead::start(path, readers)?;
			self.file.set_read_ahead(reads);
			self.ahead = Some(Ahead::new(MAX_CHANGES));
		}
		Ok(self)
	}

	/// For benchmarks and dev networks: makes a state of `count` outputs at
	/// once, in place of the blocks that would have. The `i`th is `output(i)`
	/// at `position(i)`, which has to go up. Only for a new state. Allocates.
	pub fn fill(
		&mut self,
		count: u64,
		position: impl Fn(u64) -> u64,
		output: impl Fn(u64) -> Output,
	) -> Result<(), Error> {
		assert!(self.now.blocks == 0 && self.now.next == 0 && self.now.aside.is_none());
		let mut outputs = Vec::with_capacity(MAX_CHANGES);
		let mut from = 0;
		while from < count {
			let to = count.min(from + MAX_CHANGES as u64);
			outputs.clear();
			outputs.extend((from..to).map(&output));
			self.edits.clear();
			self.edits.extend((from..to).map(|i| Edit {
				position: position(i),
				change: Change::Add((i - from) as u32),
			}));
			let mut now = self.now;
			let mut txn = self.file.begin()?;
			now.tree = self.tree.update(
				&mut txn,
				&now.tree,
				&self.edits,
				&outputs,
				&mut |_, _, _| Ok(()),
			)?;
			now.next = position(to - 1) + 1;
			txn.commit(&now.to_bytes())?;
			self.now = now;
			from = to;
		}
		Ok(())
	}

	/// The bytes in use in the file, and its length.
	pub fn space(&self) -> (u64, u64) {
		self.file.space()
	}

	/// The hash of the state: of its trees' roots ([`crate::reach::state_of`]),
	/// as a header names it.
	pub fn hash(&self) -> Hash {
		let [outputs, names, slots] = self.roots();
		crate::reach::state_of(&outputs, &names, &slots)
	}

	/// The roots of its trees: of the outputs, the names and the slots.
	pub fn roots(&self) -> [Hash; 3] {
		let naming = &self.naming;
		[
			self.tree.hash(&self.now.tree),
			naming.names_tree.hash(&self.now.names),
			naming.slots_tree.hash(&self.now.slots),
		]
	}

	/// The hashes beside the way up from the name at `place`. Allocates
	/// nothing.
	pub fn name_path(&self, place: u128) -> Result<[Hash; name::HEIGHT as usize], Error> {
		let mut path = [[0; 32]; name::HEIGHT as usize];
		let names = &self.naming.names_tree;
		names.path_into(&self.file, &self.now.names, place, &mut path)?;
		Ok(path)
	}

	/// Those from slot `slot`. Allocates nothing.
	pub fn slot_path(&self, slot: u32) -> Result<[Hash; SLOTS_HEIGHT as usize], Error> {
		let mut path = [[0; 32]; SLOTS_HEIGHT as usize];
		let slots = &self.naming.slots_tree;
		slots.path_into(&self.file, &self.now.slots, u64::from(slot), &mut path)?;
		Ok(path)
	}

	/// The names' part of the state: of the roots of the names and of the
	/// blocks' slots ([`names::digest`]).
	pub fn names_digest(&self) -> Hash {
		let naming = &self.naming;
		let names = naming.names_tree.hash(&self.now.names);
		names::digest(&names, &naming.slots_tree.hash(&self.now.slots))
	}

	/// The record of the name at `place`, if one is registered there.
	pub fn name(&self, place: u128) -> Result<Option<Held>, Error> {
		(self.naming.names_tree).get(&self.file, &self.now.names, place)
	}

	/// What the slot `slot` keeps, if a block has written it.
	pub fn slot(&self, slot: u32) -> Result<Option<Slot>, Error> {
		let slots = &self.naming.slots_tree;
		let kept = slots.get(&self.file, &self.now.slots, u64::from(slot))?;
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

	#[cfg(test)]
	pub(crate) fn into_disk(self) -> D {
		self.file.into_disk()
	}

	/// How many blocks have been applied, less those undone.
	pub fn blocks(&self) -> u64 {
		self.now.blocks
	}

	/// How many blocks apart sync points are: `SYNC_EVERY`, but in tests.
	pub fn sync_every(&self) -> u64 {
		self.every
	}

	/// How many of the last blocks can be undone.
	pub fn undoable(&self) -> usize {
		self.records.len()
	}

	/// The pasts kept, of sync points (see `past`), in no order.
	pub fn pasts(&self) -> impl Iterator<Item = &Past> {
		self.now.pasts.iter().flatten()
	}

	/// Begins a past at the state as it is (see `past`), as reaching a sync
	/// point does: for a state that's just been taken at one. There mustn't
	/// be one there already, nor no blocks.
	pub fn begin_past(&mut self) -> Result<(), Error> {
		let before = self.now;
		let mut now = before;
		assert!(now.blocks > 0 && !self.pasts().any(|past| past.height == now.blocks));
		let mut txn = self.file.begin()?;
		let past = Past::at(now.blocks, now.tip, now.next);
		let at = (&now.names, &now.slots);
		begin(
			(&self.tree, &mut self.naming),
			&mut txn,
			&mut now.pasts,
			at,
			past,
		)?;
		write_named(&mut txn, &before, &mut now)?;
		txn.commit(&now.to_bytes())?;
		self.now = now;
		Ok(())
	}

	/// For tests and dev networks: sync points `every` blocks apart.
	#[cfg(any(test, feature = "dev"))]
	pub(crate) fn with_sync_points(mut self, every: u64) -> Self {
		self.every = every;
		self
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
			return kept.read(&self.file, out);
		}
		let (tree, slots) = (&self.naming.slots_tree, &mut room.slots);
		slots.clear();
		tree.range(&self.file, &self.now.slots, unit.span_of::<Slots>(), slots)?;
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
		let (file, tree) = (&self.file, &self.tree);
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
		let (file, tree) = (&self.file, &self.naming.names_tree);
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
		let pasts_hashes = &self.naming.hashes_tree;
		pasts_hashes.range(file, &past.named.hashes, kept, kept_hashes)?;
		for (key, hash) in kept_hashes.iter() {
			hashes[(key - first) as usize] = *hash;
		}
		state_unit::put_list(hashes, out);
		Ok(())
	}

	/// Each output that isn't spent, with its position, in order, until
	/// `each` says to stop: as a wallet reads what it holds.
	pub fn each(&self, each: &mut impl FnMut(&Record) -> bool) -> Result<(), Error> {
		let all = 0..self.next_position();
		self.tree.range_with(&self.file, &self.now.tree, all, each)
	}

	/// Each registered name's record, in order of place, until `each` says to
	/// stop: as a wallet reads which are its.
	pub fn each_name(&self, each: &mut impl FnMut(&name::Record) -> bool) -> Result<(), Error> {
		let all = 0..1 << name::HEIGHT;
		let names = &self.naming.names_tree;
		names.range_with(&self.file, &self.now.names, all, &mut |(_, held)| {
			name::Record::from_bytes(held).is_none_or(|record| each(&record))
		})
	}

	/// The output at `position`, if there's one that isn't spent.
	pub fn get(&self, position: u64) -> Result<Option<Output>, Error> {
		self.tree.get(&self.file, &self.now.tree, position)
	}

	/// The hashes beside the way up from `position` to the state's hash
	/// ([`StateTree::path`]). Allocates nothing.
	pub fn path(&self, position: u64) -> Result<[Hash; HEIGHT as usize], Error> {
		self.tree.path(&self.file, &self.now.tree, position)
	}

	/// Applies a block. If that fails, the state is as it was (but see
	/// `Transaction::commit`).
	///
	/// Fails with `Code::StateHashWrong` if the state after it doesn't have
	/// the hash the block says. A block has at most `MAX_CHANGES` spends and
	/// outputs together, or it's longer than a block can be.
	pub fn apply(&mut self, block: Verified) -> Result<(), Error> {
		let StateChange {
			spent,
			outputs,
			hash,
			tip,
			ops,
			secrets,
		} = block.change;
		assert!(spent.len() + outputs.len() <= MAX_CHANGES);
		if !spent.is_sorted_by(|a, b| a < b) {
			return Err(Error::new(Code::SpentOutOfOrder));
		}
		let before = self.now;
		// A block can't spend its own outputs: they come after.
		if let Some(last) = spent.last()
			&& *last >= before.next
		{
			return Err(Error::new(Code::OutputMissing(*last)));
		}
		self.edits.clear();
		self.edits.extend(spent.iter().map(|position| Edit {
			position: *position,
			change: Change::Remove,
		}));
		self.edits.extend((0..outputs.len() as u32).map(|i| Edit {
			position: before.next + u64::from(i),
			change: Change::Add(i),
		}));

		let undo = &mut self.undo;
		undo.clear();
		undo.extend_from_slice(&before.next.to_le_bytes());
		undo.extend_from_slice(&self.tree.hash(&before.tree));
		undo.extend_from_slice(&to_bytes(None));
		undo.extend_from_slice(&before.tip);
		undo.extend_from_slice(&to_bytes(None));
		let mut txn = self.file.begin()?;
		let mut keep = |txn: &mut Transaction<D>, position: u64, output: &Output| {
			if undo.len() == UNDO_PAGE {
				let page = txn.write(undo)?;
				undo.truncate(UNDO_HEAD);
				undo[40..56].copy_from_slice(&page.to_bytes());
			}
			undo.extend_from_slice(&position.to_le_bytes()[..POSITION]);
			undo.extend_from_slice(output);
			Ok(())
		};
		if let Some(ahead) = &mut self.ahead {
			self.tree
				.read_ahead(&txn, &before.tree, &self.edits, ahead)?;
		}
		let live = (&before.tree, take::beside(&self.aside));
		let edits = (self.edits.as_slice(), outputs);
		let tree = update_live(&self.tree, &mut txn, live, edits, &mut keep)?;
		let height = u32::try_from(before.blocks + 1).unwrap_or(u32::MAX);
		let (names, slots) =
			(self.naming).ops(&mut txn, (&before, &self.aside), (ops, secrets), height)?;
		if block.hash_matters {
			let naming = &self.naming;
			let after = crate::reach::state_of(
				&self.tree.hash(&tree),
				&naming.names_tree.hash(&names),
				&naming.slots_tree.hash(&slots),
			);
			if after != hash {
				return Err(Error::new(Code::StateHashWrong));
			}
		}
		if !self.naming.names_undo.is_empty() {
			let page = txn.write(&self.naming.names_undo)?;
			self.undo[NAMES_UNDO].copy_from_slice(&page.to_bytes());
		}
		let record = txn.write(&self.undo)?;

		let mut pasts = before.pasts;
		let added = before.next..before.next + outputs.len() as u64;
		let latest = latest(&pasts);
		for past in pasts.iter_mut().flatten() {
			let is_latest = Some(past.height) == latest;
			let mut keep = Keep {
				tree: &self.tree,
				txn: &mut txn,
				past,
				edits: &mut self.edits,
				outputs: &mut self.outputs,
				room: &mut self.parts,
			};
			keep.hashes(&before.tree, spent, added.clone())?;
			// What it spends, only in the latest.
			if is_latest {
				keep.spent(&self.undo, &mut self.page)?;
			}
			let named = &mut past.named;
			self.naming
				.keep(&mut txn, &before.names, named, is_latest)?;
			self.naming.keep_slots(&mut txn, &before.slots, named)?;
		}

		// The oldest record goes if there's no room.
		let oldest = usize::from(self.records.len() == self.window);
		if oldest > 0 {
			let mut next = Some(self.records[0]);
			if let Some(names) = read_undo(&txn, self.records[0], &mut self.page)?.names {
				txn.free(names)?;
			}
			while let Some(page) = next {
				next = read_undo(&txn, page, &mut self.page)?.before;
				txn.free(page)?;
			}
		}
		self.page.clear();
		for page in self.records[oldest..].iter().chain([&record]) {
			self.page.extend_from_slice(&page.to_bytes());
		}
		if let Some(list) = before.list {
			txn.free(list)?;
		}
		let blocks = before.blocks + 1;
		if blocks.is_multiple_of(self.every) {
			let past = Past::at(blocks, tip, added.end);
			let at = (&names, &slots);
			begin(
				(&self.tree, &mut self.naming),
				&mut txn,
				&mut pasts,
				at,
				past,
			)?;
		}
		let mut now = Now {
			tree,
			names,
			slots,
			named: before.named,
			next: added.end,
			blocks,
			list: Some(txn.write(&self.page)?),
			tip,
			pasts,
			aside: before.aside,
		};
		write_named(&mut txn, &before, &mut now)?;
		txn.commit(&now.to_bytes())?;
		self.now = now;
		self.records.drain(..oldest);
		self.records.push(record);
		Ok(())
	}

	/// Undoes the last block. If that fails, the state is as it was (but see
	/// `Transaction::commit`). Fails with `Code::NothingToUndo` if it's too
	/// long ago.
	pub fn undo(&mut self) -> Result<(), Error> {
		let Some(record) = self.records.last().copied() else {
			return Err(Error::new(Code::NothingToUndo));
		};
		let now = self.now;
		let mut txn = self.file.begin()?;
		let UndoPage {
			next,
			hash,
			tip,
			names: named,
			..
		} = read_undo(&txn, record, &mut self.page)?;
		let (names, slots) = match named {
			Some(page) => {
				let roots = self.naming.undo(&mut txn, (&now, &self.aside), page)?;
				txn.free(page)?;
				roots
			}
			None => (now.names, now.slots),
		};
		let added = now.next.checked_sub(next);
		if added.is_none_or(|added| added > MAX_CHANGES as u64) {
			return Err(txn.bad_page(record));
		}

		// What it added goes. None of that can have been spent: the blocks
		// that could have are undone.
		self.edits.clear();
		self.edits.extend((next..now.next).map(|position| Edit {
			position,
			change: Change::Remove,
		}));
		let mut ignore = |_: &mut Transaction<D>, _, _: &Output| Ok(());
		let beside = take::beside(&self.aside);
		let live = (&now.tree, beside);
		let edits = (self.edits.as_slice(), &[][..]);
		let mut tree = update_live(&self.tree, &mut txn, live, edits, &mut ignore)?;

		// The past at this block goes; the latest before it, which has what
		// it spent, loses that.
		let mut pasts = now.pasts;
		for slot in &mut pasts {
			// (Its spent outputs are none: the blocks after it are undone.
			// If a bug left some, the file's check finds their pages.)
			if let Some(past) = slot.take_if(|past| past.height == now.blocks) {
				free_past((&self.tree, &self.naming), &mut txn, &past)?;
			}
		}
		let latest = latest(&pasts);

		// What it spent comes back, a page at a time.
		let mut page = Some(record);
		while let Some(this) = page {
			let undo = read_undo(&txn, this, &mut self.page)?;
			page = undo.before;
			self.edits.clear();
			self.outputs.clear();
			for (spent, i) in undo.spent.chunks(SPENT).zip(0..) {
				let (position, output) = spent.split_at(POSITION);
				let mut wide = [0; 8];
				wide[..POSITION].copy_from_slice(position);
				self.edits.push(Edit {
					position: u64::from_le_bytes(wide),
					change: Change::Add(i),
				});
				self.outputs.push(output.try_into().unwrap());
			}
			if let Some(ahead) = &mut self.ahead {
				self.tree.read_ahead(&txn, &tree, &self.edits, ahead)?;
			}
			let live = (&tree, beside);
			let edits = (self.edits.as_slice(), self.outputs.as_slice());
			tree = update_live(&self.tree, &mut txn, live, edits, &mut ignore)?;
			txn.free(this)?;
			for edit in &mut self.edits {
				edit.change = Change::Remove;
			}
			let mut kept = pasts.iter_mut().flatten();
			if let Some(past) = kept.find(|past| Some(past.height) == latest) {
				let before = self.edits.partition_point(|e| e.position < past.next);
				let edits = &self.edits[..before];
				past.spent = self
					.tree
					.update_unhashed(&mut txn, &past.spent, edits, &[])?;
			}
		}
		if self.tree.hash(&tree) != hash {
			return Err(txn.bad_page(record));
		}

		if let Some(list) = now.list {
			txn.free(list)?;
		}
		let left = &self.records[..self.records.len() - 1];
		self.page.clear();
		for page in left {
			self.page.extend_from_slice(&page.to_bytes());
		}
		let list = match left {
			[] => None,
			_ => Some(txn.write(&self.page)?),
		};
		let before = now;
		let mut now = Now {
			tree,
			names,
			slots,
			named: before.named,
			next,
			blocks: before.blocks - 1,
			list,
			tip,
			pasts,
			aside: before.aside,
		};
		write_named(&mut txn, &before, &mut now)?;
		txn.commit(&now.to_bytes())?;
		self.now = now;
		self.records.pop();
		Ok(())
	}

	/// Checks that the file's free space and pages are as they should be, which
	/// only a bug could change. Returns how many unspent outputs there are.
	/// Works out every hash again if `all`; then it reads the whole file.
	pub fn check(&mut self, all: bool) -> Result<u64, Error> {
		let mut check = self.file.check()?;
		let count = self
			.tree
			.check(&self.file, &self.now.tree, &mut check, all)?;
		let naming = &self.naming;
		(naming.names_tree).check(&self.file, &self.now.names, &mut check, all)?;
		(naming.slots_tree).check(&self.file, &self.now.slots, &mut check, all)?;
		if let Some(list) = self.now.list {
			check.mark(list)?;
		}
		if let Some(named) = self.now.named {
			check.mark(named)?;
		}
		for past in self.now.pasts.iter().flatten() {
			for root in [&past.spent, &past.hashes] {
				self.tree
					.check_unhashed(&self.file, root, &mut check, all)?;
			}
			let named = &past.named;
			(naming.names_tree).check_unhashed(&self.file, &named.names, &mut check, all)?;
			(naming.hashes_tree).check_unhashed(&self.file, &named.hashes, &mut check, all)?;
			for page in named.slot_pages() {
				check.mark(page)?;
			}
		}
		for record in &self.records {
			let mut next = Some(*record);
			if let Some(names) = read_undo(&self.file, *record, &mut self.page)?.names {
				check.mark(names)?;
			}
			while let Some(page) = next {
				check.mark(page)?;
				next = read_undo(&self.file, page, &mut self.page)?.before;
			}
		}
		let (tree, file) = (&self.tree, &self.file);
		let aside = (&self.now, &self.aside);
		take::check(
			(tree, &self.naming, file),
			aside,
			&mut check,
			&mut self.page,
			all,
		)?;
		check.finish()?;
		Ok(count)
	}
}

impl Naming {
	/// What the block at `height` does to the names and the slots of
	/// `before`, of its operations on names `ops` and the secrets shown in it:
	/// their roots after. Its own slot is written over whatever was there.
	/// What undoing it takes is left in `names_undo`. Allocates nothing.
	///
	/// Fails with `Code::NameOpsTooMany` if there are more commits or reveals
	/// than a block may have; `CommitmentMissing` if a reveal's commitment
	/// isn't in its slot, of its height, or it's out of its time;
	/// `NameTwice` if two change one name; `NameTaken` or `NameNotRegistered`
	/// if a name is revealed that's registered, or updated that isn't.
	fn ops<D: Disk>(
		&mut self,
		txn: &mut Transaction<'_, D>,
		(before, aside): (&Now, &take::Aside),
		(ops, secrets): (Ops<'_>, &[Hash]),
		height: u32,
	) -> Result<(NamesRoot, SlotsRoot), Error> {
		self.names_undo.clear();
		self.named.clear();
		self.held.clear();
		self.slotted.clear();
		self.kept.clear();
		let commits = ops.iter().filter(|op| matches!(op, Op::Commit { .. }));
		let reveals = ops.iter().filter(|op| matches!(op, Op::Reveal { .. }));
		if commits.clone().count() > name::COMMITS || reveals.count() > name::REVEALS {
			return Err(Error::new(Code::NameOpsTooMany));
		}
		let mut commits = commits;
		let undo = &mut self.names_undo;
		let mut done = |what: u8, key: u128, was: &[u8]| {
			undo.push(what);
			undo.extend_from_slice(&key.to_le_bytes());
			undo.extend_from_slice(was);
			undo.resize(undo.len() + name::RECORD - was.len(), 0);
		};
		let slots = (&self.slots_tree, &before.slots);
		let slot_of =
			|txn: &Transaction<'_, D>, slot: u32| slots.0.find(txn, slots.1, u64::from(slot));
		// The block's own slot: what was there is of a block long before.
		let own = slots::of(height);
		let change = match slot_of(txn, own)? {
			Some(was) => {
				done(SLOT_REPLACED, u128::from(own), &was);
				Change::Set(0)
			}
			None => {
				done(SLOT_WRITTEN, u128::from(own), &[]);
				Change::Add(0)
			}
		};
		self.slotted.push(EditOf {
			position: u64::from(own),
			change,
		});
		let slot = Slot {
			first: before.next,
			height,
			commitment: match commits.next() {
				Some(Op::Commit { commitment }) => commitment,
				_ => slots::NOTHING,
			},
			secrets: slots::all_shown(secrets),
		};
		self.kept.push(slot.to_bytes());
		for op in ops.iter() {
			let (record, change) = match op {
				Op::Commit { .. } => continue,
				Op::Reveal {
					record,
					salt,
					height: at,
				} => {
					// Its block's slot has its commitment, and it's in time.
					let slot = slots::of(at);
					let was = slot_of(txn, slot)?.filter(|was| {
						let was = Slot::from_bytes(was);
						(was.height, was.commitment) == (at, record.commit(&salt))
					});
					let Some(was) = was.filter(|_| name::in_time(at, height)) else {
						return Err(Error::new(Code::CommitmentMissing));
					};
					done(SLOT_REPLACED, u128::from(slot), &was);
					self.slotted.push(EditOf {
						position: u64::from(slot),
						change: Change::Set(self.kept.len() as u32),
					});
					let revealed = Slot::from_bytes(&was).revealed();
					self.kept.push(revealed.to_bytes());
					done(REGISTERED, record.name.place(), &[]);
					(record, Change::Add(self.held.len() as u32))
				}
				Op::Update { record } => (record, Change::Set(self.held.len() as u32)),
			};
			if self.held.len() == MAX_NAMED {
				return Err(Error::new(Code::NameOpsTooMany));
			}
			self.held.push(record.to_bytes());
			self.named.push(EditOf {
				position: record.name.place(),
				change,
			});
		}
		self.named.sort_unstable_by_key(|edit| edit.position);
		self.slotted.sort_unstable_by_key(|edit| edit.position);
		let twice = |a: u128, b: u128| a == b;
		if self
			.named
			.windows(2)
			.any(|w| twice(w[0].position, w[1].position))
		{
			return Err(Error::new(Code::NameTwice));
		}
		if self
			.slotted
			.windows(2)
			.any(|w| w[0].position == w[1].position)
		{
			return Err(Error::new(Code::CommitmentMissing));
		}
		let mut replaced = |_: &mut Transaction<'_, D>, place: u128, was: &Held| {
			done(REPLACED, place, was);
			Ok(())
		};
		let live = (&before.names, take::names_beside(aside));
		let edits = (self.named.as_slice(), self.held.as_slice());
		let names = update_live(&self.names_tree, txn, live, edits, &mut replaced)?;
		let mut ignore = |_: &mut Transaction<'_, D>, _, _: &Kept| Ok(());
		let live = (&before.slots, take::slots_beside(aside));
		let edits = (self.slotted.as_slice(), self.kept.as_slice());
		let slots = update_live(&self.slots_tree, txn, live, edits, &mut ignore)?;
		Ok((names, slots))
	}

	/// Undoes what a block did to the names and slots of `now`, from its
	/// names undo page `page`: their roots after.
	fn undo<D: Disk>(
		&mut self,
		txn: &mut Transaction<'_, D>,
		(now, aside): (&Now, &take::Aside),
		page: PageRef,
	) -> Result<(NamesRoot, SlotsRoot), Error> {
		if page.len() > NAMES_UNDO_PAGE || !page.len().is_multiple_of(NAMED) {
			return Err(txn.bad_page(page));
		}
		self.names_undo.resize(page.len(), 0);
		txn.read(page, &mut self.names_undo)?;
		self.named.clear();
		self.held.clear();
		self.slotted.clear();
		self.kept.clear();
		for entry in self.names_undo.chunks(NAMED) {
			let (what, rest) = (entry[0], &entry[1..]);
			let (key, was) = rest.split_at(16);
			let key = u128::from_le_bytes(key.try_into().unwrap());
			let was: &Held = was.try_into().unwrap();
			let slot = u64::try_from(key).ok().filter(|_| what >= SLOT_WRITTEN);
			let change = match (what, slot) {
				(REGISTERED, _) => Change::Remove,
				(REPLACED, _) => Change::Set(self.held.len() as u32),
				(SLOT_WRITTEN, Some(_)) => Change::Remove,
				(SLOT_REPLACED, Some(_)) => Change::Set(self.kept.len() as u32),
				_ => return Err(txn.bad_page(page)),
			};
			match slot {
				Some(slot) => {
					if change != Change::Remove {
						self.kept.push(was[..SLOT].try_into().unwrap());
					}
					self.slotted.push(EditOf {
						position: slot,
						change,
					});
				}
				None => {
					if change != Change::Remove {
						self.held.push(*was);
					}
					self.named.push(EditOf {
						position: key,
						change,
					});
				}
			}
		}
		self.named.sort_unstable_by_key(|edit| edit.position);
		self.slotted.sort_unstable_by_key(|edit| edit.position);
		let mut ignore = |_: &mut Transaction<'_, D>, _, _: &Held| Ok(());
		let live = (&now.names, take::names_beside(aside));
		let edits = (self.named.as_slice(), self.held.as_slice());
		let names = update_live(&self.names_tree, txn, live, edits, &mut ignore)?;
		let mut ignore = |_: &mut Transaction<'_, D>, _, _: &Kept| Ok(());
		let live = (&now.slots, take::slots_beside(aside));
		let edits = (self.slotted.as_slice(), self.kept.as_slice());
		let slots = update_live(&self.slots_tree, txn, live, edits, &mut ignore)?;
		Ok((names, slots))
	}

	/// What a past begun at a point where the names' root is `names` and the
	/// slots' `slots` has of them: their roots, and the slots' whole tree as
	/// it's sent.
	fn named_at<D: Disk>(
		&mut self,
		txn: &mut Transaction<'_, D>,
		names: &NamesRoot,
		slots: &SlotsRoot,
	) -> Result<Named, Error> {
		let unit = Unit::top(Tree::Slots);
		let (tree, records) = (&self.slots_tree, &mut self.slot_records);
		records.clear();
		// One more than a piece has, at most: then it's a list.
		tree.range_with(txn, slots, unit.span_of::<Slots>(), &mut |record| {
			records.push(*record);
			records.len() <= PIECE_SLOTS
		})?;
		if records.len() <= PIECE_SLOTS {
			state_unit::put_piece::<Slots>(unit, records, &mut self.slot_piece);
		} else {
			let below = unit.below().expect("a top that may be a list");
			self.slot_bases.clear();
			(self.slot_bases).extend((0..LIST as u64).map(|index| index << below));
			self.hashes.clear();
			tree.part_hashes(txn, slots, below, &self.slot_bases, &mut self.hashes)?;
			state_unit::put_list(&self.hashes, &mut self.slot_piece);
		}
		Ok(Named {
			names_at: self.names_tree.hash(names),
			slots_at: self.slots_tree.hash(slots),
			slots: KeptUnit::write(txn, &self.slot_piece)?,
			..Named::default()
		})
	}

	/// What a block that changed the slots from `before` (its edits in
	/// `slotted`) adds to `past`: each piece it's the first to change since, as
	/// it was. Allocates nothing.
	fn keep_slots<D: Disk>(
		&mut self,
		txn: &mut Transaction<'_, D>,
		before: &SlotsRoot,
		past: &mut Named,
	) -> Result<(), Error> {
		for edit in &self.slotted {
			let index = edit.position / PIECE_SLOTS as u64;
			let kept = &mut past.slot_pieces[index as usize];
			if kept.is_some() {
				continue;
			}
			let unit = Unit::top(Tree::Slots).part(index.into());
			self.slot_records.clear();
			let span = unit.span_of::<Slots>();
			(self.slots_tree).range(txn, before, span, &mut self.slot_records)?;
			state_unit::put_piece::<Slots>(unit, &self.slot_records, &mut self.slot_piece);
			*kept = KeptUnit::write(txn, &self.slot_piece)?;
		}
		Ok(())
	}

	/// What a block that changed the names from `before` (its edits in
	/// `named`, what was there in `names_undo`) adds to `past`: the hashes of
	/// the parts it's the first to change since; and if it's the latest past,
	/// the records of the names it's the first to change, as they were.
	/// Allocates nothing.
	fn keep<D: Disk>(
		&mut self,
		txn: &mut Transaction<'_, D>,
		before: &NamesRoot,
		past: &mut Named,
		latest: bool,
	) -> Result<(), Error> {
		if self.named.is_empty() {
			return Ok(());
		}
		let (tree, kept) = (&self.names_tree, &self.hashes_tree);
		for (level, height) in NAME_LEVELS.into_iter().enumerate() {
			self.keys.clear();
			let mut last = None;
			for edit in &self.named {
				let index = edit.position >> height;
				if last != Some(index) {
					last = Some(index);
					self.keys.push(past::name_key(level, index));
				}
			}
			self.absent.clear();
			kept.absent(txn, &past.hashes, &self.keys, &mut self.absent)?;
			if self.absent.is_empty() {
				continue;
			}
			let first = past::name_key(level, 0);
			self.bases.clear();
			(self.bases).extend(self.absent.iter().map(|key| (key - first) << height));
			self.hashes.clear();
			tree.part_hashes(txn, before, height, &self.bases, &mut self.hashes)?;
			self.edits.clear();
			for (key, i) in self.absent.iter().zip(0..) {
				self.edits.push(EditOf {
					position: *key,
					change: Change::Add(i),
				});
			}
			past.hashes = kept.update_unhashed(txn, &past.hashes, &self.edits, &self.hashes)?;
		}
		if !latest {
			return Ok(());
		}
		// What each name had before, from the undo page: zeros if none.
		self.had.clear();
		for entry in self.names_undo.chunks(NAMED) {
			let key = u128::from_le_bytes(entry[1..17].try_into().unwrap());
			let was: &Held = entry[17..].try_into().unwrap();
			match entry[0] {
				REGISTERED => self.had.push((key, NO_RECORD)),
				REPLACED => self.had.push((key, *was)),
				_ => {}
			}
		}
		self.had.sort_unstable_by_key(|had| had.0);
		self.keys.clear();
		self.keys.extend(self.had.iter().map(|had| had.0));
		self.absent.clear();
		tree.absent(txn, &past.names, &self.keys, &mut self.absent)?;
		self.edits.clear();
		self.records.clear();
		let mut had = self.had.iter();
		for key in &self.absent {
			let (_, was) = had.find(|had| had.0 == *key).expect("one it had");
			self.edits.push(EditOf {
				position: *key,
				change: Change::Add(self.records.len() as u32),
			});
			self.records.push(*was);
		}
		past.names = tree.update_unhashed(txn, &past.names, &self.edits, &self.records)?;
		Ok(())
	}
}

/// Puts the names page of `now` (whose `named` is still `before`'s) in
/// place: `before`'s if it's the same, else a new one, and `before`'s goes.
/// None if there's nothing in it.
fn write_named<D: Disk>(
	txn: &mut Transaction<'_, D>,
	before: &Now,
	now: &mut Now,
) -> Result<(), Error> {
	let page = now.named_bytes();
	if page == before.named_bytes() {
		now.named = before.named;
		return Ok(());
	}
	if let Some(page) = before.named {
		txn.free(page)?;
	}
	now.named = match page == [0; Now::NAMES_PAGE] {
		true => None,
		false => Some(txn.write(&page)?),
	};
	Ok(())
}

/// Changes a live tree by `edits`, which put `values`, with what's beside it,
/// if anything (see `take`).
fn update_live<D: Disk, S: Shape>(
	tree: &TreeOf<S>,
	txn: &mut Transaction<'_, D>,
	(root, beside): (&RootOf<S>, Option<BesideOf<'_, S>>),
	(edits, values): (&[EditOf<S::Key>], &[S::Value]),
	removed: &mut RemovedOf<'_, D, S>,
) -> Result<RootOf<S>, Error> {
	match beside {
		Some(beside) => tree.update_beside(txn, (root, beside), edits, values, removed),
		None => tree.update(txn, root, edits, values, removed),
	}
}

/// The height of the latest of `pasts`, if there's one.
fn latest(pasts: &[Option<Past>; PASTS]) -> Option<u64> {
	pasts.iter().flatten().map(|past| past.height).max()
}

/// Puts `past` in place of the oldest of `pasts`, if there's no room: at a
/// point where the names' root is `names` and the slots' `slots`.
fn begin<D: Disk>(
	(tree, naming): (&StateTree, &mut Naming),
	txn: &mut Transaction<D>,
	pasts: &mut [Option<Past>; PASTS],
	(names, slots): (&NamesRoot, &SlotsRoot),
	mut past: Past,
) -> Result<(), Error> {
	let height = |past: &Option<Past>| past.map_or(0, |past| past.height);
	let slot = pasts.iter_mut().min_by_key(|past| height(past)).unwrap();
	if let Some(old) = slot.take() {
		free_past((tree, naming), txn, &old)?;
	}
	past.named = naming.named_at(txn, names, slots)?;
	*slot = Some(past);
	Ok(())
}

/// Frees what `past` keeps.
fn free_past<D: Disk>(
	(tree, naming): (&StateTree, &Naming),
	txn: &mut Transaction<D>,
	past: &Past,
) -> Result<(), Error> {
	tree.free(txn, &past.spent)?;
	tree.free(txn, &past.hashes)?;
	let named = &past.named;
	naming.names_tree.free(txn, &named.names)?;
	naming.hashes_tree.free(txn, &named.hashes)?;
	named.slot_pages().try_for_each(|page| txn.free(page))
}

/// Room for the parts a block changes, `UNDO_OUTPUTS` at a time.
struct Room {
	/// Where in a past's tree of hashes they'd be; then where they are.
	keys: Vec<u64>,
	/// Those with no hash there.
	absent: Vec<u64>,
	hashes: Vec<Hash>,
}

impl Room {
	fn new() -> Self {
		Self {
			keys: room(UNDO_OUTPUTS, 1),
			absent: room(UNDO_OUTPUTS, 1),
			hashes: room(UNDO_OUTPUTS, [1; 32]),
		}
	}
}

/// What a block adds to a past.
struct Keep<'a, 'f, D: Disk> {
	tree: &'a StateTree,
	txn: &'a mut Transaction<'f, D>,
	past: &'a mut Past,
	edits: &'a mut Vec<Edit>,
	/// With room for `UNDO_OUTPUTS`.
	outputs: &'a mut Vec<Output>,
	room: &'a mut Room,
}

impl<D: Disk> Keep<'_, '_, D> {
	/// The hash at the past's point of every part the block is the first to
	/// change since: from `before`, the state before it, which `spent` (by
	/// position) and `added` change. A chunk of parts at a time, each page
	/// read once for it.
	fn hashes(&mut self, before: &Root, spent: &[u64], added: Range<u64>) -> Result<(), Error> {
		for (level, height) in LEVELS.into_iter().enumerate() {
			// Those added are after those spent. Only one part can have
			// both what was there at the point and what's added: so of
			// these, only the first.
			let mut positions = spent.iter().copied().chain(added.clone().take(1));
			let first = past::key(level, 0);
			let (mut last, mut done) = (None, false);
			while !done {
				self.room.keys.clear();
				while self.room.keys.len() < UNDO_OUTPUTS {
					let Some(position) = positions.next() else {
						done = true;
						break;
					};
					let index = position >> height;
					if last == Some(index) {
						continue;
					}
					last = Some(index);
					// Empty at the point, so its hash is known.
					if index << height >= self.past.next {
						done = true;
						break;
					}
					self.room.keys.push(first + index);
				}
				let Room {
					keys,
					absent,
					hashes,
				} = &mut *self.room;
				absent.clear();
				let had = &self.past.hashes;
				self.tree.absent(self.txn, had, keys, absent)?;
				keys.clear();
				keys.extend(absent.iter().map(|key| (key - first) << height));
				hashes.clear();
				self.tree
					.part_hashes(self.txn, before, height, keys, hashes)?;
				self.edits.clear();
				self.outputs.clear();
				for (key, hash) in absent.iter().zip(hashes.iter()) {
					self.edits.push(Edit {
						position: *key,
						change: Change::Add(self.outputs.len() as u32),
					});
					self.outputs.push(past::hash_output(hash));
				}
				self.put_hashes()?;
			}
		}
		Ok(())
	}

	fn put_hashes(&mut self) -> Result<(), Error> {
		if !self.edits.is_empty() {
			let hashes = &self.past.hashes;
			let root = self
				.tree
				.update_unhashed(self.txn, hashes, self.edits, self.outputs)?;
			self.past.hashes = root;
		}
		self.edits.clear();
		self.outputs.clear();
		Ok(())
	}

	/// What the block spent that was there at the past's point: from its
	/// undo record, of which `last` is the last page, not yet read back.
	fn spent(&mut self, last: &[u8], buf: &mut Vec<u8>) -> Result<(), Error> {
		let last = UndoPage::read(last).expect("the page being filled");
		let mut page = self.put_spent(&last)?;
		while let Some(this) = page {
			page = self.put_spent(&read_undo(self.txn, this, buf)?)?;
		}
		Ok(())
	}

	/// The outputs in an undo page; and the one before it.
	fn put_spent(&mut self, undo: &UndoPage) -> Result<Option<PageRef>, Error> {
		self.edits.clear();
		self.outputs.clear();
		for spent in undo.spent.chunks(SPENT) {
			let (position, output) = spent.split_at(POSITION);
			let mut wide = [0; 8];
			wide[..POSITION].copy_from_slice(position);
			let position = u64::from_le_bytes(wide);
			if position >= self.past.next {
				break;
			}
			self.edits.push(Edit {
				position,
				change: Change::Add(self.outputs.len() as u32),
			});
			self.outputs.push(output.try_into().unwrap());
		}
		let spent = &self.past.spent;
		let root = self
			.tree
			.update_unhashed(self.txn, spent, self.edits, self.outputs)?;
		self.past.spent = root;
		self.edits.clear();
		self.outputs.clear();
		Ok(undo.before)
	}
}

/// Reads an undo page, with `buf` for its contents.
fn read_undo<'b>(
	pages: &impl Pages,
	page: PageRef,
	buf: &'b mut Vec<u8>,
) -> Result<UndoPage<'b>, Error> {
	if page.len() > UNDO_PAGE {
		return Err(pages.bad_page(page));
	}
	buf.resize(page.len(), 0);
	UndoPage::read(pages.read(page, buf)?).ok_or_else(|| pages.bad_page(page))
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::domain::Domain;
	use crate::page_file::tests::{Fault, SimDisk, open_disk};
	use crate::slots::SLOTS;
	use crate::state_tree::tests::{
		Model, empty_hashes, hash_of, output, records, simple_hash, state_after, state_of,
	};
	use crate::state_unit::{Form, Sent};
	use crate::test_support::{FuzzRng, allocations_during, fuzz, temp_dir};
	use std::cell::RefCell;
	use std::collections::{BTreeMap, HashMap};
	use std::fs;

	/// The bytes of `ops`, one after another, in the order given.
	pub fn op_bytes(ops: &[Op]) -> Vec<u8> {
		let mut bytes = Vec::new();
		for op in ops {
			op.write(&mut bytes);
		}
		bytes
	}

	/// Applies a block of no outputs and `ops`, as the next.
	pub(super) fn named<D: Disk>(state: &mut State<D>, ops: &[Op]) -> Result<(), Error> {
		showing(state, ops, &[])
	}

	/// The same, of a block that shows `secrets` too.
	pub(super) fn showing<D: Disk>(
		state: &mut State<D>,
		ops: &[Op],
		secrets: &[Hash],
	) -> Result<(), Error> {
		let tip = [(state.blocks() as u8).wrapping_add(1); 32];
		let bytes = op_bytes(ops);
		let change = StateChange {
			spent: &[],
			outputs: &[],
			hash: [0; 32],
			tip,
			ops: Ops::read(&bytes, ops.len() as u64).unwrap().0,
			secrets,
		};
		state.apply(Verified::without_a_hash(change))
	}

	fn failed(state: &mut State<SimDisk>, ops: &[Op], code: Code) {
		let (blocks, digest) = (state.blocks(), state.names_digest());
		assert_eq!(*named(state, ops).unwrap_err().code(), code);
		assert_eq!((state.blocks(), state.names_digest()), (blocks, digest));
	}

	#[test]
	fn names_are_committed_revealed_updated_and_undone() {
		use crate::name::{Name, Record};
		let record = |name: &str, owner: u8| Record {
			name: Name::new(name).unwrap(),
			owner: [owner; 32],
			value: [2; 32],
			data: [3; 32],
		};
		let (alice, salt) = (record("alice", 1), [7; 32]);
		let commit = |r: &Record| Op::Commit {
			commitment: r.commit(&salt),
		};
		let reveal = |r: &Record, height| Op::Reveal {
			record: *r,
			salt,
			height,
		};
		let mut state = load(SimDisk::new(), 400);
		let empty = state.names_digest();
		named(&mut state, &[commit(&alice)]).unwrap();
		let alices = Slot::begun(0, 1).committed(&alice.commit(&salt));
		assert_eq!(state.slot(1).unwrap(), Some(alices));
		assert_eq!(state.slot_of(1).unwrap(), Some(alices));
		assert_eq!(state.slot_of(1 + SLOTS).unwrap(), None);
		assert_ne!(state.names_digest(), empty);
		for _ in 2..=6 {
			// Too soon, until the block after the sixth.
			failed(&mut state, &[reveal(&alice, 1)], Code::CommitmentMissing);
			named(&mut state, &[]).unwrap();
		}
		let wrong = Op::Reveal {
			record: alice,
			salt: [8; 32],
			height: 1,
		};
		failed(&mut state, &[wrong], Code::CommitmentMissing);
		failed(&mut state, &[reveal(&alice, 2)], Code::CommitmentMissing);
		let other = record("alice", 5);
		failed(&mut state, &[reveal(&other, 1)], Code::CommitmentMissing);
		named(&mut state, &[reveal(&alice, 1)]).unwrap();
		assert_eq!(state.blocks(), 7);
		assert_eq!(
			state.name(alice.name.place()).unwrap(),
			Some(alice.to_bytes())
		);
		// Revealed once, it's gone from its slot, and the rest isn't.
		assert_eq!(state.slot(1).unwrap(), Some(alices.revealed()));
		failed(&mut state, &[reveal(&alice, 1)], Code::CommitmentMissing);
		// Updated, but only a name registered, and once a block.
		let handed = record("alice", 9);
		let update = |r: &Record| Op::Update { record: *r };
		failed(
			&mut state,
			&[update(&record("bob", 1))],
			Code::NameNotRegistered,
		);
		failed(
			&mut state,
			&[update(&handed), update(&alice)],
			Code::NameTwice,
		);
		named(&mut state, &[update(&handed)]).unwrap();
		assert_eq!(
			state.name(alice.name.place()).unwrap(),
			Some(handed.to_bytes())
		);
		// One commit a block, and five reveals.
		let (carol, dave) = (record("carol", 1), record("dave", 1));
		failed(
			&mut state,
			&[commit(&carol), commit(&dave)],
			Code::NameOpsTooMany,
		);
		let six = [reveal(&carol, 1); 6];
		failed(&mut state, &six, Code::NameOpsTooMany);
		// A name taken can't be had again.
		named(&mut state, &[commit(&record("alice", 4))]).unwrap();
		let again = state.blocks() as u32;
		named(&mut state, &[commit(&carol)]).unwrap();
		let carol_at = state.blocks() as u32;
		named(&mut state, &[commit(&dave)]).unwrap();
		let dave_at = state.blocks() as u32;
		while state.blocks() < u64::from(again) + 6 {
			named(&mut state, &[]).unwrap();
		}
		failed(
			&mut state,
			&[reveal(&record("alice", 4), again)],
			Code::NameTaken,
		);
		// Revealed at the last height it may be; and one never revealed is no
		// use after.
		while state.blocks() < u64::from(carol_at + name::REVEAL_UNTIL - 1) {
			named(&mut state, &[]).unwrap();
		}
		named(&mut state, &[reveal(&carol, carol_at)]).unwrap();
		assert!(state.name(carol.name.place()).unwrap().is_some());
		named(&mut state, &[]).unwrap();
		failed(
			&mut state,
			&[reveal(&dave, dave_at)],
			Code::CommitmentMissing,
		);
		let kept = state.slot_of(dave_at).unwrap().unwrap();
		assert_eq!(kept.commitment, dave.commit(&salt));
		state.check(true).unwrap();
		// All of it is in the file.
		let (digest, blocks) = (state.names_digest(), state.blocks());
		let mut state = load(state.file.into_disk(), 400);
		assert_eq!((state.names_digest(), state.blocks()), (digest, blocks));
		assert_eq!(
			state.name(alice.name.place()).unwrap(),
			Some(handed.to_bytes())
		);
		// And undone, block by block, to where it began.
		let mut digests = vec![];
		while state.blocks() > 0 {
			digests.push(state.names_digest());
			state.undo().unwrap();
			if state.blocks() == 7 {
				assert_eq!(
					state.name(alice.name.place()).unwrap(),
					Some(alice.to_bytes())
				);
			}
			if state.blocks() == 6 {
				assert_eq!(state.name(alice.name.place()).unwrap(), None);
				assert_eq!(state.slot(1).unwrap(), Some(alices));
			}
		}
		assert_eq!(state.names_digest(), empty);
		assert_eq!(state.now.named, None);
		state.check(true).unwrap();
	}

	/// Names, as a test's state has them: by place.
	pub(super) type NamesModel = BTreeMap<u128, Held>;
	/// Slots, by slot.
	pub(super) type SlotsModel = BTreeMap<u64, Kept>;

	/// What there was of both after a block.
	struct There {
		names: NamesModel,
		slots: SlotsModel,
		roots: std::cell::OnceCell<(Hash, Hash)>,
	}

	impl There {
		/// Their roots, found when they're first asked for.
		fn roots(&self) -> (Hash, Hash) {
			*self.roots.get_or_init(|| {
				let names: Vec<_> = self.names.iter().map(|(p, r)| (*p, *r)).collect();
				let slots: Vec<_> = self.slots.iter().map(|(s, k)| (*s, *k)).collect();
				(
					NamesTree::new().records_hash(0, name::HEIGHT, &names),
					SlotsTree::new().records_hash(0, SLOTS_HEIGHT, &slots),
				)
			})
		}
	}

	/// That of each block, by its height. And the units served so far that
	/// hold: most are served again after the next block as they were, and then
	/// it's enough that their bytes are the same.
	#[derive(Default)]
	struct NamesHistory {
		there: BTreeMap<u64, There>,
		names: RefCell<Units<Names>>,
		slots: RefCell<Units<Slots>>,
	}

	/// Units of a tree that were read, and are of their hashes.
	type Units<S> = HashMap<(Unit, Hash), Known<S>>;

	/// What a unit's bytes were, and what was read of them.
	struct Known<S: Sent> {
		bytes: Vec<u8>,
		form: Form,
		hashes: Vec<Hash>,
		records: Vec<RecordOf<S>>,
	}

	/// A name's record: of `name`, its data `data`.
	pub(super) fn name_record(name: &str, data: u8) -> name::Record {
		name::Record {
			name: name::Name::new(name).unwrap(),
			owner: [1; 32],
			value: [2; 32],
			data: [data; 32],
		}
	}

	/// Puts `records` in the names of `state`, which has none, at once: as
	/// if blocks had.
	pub(super) fn fill_names<D: Disk>(state: &mut State<D>, records: &[name::Record]) {
		let before = state.now;
		assert_eq!(before.names, NamesRoot::default());
		let mut now = before;
		let mut named: Vec<(u128, Held)> = records
			.iter()
			.map(|r| (r.name.place(), r.to_bytes()))
			.collect();
		named.sort_unstable_by_key(|named| named.0);
		let edits: Vec<EditOf<u128>> = (0..named.len())
			.map(|i| EditOf {
				position: named[i].0,
				change: Change::Add(i as u32),
			})
			.collect();
		let held: Vec<Held> = named.iter().map(|named| named.1).collect();
		let mut txn = state.file.begin().unwrap();
		let mut ignore = |_: &mut Transaction<'_, D>, _, _: &Held| Ok(());
		let tree = &state.naming.names_tree;
		now.names = tree
			.update(&mut txn, &before.names, &edits, &held, &mut ignore)
			.unwrap();
		write_named(&mut txn, &before, &mut now).unwrap();
		txn.commit(&now.to_bytes()).unwrap();
		state.now = now;
	}

	/// Has `state`, which has no blocks, go on from the height `blocks`, with
	/// the slots of the blocks to there that are still kept: as if they had
	/// been, each with a commitment of its own and nothing made.
	pub(super) fn fill_slots<D: Disk>(state: &mut State<D>, blocks: u32) -> SlotsModel {
		let before = state.now;
		assert_eq!((before.blocks, before.slots), (0, SlotsRoot::default()));
		let slots: SlotsModel = (1.max((blocks + 1).saturating_sub(SLOTS))..=blocks)
			.map(|height| {
				let commitment = crate::domain::hash(Domain::Slot, &[&height.to_le_bytes()]);
				let slot = Slot::begun(before.next, height).committed(&commitment);
				(slots::of(height).into(), slot.to_bytes())
			})
			.collect();
		let edits: Vec<EditOf<u64>> = (0..)
			.zip(slots.keys())
			.map(|(i, slot)| EditOf {
				position: *slot,
				change: Change::Add(i),
			})
			.collect();
		let kept: Vec<Kept> = slots.values().copied().collect();
		let mut now = Now {
			blocks: blocks.into(),
			..before
		};
		let mut txn = state.file.begin().unwrap();
		let mut ignore = |_: &mut Transaction<'_, D>, _, _: &Kept| Ok(());
		let tree = &state.naming.slots_tree;
		now.slots = tree
			.update(&mut txn, &before.slots, &edits, &kept, &mut ignore)
			.unwrap();
		write_named(&mut txn, &before, &mut now).unwrap();
		txn.commit(&now.to_bytes()).unwrap();
		state.now = now;
		slots
	}

	/// Names to begin with: `count` by name, and `ground` more ground to be
	/// in the first part of the names' top: so it's a list, and its first
	/// part is too.
	pub(super) fn some_names(count: usize, ground: usize) -> Vec<name::Record> {
		let mut records: Vec<_> = (0..count)
			.map(|i| name_record(&format!("n{i}"), 0))
			.collect();
		let mut tries = 0;
		while records.len() < count + ground {
			let record = name_record(&format!("g{tries}"), 0);
			tries += 1;
			if record.name.place() >> 121 == 0 {
				records.push(record);
			}
		}
		records
	}

	/// What a block of a test's chain of names does.
	pub(super) struct NamedBlock {
		ops: Vec<Op>,
		secrets: Vec<Hash>,
	}

	impl NamedBlock {
		/// Applies it to `state`, as the next.
		pub(super) fn apply<D: Disk>(&self, state: &mut State<D>) -> Result<(), Error> {
			showing(state, &self.ops, &self.secrets)
		}
	}

	/// What a test's chain of names does: each block commits a name, reveals
	/// some committed in time, and updates some of those there; and some show
	/// secrets.
	#[derive(Clone)]
	pub(super) struct NameChain {
		pub(super) names: NamesModel,
		pub(super) slots: SlotsModel,
		/// Names committed, and their blocks' heights.
		committed: Vec<(name::Record, u32)>,
		/// The most names a block updates. (150 at most: few enough for a
		/// page of the tests'.)
		pub(super) updates: usize,
	}

	impl NameChain {
		pub(super) fn of(records: &[name::Record]) -> Self {
			Self {
				names: records
					.iter()
					.map(|r| (r.name.place(), r.to_bytes()))
					.collect(),
				slots: SlotsModel::new(),
				committed: Vec::new(),
				updates: 150,
			}
		}

		/// The block at `height`, by `rng`; and what it does to the names and
		/// the slots.
		pub(super) fn block(&mut self, height: u32, rng: &mut FuzzRng) -> NamedBlock {
			let salt = [7; 32];
			let mut ops = Vec::new();
			let secrets: Vec<Hash> = (0..rng.below(3)).map(|i| [i as u8; 32]).collect();
			let mut own = Slot::begun(0, height);
			own.secrets = slots::all_shown(&secrets);
			if !rng.one_in(4) {
				let record = name_record(&format!("c{height}x{}", rng.next() % 1000), 1);
				let commitment = record.commit(&salt);
				ops.push(Op::Commit { commitment });
				own = own.committed(&commitment);
				self.committed.push((record, height));
			}
			self.slots.insert(slots::of(height).into(), own.to_bytes());
			let mut revealed = Vec::new();
			let reveals = rng.below(name::REVEALS + 1);
			let mut at = 0;
			while at < self.committed.len() && revealed.len() < reveals {
				let (record, committed) = self.committed[at];
				let place = record.name.place();
				let ready = committed + name::REVEAL_FROM <= height;
				if ready && name::in_time(committed, height) && !self.names.contains_key(&place) {
					self.committed.remove(at);
					ops.push(Op::Reveal {
						record,
						salt,
						height: committed,
					});
					let kept = self.slots.get_mut(&slots::of(committed).into()).unwrap();
					*kept = Slot::from_bytes(kept).revealed().to_bytes();
					revealed.push(place);
				} else {
					at += 1;
				}
			}
			let keys: Vec<u128> = self.names.keys().copied().collect();
			let mut updated = std::collections::BTreeSet::new();
			for _ in 0..rng.below(self.updates) {
				updated.insert(keys[rng.below(keys.len())]);
			}
			for place in updated {
				let mut record = name::Record::from_bytes(&self.names[&place]).unwrap();
				record.data = [rng.next() as u8; 32];
				ops.push(Op::Update { record });
				self.names.insert(place, record.to_bytes());
			}
			for op in &ops {
				if let Op::Reveal { record, .. } = op {
					self.names.insert(record.name.place(), record.to_bytes());
				}
			}
			NamedBlock { ops, secrets }
		}

		/// Has it go on from the names and slots `there`: of names committed
		/// before, none is revealed.
		fn back_to(&mut self, there: &There) {
			(self.names, self.slots) = (there.names.clone(), there.slots.clone());
			self.committed.clear();
		}
	}

	/// The names and the slots `state` serves at each of its pasts' points
	/// are the ones it had there (in `history`, by height), and the outputs'
	/// top has their roots there.
	fn assert_names_served(state: &State<SimDisk>, history: &NamesHistory) {
		let mut room = UnitRoom::new();
		let mut out = state_unit::unit_room();
		for past in state.pasts() {
			let there = &history.there[&past.height];
			let (names_root, slots_root) = there.roots();
			// The outputs' top, held to the point's state.
			assert!(
				state
					.unit(&past.tip, Unit::TOP, &mut room, &mut out)
					.unwrap()
			);
			let outputs = StateTree::new().empty(HEIGHT);
			let point = crate::reach::state_of(&outputs, &names_root, &slots_root);
			let header = state_unit::tests::point_header(past.height as u32, past.next, point);
			let tree = StateTree::new();
			let (mut list, mut kept) = (Vec::new(), Vec::new());
			let top = state_unit::take_top(&tree, &header, &out, &mut list, &mut kept).unwrap();
			assert_eq!((top.head.names, top.head.slots), (names_root, slots_root));
			let names = (&NamesTree::new(), names_root, &there.names);
			assert_served(state, past, names, &mut history.names.borrow_mut());
			let slots = (&SlotsTree::new(), slots_root, &there.slots);
			assert_served(state, past, slots, &mut history.slots.borrow_mut());
		}
	}

	/// A tree that `state` serves at `past`, of hash `root`, is `there`: unit
	/// by unit from its top down, each a piece if it has no more than a piece
	/// can, and else a list. What holds is kept in `read`.
	fn assert_served<S: Sent>(
		state: &State<SimDisk>,
		past: &Past,
		(tree, root, there): (&TreeOf<S>, Hash, &BTreeMap<S::Key, S::Value>),
		read: &mut Units<S>,
	) {
		let (mut room, mut out) = (UnitRoom::new(), state_unit::unit_room());
		let mut asked = vec![(Unit::top(S::TREE), root)];
		while let Some((unit, hash)) = asked.pop() {
			let allocated = allocations_during(|| {
				assert!(state.unit(&past.tip, unit, &mut room, &mut out).unwrap());
			});
			assert_eq!(allocated, 0);
			let known = read.get(&(unit, hash));
			if known.is_none_or(|known| known.bytes != out) {
				let (mut hashes, mut records) = (Vec::new(), Vec::new());
				let form =
					state_unit::read_unit(tree, unit, 0, &hash, &out, &mut hashes, &mut records);
				if form == Some(Form::Piece) {
					assert!(state_unit::piece_holds(tree, unit, &hash, &records));
				}
				let known = Known {
					bytes: out.clone(),
					form: form.expect("a unit"),
					hashes,
					records,
				};
				read.insert((unit, hash), known);
			}
			let known = &read[&(unit, hash)];
			let here = there.range(unit.span_of::<S>());
			let form = match here.clone().count() <= unit.piece() {
				true => Form::Piece,
				false => Form::List,
			};
			assert_eq!(known.form, form, "{unit:?} at {}", past.height);
			if form == Form::Piece {
				let here = here.map(|(at, value)| (*at, *value));
				assert!(
					here.eq(known.records.iter().copied()),
					"{unit:?} at {}",
					past.height
				);
				continue;
			}
			let empty = tree.empty(unit.below().unwrap());
			assert_eq!(known.hashes.len(), unit.parts(0).count());
			for (index, hash) in unit.parts(0).zip(&known.hashes) {
				let part = unit.part(index);
				if *hash != empty {
					asked.push((part, *hash));
				} else {
					assert_eq!(there.range(part.span_of::<S>()).next(), None, "{part:?}");
				}
			}
		}
	}

	/// The next block of `naming` applied to `state`, and what's then there
	/// taken down in `history`.
	fn go_on(
		state: &mut State<SimDisk>,
		(naming, rng): (&mut NameChain, &mut FuzzRng),
		history: &mut NamesHistory,
	) {
		let block = naming.block(state.blocks() as u32 + 1, rng);
		block.apply(state).unwrap();
		let there = There {
			names: naming.names.clone(),
			slots: naming.slots.clone(),
			roots: Default::default(),
		};
		history.there.insert(state.blocks(), there);
	}

	/// At each sync point it keeps a past of, the state serves the names
	/// and the slots as they were there: as names are revealed and updated
	/// since, blocks undone and others applied, and the file opened again.
	#[test]
	fn the_names_at_a_point_are_served_as_they_were() {
		let mut rng = FuzzRng::new(11);
		let mut state = load(SimDisk::new(), 64).with_sync_points(4);
		// (The top is a list, its first part too, and the others pieces.)
		let records = some_names(300, state_unit::PIECE_NAMES + 20);
		fill_names(&mut state, &records);
		let mut naming = NameChain::of(&records);
		let mut history = NamesHistory::default();
		for _ in 0..14 {
			go_on(&mut state, (&mut naming, &mut rng), &mut history);
			assert_names_served(&state, &history);
		}
		assert_eq!(state.pasts().count(), PASTS);
		state.check(true).unwrap();
		// Undone to just after a point, and other blocks applied.
		for _ in 0..5 {
			state.undo().unwrap();
			history.there.pop_last();
			assert_names_served(&state, &history);
		}
		naming.back_to(&history.there[&state.blocks()]);
		for _ in 0..6 {
			go_on(&mut state, (&mut naming, &mut rng), &mut history);
			assert_names_served(&state, &history);
		}
		state.check(true).unwrap();
		let state = load(state.file.into_disk(), 64).with_sync_points(4);
		assert_names_served(&state, &history);
	}

	/// The slots go round: a block's is written over the one of the block
	/// 65,536 before, which undoing it puts back. So many are served as a list
	/// and its pieces: as they were at each point, whatever slots are written
	/// after it.
	#[test]
	fn the_slots_go_round() {
		let mut rng = FuzzRng::new(13);
		let mut state = load(SimDisk::new(), 64).with_sync_points(4);
		let records = some_names(5, 0);
		fill_names(&mut state, &records);
		let mut naming = NameChain::of(&records);
		let begun = SLOTS - 6;
		naming.slots = fill_slots(&mut state, begun);
		let first = naming.slots.clone();
		assert!(!first.contains_key(&0));
		let mut history = NamesHistory::default();
		for _ in 0..11 {
			go_on(&mut state, (&mut naming, &mut rng), &mut history);
			assert_names_served(&state, &history);
		}
		// The slots of blocks 1 to 5 are now those of blocks 65,537 to 65,541.
		assert_eq!(state.pasts().count(), PASTS);
		assert_eq!(naming.slots.len(), SLOTS as usize);
		let is = |state: &State<SimDisk>, slot: u32, slots: &SlotsModel| {
			let kept = state.slot(slot).unwrap().map(|slot| slot.to_bytes());
			assert_eq!(kept, slots.get(&slot.into()).copied(), "{slot}");
			kept.map(|kept| Slot::from_bytes(&kept).height)
		};
		for slot in 0..6 {
			assert_eq!(is(&state, slot, &naming.slots), Some(SLOTS + slot));
			assert_eq!(state.slot_of(slot).unwrap(), None);
			assert!(state.slot_of(SLOTS + slot).unwrap().is_some());
		}
		assert_eq!(is(&state, 6, &first), Some(6));
		state.check(true).unwrap();
		// Undone to before it went round, each is as it was.
		for _ in 0..8 {
			state.undo().unwrap();
			history.there.pop_last();
			assert_names_served(&state, &history);
		}
		assert_eq!(is(&state, 0, &first), None);
		for slot in 1..6 {
			assert_eq!(is(&state, slot, &first), Some(slot));
			assert!(state.slot_of(slot).unwrap().is_some());
		}
		state.check(true).unwrap();
		naming.back_to(&history.there[&state.blocks()]);
		for _ in 0..7 {
			go_on(&mut state, (&mut naming, &mut rng), &mut history);
			assert_names_served(&state, &history);
		}
		let state = load(state.file.into_disk(), 64).with_sync_points(4);
		assert_names_served(&state, &history);
	}

	#[test]
	fn what_undoes_names_goes_with_the_block_s_record() {
		let mut state = load(SimDisk::new(), 3);
		for i in 0..10u8 {
			let commitment = [i; 32];
			named(&mut state, &[Op::Commit { commitment }]).unwrap();
			state.check(true).unwrap();
		}
		state.undo().unwrap();
		state.check(true).unwrap();
		assert_eq!(state.slot(10).unwrap(), None);
		assert!(state.slot(9).unwrap().is_some());
	}

	#[test]
	fn the_deepest_reorg_is_a_week() {
		// At the main network's spacing, whatever that becomes.
		let spacing = crate::genesis::genesis().schedule.spacing;
		assert_eq!(MAX_REORG as u64 * spacing, 7 * 24 * 3600);
	}

	/// The state after some block, as it should be.
	#[derive(Clone, Default, PartialEq)]
	pub(super) struct Expected {
		pub(super) model: Model,
		pub(super) next: u64,
		/// The first position of each block, from the one at height 1.
		pub(super) firsts: Vec<u64>,
	}

	#[derive(Clone)]
	pub(super) struct Block {
		spent: Vec<u64>,
		outputs: Vec<Output>,
		hash: Hash,
	}

	impl Block {
		pub(super) fn verified(&self) -> Verified<'_> {
			Verified::without_checking(StateChange {
				spent: &self.spent,
				outputs: &self.outputs,
				hash: self.hash,
				// Each block's own: its state's.
				tip: self.hash,
				ops: Ops::default(),
				secrets: &[],
			})
		}
	}

	impl Expected {
		/// Its hash.
		pub(super) fn hash(&self) -> Hash {
			state_after(&self.model, &self.firsts)
		}

		/// Any block that can come next, and the state after it.
		pub(super) fn block(&self, rng: &mut FuzzRng) -> (Block, Self) {
			let odds = [1, 2, 5, 50][rng.below(4)];
			let mut spent: Vec<u64> = self.model.keys().copied().collect();
			spent.retain(|_| rng.one_in(odds));
			self.block_spending(spent, rng)
		}

		/// The block after, spending `spent` (in order) and adding a few.
		pub(super) fn block_spending(&self, spent: Vec<u64>, rng: &mut FuzzRng) -> (Block, Self) {
			let mut after = self.clone();
			for position in &spent {
				after.model.remove(position);
			}
			let most = [1, 3, 40][rng.below(3)];
			let n = rng.below(most);
			let outputs: Vec<Output> = (0..n).map(|_| output(rng.next())).collect();
			after
				.model
				.extend((self.next..).zip(outputs.iter().copied()));
			after.next += n as u64;
			after.firsts.push(self.next);
			let hash = after.hash();
			let block = Block {
				spent,
				outputs,
				hash,
			};
			(block, after)
		}
	}

	/// How far apart sync points are in these tests: so most have pasts.
	const EVERY: u64 = 2;

	pub(crate) fn load(disk: SimDisk, window: usize) -> State<SimDisk> {
		let state = State::load(open_disk(disk).unwrap(), window).unwrap();
		state.with_sync_points(EVERY)
	}

	/// The pasts kept are of `heights`, and each is as defined: the outputs at
	/// its point are those now below its next position and those it has
	/// spent; and each part's hash at the point is the one it has, or if it
	/// has none, the part's hash now. `history` is of the chain we're on.
	fn assert_pasts(state: &State<SimDisk>, history: &[Expected], heights: &[u64]) {
		let now = history.last().unwrap();
		let mut kept: Vec<u64> = state.pasts().map(|past| past.height).collect();
		kept.sort_unstable();
		assert_eq!(kept, heights);
		let empty = empty_hashes();
		for past in state.pasts() {
			let at = &history[past.height as usize];
			assert_eq!((past.next, past.tip), (at.next, at.hash()));
			// Each has what's spent until the next.
			let spent = records(&state.file, &past.spent);
			let live = |position: &u64| now.model.contains_key(position);
			assert!(!spent.keys().any(live));
			let mut there: Model = now.model.range(..at.next).map(|(p, o)| (*p, *o)).collect();
			for later in state.pasts().filter(|later| later.height >= past.height) {
				let spent = records(&state.file, &later.spent);
				there.extend(spent.range(..at.next).map(|(p, o)| (*p, *o)));
			}
			assert!(there == at.model, "the outputs at {}", past.height);
			let next = state
				.pasts()
				.map(|p| p.height)
				.filter(|h| *h > past.height)
				.min();
			if let Some(next) = next {
				let then = &history[next as usize].model;
				let gone = at.model.iter().filter(|(p, _)| !then.contains_key(p));
				let gone: Model = gone.map(|(p, o)| (*p, *o)).collect();
				assert!(spent == gone, "what's spent after {}", past.height);
			}
			let hashes = records(&state.file, &past.hashes);
			let mut found = 0;
			for (level, height) in LEVELS.into_iter().enumerate() {
				for index in 0..at.next.div_ceil(1 << height) {
					let base = index << height;
					let hash = simple_hash(base, height, &at.model, &empty);
					match hashes.get(&past::key(level, index)) {
						Some(kept) => {
							assert_eq!(*kept, past::hash_output(&hash));
							found += 1;
						}
						None => assert_eq!(simple_hash(base, height, &now.model, &empty), hash),
					}
				}
			}
			// And none of parts empty at the point.
			assert_eq!(found, hashes.len());
		}
	}

	/// Each past's point is served as it was, in units: taken from the top
	/// down, each checked against the hash in the one above it, they come to
	/// the outputs at the point. Nothing else is served.
	fn assert_units(state: &State<SimDisk>, history: &[Expected]) {
		let tree = StateTree::new();
		let mut room = UnitRoom::new();
		let mut out = state_unit::unit_room();
		let mut hashes = Vec::with_capacity(state_unit::LIST);
		let mut records = Vec::with_capacity(PIECE_OUTPUTS);
		for past in state.pasts() {
			// A test block's id is its state's hash, so two points can have
			// one (with next positions apart): it's the first that's served.
			// (Real blocks' ids are their own.)
			let served = state.pasts().find(|served| served.tip == past.tip);
			let at = &history[served.unwrap().height as usize];
			let mut taken = Model::new();
			// The top unit is of the outputs' root.
			let mut asked = vec![(Unit::TOP, hash_of(&at.model))];
			while let Some((unit, hash)) = asked.pop() {
				assert!(state.unit(&past.tip, unit, &mut room, &mut out).unwrap());
				let form = match unit == Unit::TOP {
					true => {
						let height = past.height as u32;
						let header = state_unit::tests::point_header(height, at.next, at.hash());
						let top =
							state_unit::take_top(&tree, &header, &out, &mut hashes, &mut records);
						let top = top.unwrap();
						assert_eq!((top.head.next, top.outputs), (at.next, hash));
						top.form
					}
					false => {
						let next = at.next;
						let (hashes, records) = (&mut hashes, &mut records);
						state_unit::read_unit(&tree, unit, next, &hash, &out, hashes, records)
							.unwrap()
					}
				};
				// A piece if it has no more outputs than one can.
				let count = at.model.range(unit.span_of::<Outputs>()).count();
				assert_eq!(form == Form::Piece, count <= PIECE_OUTPUTS, "{unit:?}");
				let Form::List = form else {
					assert!(state_unit::piece_holds(&tree, unit, &hash, &records));
					assert!(!records.is_empty() || unit == Unit::TOP);
					taken.extend(records.iter().copied());
					continue;
				};
				let below = unit.below().unwrap();
				for (index, hash) in unit.parts(at.next).zip(&hashes) {
					if *hash != tree.empty(below) {
						asked.push((unit.part(index), *hash));
					}
				}
			}
			assert!(taken == at.model, "the outputs at {}", past.height);
		}
		let tip = [0xee; 32];
		assert!(!state.pasts().any(|past| past.tip == tip));
		assert!(!state.unit(&tip, Unit::TOP, &mut room, &mut out).unwrap());
	}

	/// The heights of the pasts after a block, from those before it.
	fn applied(heights: &mut Vec<u64>, blocks: u64) {
		if blocks.is_multiple_of(EVERY) {
			heights.push(blocks);
			if heights.len() > PASTS {
				heights.remove(0);
			}
		}
	}

	pub(super) fn assert_is(state: &mut State<SimDisk>, expected: &Expected, blocks: u64) {
		assert_eq!(state.hash(), expected.hash());
		// Each test block's tip is its state's hash; none before the first.
		let tip = if blocks == 0 {
			[0; 32]
		} else {
			expected.hash()
		};
		assert_eq!(state.tip(), tip);
		assert_eq!(state.next_position(), expected.next);
		assert_eq!(state.blocks(), blocks);
		assert_eq!(state.check(true).unwrap(), expected.model.len() as u64);
	}

	/// Blocks applied and undone in any order, with the state as it should be
	/// after each, also once it's opened again.
	fn round(seed: u64) {
		const WINDOW: usize = 6;
		let mut rng = FuzzRng::new(seed);
		let mut state = load(SimDisk::new(), WINDOW);
		let mut history = vec![Expected::default()];
		let mut undoable = 0;
		let mut heights = Vec::new();
		for _ in 0..30 {
			if rng.one_in(3) {
				let result = state.undo();
				if undoable == 0 {
					assert_eq!(*result.unwrap_err().code(), Code::NothingToUndo);
				} else {
					result.unwrap();
					undoable -= 1;
					let undone = history.len() as u64 - 1;
					heights.retain(|height| *height != undone);
					history.pop();
				}
			} else {
				let (block, after) = history.last().unwrap().block(&mut rng);
				state.apply(block.verified()).unwrap();
				undoable = (undoable + 1).min(WINDOW);
				history.push(after);
				applied(&mut heights, history.len() as u64 - 1);
			}
			assert_eq!(state.undoable(), undoable);
			if rng.one_in(4) {
				state = load(state.file.into_disk(), WINDOW);
				assert_eq!(state.undoable(), undoable);
			}
			let blocks = history.len() as u64 - 1;
			assert_is(&mut state, history.last().unwrap(), blocks);
			assert_pasts(&state, &history, &heights);
			assert_units(&state, &history);
		}
	}

	#[test]
	fn undoing_a_block_gives_the_state_before_it() {
		for seed in 0..3 {
			round(seed);
		}
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_store_undoing_blocks() {
		for seed in 0..150 {
			round(seed);
		}
	}

	#[test]
	#[ignore = "fuzz: slow, has its own CI job"]
	#[cfg(not(coverage))]
	fn fuzz_blocks() {
		fuzz("blocks", round);
	}

	/// The power is cut at every write and sync of applying and undoing: the
	/// state is the one before or the one after, and goes on from there.
	#[test]
	fn a_power_cut_leaves_a_whole_state() {
		cut_power_at_every_moment(3, 5);
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_store_power_cuts_of_blocks() {
		for seed in 0..12 {
			cut_power_at_every_moment(seed, 15);
		}
	}

	/// With at least `outputs` more unspent after each block than before.
	fn cut_power_at_every_moment(seed: u64, outputs: usize) {
		let mut rng = FuzzRng::new(seed);
		let mut state = load(SimDisk::new(), 3);
		let mut history = vec![Expected::default()];
		while history.len() <= 5 {
			let (block, after) = history.last().unwrap().block(&mut rng);
			if after.model.len() < outputs * history.len() {
				continue;
			}
			state.apply(block.verified()).unwrap();
			history.push(after);
		}
		let disk = state.file.into_disk();
		let now = history[5].clone();
		let (block, after) = loop {
			let (block, after) = now.block(&mut rng);
			// A record of several pages.
			if block.spent.len() > 2 * UNDO_OUTPUTS && !block.outputs.is_empty() {
				break (block, after);
			}
		};
		for (undo, after, blocks) in [(false, &after, 6), (true, &history[4], 4)] {
			let mut outcomes = [0, 0];
			for at in 0.. {
				let mut state = load(disk.clone().with(Fault::PowerCut(at)), 3);
				let result = if undo {
					state.undo()
				} else {
					state.apply(block.verified())
				};
				if result.is_ok() {
					assert_is(&mut state, after, blocks);
					break;
				}
				let cut = state.file.into_disk();
				for (odds, torn) in [(0, false), (2, true), (4, false)] {
					let mut state = load(cut.after_power_cut(&mut rng, odds, torn), 3);
					let done = state.blocks() == blocks;
					outcomes[usize::from(done)] += 1;
					let (expected, n) = if done { (after, blocks) } else { (&now, 5) };
					assert_is(&mut state, expected, n);
					// And on from there.
					state.undo().unwrap();
					assert_is(&mut state, &history[n as usize - 1], n - 1);
				}
			}
			assert!(outcomes[0] > 10 && outcomes[1] > 0, "{outcomes:?}");
		}
	}

	/// A write or a sync that fails, or a read, at each moment of opening
	/// and of applying and undoing a block: an error, and the state before
	/// or after when it's opened again, and going on from there.
	#[test]
	fn a_failure_at_any_moment_is_the_block_or_none() {
		let mut rng = FuzzRng::new(4);
		let mut state = load(SimDisk::new(), 3);
		let mut history = vec![Expected::default()];
		while history.len() <= 4 {
			let (block, after) = history.last().unwrap().block(&mut rng);
			if after.model.len() < 5 * history.len() {
				continue;
			}
			state.apply(block.verified()).unwrap();
			history.push(after);
		}
		let disk = state.file.into_disk();
		let now = history[4].clone();
		let (block, after) = loop {
			let (block, after) = now.block(&mut rng);
			// A record of several pages.
			if block.spent.len() > 2 * UNDO_OUTPUTS && !block.outputs.is_empty() {
				break (block, after);
			}
		};
		let faults: [fn(usize) -> Fault; 2] = [Fault::Fails, Fault::ReadFails];
		for fault in faults {
			for (undo, after, blocks) in [(false, &after, 5), (true, &history[3], 3)] {
				let mut failed = 0;
				for at in 0.. {
					let opened = open_disk(disk.clone().with(fault(at)));
					let loaded = opened.and_then(|file| State::load(file, 3));
					let Ok(mut state) = loaded.map(|state| state.with_sync_points(EVERY)) else {
						failed += 1;
						continue;
					};
					let result = if undo {
						state.undo()
					} else {
						state.apply(block.verified())
					};
					let mut state = load(state.file.into_disk().healed(), 3);
					if result.is_ok() {
						assert_is(&mut state, after, blocks);
						break;
					}
					failed += 1;
					let done = state.blocks() == blocks;
					let (expected, n) = if done { (after, blocks) } else { (&now, 4) };
					assert_is(&mut state, expected, n);
					state.undo().unwrap();
					assert_is(&mut state, &history[n as usize - 1], n - 1);
				}
				assert!(failed > 5, "{failed}");
			}
		}
	}

	#[test]
	fn a_block_that_cannot_be_applied_changes_nothing() {
		let mut rng = FuzzRng::new(1);
		let mut state = load(SimDisk::new(), 3);
		let outputs = vec![output(1); 20];
		let model: Model = (0..).zip(outputs.iter().copied()).collect();
		let first = Block {
			spent: vec![],
			outputs,
			hash: state_after(&model, &[0]),
		};
		state.apply(first.verified()).unwrap();
		let now = Expected {
			model,
			next: 20,
			firsts: vec![0],
		};
		let (good, _) = now.block(&mut rng);
		let with = |spent: &[u64]| Block {
			spent: spent.to_vec(),
			outputs: vec![output(2)],
			..good.clone()
		};
		let wrong = Block {
			hash: [7; 32],
			..good.clone()
		};
		for (block, code) in [
			(wrong, Code::StateHashWrong),
			(with(&[3, 2]), Code::SpentOutOfOrder),
			(with(&[3, 3]), Code::SpentOutOfOrder),
			(with(&[3, 20]), Code::OutputMissing(20)),
		] {
			let e = state.apply(block.verified()).unwrap_err();
			assert_eq!(*e.code(), code);
			assert_is(&mut state, &now, 1);
		}
		// Spent already.
		let mut after = now.clone();
		after.model.remove(&3);
		after.firsts.push(20);
		let spend = Block {
			spent: vec![3],
			outputs: vec![],
			hash: after.hash(),
		};
		state.apply(spend.verified()).unwrap();
		let e = state.apply(spend.verified()).unwrap_err();
		assert_eq!(*e.code(), Code::OutputMissing(3));
		assert_is(&mut state, &after, 2);
	}

	/// Only a bug could write one, but then the state must not be made wrong.
	#[test]
	fn a_wrong_undo_record_is_not_used() {
		let mut rng = FuzzRng::new(1);
		let mut state = load(SimDisk::new(), 3);
		let (block, after) = Expected::default().block(&mut rng);
		state.apply(block.verified()).unwrap();
		let mut record = state.next_position().to_le_bytes().to_vec();
		record.extend_from_slice(&[9; 32]);
		record.resize(UNDO_HEAD, 0);
		let root = state.now.to_bytes();
		let mut txn = state.file.begin().unwrap();
		let page = txn.write(&record).unwrap();
		txn.commit(&root).unwrap();
		let right = std::mem::replace(&mut state.records[0], page);
		let e = state.undo().unwrap_err();
		assert!(matches!(
			e.code(),
			Code::StoreFile {
				problem: StoreFileProblem::BadPage(_),
				..
			}
		));
		state.records[0] = right;
		assert_eq!(state.hash(), after.hash());
		state.undo().unwrap();
		assert_eq!(state.hash(), state_of(&Model::new()));
	}

	fn problem<T>(result: Result<T, Error>) -> StoreFileProblem {
		match result.map(|_| ()).unwrap_err().code() {
			Code::StoreFile { problem, .. } => *problem,
			other => panic!("{other}"),
		}
	}

	/// Files that only a bug could write, or something else.
	#[test]
	fn a_wrong_state_is_not_opened() {
		let mut state = load(SimDisk::new(), 3);
		let mut now = Expected::default();
		let mut rng = FuzzRng::new(1);
		for _ in 0..3 {
			let (block, after) = now.block(&mut rng);
			state.apply(block.verified()).unwrap();
			now = after;
		}
		// The list has three records, and there's only room for two.
		let list = state.now.list.unwrap();
		let disk = state.file.into_disk();
		let open = |disk: &SimDisk, window| State::load(open_disk(disk.clone()).unwrap(), window);
		assert!(open(&disk, 3).is_ok());
		assert_eq!(
			problem(open(&disk, 2)),
			StoreFileProblem::BadPage(list.offset())
		);
		// A root record that isn't one of a state.
		let mut file = open_disk(disk).unwrap();
		file.begin().unwrap().commit(b"something else").unwrap();
		let disk = file.into_disk();
		assert_eq!(problem(open(&disk, 3)), StoreFileProblem::WrongKind);
	}

	#[test]
	fn wrong_undo_pages_are_refused() {
		let mut state = load(SimDisk::new(), 3);
		let mut txn = state.file.begin().unwrap();
		let mut buf = Vec::new();
		for (len, good) in [
			(UNDO_HEAD - 1, false),
			(UNDO_HEAD, true),
			(UNDO_HEAD + 1, false),
			(UNDO_HEAD + SPENT, true),
			(UNDO_PAGE, true),
			(UNDO_PAGE + SPENT, false),
		] {
			let page = txn.write(&vec![0; len]).unwrap();
			let result = read_undo(&txn, page, &mut buf);
			assert_eq!(result.is_ok(), good, "{len}");
			if !good {
				let expected = StoreFileProblem::BadPage(page.offset());
				assert_eq!(problem(result), expected);
			}
		}
		// One that says there were more outputs before the block than after.
		let mut record = vec![0; UNDO_HEAD];
		record[0] = 1;
		let page = txn.write(&record).unwrap();
		txn.commit(&Now::default().to_bytes()).unwrap();
		state.records.push(page);
		let expected = StoreFileProblem::BadPage(page.offset());
		assert_eq!(problem(state.undo()), expected);
	}

	/// What benchmarks use: a state made at once is the same as from blocks,
	/// and blocks can go without a hash.
	#[test]
	fn a_state_can_be_filled_at_once() {
		let dir = temp_dir("state_filled");
		let path = dir.join("state.dat");
		create(&path).unwrap();
		let outputs = [output(1), output(2), output(3)];
		let model: Model = (0..500).map(|i| (i * 7, outputs[i as usize % 3])).collect();
		let mut state = open(&path).unwrap();
		state
			.fill(500, |i| i * 7, |i| outputs[i as usize % outputs.len()])
			.unwrap();
		assert_eq!((state.next_position(), state.blocks()), (499 * 7 + 1, 0));
		assert_eq!(state.hash(), state_of(&model));
		assert_eq!(state.check(true).unwrap(), 500);
		drop(state);

		for readers in [0, 2] {
			let file = File::options().read(true).write(true).open(&path);
			let mut state = open_on(file.unwrap(), &path, readers).unwrap();
			assert_eq!(state.get(14).unwrap(), Some(outputs[2]));
			let block = Verified::without_a_hash(StateChange {
				spent: &[14],
				outputs: &outputs[..1],
				hash: [0; 32],
				tip: [0; 32],
				ops: Ops::default(),
				secrets: &[],
			});
			state.apply(block).unwrap();
			assert_eq!(state.get(14).unwrap(), None);
			let mut after = model.clone();
			after.remove(&14);
			after.insert(499 * 7 + 1, outputs[0]);
			assert_eq!(state.hash(), state_after(&after, &[499 * 7 + 1]));
			state.undo().unwrap();
			assert_eq!(state.hash(), state_of(&model));
			let (used, length) = state.space();
			assert!(0 < used && used <= length);
		}
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn blocks_do_not_allocate() {
		let dir = temp_dir("state_blocks");
		let path = dir.join("state.dat");
		create(&path).unwrap();
		// With pasts begun, and dropped.
		let mut state = open(&path).unwrap().with_sync_points(3);
		let mut rng = FuzzRng::new(9);
		let mut now = Expected::default();
		let mut blocks = Vec::new();
		for _ in 0..12 {
			let (block, after) = now.block(&mut rng);
			blocks.push(block);
			now = after;
		}
		let allocations = allocations_during(|| {
			for block in &blocks {
				state.apply(block.verified()).unwrap();
			}
			for _ in 0..blocks.len() {
				state.undo().unwrap();
			}
		});
		assert_eq!(allocations, 0);
		assert_eq!(state.hash(), state_of(&Model::new()));
		fs::remove_dir_all(&dir).unwrap();
	}

	/// Outputs far apart, so a block changes many parts of each height: and
	/// blocks undone past a point, and others taken in their place.
	#[test]
	fn a_past_has_the_hashes_of_many_parts() {
		let most = past_of_many_parts(600);
		// Parts of each height.
		assert!(most > 100, "{most}");
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_store_a_past_has_the_hashes_of_more_parts() {
		let most = past_of_many_parts(3000);
		assert!(most > 1000, "{most}");
	}

	/// With `count` outputs: the most parts a past had.
	fn past_of_many_parts(count: u64) -> usize {
		let mut rng = FuzzRng::new(5);
		let mut state = load(SimDisk::new(), 8);
		let outputs: Vec<Output> = (0..7).map(output).collect();
		let position = |i: u64| i * 3001 + i * i % 17;
		state
			.fill(count, position, |i| outputs[i as usize % outputs.len()])
			.unwrap();
		let model: Model = (0..count)
			.map(|i| (position(i), outputs[i as usize % 7]))
			.collect();
		let filled = Expected {
			next: position(count - 1) + 1,
			model,
			firsts: vec![],
		};
		let mut history = vec![filled];
		let mut heights = Vec::new();
		let mut most = 0;
		for round in 0..3 {
			for _ in 0..5 {
				let (block, after) = history.last().unwrap().block(&mut rng);
				state.apply(block.verified()).unwrap();
				history.push(after);
				applied(&mut heights, history.len() as u64 - 1);
				assert_pasts(&state, &history, &heights);
				state.check(true).unwrap();
				for past in state.pasts() {
					most = most.max(records(&state.file, &past.hashes).len());
				}
			}
			// Back below a point, or two.
			for _ in 0..2 + round {
				state.undo().unwrap();
				let undone = history.len() as u64 - 1;
				heights.retain(|height| *height != undone);
				history.pop();
				assert_pasts(&state, &history, &heights);
			}
		}
		state.check(true).unwrap();
		let state = load(state.file.into_disk(), 8);
		assert_pasts(&state, &history, &heights);
		most
	}

	/// Units of every kind, of a state with outputs in many of them: full
	/// lists, a full piece, and lists of the top's first and later parts.
	/// Also as blocks change them, and are undone.
	/// A unit of as many outputs as a piece may have is a piece; of one
	/// more, a list.
	#[test]
	fn a_unit_of_a_piece_s_worth_is_a_piece() {
		for (count, form) in [
			(PIECE_OUTPUTS, Form::Piece),
			(PIECE_OUTPUTS + 1, Form::List),
		] {
			let mut state = load(SimDisk::new(), 8);
			let count = count as u64;
			state.fill(count, |i| i, output).unwrap();
			let change = StateChange {
				spent: &[],
				outputs: &[],
				hash: [0; 32],
				tip: [1; 32],
				ops: Ops::default(),
				secrets: &[],
			};
			state.apply(Verified::without_a_hash(change)).unwrap();
			state.begin_past().unwrap();
			let tip = state.pasts().max_by_key(|past| past.height).unwrap().tip;
			let (mut room, mut out) = (UnitRoom::default(), state_unit::unit_room());
			let unit = Unit::new(Tree::Outputs, 17, 0).unwrap();
			assert!(state.unit(&tip, unit, &mut room, &mut out).unwrap());
			assert_eq!(state_unit::form_of(unit, &out), Some(form), "{count}");
		}
	}

	#[test]
	fn a_point_is_served_in_units() {
		let mut rng = FuzzRng::new(7);
		let mut state = load(SimDisk::new(), 8);
		let outputs: Vec<Output> = (0..7).map(output).collect();
		// Packed, so parts below the top are lists; then far apart, so
		// pieces are high.
		const PACKED: u64 = 2 * PIECE_OUTPUTS as u64;
		const ALL: u64 = PACKED + 2500;
		let position = |i: u64| match i {
			..PACKED => i,
			_ => (1 << 35) + (i - PACKED) * (1 << 22) + 7,
		};
		state
			.fill(ALL, position, |i| outputs[i as usize % outputs.len()])
			.unwrap();
		let model: Model = (0..ALL)
			.map(|i| (position(i), outputs[i as usize % 7]))
			.collect();
		let next = position(ALL - 1) + 1;
		assert!(next < 1 << 36);
		let mut history = vec![Expected {
			next,
			model,
			firsts: vec![],
		}];
		for _ in 0..4 {
			let (block, after) = loop {
				let (block, after) = history.last().unwrap().block(&mut rng);
				// Most stay.
				if block.spent.len() < history.last().unwrap().model.len() / 10 {
					break (block, after);
				}
			};
			state.apply(block.verified()).unwrap();
			history.push(after);
			assert_units(&state, &history);
		}
		state.undo().unwrap();
		history.pop();
		assert_units(&state, &history);
		let state = load(state.file.into_disk(), 8);
		assert_units(&state, &history);

		// The longest units, and an empty piece below the next position.
		let past = *state.pasts().max_by_key(|past| past.height).unwrap();
		let mut room = UnitRoom::default();
		let mut out = state_unit::unit_room();
		let mut read = |unit: Option<Unit>, out: &mut Vec<u8>| {
			let allocated = allocations_during(|| {
				assert!(
					state
						.unit(&past.tip, unit.unwrap(), &mut room, out)
						.unwrap()
				);
			});
			assert_eq!(allocated, 0);
			out.len()
		};
		let model = &history[past.height as usize].model;
		let count = |unit: Option<Unit>| model.range(unit.unwrap().span_of::<Outputs>()).count();
		// Lists of all their parts below the next position.
		assert_eq!(read(Some(Unit::TOP), &mut out), 72 + 1 + 2 * 32);
		for height in [35, 29, 23, 17] {
			assert!(count(Unit::new(Tree::Outputs, height, 0)) > PIECE_OUTPUTS);
			assert_eq!(
				read(Unit::new(Tree::Outputs, height, 0), &mut out),
				1 + 64 * 32
			);
		}
		let spread = Unit::new(Tree::Outputs, 35, 1);
		assert!(count(spread) > PIECE_OUTPUTS);
		let parts = (past.next - (1 << 35)).div_ceil(1 << 29) as usize;
		assert_eq!(read(spread, &mut out), 1 + 32 * parts);
		// Pieces, packed or far apart.
		let full = count(Unit::new(Tree::Outputs, 11, 0));
		assert_eq!(
			read(Unit::new(Tree::Outputs, 11, 0), &mut out),
			3 + 46 * full
		);
		assert!(full > 1500, "{full}");
		let apart = count(Unit::new(Tree::Outputs, 29, 64));
		assert_eq!(
			read(Unit::new(Tree::Outputs, 29, 64), &mut out),
			3 + 48 * apart
		);
		assert!(apart > 100, "{apart}");
		assert_eq!(read(Unit::new(Tree::Outputs, 11, 2), &mut out), 3);
		assert_eq!(out, [0, 0, 0]);
	}

	/// A past begun where the state is, as a state just taken has, is kept as
	/// one a block begins.
	#[test]
	fn a_past_can_be_begun_where_the_state_is() {
		let mut rng = FuzzRng::new(6);
		let mut state = load(SimDisk::new(), 4).with_sync_points(1000);
		let mut history = vec![Expected::default()];
		for _ in 0..3 {
			let (block, after) = history.last().unwrap().block(&mut rng);
			state.apply(block.verified()).unwrap();
			history.push(after);
		}
		state.begin_past().unwrap();
		let (block, after) = history.last().unwrap().block(&mut rng);
		state.apply(block.verified()).unwrap();
		history.push(after);
		state.begin_past().unwrap();
		assert_pasts(&state, &history, &[3, 4]);
		// A third: the oldest goes.
		let (block, after) = history.last().unwrap().block(&mut rng);
		state.apply(block.verified()).unwrap();
		history.push(after);
		state.begin_past().unwrap();
		assert_pasts(&state, &history, &[4, 5]);
		assert_units(&state, &history);
		state.check(true).unwrap();
		let state = load(state.file.into_disk(), 4);
		assert_pasts(&state, &history, &[4, 5]);
	}

	#[test]
	#[should_panic]
	fn no_two_pasts_are_of_one_point() {
		let mut rng = FuzzRng::new(6);
		let mut state = load(SimDisk::new(), 4).with_sync_points(1000);
		let (block, _) = Expected::default().block(&mut rng);
		state.apply(block.verified()).unwrap();
		state.begin_past().unwrap();
		state.begin_past().unwrap();
	}

	#[test]
	#[should_panic]
	fn there_is_no_past_before_the_first_block() {
		load(SimDisk::new(), 4).begin_past().unwrap();
	}

	/// A root record of any other length isn't a state's: cut short, or
	/// longer. (None at all is a new file's.)
	#[test]
	fn a_root_record_of_another_length_is_no_state_s() {
		let mut rng = FuzzRng::new(2);
		let mut state = load(SimDisk::new(), 3);
		let (block, after) = Expected::default().block(&mut rng);
		state.apply(block.verified()).unwrap();
		let record = state.now.to_bytes();
		let disk = state.file.into_disk();
		let opened = |bytes: &[u8]| {
			let mut file = open_disk(disk.clone()).unwrap();
			file.begin().unwrap().commit(bytes).unwrap();
			State::load(open_disk(file.into_disk()).unwrap(), 3)
		};
		assert_eq!(opened(&record).unwrap().hash(), after.hash());
		let longer = [&record[..], &[0]].concat();
		let shorter = [
			1,
			Now::TO_PASTS,
			Now::SIZE - 2 * PageRef::SIZE,
			Now::SIZE - PageRef::SIZE,
			Now::SIZE - 1,
		];
		let all = shorter.map(|len| &record[..len]);
		for bytes in all.into_iter().chain([&longer[..]]) {
			let result = problem(opened(bytes));
			assert_eq!(result, StoreFileProblem::WrongKind, "{}", bytes.len());
		}
	}
}
