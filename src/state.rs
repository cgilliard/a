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
//!           none was, a slot written over, a slot emptied)
//! list page: a reference to the last undo page of each block, oldest first
//! root record's payload:
//!    0..49  the state tree's root (see `Root`)
//!   49..57  the next position
//!   57..65  how many blocks have been applied
//!   65..81  reference to the list page, or zeros
//!   81..113 the chain's tip: the id of the last block's header, or zeros
//!           before the first
//!  113..405 the pasts, `past::PASTS` of them (see `Past`); a file from
//!           before they were kept ends at 113, and has none
//!  405..421 reference to the page of what's aside (see `take`), or zeros;
//!           a file from before ends at 405, and has nothing aside
//!  421..437 reference to the names page, or zeros if there's no name or
//!           commitment; a file from before names ends at 421, and has none
//! names page: the root of the names (see `names`) | the root of the
//!           commitments' slots
//! ```
//!
//! # Pasts
//!
//! For serving the state as it was at a sync point (see `past`). When the
//! state reaches a multiple of `SYNC_EVERY` blocks, a past begins there, and
//! the oldest of `PASTS` goes. A block adds to each the hashes of the parts
//! it's the first to change, and to the latest what it spends; undoing it
//! takes out what it spent, and undoing the block at a past's point drops the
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
use crate::name::{self, Op};
use crate::names::{self, Held, Kept, NamesRoot, NamesTree, SlotsRoot, SlotsTree};
use crate::page_file::{self, Disk, PageFile, PageRef, Transaction};
use crate::past::{self, LEVELS, PASTS, Past, SYNC_EVERY};
use crate::read_ahead::ReadAhead;
use crate::state_tree::{
	Ahead, Beside, Change, Edit, EditOf, HEIGHT, OUTPUT, Output, Pages, Record, Removed, Root,
	StateTree,
};
use crate::state_unit::{self, PIECE_OUTPUTS, Unit, UnitRoom};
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
/// The most slots a block writes: its own, and those it reveals.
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
const SLOT_EMPTIED: u8 = 5;
/// The most bytes of a names undo page.
const NAMES_UNDO_PAGE: usize = (MAX_NAMED + MAX_SLOTS) * NAMED;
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
	pub ops: &'a [Op],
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
	/// A root record from before pasts were kept: one with none.
	const BEFORE_PASTS: usize = Root::SIZE + 8 + 8 + PageRef::SIZE + 32;
	/// One from before states were taken: with nothing aside.
	const BEFORE_ASIDE: usize = Self::BEFORE_PASTS + PASTS * Past::SIZE;
	/// One from before names: with none.
	const BEFORE_NAMES: usize = Self::BEFORE_ASIDE + PageRef::SIZE;
	const SIZE: usize = Self::BEFORE_NAMES + PageRef::SIZE;
	/// The names page.
	const NAMES_PAGE: usize = 2 * Root::SIZE;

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
		let sizes = [
			Self::BEFORE_PASTS,
			Self::BEFORE_ASIDE,
			Self::BEFORE_NAMES,
			Self::SIZE,
		];
		if !sizes.contains(&bytes.len()) {
			return None;
		}
		let (before, named) = bytes.split_at(bytes.len().min(Self::BEFORE_NAMES));
		let (tree, rest) = before.split_at(Root::SIZE);
		let mut pasts = [None; PASTS];
		let (kept, aside) = rest[64..].as_chunks::<{ Past::SIZE }>();
		for (past, bytes) in pasts.iter_mut().zip(kept) {
			*past = Past::from_bytes(bytes);
		}
		let aside = (!aside.is_empty()).then(|| to_page(aside)).flatten();
		let named = (!named.is_empty()).then(|| to_page(named)).flatten();
		Some(Self {
			// Read from the names page once this is.
			names: NamesRoot::default(),
			slots: SlotsRoot::default(),
			named,
			tree: Root::from_bytes(tree.try_into().unwrap()),
			next: u64::from_le_bytes(rest[..8].try_into().unwrap()),
			blocks: u64::from_le_bytes(rest[8..16].try_into().unwrap()),
			list: to_page(&rest[16..32]),
			tip: rest[32..64].try_into().unwrap(),
			pasts,
			aside,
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
/// those of the slots and what they keep; and the names undo page.
struct Naming {
	names_tree: NamesTree,
	slots_tree: SlotsTree,
	named: Vec<EditOf<u128>>,
	held: Vec<Held>,
	slotted: Vec<EditOf<u64>>,
	kept: Vec<Kept>,
	names_undo: Vec<u8>,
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
				named: room(MAX_NAMED, named),
				held: room(MAX_NAMED, [1; name::RECORD]),
				slotted: room(MAX_SLOTS, slotted),
				kept: room(MAX_SLOTS, [1; 36]),
				names_undo: room(NAMES_UNDO_PAGE, 1),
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
			let roots = state.file.read(page, &mut bytes)?;
			let (names, slots) = roots.split_at(Root::SIZE);
			state.now.names = NamesRoot::from_bytes(names.try_into().unwrap());
			state.now.slots = SlotsRoot::from_bytes(slots.try_into().unwrap());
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

	/// The hash of the state.
	pub fn hash(&self) -> Hash {
		self.tree.hash(&self.now.tree)
	}

	/// The names' part of the state: of the roots of the names and of the
	/// commitments' slots ([`names::digest`]).
	pub fn names_digest(&self) -> Hash {
		let naming = &self.naming;
		let names = naming.names_tree.hash(&self.now.names);
		names::digest(&names, &naming.slots_tree.hash(&self.now.slots))
	}

	/// The record of the name at `place`, if one is registered there.
	pub fn name(&self, place: u128) -> Result<Option<Held>, Error> {
		(self.naming.names_tree).get(&self.file, &self.now.names, place)
	}

	/// What the commitments' slot `slot` keeps, if anything.
	pub fn slot(&self, slot: u32) -> Result<Option<Kept>, Error> {
		let slots = &self.naming.slots_tree;
		slots.get(&self.file, &self.now.slots, u64::from(slot))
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
		let mut now = self.now;
		assert!(now.blocks > 0 && !self.pasts().any(|past| past.height == now.blocks));
		let mut txn = self.file.begin()?;
		let past = Past::at(now.blocks, now.tip, now.next);
		begin(&self.tree, &mut txn, &mut now.pasts, past)?;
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
	/// `PIECE_OUTPUTS` outputs at the point, else a list. `false` if there's
	/// no past of it here, so it isn't served. Allocates nothing if `out`
	/// has room for `state_unit::MOST`. Reads no more than a piece's outputs,
	/// however many the part has.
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
		let (file, tree) = (&self.file, &self.tree);
		let UnitRoom {
			bases,
			hashes,
			records,
		} = room;
		records.clear();
		// The outputs there at the point: those there now, and those spent
		// since. One more than a piece has, at most: then it's a list.
		let span = unit.span();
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
					true => state_unit::put_top_piece(past.next, records, out),
					false => state_unit::put_piece(unit, records, out),
				}
				return Ok(true);
			}
		};
		records.clear();
		// The parts' hashes now, but for those it has, which have changed.
		let parts = unit.parts(past.next);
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
			true => state_unit::put_top_list(past.next, hashes, out),
			false => state_unit::put_list(hashes, out),
		}
		Ok(true)
	}

	/// Each output that isn't spent, with its position, in order, until
	/// `each` says to stop: as a wallet reads what it holds.
	pub fn each(&self, each: &mut impl FnMut(&Record) -> bool) -> Result<(), Error> {
		let all = 0..self.next_position();
		self.tree.range_with(&self.file, &self.now.tree, all, each)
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
		let beside = take::beside(&self.aside);
		let live = (&before.tree, beside);
		let tree = update_live(&self.tree, &mut txn, live, &self.edits, outputs, &mut keep)?;
		if block.hash_matters && self.tree.hash(&tree) != hash {
			return Err(Error::new(Code::StateHashWrong));
		}
		let height = u32::try_from(before.blocks + 1).unwrap_or(u32::MAX);
		let (names, slots) = self.naming.ops(&mut txn, &before, ops, height)?;
		let named = write_named(&mut txn, &before, (names, slots))?;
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
			begin(&self.tree, &mut txn, &mut pasts, past)?;
		}
		let now = Now {
			tree,
			names,
			slots,
			named,
			next: added.end,
			blocks,
			list: Some(txn.write(&self.page)?),
			tip,
			pasts,
			aside: before.aside,
		};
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
				let roots = self.naming.undo(&mut txn, &now, page)?;
				txn.free(page)?;
				roots
			}
			None => (now.names, now.slots),
		};
		let named = write_named(&mut txn, &now, (names, slots))?;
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
		let mut tree = update_live(&self.tree, &mut txn, live, &self.edits, &[], &mut ignore)?;

		// The past at this block goes; the latest before it, which has what
		// it spent, loses that.
		let mut pasts = now.pasts;
		for slot in &mut pasts {
			// (Its spent outputs are none: the blocks after it are undone.
			// If a bug left some, the file's check finds their pages.)
			if let Some(past) = slot.take_if(|past| past.height == now.blocks) {
				self.tree.free(&mut txn, &past.hashes)?;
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
			tree = update_live(
				&self.tree,
				&mut txn,
				live,
				&self.edits,
				&self.outputs,
				&mut ignore,
			)?;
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
		let now = Now {
			tree,
			names,
			slots,
			named,
			next,
			blocks: now.blocks - 1,
			list,
			tip,
			pasts,
			aside: now.aside,
		};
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
		take::check((tree, file), aside, &mut check, &mut self.page, all)?;
		check.finish()?;
		Ok(count)
	}
}

impl Naming {
	/// What `ops`, the operations on names of the block at `height`, do to
	/// the names and the slots of `before`: their roots after. What undoing
	/// it takes is left in `names_undo`. Allocates nothing.
	///
	/// Fails with `Code::NameOpsTooMany` if there are more commits or reveals
	/// than a block may have; `CommitmentMissing` if a reveal's commitment
	/// isn't in its slot, of its height, or it's out of its time;
	/// `NameTwice` if two change one name; `NameTaken` or `NameNotRegistered`
	/// if a name is revealed that's registered, or updated that isn't.
	fn ops<D: Disk>(
		&mut self,
		txn: &mut Transaction<'_, D>,
		before: &Now,
		ops: &[Op],
		height: u32,
	) -> Result<(NamesRoot, SlotsRoot), Error> {
		self.names_undo.clear();
		self.named.clear();
		self.held.clear();
		self.slotted.clear();
		self.kept.clear();
		if ops.is_empty() && before.slots == SlotsRoot::default() {
			return Ok((before.names, before.slots));
		}
		let mut commits = ops.iter().filter(|op| matches!(op, Op::Commit { .. }));
		let reveals = ops.iter().filter(|op| matches!(op, Op::Reveal { .. }));
		if commits.clone().count() > name::COMMITS || reveals.count() > name::REVEALS {
			return Err(Error::new(Code::NameOpsTooMany));
		}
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
		// The block's own slot: what was there is past its time.
		let own = name::slot(height);
		let commitment = commits.next_back().map(|op| match op {
			Op::Commit { commitment } => *commitment,
			_ => unreachable!("a commit"),
		});
		let change = match (slot_of(txn, own)?, commitment) {
			(Some(was), Some(_)) => {
				done(SLOT_REPLACED, u128::from(own), &was);
				Some(Change::Set(0))
			}
			(None, Some(_)) => {
				done(SLOT_WRITTEN, u128::from(own), &[]);
				Some(Change::Add(0))
			}
			(Some(was), None) => {
				done(SLOT_EMPTIED, u128::from(own), &was);
				Some(Change::Remove)
			}
			(None, None) => None,
		};
		if let (Some(change), commitment) = (change, commitment) {
			self.slotted.push(EditOf {
				position: u64::from(own),
				change,
			});
			if let Some(commitment) = commitment {
				self.kept.push(names::kept(&commitment, height));
			}
		}
		for op in ops {
			let (record, change) = match op {
				Op::Commit { .. } => continue,
				Op::Reveal {
					record,
					salt,
					height: at,
				} => {
					// Its commitment is in its slot, of its height, in time.
					let slot = name::slot(*at);
					let kept = slot_of(txn, slot)?;
					let is = kept.is_some_and(|k| names::of_kept(&k) == (record.commit(salt), *at));
					if !is || !name::in_time(*at, height) {
						return Err(Error::new(Code::CommitmentMissing));
					}
					if let Some(was) = kept {
						done(SLOT_EMPTIED, u128::from(slot), &was);
					}
					self.slotted.push(EditOf {
						position: u64::from(slot),
						change: Change::Remove,
					});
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
		let names =
			(self.names_tree).update(txn, &before.names, &self.named, &self.held, &mut replaced)?;
		let mut ignore = |_: &mut Transaction<'_, D>, _, _: &Kept| Ok(());
		let slots =
			(self.slots_tree).update(txn, &before.slots, &self.slotted, &self.kept, &mut ignore)?;
		Ok((names, slots))
	}

	/// Undoes what a block did to the names and slots of `now`, from its
	/// names undo page `page`: their roots after.
	fn undo<D: Disk>(
		&mut self,
		txn: &mut Transaction<'_, D>,
		now: &Now,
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
				(SLOT_EMPTIED, Some(_)) => Change::Add(self.kept.len() as u32),
				_ => return Err(txn.bad_page(page)),
			};
			match slot {
				Some(slot) => {
					if change != Change::Remove {
						self.kept.push(was[..36].try_into().unwrap());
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
		let names =
			(self.names_tree).update(txn, &now.names, &self.named, &self.held, &mut ignore)?;
		let mut ignore = |_: &mut Transaction<'_, D>, _, _: &Kept| Ok(());
		let slots =
			(self.slots_tree).update(txn, &now.slots, &self.slotted, &self.kept, &mut ignore)?;
		Ok((names, slots))
	}
}

/// The names page for the roots `(names, slots)`, after `before`: its own if
/// they're the same, else a new one, and its own goes. None if there's
/// nothing in either.
fn write_named<D: Disk>(
	txn: &mut Transaction<'_, D>,
	before: &Now,
	(names, slots): (NamesRoot, SlotsRoot),
) -> Result<Option<PageRef>, Error> {
	if (names, slots) == (before.names, before.slots) {
		return Ok(before.named);
	}
	if let Some(page) = before.named {
		txn.free(page)?;
	}
	if (names, slots) == Default::default() {
		return Ok(None);
	}
	let mut page = [0; Now::NAMES_PAGE];
	page[..Root::SIZE].copy_from_slice(&names.to_bytes());
	page[Root::SIZE..].copy_from_slice(&slots.to_bytes());
	Ok(Some(txn.write(&page)?))
}

/// Changes the live tree, with what's beside it, if anything (see `take`).
fn update_live<D: Disk>(
	tree: &StateTree,
	txn: &mut Transaction<'_, D>,
	(root, beside): (&Root, Option<Beside>),
	edits: &[Edit],
	outputs: &[Output],
	removed: &mut Removed<'_, D>,
) -> Result<Root, Error> {
	match beside {
		Some(beside) => tree.update_beside(txn, (root, beside), edits, outputs, removed),
		None => tree.update(txn, root, edits, outputs, removed),
	}
}

/// The height of the latest of `pasts`, if there's one.
fn latest(pasts: &[Option<Past>; PASTS]) -> Option<u64> {
	pasts.iter().flatten().map(|past| past.height).max()
}

/// Puts `past` in place of the oldest of `pasts`, if there's no room.
fn begin<D: Disk>(
	tree: &StateTree,
	txn: &mut Transaction<D>,
	pasts: &mut [Option<Past>; PASTS],
	past: Past,
) -> Result<(), Error> {
	let height = |past: &Option<Past>| past.map_or(0, |past| past.height);
	let slot = pasts.iter_mut().min_by_key(|past| height(past)).unwrap();
	if let Some(old) = slot.take() {
		tree.free(txn, &old.spent)?;
		tree.free(txn, &old.hashes)?;
	}
	*slot = Some(past);
	Ok(())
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
	use crate::page_file::tests::{Fault, SimDisk, open_disk};
	use crate::state_tree::tests::{Model, empty_hashes, hash_of, output, records, simple_hash};
	use crate::state_unit::Form;
	use crate::test_support::{FuzzRng, allocations_during, fuzz, temp_dir};
	use std::fs;

	/// Applies a block of no outputs and `ops`, as the next.
	fn named(state: &mut State<SimDisk>, ops: &[Op]) -> Result<(), Error> {
		let tip = [(state.blocks() as u8).wrapping_add(1); 32];
		let change = StateChange {
			spent: &[],
			outputs: &[],
			hash: state.hash(),
			tip,
			ops,
		};
		state.apply(Verified::without_checking(change))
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
		let kept = names::kept(&alice.commit(&salt), 1);
		assert_eq!(state.slot(name::slot(1)).unwrap(), Some(kept));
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
		assert_eq!(state.slot(name::slot(1)).unwrap(), None);
		// Revealed once, it's gone from its slot.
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
		// Revealed at the last height it may be; and one never revealed goes
		// by itself.
		while state.blocks() < u64::from(carol_at + name::REVEAL_UNTIL - 1) {
			named(&mut state, &[]).unwrap();
		}
		named(&mut state, &[reveal(&carol, carol_at)]).unwrap();
		assert!(state.name(carol.name.place()).unwrap().is_some());
		assert!(state.slot(name::slot(dave_at)).unwrap().is_some());
		while state.blocks() < u64::from(dave_at + name::SLOTS - 1) {
			named(&mut state, &[]).unwrap();
		}
		assert!(state.slot(name::slot(dave_at)).unwrap().is_some());
		failed(
			&mut state,
			&[reveal(&dave, dave_at)],
			Code::CommitmentMissing,
		);
		named(&mut state, &[]).unwrap();
		assert_eq!(state.slot(name::slot(dave_at)).unwrap(), None);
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
				assert_eq!(state.slot(name::slot(1)).unwrap(), Some(kept));
			}
		}
		assert_eq!(state.names_digest(), empty);
		assert_eq!(state.now.named, None);
		state.check(true).unwrap();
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
		assert_eq!(state.slot(name::slot(10)).unwrap(), None);
		assert!(state.slot(name::slot(9)).unwrap().is_some());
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
				ops: &[],
			})
		}
	}

	impl Expected {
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
			let hash = hash_of(&after.model);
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
			assert_eq!((past.next, past.tip), (at.next, hash_of(&at.model)));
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
			let mut asked = vec![(Unit::TOP, hash_of(&at.model))];
			while let Some((unit, hash)) = asked.pop() {
				assert!(state.unit(&past.tip, unit, &mut room, &mut out).unwrap());
				let form = match unit == Unit::TOP {
					true => {
						let height = past.height as u32;
						let header = state_unit::tests::point_header(height, at.next, hash);
						let top =
							state_unit::take_top(&tree, &header, &out, &mut hashes, &mut records);
						let (next, form) = top.unwrap();
						assert_eq!(next, at.next);
						form
					}
					false => {
						let next = at.next;
						let (hashes, records) = (&mut hashes, &mut records);
						state_unit::read_unit(&tree, unit, next, &hash, &out, hashes, records)
							.unwrap()
					}
				};
				// A piece if it has no more outputs than one can.
				let count = at.model.range(unit.span()).count();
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
		assert_eq!(state.hash(), hash_of(&expected.model));
		// Each test block's tip is its state's hash; none before the first.
		let tip = if blocks == 0 {
			[0; 32]
		} else {
			hash_of(&expected.model)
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
			hash: hash_of(&model),
		};
		state.apply(first.verified()).unwrap();
		let now = Expected { model, next: 20 };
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
		let spend = Block {
			spent: vec![3],
			outputs: vec![],
			hash: hash_of(&after.model),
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
		assert_eq!(state.hash(), hash_of(&after.model));
		state.undo().unwrap();
		assert_eq!(state.hash(), hash_of(&Model::new()));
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
		assert_eq!(state.hash(), hash_of(&model));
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
				ops: &[],
			});
			state.apply(block).unwrap();
			assert_eq!(state.get(14).unwrap(), None);
			let mut after = model.clone();
			after.remove(&14);
			after.insert(499 * 7 + 1, outputs[0]);
			assert_eq!(state.hash(), hash_of(&after));
			state.undo().unwrap();
			assert_eq!(state.hash(), hash_of(&model));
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
		assert_eq!(state.hash(), hash_of(&Model::new()));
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
		let mut history = vec![Expected { next, model }];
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
		let count = |unit: Option<Unit>| model.range(unit.unwrap().span()).count();
		// Lists of all their parts below the next position.
		assert_eq!(read(Some(Unit::TOP), &mut out), 8 + 1 + 2 * 32);
		for height in [35, 29, 23, 17] {
			assert!(count(Unit::new(height, 0)) > PIECE_OUTPUTS);
			assert_eq!(read(Unit::new(height, 0), &mut out), 1 + 64 * 32);
		}
		let spread = Unit::new(35, 1);
		assert!(count(spread) > PIECE_OUTPUTS);
		let parts = (past.next - (1 << 35)).div_ceil(1 << 29) as usize;
		assert_eq!(read(spread, &mut out), 1 + 32 * parts);
		// Pieces, packed or far apart.
		let full = count(Unit::new(11, 0));
		assert_eq!(read(Unit::new(11, 0), &mut out), 3 + 46 * full);
		assert!(full > 1500, "{full}");
		let apart = count(Unit::new(29, 64));
		assert_eq!(read(Unit::new(29, 64), &mut out), 3 + 48 * apart);
		assert!(apart > 100, "{apart}");
		assert_eq!(read(Unit::new(11, 2), &mut out), 3);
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

	/// A file from before pasts were kept: it has none, and they're begun as
	/// blocks are taken.
	#[test]
	fn a_state_from_before_pasts_has_none() {
		let mut rng = FuzzRng::new(2);
		let mut state = load(SimDisk::new(), 3);
		let (block, first) = Expected::default().block(&mut rng);
		state.apply(block.verified()).unwrap();
		let old = &state.now.to_bytes()[..Now::BEFORE_PASTS];
		state.file.begin().unwrap().commit(old).unwrap();
		let mut state = load(state.file.into_disk(), 3);
		assert_eq!(state.pasts().count(), 0);
		let history = vec![Expected::default(), first];
		let (block, second) = history[1].block(&mut rng);
		state.apply(block.verified()).unwrap();
		let history = [history, vec![second]].concat();
		assert_pasts(&state, &history, &[2]);
		// Any other length isn't one.
		let longer = [old, &[0]].concat();
		state.file.begin().unwrap().commit(&longer).unwrap();
		let disk = state.file.into_disk();
		let opened = State::load(open_disk(disk).unwrap(), 3);
		assert_eq!(problem(opened), StoreFileProblem::WrongKind);
	}

	/// A file from before states were taken has nothing aside.
	#[test]
	fn a_state_from_before_taking_has_nothing_aside() {
		let mut rng = FuzzRng::new(3);
		let mut state = load(SimDisk::new(), 3);
		let (block, first) = Expected::default().block(&mut rng);
		state.apply(block.verified()).unwrap();
		let old = &state.now.to_bytes()[..Now::BEFORE_ASIDE];
		state.file.begin().unwrap().commit(old).unwrap();
		let mut state = load(state.file.into_disk(), 3);
		assert!(state.taking().is_none() && state.can_take());
		assert_is(&mut state, &first, 1);
		assert_eq!(state.now.to_bytes().len(), Now::SIZE);
	}
}
