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
//!   56..    outputs it spent: position (6) | output (56)
//! list page: a reference to the last undo page of each block, oldest first
//! root record's payload:
//!    0..49  the state tree's root (see `Root`)
//!   49..57  the next position
//!   57..65  how many blocks have been applied
//!   65..81  reference to the list page, or zeros
//!   81..113 the chain's tip: the id of the last block's header, or zeros
//!           before the first
//! ```
//!
//! A record is written while the block is applied, a page at a time, so a
//! block that spends hundreds of thousands of outputs takes no more memory
//! than another. It's read back the same way.
//!
//! # Memory
//!
//! All of it is taken when the file is opened (see `touch`), for the largest
//! block there can be: about 20 MB, besides the page file's. Most of that is
//! for reading pages ahead.

use crate::domain::Hash;
use crate::error::{Code, Error, StoreFileProblem};
use crate::page_file::{self, Disk, PageFile, PageRef, Transaction};
use crate::read_ahead::ReadAhead;
use crate::state_tree::{Ahead, Change, Edit, HEIGHT, OUTPUT, Output, Pages, Root, StateTree};
use crate::touch;
use std::fs::File;
use std::path::Path;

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

/// How many threads read pages ahead. More are no faster on an SSD, and on a
/// hard disk it's the order that matters.
pub const READERS: usize = 16;

/// Before the outputs in an undo page.
const UNDO_HEAD: usize = 88;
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
	next: u64,
	blocks: u64,
	list: Option<PageRef>,
	tip: Hash,
}

impl Now {
	const SIZE: usize = Root::SIZE + 8 + 8 + PageRef::SIZE + 32;

	fn to_bytes(self) -> [u8; Self::SIZE] {
		let mut bytes = [0; Self::SIZE];
		let (tree, rest) = bytes.split_at_mut(Root::SIZE);
		tree.copy_from_slice(&self.tree.to_bytes());
		rest[..8].copy_from_slice(&self.next.to_le_bytes());
		rest[8..16].copy_from_slice(&self.blocks.to_le_bytes());
		rest[16..32].copy_from_slice(&to_bytes(self.list));
		rest[32..].copy_from_slice(&self.tip);
		bytes
	}

	fn from_bytes(bytes: &[u8; Self::SIZE]) -> Self {
		let (tree, rest) = bytes.split_at(Root::SIZE);
		Self {
			tree: Root::from_bytes(tree.try_into().unwrap()),
			next: u64::from_le_bytes(rest[..8].try_into().unwrap()),
			blocks: u64::from_le_bytes(rest[8..16].try_into().unwrap()),
			list: to_page(&rest[16..32]),
			tip: rest[32..].try_into().unwrap(),
		}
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
			tip: head[56..].try_into().unwrap(),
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
	let state = State::load(page_file::open(path, MAGIC)?, MAX_REORG)?;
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
	/// How many blocks can be undone, at most.
	window: usize,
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
				let root = root.try_into();
				Now::from_bytes(root.map_err(|_| file.problem(StoreFileProblem::WrongKind))?)
			}
		};
		let nothing = PageRef::from_bytes(&[0; PageRef::SIZE]);
		let edit = Edit {
			position: 0,
			change: Change::Remove,
		};
		let mut state = Self {
			file,
			tree: StateTree::new(),
			window,
			now,
			records: room(window, nothing),
			ahead: None,
			edits: room(MAX_CHANGES, edit),
			outputs: room(UNDO_OUTPUTS, [1; OUTPUT]),
			undo: room(UNDO_PAGE, 1),
			page: room(UNDO_PAGE.max(window * PageRef::SIZE), 1),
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

	/// For benchmarks: makes a state of `count` outputs at once, in place of
	/// the blocks that would have. The `i`th is at `position(i)`, which has to
	/// go up, and is one of `outputs`. Only for a new state.
	pub fn fill(
		&mut self,
		count: u64,
		position: impl Fn(u64) -> u64,
		outputs: &[Output],
	) -> Result<(), Error> {
		assert!(self.now.blocks == 0 && self.now.next == 0);
		let mut from = 0;
		while from < count {
			let to = count.min(from + MAX_CHANGES as u64);
			self.edits.clear();
			self.edits.extend((from..to).map(|i| Edit {
				position: position(i),
				change: Change::Add((i % outputs.len() as u64) as u32),
			}));
			let mut now = self.now;
			let mut txn = self.file.begin()?;
			now.tree =
				self.tree
					.update(&mut txn, &now.tree, &self.edits, outputs, &mut |_, _, _| {
						Ok(())
					})?;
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

	/// How many of the last blocks can be undone.
	pub fn undoable(&self) -> usize {
		self.records.len()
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
		let tree = self
			.tree
			.update(&mut txn, &before.tree, &self.edits, outputs, &mut keep)?;
		if block.hash_matters && self.tree.hash(&tree) != hash {
			return Err(Error::new(Code::StateHashWrong));
		}
		let record = txn.write(&self.undo)?;

		// The oldest record goes if there's no room.
		let oldest = usize::from(self.records.len() == self.window);
		if oldest > 0 {
			let mut next = Some(self.records[0]);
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
		let now = Now {
			tree,
			next: before.next + outputs.len() as u64,
			blocks: before.blocks + 1,
			list: Some(txn.write(&self.page)?),
			tip,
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
			next, hash, tip, ..
		} = read_undo(&txn, record, &mut self.page)?;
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
		let mut tree = self
			.tree
			.update(&mut txn, &now.tree, &self.edits, &[], &mut ignore)?;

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
			tree = self
				.tree
				.update(&mut txn, &tree, &self.edits, &self.outputs, &mut ignore)?;
			txn.free(this)?;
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
			next,
			blocks: now.blocks - 1,
			list,
			tip,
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
		if let Some(list) = self.now.list {
			check.mark(list)?;
		}
		for record in &self.records {
			let mut next = Some(*record);
			while let Some(page) = next {
				check.mark(page)?;
				next = read_undo(&self.file, page, &mut self.page)?.before;
			}
		}
		check.finish()?;
		Ok(count)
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
	use crate::state_tree::tests::{Model, hash_of, output};
	use crate::test_support::{FuzzRng, allocations_during, fuzz, temp_dir};
	use std::fs;

	#[test]
	fn the_deepest_reorg_is_a_week() {
		// At the main network's spacing, whatever that becomes.
		let spacing = crate::genesis::genesis().schedule.spacing;
		assert_eq!(MAX_REORG as u64 * spacing, 7 * 24 * 3600);
	}

	/// The state after some block, as it should be.
	#[derive(Clone, Default, PartialEq)]
	struct Expected {
		model: Model,
		next: u64,
	}

	#[derive(Clone)]
	struct Block {
		spent: Vec<u64>,
		outputs: Vec<Output>,
		hash: Hash,
	}

	impl Block {
		fn verified(&self) -> Verified<'_> {
			Verified::without_checking(StateChange {
				spent: &self.spent,
				outputs: &self.outputs,
				hash: self.hash,
				// Each block's own: its state's.
				tip: self.hash,
			})
		}
	}

	impl Expected {
		/// Any block that can come next, and the state after it.
		fn block(&self, rng: &mut FuzzRng) -> (Block, Self) {
			let mut after = self.clone();
			let odds = [1, 2, 5, 50][rng.below(4)];
			let mut spent: Vec<u64> = self.model.keys().copied().collect();
			spent.retain(|_| rng.one_in(odds));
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

	pub(crate) fn load(disk: SimDisk, window: usize) -> State<SimDisk> {
		State::load(open_disk(disk).unwrap(), window).unwrap()
	}

	fn assert_is(state: &mut State<SimDisk>, expected: &Expected, blocks: u64) {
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
		for _ in 0..30 {
			if rng.one_in(3) {
				let result = state.undo();
				if undoable == 0 {
					assert_eq!(*result.unwrap_err().code(), Code::NothingToUndo);
				} else {
					result.unwrap();
					undoable -= 1;
					history.pop();
				}
			} else {
				let (block, after) = history.last().unwrap().block(&mut rng);
				state.apply(block.verified()).unwrap();
				undoable = (undoable + 1).min(WINDOW);
				history.push(after);
			}
			assert_eq!(state.undoable(), undoable);
			if rng.one_in(4) {
				state = load(state.file.into_disk(), WINDOW);
				assert_eq!(state.undoable(), undoable);
			}
			let blocks = history.len() as u64 - 1;
			assert_is(&mut state, history.last().unwrap(), blocks);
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
					let Ok(mut state) = opened.and_then(|file| State::load(file, 3)) else {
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
		state.fill(500, |i| i * 7, &outputs).unwrap();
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
		let mut state = open(&path).unwrap();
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
}
