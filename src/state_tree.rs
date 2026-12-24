//! The state: every unspent output, in a tree of hashes on the pages of a
//! page file (see `page_file`).
//!
//! # The tree
//!
//! This part is the protocol's: the proof of a block proves the state's hash
//! before and after it. The tree is binary and has 2^41 places, one for each
//! position an output can have. A place's hash is that of the output there, or
//! 32 zero bytes if there's none. Above, each node is the hash of the two
//! below it. The root is the hash of the state.
//!
//! Nearly all places are empty. A part of the tree with nothing in it has a
//! hash that depends only on its height, so only what isn't empty is kept.
//!
//! # On disk
//!
//! This part is ours. There are two kinds of pages:
//!
//! - A **leaf** has the outputs of a part of the tree with 1 to `LEAF` of
//!   them. It's always the largest such part, so pages stay well filled where
//!   most outputs are spent, and how the tree is laid out depends only on
//!   which outputs there are.
//! - A **node** has a part with more. It divides it into up to 16 slots, each
//!   the same size, and has an entry for every leaf or node in them: where its
//!   page is, and its hash. A leaf can take 1, 2, 4 or 8 slots.
//!
//! So one path down gives an output, and the hashes in the nodes on the way
//! are all that's needed to work out the new root after a change.
//!
//! ```text
//! leaf page: for each output, by position:
//!   where it is in the leaf's part (as many bytes as that needs) | output (56)
//! node page: for each entry, by position:
//!   kind (1): bits 0-3 its first slot, bits 4-6 how many slots it has (as a
//!             power of two), bit 7 set if it's a node
//!   hash (32) | reference to its page (16)
//! ```
//!
//! Slots are of 2^6, 2^10, 2^14 … positions, so that outputs with none
//! missing between them make leaves of 64, 16 to a node.
//!
//! # Changing it
//!
//! `StateTree::update` makes any number of changes in one go over the tree, by
//! position, writing each page once. Pages are never changed in place: the old
//! tree is there until the transaction commits. It allocates nothing.

use crate::domain::{self, Domain, Hash};
use crate::error::{Code, Error};
use crate::page_file::{Check, Disk, PageFile, PageRef, Transaction};
use crate::touch;
use std::array;
use std::collections::VecDeque;

/// The bytes of an output.
pub const OUTPUT: usize = 56;
pub type Output = [u8; OUTPUT];

/// Levels of the tree: positions are below 2^41.
pub const HEIGHT: u32 = 41;
/// The most outputs in a leaf.
pub const LEAF: usize = 64;

/// Entries in a node, at most.
const SLOTS: usize = 16;
/// The height of the smallest slots. A leaf is at least this high, since a
/// part of 2^6 positions can't have too many outputs for one.
const SLOT_HEIGHT: u32 = 6;
/// The levels in a node, except that the top one has fewer.
const NODE_LEVELS: u32 = 4;
/// The hash of a place with no output.
const NOTHING: Hash = [0; 32];

const HASH: usize = 32;
const ENTRY: usize = 1 + HASH + PageRef::SIZE;
const NODE_PAGE: usize = SLOTS * ENTRY;
/// The longest leaf: its positions take up to 6 bytes.
const LEAF_PAGE: usize = LEAF * (6 + OUTPUT);

/// A change to the state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Edit {
	pub position: u64,
	pub change: Change,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Change {
	/// The output there is spent.
	Remove,
	/// There's a new output there: the one with this number in the list given
	/// to `update`.
	Add(u32),
}

/// A leaf or a node, as what's above it knows it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Entry {
	/// Its first position.
	base: u64,
	height: u32,
	is_node: bool,
	hash: Hash,
	page: PageRef,
}

impl Entry {
	/// How many outputs a leaf has; `None` for a node, which has more than
	/// `LEAF`.
	fn count(&self) -> Option<usize> {
		(!self.is_node).then(|| self.page.len() / record_size(self.height))
	}
}

/// The state's root. `Default` is of a state with no outputs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Root(Option<Entry>);

impl Root {
	pub const SIZE: usize = ENTRY;

	/// All zeros if there are no outputs.
	pub fn to_bytes(&self) -> [u8; Self::SIZE] {
		let mut bytes = [0; Self::SIZE];
		if let Some(top) = &self.0 {
			bytes[0] = u8::from(top.is_node) << 7;
			bytes[1..=HASH].copy_from_slice(&top.hash);
			bytes[1 + HASH..].copy_from_slice(&top.page.to_bytes());
		}
		bytes
	}

	pub fn from_bytes(bytes: &[u8; Self::SIZE]) -> Self {
		let page = PageRef::from_bytes(bytes[1 + HASH..].try_into().unwrap());
		Self((page.len() > 0).then(|| Entry {
			base: 0,
			height: HEIGHT,
			is_node: bytes[0] >> 7 == 1,
			hash: bytes[1..=HASH].try_into().unwrap(),
			page,
		}))
	}
}

/// An output and its position.
type Record = (u64, Output);

/// A list with its room on the stack.
struct List<T, const N: usize> {
	items: [T; N],
	len: usize,
}

impl<T: Copy, const N: usize> List<T, N> {
	fn new(filler: T) -> Self {
		Self {
			items: [filler; N],
			len: 0,
		}
	}

	/// Does nothing if it's full.
	fn push(&mut self, item: T) {
		if let Some(place) = self.items.get_mut(self.len) {
			*place = item;
			self.len += 1;
		}
	}

	fn as_slice(&self) -> &[T] {
		&self.items[..self.len]
	}

	fn extend(&mut self, items: &[T]) {
		items.iter().for_each(|item| self.push(*item));
	}
}

type Records = List<Record, LEAF>;
type Entries = List<Entry, SLOTS>;

fn no_records() -> Records {
	List::new((0, [0; OUTPUT]))
}

fn no_entries() -> Entries {
	List::new(Entry {
		base: 0,
		height: 0,
		is_node: false,
		hash: NOTHING,
		page: PageRef::from_bytes(&[0; PageRef::SIZE]),
	})
}

/// How many bytes a position within a leaf of `height` takes.
fn offset_size(height: u32) -> usize {
	height.div_ceil(8) as usize
}

fn record_size(height: u32) -> usize {
	offset_size(height) + OUTPUT
}

/// The height of the slots of a node of `height`.
fn slot_height(height: u32) -> u32 {
	SLOT_HEIGHT + (height - SLOT_HEIGHT - 1) / NODE_LEVELS * NODE_LEVELS
}

/// One past the last position of the part at `base`.
fn end(base: u64, height: u32) -> u64 {
	base + (1 << height)
}

/// Splits `items`, which are by position, at `at`.
fn split<T>(items: &[T], at: u64, position: impl Fn(&T) -> u64) -> (&[T], &[T]) {
	items.split_at(items.partition_point(|item| position(item) < at))
}

/// Whether these are all leaves, whose outputs would fit in one.
fn fit_in_a_leaf(entries: &[Entry]) -> bool {
	let count: Option<usize> = entries.iter().map(Entry::count).sum();
	count.is_some_and(|count| count <= LEAF)
}

/// Pages can be read from the file, or in a transaction.
pub(crate) trait Pages {
	fn read<'b>(&self, page: PageRef, buf: &'b mut [u8]) -> Result<&'b [u8], Error>;
	fn bad_page(&self, page: PageRef) -> Error;
}

/// The tree's pages.
trait TreePages: Pages {
	/// The entries of `node`.
	fn node(&self, node: &Entry) -> Result<Entries, Error> {
		let mut buf = [0; NODE_PAGE];
		if node.page.len() > buf.len() {
			return Err(self.bad_page(node.page));
		}
		let slot = slot_height(node.height);
		let mut entries = no_entries();
		let (pages, rest) = self.read(node.page, &mut buf)?.as_chunks::<ENTRY>();
		let mut at = node.base;
		for bytes in pages {
			let entry = Entry {
				base: node.base + (u64::from(bytes[0] & 15) << slot),
				height: slot + u32::from(bytes[0] >> 4 & 7),
				is_node: bytes[0] >> 7 == 1,
				hash: bytes[1..=HASH].try_into().unwrap(),
				page: PageRef::from_bytes(bytes[1 + HASH..].try_into().unwrap()),
			};
			// The checksum was right, so only a bug can make these wrong.
			let is_part = entry.base.is_multiple_of(1 << entry.height)
				&& entry.base >= at
				&& entry.height < node.height
				&& (!entry.is_node || entry.height == slot);
			at = end(entry.base, entry.height);
			if !is_part || at > end(node.base, node.height) {
				return Err(self.bad_page(node.page));
			}
			entries.push(entry);
		}
		if !rest.is_empty() || entries.len == 0 {
			return Err(self.bad_page(node.page));
		}
		Ok(entries)
	}

	/// The outputs of `leaf`.
	fn leaf(&self, leaf: &Entry) -> Result<Records, Error> {
		let mut buf = [0; LEAF_PAGE];
		let size = record_size(leaf.height);
		let len = leaf.page.len();
		if len > LEAF * size || !len.is_multiple_of(size) {
			return Err(self.bad_page(leaf.page));
		}
		let mut records = no_records();
		let mut at = leaf.base;
		for bytes in self.read(leaf.page, &mut buf)?.chunks(size) {
			let (offset, output) = bytes.split_at(offset_size(leaf.height));
			let mut wide = [0; 8];
			wide[..offset.len()].copy_from_slice(offset);
			let position = leaf.base + u64::from_le_bytes(wide);
			if position < at || position >= end(leaf.base, leaf.height) {
				return Err(self.bad_page(leaf.page));
			}
			at = position + 1;
			records.push((position, output.try_into().unwrap()));
		}
		Ok(records)
	}
}

impl<P: Pages> TreePages for P {}

impl<D: Disk> Pages for PageFile<D> {
	fn read<'b>(&self, page: PageRef, buf: &'b mut [u8]) -> Result<&'b [u8], Error> {
		self.read(page, buf)
	}

	fn bad_page(&self, page: PageRef) -> Error {
		self.bad_page(page)
	}
}

impl<D: Disk> Pages for Transaction<'_, D> {
	fn read<'b>(&self, page: PageRef, buf: &'b mut [u8]) -> Result<&'b [u8], Error> {
		self.read(page, buf)
	}

	fn bad_page(&self, page: PageRef) -> Error {
		self.bad_page(page)
	}
}

/// The hashes of empty parts of the tree, by height.
struct Empty([Hash; HEIGHT as usize + 1]);

impl Empty {
	fn new() -> Self {
		let mut below = NOTHING;
		Self(array::from_fn(|height| {
			if height > 0 {
				below = node_hash(&below, &below);
			}
			below
		}))
	}

	fn at(&self, height: u32) -> Hash {
		self.0[height as usize]
	}

	/// The hash of the part at `base` with `records`.
	fn hash_records(&self, base: u64, height: u32, records: &[Record]) -> Hash {
		match records {
			[] => self.at(height),
			[(_, output)] if height == 0 => domain::hash(Domain::Output, &[output]),
			_ => {
				let middle = end(base, height - 1);
				let (left, right) = split(records, middle, |r| r.0);
				node_hash(
					&self.hash_records(base, height - 1, left),
					&self.hash_records(middle, height - 1, right),
				)
			}
		}
	}

	/// The hash of the part at `base` with `entries`.
	fn hash_entries(&self, base: u64, height: u32, entries: &[Entry]) -> Hash {
		match entries {
			[] => self.at(height),
			[entry] if entry.height == height => entry.hash,
			_ => {
				let middle = end(base, height - 1);
				let (left, right) = split(entries, middle, |e| e.base);
				node_hash(
					&self.hash_entries(base, height - 1, left),
					&self.hash_entries(middle, height - 1, right),
				)
			}
		}
	}
}

fn node_hash(left: &Hash, right: &Hash) -> Hash {
	domain::hash(Domain::StateNode, &[left, right])
}

/// The hash of the state with no outputs: where a chain begins.
pub fn empty_hash() -> Hash {
	Empty::new().at(HEIGHT)
}

/// Has the pages a change needs read ahead: all those on the way to its edits.
/// The nodes go first, a level of the tree at a time, since each level says
/// where the next one's pages are. Then the leaves, all at once. Each lot is
/// read in the order it's in the file.
pub struct Ahead {
	/// Nodes to go through, each with its first position.
	nodes: VecDeque<(PageRef, u64)>,
	/// Leaves found, and after them the nodes of a level while they're put in
	/// order. (Each has edits of its own, so that's never more than the edits.)
	pages: Vec<PageRef>,
	/// All that was read ahead.
	#[cfg(test)]
	all: Vec<PageRef>,
}

impl Ahead {
	/// For at most `edits` edits.
	pub fn new(edits: usize) -> Self {
		let nothing = PageRef::from_bytes(&[0; PageRef::SIZE]);
		let mut nodes = Vec::with_capacity(edits);
		touch::vec(&mut nodes, (nothing, 1));
		let mut pages = Vec::with_capacity(edits);
		touch::vec(&mut pages, nothing);
		Self {
			nodes: nodes.into(),
			pages,
			#[cfg(test)]
			all: Vec::with_capacity(1000),
		}
	}

	/// Has the pages from the `from`th on read, and forgets them.
	fn read<D: Disk>(&mut self, txn: &Transaction<'_, D>, from: usize) {
		let pages = &mut self.pages[from..];
		pages.sort_unstable_by_key(PageRef::offset);
		txn.read_ahead(pages);
		#[cfg(test)]
		self.all.extend_from_slice(pages);
		self.pages.truncate(from);
	}
}

/// Called with each output removed from the tree, and its position.
pub type Removed<'a, D> =
	dyn FnMut(&mut Transaction<'_, D>, u64, &Output) -> Result<(), Error> + 'a;

/// What it takes to work with states. One is enough for any number of them.
pub struct StateTree {
	empty: Empty,
}

impl Default for StateTree {
	fn default() -> Self {
		Self::new()
	}
}

impl StateTree {
	pub fn new() -> Self {
		Self {
			empty: Empty::new(),
		}
	}

	/// The hash of the state, which headers commit to.
	pub fn hash(&self, root: &Root) -> Hash {
		root.0.map_or(self.empty.at(HEIGHT), |top| top.hash)
	}

	/// The output at `position`, if there's one that isn't spent.
	pub fn get<D: Disk>(
		&self,
		file: &PageFile<D>,
		root: &Root,
		position: u64,
	) -> Result<Option<Output>, Error> {
		let mut next = root.0;
		while let Some(entry) = next {
			if !(entry.base..end(entry.base, entry.height)).contains(&position) {
				break;
			}
			if !entry.is_node {
				let records = file.leaf(&entry)?;
				let records = records.as_slice();
				let found = records.binary_search_by_key(&position, |r| r.0);
				return Ok(found.ok().map(|i| records[i].1));
			}
			let entries = file.node(&entry)?;
			let (before, _) = split(entries.as_slice(), position + 1, |e| e.base);
			next = before.last().copied();
		}
		Ok(None)
	}

	/// The hashes beside the way up from `position` to the root, the
	/// lowest first: at each height, the hash of the part of that height
	/// beside the one `position` is in. With the hash at `position`, they
	/// come to the state's hash; whoever proves a change is given them.
	/// Reads the pages on the way down, as [`StateTree::get`] does.
	/// Allocates nothing.
	pub fn path<D: Disk>(
		&self,
		file: &PageFile<D>,
		root: &Root,
		position: u64,
	) -> Result<[Hash; HEIGHT as usize], Error> {
		assert!(position < 1 << HEIGHT, "a position past the tree");
		let mut path = array::from_fn(|height| self.empty.at(height as u32));
		let (mut base, mut height) = (0, HEIGHT);
		let mut entries = no_entries();
		entries.extend(root.0.as_slice());
		let mut here = 0..entries.len;
		// Down through the nodes: the part `position` is in, a height at a
		// time, until it's one entry's.
		let leaf = loop {
			let items = &entries.as_slice()[here.clone()];
			if let [entry] = items
				&& entry.height == height
			{
				if !entry.is_node {
					break *entry;
				}
				entries = file.node(entry)?;
				here = 0..entries.len;
				continue;
			}
			// With nothing here, nothing is below: what's beside is empty
			// all the way down.
			if items.is_empty() {
				return Ok(path);
			}
			height -= 1;
			let middle = end(base, height);
			let at = here.start + items.partition_point(|e| e.base < middle);
			let (low, high) = (here.start..at, at..here.end);
			let ((part, beside), beside_at) = match position < middle {
				true => ((low, high), middle),
				false => ((high, low), base),
			};
			let beside = &entries.as_slice()[beside];
			path[height as usize] = self.empty.hash_entries(beside_at, height, beside);
			if position >= middle {
				base = middle;
			}
			here = part;
		};
		// And through the leaf's outputs, to the place.
		let records = file.leaf(&leaf)?;
		let mut records = records.as_slice();
		while height > 0 {
			height -= 1;
			let middle = end(base, height);
			let (low, high) = split(records, middle, |r| r.0);
			let (part, beside, beside_at) = match position < middle {
				true => (low, high, middle),
				false => (high, low, base),
			};
			path[height as usize] = self.empty.hash_records(beside_at, height, beside);
			if position >= middle {
				base = middle;
			}
			records = part;
		}
		Ok(path)
	}

	/// Makes `edits`, which are by position and one to a position, and returns
	/// the root of the state after them. `outputs` are the ones they add.
	/// `removed` is called with every output removed, by position.
	///
	/// Fails with `Code::OutputMissing` or `OutputExists` if an edit can't be
	/// made. Then, as after any error, the transaction is no use any more.
	pub fn update<D: Disk>(
		&self,
		txn: &mut Transaction<'_, D>,
		root: &Root,
		edits: &[Edit],
		outputs: &[Output],
		removed: &mut Removed<'_, D>,
	) -> Result<Root, Error> {
		assert!(edits.is_sorted_by(|a, b| a.position < b.position));
		assert!(edits.last().is_none_or(|e| e.position < end(0, HEIGHT)));
		let mut update = Update {
			empty: &self.empty,
			txn,
			outputs,
			removed,
		};
		// As if it was the one slot of a node above.
		let mut above = no_entries();
		let all = Part {
			base: 0,
			height: HEIGHT,
			had: Had::Entries(root.0.as_slice()),
			edits,
		};
		update.part(&mut above, HEIGHT, all)?;
		Ok(Root(above.as_slice().first().copied()))
	}

	/// Has the pages that `update` will read for `edits` read ahead.
	pub fn read_ahead<D: Disk>(
		&self,
		txn: &Transaction<'_, D>,
		root: &Root,
		edits: &[Edit],
		ahead: &mut Ahead,
	) -> Result<(), Error> {
		ahead.nodes.clear();
		ahead.pages.clear();
		match &root.0 {
			Some(top) if top.is_node => ahead.nodes.push_back((top.page, top.base)),
			// One page, or none.
			_ => return Ok(()),
		}
		// All the nodes of a level are of the same height.
		let mut height = HEIGHT;
		while !ahead.nodes.is_empty() {
			let leaves = ahead.pages.len();
			ahead.pages.extend(ahead.nodes.iter().map(|node| node.0));
			ahead.read(txn, leaves);
			let mut edits = edits;
			for _ in 0..ahead.nodes.len() {
				let Some((page, base)) = ahead.nodes.pop_front() else {
					break;
				};
				let node = Entry {
					base,
					height,
					is_node: true,
					hash: NOTHING,
					page,
				};
				for entry in txn.node(&node)?.as_slice() {
					edits = split(edits, entry.base, |e| e.position).1;
					let last = end(entry.base, entry.height);
					if edits.first().is_none_or(|e| e.position >= last) {
						continue;
					}
					if entry.is_node {
						ahead.nodes.push_back((entry.page, entry.base));
					} else {
						ahead.pages.push(entry.page);
					}
				}
			}
			height = slot_height(height);
		}
		ahead.read(txn, 0);
		Ok(())
	}

	/// Marks the state's pages for a check of the page file, and checks that
	/// they're as they should be. Returns how many outputs there are. Reads all
	/// of the nodes; and all of the leaves too, and works out every hash, if
	/// `all`.
	pub fn check<D: Disk>(
		&self,
		file: &PageFile<D>,
		root: &Root,
		check: &mut Check<'_, D>,
		all: bool,
	) -> Result<u64, Error> {
		let Some(top) = &root.0 else {
			return Ok(0);
		};
		self.check_part(file, top, check, all)
	}

	fn check_part<D: Disk>(
		&self,
		file: &PageFile<D>,
		entry: &Entry,
		check: &mut Check<'_, D>,
		all: bool,
	) -> Result<u64, Error> {
		check.mark(entry.page)?;
		let (base, height) = (entry.base, entry.height);
		let (count, hash) = if entry.is_node {
			let entries = file.node(entry)?;
			let entries = entries.as_slice();
			let mut count = 0;
			for entry in entries {
				count += self.check_part(file, entry, check, all)?;
			}
			if count <= LEAF as u64 {
				return Err(file.bad_page(entry.page));
			}
			(count, self.empty.hash_entries(base, height, entries))
		} else if all {
			let records = file.leaf(entry)?;
			let hash = self.empty.hash_records(base, height, records.as_slice());
			(records.len as u64, hash)
		} else {
			(entry.count().unwrap_or(0) as u64, entry.hash)
		};
		if hash != entry.hash || count == 0 {
			return Err(file.bad_page(entry.page));
		}
		Ok(count)
	}
}

/// A part of the tree to be changed.
struct Part<'a> {
	base: u64,
	height: u32,
	had: Had<'a>,
	edits: &'a [Edit],
}

/// What was in a part of the tree.
#[derive(Clone, Copy)]
enum Had<'a> {
	/// These leaves and nodes.
	Entries(&'a [Entry]),
	/// These outputs, of a leaf that was larger than the part. Its page is
	/// freed already.
	Records(&'a [Record]),
}

impl Part<'_> {
	/// The two halves.
	fn halves(&self) -> [Self; 2] {
		let height = self.height - 1;
		let middle = end(self.base, height);
		let (left, right) = split(self.edits, middle, |e| e.position);
		let (had_left, had_right) = match self.had {
			Had::Entries(entries) => {
				let (left, right) = split(entries, middle, |e| e.base);
				(Had::Entries(left), Had::Entries(right))
			}
			Had::Records(records) => {
				let (left, right) = split(records, middle, |r| r.0);
				(Had::Records(left), Had::Records(right))
			}
		};
		[
			Self {
				base: self.base,
				height,
				had: had_left,
				edits: left,
			},
			Self {
				base: middle,
				height,
				had: had_right,
				edits: right,
			},
		]
	}

	/// How many outputs it will have, if every edit can be made. `None` if
	/// there's a node in it, so that isn't known.
	fn count(&self) -> Option<usize> {
		let had = match self.had {
			Had::Entries(entries) => entries.iter().map(Entry::count).sum::<Option<usize>>()?,
			Had::Records(records) => records.len(),
		};
		let is_remove = |edit: &&Edit| edit.change == Change::Remove;
		let removed = self.edits.iter().filter(is_remove).count();
		Some((had + self.edits.len() - removed).saturating_sub(removed))
	}
}

struct Update<'a, 'f, D: Disk> {
	empty: &'a Empty,
	txn: &'a mut Transaction<'f, D>,
	outputs: &'a [Output],
	removed: &'a mut Removed<'a, D>,
}

impl<D: Disk> Update<'_, '_, D> {
	/// Changes `part`, which is in a node with slots of height `slot`, or is
	/// such a slot. What it's made of goes to `out`.
	fn part(&mut self, out: &mut Entries, slot: u32, part: Part) -> Result<(), Error> {
		if let (Had::Entries(entries), []) = (part.had, part.edits) {
			for entry in entries {
				out.push(*entry);
			}
			return Ok(());
		}
		// (In the smallest, more can only be if there's an edit that can't be
		// made, which is found there.)
		let count = part.count();
		if count.is_some_and(|n| n <= LEAF) || part.height == SLOT_HEIGHT {
			return self.make_leaf(out, &part);
		}
		match part.had {
			// Too many for this leaf now.
			Had::Entries([leaf]) if !leaf.is_node && leaf.height == part.height => {
				self.split_leaf(out, slot, leaf, part)
			}
			_ if part.height == slot => self.make_node(out, part),
			_ => {
				let [left, right] = part.halves();
				self.part(out, slot, left)?;
				self.part(out, slot, right)
			}
		}
	}

	// (Not inlined, so that `part`, which calls itself, doesn't take room for
	// a leaf's outputs each time.)
	#[inline(never)]
	fn split_leaf(
		&mut self,
		out: &mut Entries,
		slot: u32,
		leaf: &Entry,
		part: Part,
	) -> Result<(), Error> {
		let records = self.txn.leaf(leaf)?;
		self.txn.free(leaf.page)?;
		let part = Part {
			had: Had::Records(records.as_slice()),
			..part
		};
		self.part(out, slot, part)
	}

	/// Makes `part` a node, or a leaf if it has only a few outputs left.
	#[inline(never)]
	fn make_node(&mut self, out: &mut Entries, part: Part) -> Result<(), Error> {
		let (base, height) = (part.base, part.height);
		let old;
		let had = match part.had {
			Had::Entries([node]) if node.is_node => {
				old = self.txn.node(node)?;
				self.txn.free(node.page)?;
				Had::Entries(old.as_slice())
			}
			had => had,
		};
		let mut made = no_entries();
		for half in (Part { had, ..part }).halves() {
			self.part(&mut made, slot_height(height), half)?;
		}
		let mut entries = no_entries();
		self.join_leaves(&mut entries, base, height, made.as_slice())?;
		let entries = entries.as_slice();
		match entries {
			[] => return Ok(()),
			[leaf] if leaf.height == height => {
				out.push(*leaf);
				return Ok(());
			}
			_ => {}
		}
		let mut page = [0; NODE_PAGE];
		let slot = slot_height(height);
		let (places, _) = page.as_chunks_mut::<ENTRY>();
		for (place, entry) in places.iter_mut().zip(entries) {
			place[0] = ((entry.base - base) >> slot) as u8
				| ((entry.height - slot) as u8) << 4
				| u8::from(entry.is_node) << 7;
			place[1..=HASH].copy_from_slice(&entry.hash);
			place[1 + HASH..].copy_from_slice(&entry.page.to_bytes());
		}
		let page = self.txn.write_index(&page[..entries.len() * ENTRY])?;
		out.push(Entry {
			base,
			height,
			is_node: true,
			hash: self.empty.hash_entries(base, height, entries),
			page,
		});
		Ok(())
	}

	/// Puts `entries`, which are all of the part at `base`, in `out`, with
	/// leaves joined that fit in one. There are only some when a node lost
	/// most of its outputs.
	fn join_leaves(
		&mut self,
		out: &mut Entries,
		base: u64,
		height: u32,
		entries: &[Entry],
	) -> Result<(), Error> {
		match entries {
			[] => return Ok(()),
			[entry] if entry.height == height => {
				out.push(*entry);
				return Ok(());
			}
			_ => {}
		}
		if fit_in_a_leaf(entries) {
			let part = Part {
				base,
				height,
				had: Had::Entries(entries),
				edits: &[],
			};
			return self.make_leaf(out, &part);
		}
		let middle = end(base, height - 1);
		let (left, right) = split(entries, middle, |e| e.base);
		self.join_leaves(out, base, height - 1, left)?;
		self.join_leaves(out, middle, height - 1, right)
	}

	/// Makes `part`, which has no nodes, one leaf, or nothing if it has no
	/// outputs left.
	#[inline(never)]
	fn make_leaf(&mut self, out: &mut Entries, part: &Part) -> Result<(), Error> {
		let mut left = no_records();
		let mut edits = part.edits;
		match part.had {
			Had::Entries(leaves) => {
				for leaf in leaves {
					let records = self.txn.leaf(leaf)?;
					self.txn.free(leaf.page)?;
					let last = end(leaf.base, leaf.height);
					let (its, rest) = split(edits, last, |e| e.position);
					self.edit(records.as_slice(), its, &mut left)?;
					edits = rest;
				}
				self.edit(&[], edits, &mut left)?;
			}
			Had::Records(records) => self.edit(records, edits, &mut left)?,
		}
		let records = left.as_slice();
		if records.is_empty() {
			return Ok(());
		}
		let mut page = [0; LEAF_PAGE];
		let size = record_size(part.height);
		for (place, (position, output)) in page.chunks_mut(size).zip(records) {
			let (offset, rest) = place.split_at_mut(offset_size(part.height));
			offset.copy_from_slice(&(position - part.base).to_le_bytes()[..offset.len()]);
			rest.copy_from_slice(output);
		}
		out.push(Entry {
			base: part.base,
			height: part.height,
			is_node: false,
			hash: self.empty.hash_records(part.base, part.height, records),
			page: self.txn.write(&page[..records.len() * size])?,
		});
		Ok(())
	}

	/// Adds `records` with `edits` made to `out`. There's room for them all if
	/// every edit can be made; if not, that's an error here or in what's left
	/// of the part.
	fn edit(&mut self, records: &[Record], edits: &[Edit], out: &mut Records) -> Result<(), Error> {
		let mut records = records.iter().peekable();
		for edit in edits {
			let position = edit.position;
			while let Some(record) = records.next_if(|r| r.0 < position) {
				out.push(*record);
			}
			let there = records.next_if(|r| r.0 == position);
			match (edit.change, there) {
				(Change::Remove, Some((_, output))) => {
					(self.removed)(self.txn, position, output)?;
				}
				(Change::Add(number), None) => {
					out.push((position, self.outputs[number as usize]));
				}
				(Change::Remove, None) => return Err(Error::new(Code::OutputMissing(position))),
				(Change::Add(_), Some(_)) => return Err(Error::new(Code::OutputExists(position))),
			}
		}
		for record in records {
			out.push(*record);
		}
		Ok(())
	}
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::error::StoreFileProblem;
	use crate::page_file::{create, open};
	use crate::read_ahead::ReadAhead;
	use crate::test_support::{FuzzRng, allocations_during, fuzz, temp_dir};
	use std::collections::BTreeMap;
	use std::fs::{self, File};
	use std::path::PathBuf;

	pub(crate) type Model = BTreeMap<u64, Output>;

	/// A tree in a file of its own, and what should be in it.
	struct Store {
		dir: PathBuf,
		file: PageFile<File>,
		tree: StateTree,
		root: Root,
		model: Model,
	}

	impl Drop for Store {
		fn drop(&mut self) {
			let _ = fs::remove_dir_all(&self.dir);
		}
	}

	pub(crate) fn output(n: u64) -> Output {
		let mut output = [0; OUTPUT];
		output[..8].copy_from_slice(&n.to_le_bytes());
		output[OUTPUT - 1] = 1;
		output
	}

	/// The hash of a part, straight from the definition. `empty` has those of
	/// empty parts by height.
	fn simple_hash(base: u64, height: u32, model: &Model, empty: &[Hash]) -> Hash {
		let mut there = model.range(base..end(base, height));
		let Some((_, output)) = there.next() else {
			return empty[height as usize];
		};
		if height == 0 {
			return domain::hash(Domain::Output, &[output]);
		}
		let left = simple_hash(base, height - 1, model, empty);
		let right = simple_hash(end(base, height - 1), height - 1, model, empty);
		domain::hash(Domain::StateNode, &[&left, &right])
	}

	/// The hash of a state, from the definition.
	pub(crate) fn hash_of(model: &Model) -> Hash {
		simple_hash(0, HEIGHT, model, &empty_hashes())
	}

	fn empty_hashes() -> Vec<Hash> {
		let above = |below: &Hash| Some(domain::hash(Domain::StateNode, &[below, below]));
		std::iter::successors(Some([0; 32]), above)
			.take(42)
			.collect()
	}

	impl Store {
		fn new(name: &str) -> Self {
			let dir = temp_dir(name);
			let path = dir.join("state.dat");
			create(&path, b"TABSTATE").unwrap();
			Self {
				file: open(&path, b"TABSTATE").unwrap(),
				dir,
				tree: StateTree::new(),
				root: Root::default(),
				model: Model::new(),
			}
		}

		/// Removes and adds, commits, and checks everything but the hashes'
		/// definition.
		fn change(&mut self, removes: &[u64], adds: &[(u64, Output)]) {
			let outputs: Vec<Output> = adds.iter().map(|a| a.1).collect();
			let adds_at = adds.iter().zip(0..).map(|(a, i)| (a.0, Change::Add(i)));
			let removes_at = removes.iter().map(|r| (*r, Change::Remove));
			let edits = removes_at.chain(adds_at);
			let mut edits: Vec<Edit> = edits
				.map(|(position, change)| Edit { position, change })
				.collect();
			edits.sort_by_key(|e| e.position);

			let mut removed = Vec::new();
			let mut txn = self.file.begin().unwrap();
			let mut remove = |_: &mut Transaction<File>, position, output: &Output| {
				removed.push((position, *output));
				Ok(())
			};
			self.root = self
				.tree
				.update(&mut txn, &self.root, &edits, &outputs, &mut remove)
				.unwrap();
			txn.commit(&self.root.to_bytes()).unwrap();

			let mut expected = Vec::new();
			for edit in &edits {
				if edit.change == Change::Remove {
					let output = self.model.remove(&edit.position).unwrap();
					expected.push((edit.position, output));
				}
			}
			assert!(removed == expected);
			self.model.extend(adds.iter().copied());
			assert_eq!(Root::from_bytes(&self.root.to_bytes()), self.root);
			self.check();
		}

		fn check(&self) {
			let mut check = self.file.check().unwrap();
			let count = self.tree.check(&self.file, &self.root, &mut check, true);
			assert_eq!(count.unwrap(), self.model.len() as u64);
			check.finish().unwrap();
			if let Some(top) = &self.root.0 {
				self.check_layout(top);
			}
		}

		/// Every leaf is the largest it can be, and has the right outputs.
		fn check_layout(&self, entry: &Entry) {
			let count = |base, height| self.model.range(base..end(base, height)).count();
			let (base, height) = (entry.base, entry.height);
			if entry.is_node {
				assert!(count(base, height) > LEAF);
				for entry in self.file.node(entry).unwrap().as_slice() {
					self.check_layout(entry);
				}
				return;
			}
			let records = self.file.leaf(entry).unwrap();
			let expected = self.model.range(base..end(base, height));
			assert!(
				expected
					.map(|(p, o)| (*p, *o))
					.eq(records.as_slice().iter().copied())
			);
			assert_eq!(entry.count(), Some(records.len));
			if height < HEIGHT {
				let above = base >> (height + 1) << (height + 1);
				assert!(count(above, height + 1) > LEAF);
			}
		}

		fn check_hash(&self) {
			let hash = self.tree.hash(&self.root);
			assert_eq!(hash, hash_of(&self.model));
		}
	}

	fn run(positions: std::ops::Range<u64>) -> Vec<(u64, Output)> {
		positions.map(|p| (p, output(p))).collect()
	}

	/// Compared with `simple_hash`, which is the definition.
	#[test]
	fn the_hash_is_as_defined() {
		let mut store = Store::new("state_hash");
		store.check_hash();
		assert_eq!(store.tree.hash(&store.root), store.tree.empty.at(HEIGHT));
		store.change(&[], &run(0..1));
		store.check_hash();
		let last = (1 << HEIGHT) - 1;
		store.change(&[0], &run(last..last + 1));
		store.check_hash();
		store.change(&[last], &run(5..500));
		store.check_hash();
		// It's part of the protocol, so it mustn't change.
		let hash = store.tree.hash(&store.root);
		assert_eq!(hash[..8], [97, 102, 102, 160, 157, 65, 21, 200]);
	}

	#[test]
	fn slots_line_up() {
		assert_eq!(
			[41, 38, 34, 14, 10, 7].map(slot_height),
			[38, 34, 30, 10, 6, 6]
		);
		assert_eq!([6, 8, 9, 16, 41].map(offset_size), [1, 1, 2, 2, 6]);
	}

	/// The path of `position` from the definition: at each height, the
	/// hash of the part beside.
	fn simple_path(simple: &mut Simple, position: u64) -> Vec<Hash> {
		let beside = |height: u32| ((position >> height) ^ 1) << height;
		(0..HEIGHT).map(|h| simple.hash(beside(h), h)).collect()
	}

	/// The hashes of the parts of a model, as [`simple_hash`] has them: each
	/// kept once it's found, for the paths of many places.
	struct Simple<'a> {
		model: &'a Model,
		empty: Vec<Hash>,
		known: std::collections::HashMap<(u64, u32), Hash>,
	}

	impl<'a> Simple<'a> {
		fn new(model: &'a Model) -> Self {
			Self {
				model,
				empty: empty_hashes(),
				known: std::collections::HashMap::new(),
			}
		}

		fn hash(&mut self, base: u64, height: u32) -> Hash {
			if let Some(hash) = self.known.get(&(base, height)) {
				return *hash;
			}
			let mut there = self.model.range(base..end(base, height));
			let hash = match there.next() {
				None => self.empty[height as usize],
				Some((_, output)) if height == 0 => domain::hash(Domain::Output, &[output]),
				Some(_) => {
					let left = self.hash(base, height - 1);
					let right = self.hash(end(base, height - 1), height - 1);
					domain::hash(Domain::StateNode, &[&left, &right])
				}
			};
			self.known.insert((base, height), hash);
			hash
		}
	}

	/// The way up from a place, by its path, to the root.
	fn climbed(position: u64, at: Hash, path: &[Hash]) -> Hash {
		let up = |(below, height): (Hash, usize)| {
			let (left, right) = match position >> height & 1 {
				0 => (below, path[height]),
				_ => (path[height], below),
			};
			node_hash(&left, &right)
		};
		(0..HEIGHT as usize).fold(at, |below, height| up((below, height)))
	}

	#[test]
	fn the_path_of_a_place() {
		// Of trees of nothing, a leaf, nodes, and outputs far apart: of a
		// place with an output, one without, at the edges and beyond what
		// there is. Each the definition's, and climbing to the root.
		let mut store = Store::new("state_path");
		let mut rng = FuzzRng::new(41);
		let places = |model: &Model, rng: &mut FuzzRng| {
			let mut places = vec![0, 1, 63, 64, 1 << 20, (1 << HEIGHT) - 1];
			places.extend(model.keys().copied().take(20));
			places.extend((0..20).map(|_| rng.next() % (1 << HEIGHT)));
			places.extend(model.keys().map(|p| p ^ 1).take(10));
			places
		};
		let check = |store: &Store, places: Vec<u64>| {
			let simple = &mut Simple::new(&store.model);
			for position in places {
				let path = store.tree.path(&store.file, &store.root, position).unwrap();
				assert_eq!(path.to_vec(), simple_path(simple, position), "{position}");
				let at = store.model.get(&position);
				let at = at.map_or(NOTHING, |output| domain::hash(Domain::Output, &[output]));
				assert_eq!(climbed(position, at, &path), store.tree.hash(&store.root));
			}
		};
		check(&store, places(&store.model, &mut rng));
		let steps: [(&[u64], Vec<Record>); 4] = [
			(&[], run(0..40)),
			(&[], run(40..3000)),
			(
				&[],
				vec![(1 << 39, output(7)), ((1 << HEIGHT) - 1, output(8))],
			),
			(&[5, 6, 700, 2999], vec![]),
		];
		for (removes, adds) in steps {
			store.change(removes, &adds);
			check(&store, places(&store.model, &mut rng));
		}
		let n = allocations_during(|| {
			assert!(store.tree.path(&store.file, &store.root, 1234).is_ok());
		});
		assert_eq!(n, 0);
	}

	/// New outputs, one after another, fill whole leaves.
	#[test]
	fn new_outputs_fill_their_pages() {
		let mut store = Store::new("state_fill");
		store.change(&[], &run(0..64));
		assert!(!store.root.0.unwrap().is_node);
		store.change(&[], &run(64..65));
		assert!(store.root.0.unwrap().is_node);
		store.change(&[], &run(65..2048));
		let mut entry = store.root.0.unwrap();
		while entry.height > 10 {
			entry = store.file.node(&entry).unwrap().as_slice()[0];
		}
		let leaves = store.file.node(&entry).unwrap();
		assert_eq!(leaves.len, 16);
		assert!(leaves.as_slice().iter().all(|l| l.count() == Some(64)));
	}

	/// All but a few are spent, in one go: nodes at every level go.
	#[test]
	fn a_tree_shrinks_to_a_leaf_and_to_nothing() {
		let mut store = Store::new("state_shrink");
		store.change(&[], &run(0..5000));
		// The most a leaf can have.
		let spent: Vec<u64> = (0..5000).filter(|p| p % 79 != 0).collect();
		store.change(&spent, &[]);
		assert_eq!(store.model.len(), LEAF);
		assert!(!store.root.0.unwrap().is_node);
		store.check_hash();
		let left: Vec<u64> = store.model.keys().copied().collect();
		store.change(&left, &[]);
		assert_eq!(store.root, Root::default());
		store.check_hash();
	}

	/// The nodes are together in the file, apart from the leaves.
	#[test]
	fn nodes_have_their_own_area() {
		use crate::page_file::UNIT;
		use crate::space_map::REGION;
		let mut store = Store::new("state_areas");
		for i in 0..4 {
			store.change(&[], &run(i * 1000..(i + 1) * 1000));
		}
		let mut regions = [Vec::new(), Vec::new()];
		let mut entries = vec![store.root.0.unwrap()];
		while let Some(entry) = entries.pop() {
			let region = entry.page.offset() / UNIT as u64 / REGION;
			regions[usize::from(entry.is_node)].push(region);
			if entry.is_node {
				entries.extend(store.file.node(&entry).unwrap().as_slice());
			}
		}
		let [leaves, nodes] = regions;
		assert!(leaves.len() > 60 && nodes.len() > 4);
		assert!(nodes.iter().all(|region| !leaves.contains(region)));
	}

	/// What only a bug could write.
	#[test]
	fn a_check_finds_what_is_wrong() {
		let mut store = Store::new("state_check");
		store.change(&[], &run(0..1));
		let leaf = store.root.0.unwrap();
		let fails = |store: &Store, top: Entry| {
			let mut check = store.file.check().unwrap();
			let root = Root(Some(top));
			store
				.tree
				.check(&store.file, &root, &mut check, true)
				.is_err()
		};
		assert!(!fails(&store, leaf));
		let hash = [1; 32];
		assert!(fails(&store, Entry { hash, ..leaf }));

		// A node with one output, which should be a leaf.
		let mut txn = store.file.begin().unwrap();
		let mut page = [0; ENTRY];
		let (base, height) = (0, slot_height(HEIGHT));
		let records = [(0, output(0))];
		let mut contents = vec![0; record_size(height)];
		contents[offset_size(height)..].copy_from_slice(&records[0].1);
		let below = Entry {
			base,
			height,
			is_node: false,
			hash: store.tree.empty.hash_records(base, height, &records),
			page: txn.write(&contents).unwrap(),
		};
		page[1..=HASH].copy_from_slice(&below.hash);
		page[1 + HASH..].copy_from_slice(&below.page.to_bytes());
		let node = Entry {
			is_node: true,
			page: txn.write_index(&page).unwrap(),
			..leaf
		};
		txn.commit(b"").unwrap();
		assert_eq!(store.file.node(&node).unwrap().as_slice(), [below]);
		assert!(fails(&store, node));
	}

	/// Pages with a right checksum that aren't a node or a leaf.
	#[test]
	fn wrong_pages_are_refused() {
		let mut store = Store::new("state_wrong_pages");
		let mut txn = store.file.begin().unwrap();
		let page = txn.write(&[1]).unwrap();
		let top = |is_node, page| Entry {
			base: 0,
			height: if is_node { HEIGHT } else { SLOT_HEIGHT },
			is_node,
			hash: NOTHING,
			page,
		};
		let entry = |slot: u8, below: u8, is_node: bool| {
			let mut entry = [0; ENTRY];
			entry[0] = slot | below << 4 | u8::from(is_node) << 7;
			entry[1 + HASH..].copy_from_slice(&page.to_bytes());
			entry
		};
		let output = |offset: u8| {
			let mut record = vec![0; record_size(SLOT_HEIGHT)];
			record[0] = offset;
			record
		};
		let good = [
			(true, [entry(0, 0, true), entry(3, 0, false)].concat()),
			(false, [output(0), output(5)].concat()),
		];
		let wrong = [
			// Nothing, a part of an entry, and too many.
			(true, vec![0]),
			(true, [&entry(0, 0, true)[..], &[0]].concat()),
			(true, vec![0; NODE_PAGE + 1]),
			// Out of order, twice, and one inside another.
			(true, [entry(3, 0, true), entry(0, 0, true)].concat()),
			(true, [entry(3, 0, true), entry(3, 0, true)].concat()),
			(true, [entry(0, 2, false), entry(1, 0, false)].concat()),
			// Not at the start of a part, and a node of a height nodes don't have.
			(true, entry(1, 1, false).to_vec()),
			(true, entry(0, 1, true).to_vec()),
			(false, vec![0]),
			(false, vec![0; (LEAF + 1) * record_size(SLOT_HEIGHT)]),
			(false, [output(5), output(0)].concat()),
			(false, [output(5), output(5)].concat()),
			(false, output(1 << SLOT_HEIGHT)),
		];
		let mut written = Vec::new();
		for (is_good, pages) in [(true, &good[..]), (false, &wrong[..])] {
			for (is_node, contents) in pages {
				let top = top(*is_node, txn.write(contents).unwrap());
				written.push((is_good, top));
			}
		}
		fn is_good(pages: &impl TreePages, top: &Entry) -> bool {
			let result = match top.is_node {
				true => pages.node(top).map(|_| ()),
				false => pages.leaf(top).map(|_| ()),
			};
			let refused = result.as_ref().is_err_and(|e| {
				let problem = StoreFileProblem::BadPage(top.page.offset());
				matches!(e.code(), Code::StoreFile { problem: p, .. } if *p == problem)
			});
			assert!(result.is_ok() || refused, "{result:?}");
			result.is_ok()
		}
		for (i, (expected, top)) in written.iter().enumerate() {
			assert_eq!(is_good(&txn, top), *expected, "{i}");
		}
		txn.commit(b"").unwrap();
		for (i, (expected, top)) in written.iter().enumerate() {
			assert_eq!(is_good(&store.file, top), *expected, "{i}");
		}
	}

	#[test]
	fn an_output_is_found_by_its_position() {
		let mut store = Store::new("state_get");
		let get = |store: &Store, at| store.tree.get(&store.file, &store.root, at).unwrap();
		assert_eq!(get(&store, 0), None);
		store.change(&[], &run(100..1000));
		let far = 1 << 40;
		store.change(&[500], &run(far..far + 1));
		for at in [0, 99, 100, 499, 500, 501, 999, 1000, far - 1, far, far + 1] {
			assert_eq!(get(&store, at), store.model.get(&at).copied(), "{at}");
		}
		assert_eq!(get(&store, u64::MAX), None);
	}

	#[test]
	fn edits_that_cannot_be_made_are_refused() {
		let mut store = Store::new("state_refused");
		store.change(&[], &run(0..300));
		let before = store.root;
		let remove = |position| Edit {
			position,
			change: Change::Remove,
		};
		let add = |position| Edit {
			position,
			change: Change::Add(0),
		};
		let everything: Vec<Edit> = (0..300).map(add).collect();
		let too_many: Vec<Edit> = (0..400).map(remove).collect();
		for (edits, code) in [
			(vec![remove(300)], Code::OutputMissing(300)),
			(vec![remove(1 << 40)], Code::OutputMissing(1 << 40)),
			(vec![add(299)], Code::OutputExists(299)),
			(everything, Code::OutputExists(0)),
			(too_many, Code::OutputMissing(300)),
		] {
			let mut txn = store.file.begin().unwrap();
			let result =
				store
					.tree
					.update(&mut txn, &before, &edits, &[output(1)], &mut |_, _, _| {
						Ok(())
					});
			assert_eq!(*result.unwrap_err().code(), code);
			drop(txn);
			store.check();
		}
	}

	/// Any changes: single outputs, runs of new ones at the end, many spent
	/// close together, outputs far apart.
	fn round(seed: u64, changes: usize, name: &str) {
		let mut rng = FuzzRng::new(seed);
		let mut store = Store::new(name);
		let mut next = if rng.one_in(3) { rng.next() >> 24 } else { 0 };
		for _ in 0..changes {
			let there: Vec<u64> = store.model.keys().copied().collect();
			let mut removes: Vec<u64> = Vec::new();
			let odds = [1, 2, 10, 100][rng.below(4)];
			if !there.is_empty() {
				let from = rng.below(there.len());
				let n = rng.below(there.len() - from + 1);
				let some = there[from..from + n].iter().copied();
				removes.extend(some.filter(|_| rng.one_in(odds)));
			}
			let mut adds = Vec::new();
			let n = [0, 1, 70, 900][rng.below(4)];
			let gap = [1, 1, 3, 1 << 9, 1 << 20][rng.below(5)];
			for _ in 0..rng.below(n + 1) {
				adds.push((next, output(rng.next())));
				next += 1 + rng.below(gap) as u64;
			}
			// Also where one was before.
			for at in &there {
				if rng.one_in(200) && !removes.contains(at) {
					removes.push(*at);
				} else if rng.one_in(200) {
					let free = at + 1;
					let taken = there.contains(&free) || adds.iter().any(|a| a.0 == free);
					if !taken && free < next {
						adds.push((free, output(rng.next())));
					}
				}
			}
			store.change(&removes, &adds);
		}
		store.check_hash();
		// The paths of places there are outputs at, and of others: the
		// definition's, and climbing to the root.
		let there: Vec<u64> = store.model.keys().copied().collect();
		let mut places: Vec<u64> = (0..4).map(|_| rng.next() % next.max(1)).collect();
		places.extend((0..4).filter_map(|_| there.get(rng.below(there.len().max(1)))));
		places.extend(places.clone().iter().map(|at| at ^ 1));
		let simple = &mut Simple::new(&store.model);
		for position in places {
			let path = store.tree.path(&store.file, &store.root, position).unwrap();
			assert_eq!(path.to_vec(), simple_path(simple, position), "{position}");
			let at = store.model.get(&position);
			let at = at.map_or(NOTHING, |output| domain::hash(Domain::Output, &[output]));
			assert_eq!(climbed(position, at, &path), store.tree.hash(&store.root));
		}
	}

	#[test]
	fn the_tree_agrees_with_a_simple_one() {
		for seed in 0..3 {
			round(seed, 4, "state_agrees");
		}
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_store_tree_agrees_with_a_simple_one() {
		for seed in 0..40 {
			round(seed, 12, "slow_state_agrees");
		}
	}

	#[test]
	#[ignore = "fuzz: slow, has its own CI job"]
	#[cfg(not(coverage))]
	fn fuzz_the_state_tree() {
		fuzz("state tree", |seed| round(seed, 12, "fuzz_state_tree"));
	}

	/// What's read ahead is what's replaced, each page once.
	#[test]
	fn the_pages_a_change_needs_are_read_ahead() {
		let mut store = Store::new("state_ahead");
		let far = 1 << 30;
		let mut outputs = run(0..4000);
		outputs.extend(run(far..far + 300));
		store.change(&[], &outputs);
		let pages = |store: &Store| {
			let mut pages = Vec::new();
			let mut entries = vec![store.root.0.unwrap()];
			while let Some(entry) = entries.pop() {
				pages.push(entry.page.to_bytes());
				if entry.is_node {
					entries.extend(store.file.node(&entry).unwrap().as_slice());
				}
			}
			pages
		};
		let before = pages(&store);
		let removes = [3, 5, 700, 2000, 2001, 3999, far + 9];
		let edits = removes.map(|position| Edit {
			position,
			change: Change::Remove,
		});
		let reads = ReadAhead::start(&store.dir.join("state.dat"), 2).unwrap();
		store.file.set_read_ahead(reads);
		let mut ahead = Ahead::new(edits.len());
		let txn = store.file.begin().unwrap();
		let allocations = allocations_during(|| {
			let root = &store.root;
			store
				.tree
				.read_ahead(&txn, root, &edits, &mut ahead)
				.unwrap();
		});
		assert_eq!(allocations, 0);
		drop(txn);
		store.change(&removes, &[]);
		let after = pages(&store);
		let mut replaced = before;
		replaced.retain(|page| !after.contains(page));
		replaced.sort();
		let mut read: Vec<_> = ahead.all.iter().map(PageRef::to_bytes).collect();
		read.sort();
		assert!(read == replaced && read.len() > 10);
	}

	#[test]
	fn changing_it_does_not_allocate() {
		let mut store = Store::new("state_allocations");
		store.change(&[], &run(0..3000));
		let edits: Vec<Edit> = (0..3000)
			.step_by(3)
			.map(|position| (position, Change::Remove))
			.chain((3000..3500).map(|position| (position, Change::Add(0))))
			.map(|(position, change)| Edit { position, change })
			.collect();
		let mut removed = 0;
		let allocations = allocations_during(|| {
			let mut txn = store.file.begin().unwrap();
			let root = store.tree.update(
				&mut txn,
				&store.root,
				&edits,
				&[output(1)],
				&mut |_, _, _| {
					removed += 1;
					Ok(())
				},
			);
			txn.commit(&root.unwrap().to_bytes()).unwrap();
		});
		assert_eq!((allocations, removed), (0, 1000));
	}
}
