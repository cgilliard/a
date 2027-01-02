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
//!
//! `StateTree::update_ahead` is the same, with most of the work done ahead of
//! it, on threads (see `ahead`).

mod ahead;

pub use ahead::{Ahead, AheadOf};

use crate::domain::{self, Domain, Hash};
use crate::error::{Code, Error, StoreFileProblem};
use crate::page_file::{Check, Disk, PageFile, PageRef, Transaction, View};
use ahead::Work;
use std::array;
use std::fmt;
use std::ops::{Add, Range, Shl, Shr, Sub};

/// The bytes of an output.
pub const OUTPUT: usize = 56;
pub type Output = [u8; OUTPUT];

/// Levels of the tree: positions are below 2^41.
pub const HEIGHT: u32 = 41;

/// The most levels a tree of this shape has: the names' (see `crate::name`).
pub const MOST_HEIGHT: u32 = 127;
/// The most bytes a record's value is: a name's record.
const MOST_VALUE: usize = 128;

/// A tree's places: a number below `2^Shape::HEIGHT`.
pub trait Key:
	Copy
	+ Ord
	+ Default
	+ fmt::Debug
	+ Add<Output = Self>
	+ Sub<Output = Self>
	+ Shl<u32, Output = Self>
	+ Shr<u32, Output = Self>
	+ From<u8>
	+ Send
	+ Sync
{
	/// The number in `bytes`, the lowest first: at most as many as it has.
	fn from_le(bytes: &[u8]) -> Self;
	/// Its lowest `out.len()` bytes, the lowest first.
	fn to_le(self, out: &mut [u8]);
	/// Its lowest byte.
	fn low_byte(self) -> u8;
}

macro_rules! key {
	($t:ty) => {
		impl Key for $t {
			fn from_le(bytes: &[u8]) -> Self {
				let mut wide = [0; size_of::<$t>()];
				wide[..bytes.len()].copy_from_slice(bytes);
				<$t>::from_le_bytes(wide)
			}

			fn to_le(self, out: &mut [u8]) {
				out.copy_from_slice(&self.to_le_bytes()[..out.len()]);
			}

			fn low_byte(self) -> u8 {
				self as u8
			}
		}
	};
}
key!(u64);
key!(u128);

/// What a tree holds, and how it's hashed: the outputs' ([`Outputs`]), or
/// the names' (`crate::names`). Every part of how it lies on pages is the
/// same for each.
pub trait Shape: Copy + fmt::Debug + Default + PartialEq + Eq + Send + Sync + 'static {
	type Key: Key;
	/// What's at a place: some bytes, at most `MOST_VALUE`.
	type Value: Copy + fmt::Debug + Eq + AsRef<[u8]> + for<'v> TryFrom<&'v [u8]> + Send + Sync;
	/// Levels of the tree: places are below `2^HEIGHT`.
	const HEIGHT: u32;
	/// A value of zeros, to fill room with.
	const ZERO: Self::Value;
	/// What the hash of a part is, of the two halves below it.
	const NODE: Domain;
	/// The hash at the place of `value`.
	fn leaf(value: &Self::Value) -> Hash;
	/// The hashes at the places of `records`, at most `LEAF`, to `hashes`, which
	/// is as long.
	fn leaves(records: &[RecordOf<Self>], hashes: &mut [Hash]) {
		for ((_, value), hash) in records.iter().zip(hashes) {
			*hash = Self::leaf(value);
		}
	}
	/// The hash of a part, of the two halves below it.
	fn node(left: &Hash, right: &Hash) -> Hash {
		domain::hash(Self::NODE, &[left, right])
	}
	/// The error of a change that takes out what isn't at `key`, or adds
	/// what's there already.
	fn missing(key: Self::Key) -> Error;
	fn exists(key: Self::Key) -> Error;
}

/// The state's outputs, by position.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Outputs;

impl Shape for Outputs {
	type Key = u64;
	type Value = Output;
	const HEIGHT: u32 = HEIGHT;
	const ZERO: Output = [0; OUTPUT];
	const NODE: Domain = Domain::StateNode;

	fn leaf(value: &Output) -> Hash {
		domain::hash(Domain::Output, &[value])
	}

	fn leaves(records: &[Record], hashes: &mut [Hash]) {
		let mut blocks = [[0; BLOCK]; LEAF];
		for ((_, output), block) in records.iter().zip(&mut blocks) {
			block[..OUTPUT].copy_from_slice(output);
		}
		domain::hash_blocks(Domain::Output, OUTPUT, &blocks[..records.len()], hashes);
	}

	fn missing(key: u64) -> Error {
		Error::new(Code::OutputMissing(key))
	}

	fn exists(key: u64) -> Error {
		Error::new(Code::OutputExists(key))
	}
}

/// The value of `bytes`, which are as many as one is.
fn value_of<S: Shape>(bytes: &[u8]) -> S::Value {
	match S::Value::try_from(bytes) {
		Ok(value) => value,
		Err(_) => unreachable!("as many bytes as a value"),
	}
}

/// How many bytes a value of `S` is.
const fn value_size<S: Shape>() -> usize {
	size_of::<S::Value>()
}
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
/// Two hashes: what a node's is of. An output is shorter.
const BLOCK: usize = 2 * HASH;
const ENTRY: usize = 1 + HASH + PageRef::SIZE;
const NODE_PAGE: usize = SLOTS * ENTRY;
/// The fewest pages a batch of `StateTree::free_some` frees: more than a
/// tree is deep, so it always gets on.
pub const FREE_MOST: usize = 16;
const _: () = assert!(FREE_MOST > deepest(HEIGHT));

/// How many pages deep a tree of `height` is at the most, and how few a
/// batch of `free_some` frees of one: more than that, so it always gets on.
pub const fn free_most(height: u32) -> usize {
	let most = deepest(height) + 1;
	if most > FREE_MOST { most } else { FREE_MOST }
}

const fn deepest(height: u32) -> usize {
	(height - SLOT_HEIGHT).div_ceil(NODE_LEVELS) as usize + 1
}
/// The longest leaf of any shape: its places take up to 16 bytes.
const LEAF_PAGE: usize = LEAF * (16 + MOST_VALUE);

/// A change to the state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EditOf<K> {
	pub position: K,
	pub change: Change,
}

pub type Edit = EditOf<u64>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Change {
	/// The output there is spent.
	Remove,
	/// There's a new output there: the one with this number in the list given
	/// to `update`.
	Add(u32),
	/// The one there is replaced by the one with this number.
	Set(u32),
}

/// A leaf or a node, as what's above it knows it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Entry<K> {
	/// Its first position.
	base: K,
	height: u32,
	is_node: bool,
	hash: Hash,
	page: PageRef,
}

impl<K> Entry<K> {
	/// How many outputs a leaf has, of values of `value` bytes; `None` for a
	/// node, which has more than `LEAF`.
	fn count(&self, value: usize) -> Option<usize> {
		(!self.is_node).then(|| self.page.len() / (offset_size(self.height) + value))
	}
}

/// A tree's root. `Default` is of a tree with nothing in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RootOf<S: Shape>(Option<Entry<S::Key>>);

/// The state's root.
pub type Root = RootOf<Outputs>;

impl<S: Shape> Default for RootOf<S> {
	fn default() -> Self {
		Self(None)
	}
}

impl<S: Shape> RootOf<S> {
	pub const SIZE: usize = ENTRY;

	/// All zeros if there are no outputs.
	pub fn to_bytes(&self) -> [u8; ENTRY] {
		let mut bytes = [0; ENTRY];
		if let Some(top) = &self.0 {
			bytes[0] = u8::from(top.is_node) << 7;
			bytes[1..=HASH].copy_from_slice(&top.hash);
			bytes[1 + HASH..].copy_from_slice(&top.page.to_bytes());
		}
		bytes
	}

	pub fn from_bytes(bytes: &[u8; ENTRY]) -> Self {
		let page = PageRef::from_bytes(bytes[1 + HASH..].try_into().unwrap());
		Self((page.len() > 0).then(|| Entry {
			base: S::Key::default(),
			height: S::HEIGHT,
			is_node: bytes[0] >> 7 == 1,
			hash: bytes[1..=HASH].try_into().unwrap(),
			page,
		}))
	}
}

/// An output and its position.
pub type Record = RecordOf<Outputs>;
/// What's at a place of a tree, and the place.
pub type RecordOf<S> = (<S as Shape>::Key, <S as Shape>::Value);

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

	fn clear(&mut self) {
		self.len = 0;
	}
}

type Records<S> = List<RecordOf<S>, LEAF>;
type Entries<K> = List<Entry<K>, SLOTS>;

fn no_records<S: Shape>() -> Records<S> {
	List::new((S::Key::default(), S::ZERO))
}

fn no_entries<K: Key>() -> Entries<K> {
	List::new(Entry {
		base: K::default(),
		height: 0,
		is_node: false,
		hash: NOTHING,
		page: PageRef::from_bytes(&[0; PageRef::SIZE]),
	})
}

/// How many bytes a position within a leaf of `height` takes.
const fn offset_size(height: u32) -> usize {
	height.div_ceil(8) as usize
}

const fn record_size<S: Shape>(height: u32) -> usize {
	offset_size(height) + value_size::<S>()
}

/// The height of the slots of a node of `height`.
fn slot_height(height: u32) -> u32 {
	SLOT_HEIGHT + (height - SLOT_HEIGHT - 1) / NODE_LEVELS * NODE_LEVELS
}

/// One past the last position of the part at `base`.
fn end<K: Key>(base: K, height: u32) -> K {
	base + (K::from(1) << height)
}

/// Splits `items`, which are by position, at `at`.
fn split<T, K: Key>(items: &[T], at: K, position: impl Fn(&T) -> K) -> (&[T], &[T]) {
	items.split_at(items.partition_point(|item| position(item) < at))
}

/// Whether these are all leaves, whose values of `value` bytes would fit in
/// one.
fn fit_in_a_leaf<K>(entries: &[Entry<K>], value: usize) -> bool {
	let count: Option<usize> = entries.iter().map(|e| e.count(value)).sum();
	count.is_some_and(|count| count <= LEAF)
}

/// Pages can be read from the file, in a transaction, or in a view.
pub trait Pages {
	fn read<'b>(&self, page: PageRef, buf: &'b mut [u8]) -> Result<&'b [u8], Error>;
	/// The error for something wrong with the file.
	fn problem(&self, found: StoreFileProblem) -> Error;

	/// The error for a page that isn't as it should be.
	fn bad_page(&self, page: PageRef) -> Error {
		self.problem(StoreFileProblem::BadPage(page.offset()))
	}
}

/// The tree's pages.
trait TreePages: Pages {
	/// The entries of `node`.
	fn node<K: Key>(&self, node: &Entry<K>) -> Result<Entries<K>, Error> {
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
				base: node.base + (K::from(bytes[0] & 15) << slot),
				height: slot + u32::from(bytes[0] >> 4 & 7),
				is_node: bytes[0] >> 7 == 1,
				hash: bytes[1..=HASH].try_into().unwrap(),
				page: PageRef::from_bytes(bytes[1 + HASH..].try_into().unwrap()),
			};
			// The checksum was right, so only a bug can make these wrong.
			let is_part = is_aligned(entry.base, entry.height)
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
	fn leaf<S: Shape>(&self, leaf: &Entry<S::Key>) -> Result<Records<S>, Error> {
		let mut buf = [0; LEAF_PAGE];
		let size = record_size::<S>(leaf.height);
		let len = leaf.page.len();
		if len > LEAF * size || !len.is_multiple_of(size) {
			return Err(self.bad_page(leaf.page));
		}
		let mut records = no_records::<S>();
		let mut at = leaf.base;
		for bytes in self.read(leaf.page, &mut buf)?.chunks(size) {
			let (offset, value) = bytes.split_at(offset_size(leaf.height));
			let position = leaf.base + S::Key::from_le(offset);
			if position < at || position >= end(leaf.base, leaf.height) {
				return Err(self.bad_page(leaf.page));
			}
			at = position + S::Key::from(1);
			records.push((position, value_of::<S>(value)));
		}
		Ok(records)
	}
}

impl<P: Pages> TreePages for P {}

impl<D: Disk> Pages for PageFile<D> {
	fn read<'b>(&self, page: PageRef, buf: &'b mut [u8]) -> Result<&'b [u8], Error> {
		self.read(page, buf)
	}

	fn problem(&self, found: StoreFileProblem) -> Error {
		self.problem(found)
	}
}

impl<D: Disk> Pages for Transaction<'_, D> {
	fn read<'b>(&self, page: PageRef, buf: &'b mut [u8]) -> Result<&'b [u8], Error> {
		self.read(page, buf)
	}

	fn problem(&self, found: StoreFileProblem) -> Error {
		self.problem(found)
	}
}

impl<D: Disk> Pages for View<'_, D> {
	fn read<'b>(&self, page: PageRef, buf: &'b mut [u8]) -> Result<&'b [u8], Error> {
		self.read(page, buf)
	}

	fn problem(&self, found: StoreFileProblem) -> Error {
		self.problem(found)
	}
}

/// The hashes of empty parts of a tree, by height.
struct Empty<S>(
	[Hash; MOST_HEIGHT as usize + 1],
	std::marker::PhantomData<S>,
);

impl<S: Shape> Empty<S> {
	fn new() -> Self {
		let mut below = NOTHING;
		let hashes = array::from_fn(|height| {
			if height > 0 && height <= S::HEIGHT as usize {
				below = S::node(&below, &below);
			}
			below
		});
		Self(hashes, std::marker::PhantomData)
	}

	fn at(&self, height: u32) -> Hash {
		self.0[height as usize]
	}

	/// The hash of the part at `base` with `records`.
	fn hash_records(&self, base: S::Key, height: u32, records: &[RecordOf<S>]) -> Hash {
		if records.len() > LEAF {
			let middle = end(base, height - 1);
			let (left, right) = split(records, middle, |r| r.0);
			return S::node(
				&self.hash_records(base, height - 1, left),
				&self.hash_records(middle, height - 1, right),
			);
		}
		let mut parts = Parts::<S, LEAF>::new();
		for (position, _) in records {
			parts.push(*position - base, 0);
		}
		S::leaves(records, parts.hashes(records.len()));
		self.climb(parts, height)
	}

	/// The hash of the part of `height` whose parts of height `below` have
	/// `hashes`, from its first.
	fn hash_list(&self, below: u32, height: u32, hashes: &[Hash]) -> Hash {
		if hashes.len() > LEAF {
			let half = 1usize.checked_shl(height - 1 - below).unwrap_or(usize::MAX);
			let (left, right) = hashes.split_at(hashes.len().min(half));
			return S::node(
				&self.hash_list(below, height - 1, left),
				&self.hash_list(below, height - 1, right),
			);
		}
		let mut parts = Parts::<S, LEAF>::new();
		for at in 0..hashes.len() as u8 {
			parts.push(S::Key::from(at) << below, below);
		}
		parts.hashes(hashes.len()).copy_from_slice(hashes);
		self.climb(parts, height)
	}

	/// The hash of the part at `base` with `entries`, of one node.
	fn hash_entries(&self, base: S::Key, height: u32, entries: &[Entry<S::Key>]) -> Hash {
		let mut parts = Parts::<S, SLOTS>::new();
		for entry in entries {
			parts.push(entry.base - base, entry.height);
		}
		for (hash, entry) in parts.hashes(entries.len()).iter_mut().zip(entries) {
			*hash = entry.hash;
		}
		self.climb(parts, height)
	}

	/// The hash of the part of `height` that `parts` are all of what's in: a
	/// level of the tree at a time, whose hashes don't wait on one another, so
	/// they're made side by side.
	fn climb<const N: usize>(&self, mut parts: Parts<S, N>, height: u32) -> Hash {
		let Some(lowest) = parts.places().iter().map(|part| part.1).min() else {
			return self.at(height);
		};
		let mut blocks = [[0; BLOCK]; N];
		let mut made = [NOTHING; N];
		for level in lowest..height {
			let over = |place: S::Key| place >> level >> 1;
			let (len, empty) = (parts.len, self.at(level));
			// How many are left, and of which of them the hash is to be made.
			let (mut left, mut count) = (0, 0);
			let mut whose = [0; N];
			let mut at = 0;
			while at < len {
				let (place, own) = parts.places[at];
				let hash = parts.hashes[at];
				at += 1;
				parts.places[left] = (place, own);
				if own > level {
					// It's higher: it waits.
					parts.hashes[left] = hash;
				} else {
					let mut halves = [empty; 2];
					halves[usize::from((place >> level).low_byte() & 1)] = hash;
					// (One that's higher has nothing else below what it's in.)
					if at < len && over(parts.places[at].0) == over(place) {
						halves[1] = parts.hashes[at];
						at += 1;
					}
					blocks[count].copy_from_slice(halves.as_flattened());
					whose[count] = left;
					count += 1;
				}
				left += 1;
			}
			domain::hash_blocks(S::NODE, BLOCK, &blocks[..count], &mut made[..count]);
			for (hash, left) in made[..count].iter().zip(whose) {
				parts.hashes[left] = *hash;
			}
			parts.len = left;
		}
		parts.hashes[0]
	}
}

/// Parts of a part of a tree, by position: where each begins, from where that does,
/// and its height; and their hashes. As a level's are made, two of them become one.
struct Parts<S: Shape, const N: usize> {
	places: [(S::Key, u32); N],
	hashes: [Hash; N],
	len: usize,
}

impl<S: Shape, const N: usize> Parts<S, N> {
	fn new() -> Self {
		Self {
			places: [(S::Key::default(), 0); N],
			hashes: [NOTHING; N],
			len: 0,
		}
	}

	fn push(&mut self, place: S::Key, height: u32) {
		self.places[self.len] = (place, height);
		self.len += 1;
	}

	fn places(&self) -> &[(S::Key, u32)] {
		&self.places[..self.len]
	}

	/// The hashes of the first `len`, to be put there.
	fn hashes(&mut self, len: usize) -> &mut [Hash] {
		&mut self.hashes[..len]
	}
}

#[cfg(test)]
fn node_hash(left: &Hash, right: &Hash) -> Hash {
	Outputs::node(left, right)
}

/// Whether `base` is the first place of a part of `height`.
fn is_aligned<K: Key>(base: K, height: u32) -> bool {
	(base >> height) << height == base
}

/// The hash of the state with no outputs: where a chain begins.
pub fn empty_hash() -> Hash {
	Empty::<Outputs>::new().at(HEIGHT)
}

/// Called with each output removed from the tree, and its position.
pub type Removed<'a, D> = RemovedOf<'a, D, Outputs>;
/// Called with each value taken out of a tree, or replaced, and its place.
pub type RemovedOf<'a, D, S> = dyn FnMut(&mut Transaction<'_, D>, <S as Shape>::Key, &<S as Shape>::Value) -> Result<(), Error>
	+ 'a;

/// What it takes to work with trees of a shape. One is enough for any number
/// of them.
pub struct TreeOf<S> {
	empty: Empty<S>,
}

/// What it takes to work with states.
pub type StateTree = TreeOf<Outputs>;

impl<S: Shape> Default for TreeOf<S> {
	fn default() -> Self {
		Self::new()
	}
}

impl StateTree {
	/// The hashes beside the way up from `position` to the root, the
	/// lowest first (see `path_into`).
	pub fn path(
		&self,
		pages: &impl Pages,
		root: &Root,
		position: u64,
	) -> Result<[Hash; HEIGHT as usize], Error> {
		let mut path = [NOTHING; HEIGHT as usize];
		self.path_into(pages, root, position, &mut path)?;
		Ok(path)
	}
}

impl<S: Shape> TreeOf<S> {
	pub fn new() -> Self {
		const { assert!(value_size::<S>() <= MOST_VALUE && S::HEIGHT <= MOST_HEIGHT) };
		Self {
			empty: Empty::new(),
		}
	}

	/// The hash of the tree, which headers commit to.
	pub fn hash(&self, root: &RootOf<S>) -> Hash {
		root.0.map_or(self.empty.at(S::HEIGHT), |top| top.hash)
	}

	/// The output at `position`, if there's one that isn't spent.
	pub fn get(
		&self,
		pages: &impl Pages,
		root: &RootOf<S>,
		position: S::Key,
	) -> Result<Option<S::Value>, Error> {
		let mut next = root.0;
		while let Some(entry) = next {
			if !(entry.base..end(entry.base, entry.height)).contains(&position) {
				break;
			}
			if !entry.is_node {
				let records = pages.leaf::<S>(&entry)?;
				let records = records.as_slice();
				let found = records.binary_search_by_key(&position, |r| r.0);
				return Ok(found.ok().map(|i| records[i].1));
			}
			let entries = pages.node(&entry)?;
			let (before, _) = split(entries.as_slice(), position + S::Key::from(1), |e| e.base);
			next = before.last().copied();
		}
		Ok(None)
	}

	/// Of `positions` (in order), those with no output there, to `absent`
	/// in order. Reads each page on the way to them once. Allocates nothing.
	pub(crate) fn absent(
		&self,
		pages: &impl Pages,
		root: &RootOf<S>,
		positions: &[S::Key],
		absent: &mut Vec<S::Key>,
	) -> Result<(), Error> {
		assert!(positions.is_sorted_by(|a, b| a < b));
		assert!(
			positions
				.last()
				.is_none_or(|p| *p < end(S::Key::default(), S::HEIGHT))
		);
		match &root.0 {
			Some(top) => absent_in::<S>(pages, top, positions, absent),
			None => {
				absent.extend_from_slice(positions);
				Ok(())
			}
		}
	}

	/// The hashes of the parts of the tree of `height` at `bases` (in order,
	/// each a multiple of its size), to `hashes` in that order. Reads each
	/// page on the way down to them once. Allocates nothing.
	pub(crate) fn part_hashes(
		&self,
		pages: &impl Pages,
		root: &RootOf<S>,
		height: u32,
		bases: &[S::Key],
		hashes: &mut Vec<Hash>,
	) -> Result<(), Error> {
		assert!(height <= S::HEIGHT && bases.is_sorted_by(|a, b| a < b));
		let last = end(S::Key::default(), S::HEIGHT);
		assert!(bases.iter().all(|b| is_aligned(*b, height) && *b < last));
		self.hashes_in(pages, root.0.as_slice(), height, bases, hashes)
	}

	/// The same for parts in `entries`, those of a node (or the root).
	fn hashes_in(
		&self,
		pages: &impl Pages,
		entries: &[Entry<S::Key>],
		height: u32,
		mut bases: &[S::Key],
		hashes: &mut Vec<Hash>,
	) -> Result<(), Error> {
		while let Some(&base) = bases.first() {
			// Parts of the tree are in each other or apart: those in this
			// one, or the one it's in.
			let last = end(base, height);
			let from = entries.partition_point(|e| end(e.base, e.height) <= base);
			let to = entries.partition_point(|e| e.base < last);
			let entry = match &entries[from..to] {
				[entry] if entry.height > height => *entry,
				items => {
					hashes.push(self.empty.hash_entries(base, height, items));
					bases = &bases[1..];
					continue;
				}
			};
			// All those in it at once.
			let (inside, rest) = split(bases, end(entry.base, entry.height), |b| *b);
			if entry.is_node {
				let below = pages.node(&entry)?;
				self.hashes_in(pages, below.as_slice(), height, inside, hashes)?;
			} else {
				let records = pages.leaf::<S>(&entry)?;
				for base in inside {
					let (_, from) = split(records.as_slice(), *base, |r| r.0);
					let (part, _) = split(from, end(*base, height), |r| r.0);
					hashes.push(self.empty.hash_records(*base, height, part));
				}
			}
			bases = rest;
		}
		Ok(())
	}

	/// The outputs at the positions in `range`, by position, to `records`.
	/// Reads only the pages on the way to them. Allocates nothing if
	/// `records` has room.
	pub(crate) fn range(
		&self,
		pages: &impl Pages,
		root: &RootOf<S>,
		range: Range<S::Key>,
		records: &mut Vec<RecordOf<S>>,
	) -> Result<(), Error> {
		self.range_with(pages, root, range, &mut |record| {
			records.push(*record);
			true
		})
	}

	/// The same, each to `each`, until it says to stop.
	pub(crate) fn range_with(
		&self,
		pages: &impl Pages,
		root: &RootOf<S>,
		range: Range<S::Key>,
		each: &mut impl FnMut(&RecordOf<S>) -> bool,
	) -> Result<(), Error> {
		if let Some(top) = &root.0 {
			range_in::<S>(pages, top, &range, each)?;
		}
		Ok(())
	}

	/// The hash of the part of `height` whose parts of height `below` have
	/// `hashes`, from its first: the rest are empty.
	pub fn list_hash(&self, below: u32, height: u32, hashes: &[Hash]) -> Hash {
		assert!(below <= height && height <= S::HEIGHT);
		assert!(height - below >= 64 || hashes.len() as u64 <= 1 << (height - below));
		self.empty.hash_list(below, height, hashes)
	}

	/// The hash of the part of `height` at `base` with `records`, which are in
	/// it, by position.
	pub fn records_hash(&self, base: S::Key, height: u32, records: &[RecordOf<S>]) -> Hash {
		self.empty.hash_records(base, height, records)
	}

	/// The hash of an empty part of `height`.
	pub fn empty(&self, height: u32) -> Hash {
		self.empty.at(height)
	}

	/// Frees the pages of the tree at `root`, which goes, a batch at a time:
	/// those `beside` doesn't have, from the first position. Those of parts
	/// wholly below `*from` are freed already. At most `*budget`, less those
	/// it frees, and at least `FREE_MOST`. Whether all are; if not, `*from`
	/// is how far it's got, for the next batch. (Each batch can be committed
	/// on its own: what's left is all there.)
	pub(crate) fn free_some<D: Disk>(
		&self,
		txn: &mut Transaction<'_, D>,
		(root, beside): (&RootOf<S>, Option<BesideOf<S>>),
		from: &mut S::Key,
		budget: &mut usize,
	) -> Result<bool, Error> {
		match &root.0 {
			Some(top) => {
				let most = free_most(S::HEIGHT);
				assert!(*budget >= most, "batches of at least `free_most`");
				free_from::<D, S>(txn, (top, 0), beside, from, budget)
			}
			None => Ok(true),
		}
	}

	/// Marks what's left of a tree being freed by `free_some`, from `from`.
	pub(crate) fn mark_left<D: Disk>(
		&self,
		file: &PageFile<D>,
		(root, beside): (&RootOf<S>, Option<BesideOf<S>>),
		from: S::Key,
		check: &mut Check<'_, D>,
	) -> Result<(), Error> {
		match &root.0 {
			Some(top) => mark_left::<D, S>(file, top, beside, from, check),
			None => Ok(()),
		}
	}

	/// Frees every page of the tree at `root`, which goes.
	pub(crate) fn free<D: Disk>(
		&self,
		txn: &mut Transaction<'_, D>,
		root: &RootOf<S>,
	) -> Result<(), Error> {
		match &root.0 {
			Some(top) => free_part(txn, top),
			None => Ok(()),
		}
	}

	/// The hashes beside the way up from `position` to the root, the
	/// lowest first: at each height, the hash of the part of that height
	/// beside the one `position` is in. With the hash at `position`, they
	/// come to the state's hash; whoever proves a change is given them.
	/// Reads the pages on the way down, as [`StateTree::get`] does. Into
	/// `path`, one for each level. Allocates nothing.
	pub fn path_into(
		&self,
		pages: &impl Pages,
		root: &RootOf<S>,
		position: S::Key,
		path: &mut [Hash],
	) -> Result<(), Error> {
		assert!(
			position < end(S::Key::default(), S::HEIGHT),
			"a position past the tree"
		);
		assert_eq!(path.len(), S::HEIGHT as usize);
		for (height, hash) in path.iter_mut().enumerate() {
			*hash = self.empty.at(height as u32);
		}
		let (mut base, mut height) = (S::Key::default(), S::HEIGHT);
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
				entries = pages.node(entry)?;
				here = 0..entries.len;
				continue;
			}
			// With nothing here, nothing is below: what's beside is empty
			// all the way down.
			if items.is_empty() {
				return Ok(());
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
		let records = pages.leaf::<S>(&leaf)?;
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
		Ok(())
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
		root: &RootOf<S>,
		edits: &[EditOf<S::Key>],
		outputs: &[S::Value],
		removed: &mut RemovedOf<'_, D, S>,
	) -> Result<RootOf<S>, Error> {
		let edits = (edits, outputs);
		self.update_in(Kind::HASHED, txn, root, edits, removed, None)
	}

	/// The same for a change of many leaves: what can be is done ahead, on
	/// threads (see `ahead`), in the room of `ahead`, and the pages it needs are
	/// read ahead. The tree may share pages with `beside` (see `BesideOf`). What
	/// comes of it is the same, and so is what's written; but one of more edits than
	/// there's room for is made as several, one after another, and the few nodes above
	/// them all are written for each.
	pub(crate) fn update_ahead<D: Disk>(
		&self,
		txn: &mut Transaction<'_, D>,
		(root, beside): (&RootOf<S>, Option<BesideOf<S>>),
		(edits, outputs): (&[EditOf<S::Key>], &[S::Value]),
		removed: &mut RemovedOf<'_, D, S>,
		ahead: &mut AheadOf<S>,
	) -> Result<RootOf<S>, Error> {
		assert!(edits.is_sorted_by(|a, b| a.position < b.position));
		let mut root = *root;
		for edits in edits.chunks(ahead.most()) {
			ahead.walk(txn, root.0.as_ref(), edits)?;
			let kind = Kind {
				beside,
				..Kind::HASHED
			};
			let edits = (edits, outputs);
			root = self.update_in(kind, txn, &root, edits, removed, Some(&mut *ahead))?;
		}
		Ok(root)
	}

	/// The same for a tree that may share pages with another (see `Beside`):
	/// none that the other has is freed.
	pub(crate) fn update_beside<D: Disk>(
		&self,
		txn: &mut Transaction<'_, D>,
		(root, beside): (&RootOf<S>, BesideOf<S>),
		edits: &[EditOf<S::Key>],
		outputs: &[S::Value],
		removed: &mut RemovedOf<'_, D, S>,
	) -> Result<RootOf<S>, Error> {
		let kind = Kind {
			beside: Some(beside),
			..Kind::HASHED
		};
		self.update_in(kind, txn, root, (edits, outputs), removed, None)
	}

	/// The same for a tree whose hashes aren't used: they're all zeros, and
	/// none is worked out. (Its pages are laid out as if they were.) It's
	/// most of what a change costs.
	pub(crate) fn update_unhashed<D: Disk>(
		&self,
		txn: &mut Transaction<'_, D>,
		root: &RootOf<S>,
		edits: &[EditOf<S::Key>],
		outputs: &[S::Value],
	) -> Result<RootOf<S>, Error> {
		let mut ignore = |_: &mut Transaction<D>, _, _: &S::Value| Ok(());
		let kind = Kind {
			hashed: false,
			beside: None,
		};
		self.update_in(kind, txn, root, (edits, outputs), &mut ignore, None)
	}

	fn update_in<D: Disk>(
		&self,
		Kind { hashed, beside }: Kind<S>,
		txn: &mut Transaction<'_, D>,
		root: &RootOf<S>,
		(edits, outputs): (&[EditOf<S::Key>], &[S::Value]),
		removed: &mut RemovedOf<'_, D, S>,
		ahead: Option<&mut AheadOf<S>>,
	) -> Result<RootOf<S>, Error> {
		assert!(edits.is_sorted_by(|a, b| a.position < b.position));
		let last = end(S::Key::default(), S::HEIGHT);
		assert!(edits.last().is_none_or(|e| e.position < last));
		let mut update = Update {
			empty: &self.empty,
			hashed,
			txn,
			edits,
			outputs,
			removed,
			beside,
			ahead,
		};
		// As if it was the one slot of a node above.
		let mut above = no_entries();
		let all = Part {
			base: S::Key::default(),
			height: S::HEIGHT,
			had: Had::Entries(root.0.as_slice()),
			edits,
		};
		update.part(&mut above, S::HEIGHT, all)?;
		Ok(RootOf(above.as_slice().first().copied()))
	}

	/// Marks the state's pages for a check of the page file, and checks that
	/// they're as they should be. Returns how many outputs there are. Reads all
	/// of the nodes; and all of the leaves too, and works out every hash, if
	/// `all`.
	pub fn check<D: Disk>(
		&self,
		file: &PageFile<D>,
		root: &RootOf<S>,
		check: &mut Check<'_, D>,
		all: bool,
	) -> Result<u64, Error> {
		self.check_in(true, file, root, check, all)
	}

	/// The same for a tree that may share pages with `beside`: those it has
	/// aren't marked, since its own check marks them, but they're checked.
	pub(crate) fn check_beside<D: Disk>(
		&self,
		file: &PageFile<D>,
		(root, beside): (&RootOf<S>, BesideOf<S>),
		check: &mut Check<'_, D>,
		all: bool,
	) -> Result<u64, Error> {
		let Some(top) = &root.0 else {
			return Ok(0);
		};
		let kind = Kind {
			beside: Some(beside),
			..Kind::HASHED
		};
		self.check_part(kind, file, top, check, all)
	}

	/// The same for a tree made by `update_unhashed`: its hashes are zeros.
	pub(crate) fn check_unhashed<D: Disk>(
		&self,
		file: &PageFile<D>,
		root: &RootOf<S>,
		check: &mut Check<'_, D>,
		all: bool,
	) -> Result<u64, Error> {
		self.check_in(false, file, root, check, all)
	}

	fn check_in<D: Disk>(
		&self,
		hashed: bool,
		file: &PageFile<D>,
		root: &RootOf<S>,
		check: &mut Check<'_, D>,
		all: bool,
	) -> Result<u64, Error> {
		let Some(top) = &root.0 else {
			return Ok(0);
		};
		let kind = Kind {
			hashed,
			beside: None,
		};
		self.check_part(kind, file, top, check, all)
	}

	fn check_part<D: Disk>(
		&self,
		kind: Kind<S>,
		file: &PageFile<D>,
		entry: &Entry<S::Key>,
		check: &mut Check<'_, D>,
		all: bool,
	) -> Result<u64, Error> {
		let hashed = kind.hashed;
		let shared = match kind.beside {
			Some(beside) => beside.holds(file, entry)?,
			None => false,
		};
		if !shared {
			check.mark(entry.page)?;
		}
		let (base, height) = (entry.base, entry.height);
		let (count, hash) = if entry.is_node {
			let entries = file.node(entry)?;
			let entries = entries.as_slice();
			let mut count = 0;
			for entry in entries {
				count += self.check_part(kind, file, entry, check, all)?;
			}
			if count <= LEAF as u64 {
				return Err(file.bad_page(entry.page));
			}
			let hash = match hashed {
				true => self.empty.hash_entries(base, height, entries),
				false => NOTHING,
			};
			(count, hash)
		} else if all {
			let records = file.leaf::<S>(entry)?;
			let hash = match hashed {
				true => self.empty.hash_records(base, height, records.as_slice()),
				false => NOTHING,
			};
			(records.len as u64, hash)
		} else {
			(
				entry.count(value_size::<S>()).unwrap_or(0) as u64,
				entry.hash,
			)
		};
		if hash != entry.hash || count == 0 {
			return Err(file.bad_page(entry.page));
		}
		Ok(count)
	}
}

/// Of `positions`, which are in `entry`'s part, those with no output, to
/// `absent`.
fn absent_in<S: Shape>(
	pages: &impl Pages,
	entry: &Entry<S::Key>,
	positions: &[S::Key],
	absent: &mut Vec<S::Key>,
) -> Result<(), Error> {
	if !entry.is_node {
		let records = pages.leaf::<S>(entry)?;
		let mut records = records.as_slice();
		for position in positions {
			records = split(records, *position, |r| r.0).1;
			if records.first().is_none_or(|r| r.0 != *position) {
				absent.push(*position);
			}
		}
		return Ok(());
	}
	let mut rest = positions;
	for below in pages.node(entry)?.as_slice() {
		let (before, from) = split(rest, below.base, |p| *p);
		absent.extend_from_slice(before);
		let (inside, after) = split(from, end(below.base, below.height), |p| *p);
		if !inside.is_empty() {
			absent_in::<S>(pages, below, inside, absent)?;
		}
		rest = after;
	}
	absent.extend_from_slice(rest);
	Ok(())
}

/// The outputs in `entry`'s part at the positions in `range`, to `each`.
/// Whether to go on.
fn range_in<S: Shape>(
	pages: &impl Pages,
	entry: &Entry<S::Key>,
	range: &Range<S::Key>,
	each: &mut impl FnMut(&RecordOf<S>) -> bool,
) -> Result<bool, Error> {
	if !entry.is_node {
		let leaf = pages.leaf::<S>(entry)?;
		for record in leaf.as_slice().iter().filter(|r| range.contains(&r.0)) {
			if !each(record) {
				return Ok(false);
			}
		}
		return Ok(true);
	}
	for below in pages.node(entry)?.as_slice() {
		if below.base < range.end
			&& end(below.base, below.height) > range.start
			&& !range_in::<S>(pages, below, range, each)?
		{
			return Ok(false);
		}
	}
	Ok(true)
}

/// Frees the page of `entry`, and all below it. (Nodes are a few deep.)
fn free_part<D: Disk, K: Key>(txn: &mut Transaction<'_, D>, entry: &Entry<K>) -> Result<(), Error> {
	if entry.is_node {
		for below in txn.node(entry)?.as_slice() {
			free_part(txn, below)?;
		}
	}
	txn.free(entry.page)
}

/// What kind of tree a change is to.
#[derive(Clone, Copy)]
struct Kind<'b, S: Shape> {
	/// Whether it has hashes, or zeros in their place.
	hashed: bool,
	beside: Option<BesideOf<'b, S>>,
}

impl<S: Shape> Kind<'_, S> {
	const HASHED: Self = Self {
		hashed: true,
		beside: None,
	};
}

/// Another tree that may share pages with one: the state being taken beside
/// the live one, which began as it (see `state`). A tree's layout depends
/// only on its outputs, so a page they share is at the same place in both.
/// It's freed only when the last of them lets go of it. Of a tree being
/// freed a batch at a time, the parts wholly below `from` are gone already.
#[derive(Debug)]
pub(crate) struct BesideOf<'b, S: Shape> {
	pub(crate) root: &'b RootOf<S>,
	pub(crate) from: S::Key,
}

impl<S: Shape> Clone for BesideOf<'_, S> {
	fn clone(&self) -> Self {
		*self
	}
}

impl<S: Shape> Copy for BesideOf<'_, S> {}

pub(crate) type Beside<'b> = BesideOf<'b, Outputs>;

impl<S: Shape> BesideOf<'_, S> {
	/// Whether this tree has `entry`'s page, at its place. Reads the nodes on
	/// the way down to it.
	fn holds(&self, pages: &impl Pages, entry: &Entry<S::Key>) -> Result<bool, Error> {
		let mut next = self.root.0;
		while let Some(at) = next {
			// Gone, or not where it is.
			let last = end(at.base, at.height);
			if last <= self.from || last <= entry.base {
				break;
			}
			if (at.base, at.height) == (entry.base, entry.height) {
				return Ok(at.page == entry.page);
			}
			if !at.is_node || at.height < entry.height {
				break;
			}
			let entries = pages.node(&at)?;
			let (before, _) = split(entries.as_slice(), entry.base + S::Key::from(1), |e| e.base);
			next = before.last().copied();
		}
		Ok(false)
	}
}

/// Frees the pages of `entry`'s part that `beside` doesn't have, but for
/// those of parts wholly below `*from`, which are freed already: at most
/// `*budget` of them, less those freed. Whether all are; `*from` is how far
/// it's got. The pages below a node go before it, so a node still there has
/// all it needs to go on. `closing` nodes above end where it does, so it
/// goes only if there's room for them too: `*from` never passes a node
/// that's there.
fn free_from<D: Disk, S: Shape>(
	txn: &mut Transaction<'_, D>,
	(entry, closing): (&Entry<S::Key>, usize),
	beside: Option<BesideOf<S>>,
	from: &mut S::Key,
	budget: &mut usize,
) -> Result<bool, Error> {
	let last = end(entry.base, entry.height);
	if last <= *from {
		return Ok(true);
	}
	let shared = match beside {
		Some(beside) => beside.holds(txn, entry)?,
		None => false,
	};
	if !shared {
		if entry.is_node {
			for below in txn.node(entry)?.as_slice() {
				let closes = end(below.base, below.height) == last;
				let closing = if closes { closing + 1 } else { 0 };
				if !free_from::<D, S>(txn, (below, closing), beside, from, budget)? {
					return Ok(false);
				}
			}
		}
		// For a node, the last below it kept this room if it ends where the
		// node does; if not, or if it went in a batch before, it may not be
		// there.
		if *budget < 1 + closing {
			return Ok(false);
		}
		txn.free(entry.page)?;
		*budget -= 1;
	} else if *budget < closing {
		return Ok(false);
	}
	*from = last;
	Ok(true)
}

/// Marks the pages of `entry`'s part for a check of the page file, but for
/// those `beside` has and those of parts wholly below `from`: of a tree
/// being freed.
fn mark_left<D: Disk, S: Shape>(
	file: &PageFile<D>,
	entry: &Entry<S::Key>,
	beside: Option<BesideOf<S>>,
	from: S::Key,
	check: &mut Check<'_, D>,
) -> Result<(), Error> {
	if end(entry.base, entry.height) <= from {
		return Ok(());
	}
	if let Some(beside) = beside
		&& beside.holds(file, entry)?
	{
		return Ok(());
	}
	check.mark(entry.page)?;
	if entry.is_node {
		for below in file.node(entry)?.as_slice() {
			mark_left::<D, S>(file, below, beside, from, check)?;
		}
	}
	Ok(())
}

/// A part of the tree to be changed.
struct Part<'a, S: Shape> {
	base: S::Key,
	height: u32,
	had: Had<'a, S>,
	edits: &'a [EditOf<S::Key>],
}

/// What was in a part of the tree.
enum Had<'a, S: Shape> {
	/// These leaves and nodes.
	Entries(&'a [Entry<S::Key>]),
	/// These outputs, of a leaf that was larger than the part. Its page is
	/// freed already.
	Records(&'a [RecordOf<S>]),
}

impl<S: Shape> Clone for Had<'_, S> {
	fn clone(&self) -> Self {
		*self
	}
}

impl<S: Shape> Copy for Had<'_, S> {}

impl<S: Shape> Part<'_, S> {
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
		let value = value_size::<S>();
		let had = match self.had {
			Had::Entries(entries) => entries
				.iter()
				.map(|e| e.count(value))
				.sum::<Option<usize>>()?,
			Had::Records(records) => records.len(),
		};
		let is_remove = |edit: &&EditOf<S::Key>| edit.change == Change::Remove;
		let removed = self.edits.iter().filter(is_remove).count();
		let set = self
			.edits
			.iter()
			.filter(|e| matches!(e.change, Change::Set(_)))
			.count();
		Some((had + self.edits.len() - removed - set).saturating_sub(removed))
	}

	/// It, made a leaf.
	fn leaf(&self, hash: Hash, page: PageRef) -> Entry<S::Key> {
		Entry {
			base: self.base,
			height: self.height,
			is_node: false,
			hash,
			page,
		}
	}
}

struct Update<'a, 'f, D: Disk, S: Shape> {
	empty: &'a Empty<S>,
	/// Whether the tree has hashes, or zeros in their place.
	hashed: bool,
	txn: &'a mut Transaction<'f, D>,
	/// All there are.
	edits: &'a [EditOf<S::Key>],
	outputs: &'a [S::Value],
	removed: &'a mut RemovedOf<'a, D, S>,
	/// A tree that may share pages with this one.
	beside: Option<BesideOf<'a, S>>,
	/// Leaves made ahead for `edits`.
	ahead: Option<&'a mut AheadOf<S>>,
}

impl<D: Disk, S: Shape> Update<'_, '_, D, S> {
	/// Frees the page of `entry`, which this tree has let go of, unless the
	/// tree beside still has it.
	fn let_go(&mut self, entry: &Entry<S::Key>) -> Result<(), Error> {
		if let Some(beside) = self.beside
			&& beside.holds(self.txn, entry)?
		{
			return Ok(());
		}
		self.txn.free(entry.page)
	}

	/// Changes `part`, which is in a node with slots of height `slot`, or is
	/// such a slot. What it's made of goes to `out`.
	fn part(&mut self, out: &mut Entries<S::Key>, slot: u32, part: Part<S>) -> Result<(), Error> {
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
		out: &mut Entries<S::Key>,
		slot: u32,
		leaf: &Entry<S::Key>,
		part: Part<S>,
	) -> Result<(), Error> {
		let records = self.txn.leaf::<S>(leaf)?;
		self.let_go(leaf)?;
		let part = Part {
			had: Had::Records(records.as_slice()),
			..part
		};
		self.part(out, slot, part)
	}

	/// Makes `part` a node, or a leaf if it has only a few outputs left.
	#[inline(never)]
	fn make_node(&mut self, out: &mut Entries<S::Key>, part: Part<S>) -> Result<(), Error> {
		let (base, height) = (part.base, part.height);
		let old;
		let had = match part.had {
			Had::Entries([node]) if node.is_node => {
				old = self.txn.node(node)?;
				self.let_go(node)?;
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
			place[0] = ((entry.base - base) >> slot).low_byte()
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
			hash: match self.hashed {
				true => self.empty.hash_entries(base, height, entries),
				false => NOTHING,
			},
			page,
		});
		Ok(())
	}

	/// Puts `entries`, which are all of the part at `base`, in `out`, with
	/// leaves joined that fit in one. There are only some when a node lost
	/// most of its outputs.
	fn join_leaves(
		&mut self,
		out: &mut Entries<S::Key>,
		base: S::Key,
		height: u32,
		entries: &[Entry<S::Key>],
	) -> Result<(), Error> {
		match entries {
			[] => return Ok(()),
			[entry] if entry.height == height => {
				out.push(*entry);
				return Ok(());
			}
			_ => {}
		}
		if fit_in_a_leaf(entries, value_size::<S>()) {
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
	fn make_leaf(&mut self, out: &mut Entries<S::Key>, part: &Part<S>) -> Result<(), Error> {
		if self.take_made(out, part)? {
			return Ok(());
		}
		let mut left = no_records::<S>();
		let mut edits = part.edits;
		match part.had {
			Had::Entries(leaves) => {
				for leaf in leaves {
					let records = self.txn.leaf::<S>(leaf)?;
					self.let_go(leaf)?;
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
		let mut page = [0; LEAF_PAGE];
		let len = put_page::<S>(part.base, part.height, records, &mut page);
		if len > 0 {
			let hash = match self.hashed {
				true => self.empty.hash_records(part.base, part.height, records),
				false => NOTHING,
			};
			let page = self.txn.write(&page[..len])?;
			out.push(part.leaf(hash, page));
		}
		Ok(())
	}

	/// Makes `part` the leaf that was made of it ahead, if one was: whether it
	/// is. That's only if it's one leaf, and stays that.
	fn take_made(&mut self, out: &mut Entries<S::Key>, part: &Part<S>) -> Result<bool, Error> {
		let Had::Entries([leaf]) = part.had else {
			return Ok(false);
		};
		if (leaf.base, leaf.height) != (part.base, part.height) {
			return Ok(false);
		}
		let Some(ahead) = self.ahead.take() else {
			return Ok(false);
		};
		let work = Work {
			empty: self.empty,
			txn: self.txn,
			edits: self.edits,
			values: self.outputs,
		};
		let made = ahead.take(leaf, &work);
		if let Some(made) = made {
			self.let_go(leaf)?;
			let mut gone = made.gone().iter();
			for edit in part.edits {
				if !matches!(edit.change, Change::Add(_))
					&& let Some(value) = gone.next()
				{
					(self.removed)(self.txn, edit.position, value)?;
				}
			}
			if !made.page().is_empty() {
				let page = self.txn.write_summed(made.page(), made.sum())?;
				out.push(part.leaf(made.hash(), page));
			}
		}
		let is_made = made.is_some();
		self.ahead = Some(ahead);
		Ok(is_made)
	}

	/// Adds `records` with `edits` made to `out`, as [`edited`] does.
	fn edit(
		&mut self,
		records: &[RecordOf<S>],
		edits: &[EditOf<S::Key>],
		out: &mut Records<S>,
	) -> Result<(), Error> {
		edited::<S>(
			records,
			(edits, self.outputs),
			out,
			&mut |position, value| (self.removed)(self.txn, position, value),
		)
	}
}

/// Adds `records` with `edits` made, which put `values`, to `out`. Each value
/// taken out or replaced goes to `gone`. There's room for them all if every
/// edit can be made; if not, that's an error here or in what's left of the
/// part.
fn edited<S: Shape>(
	records: &[RecordOf<S>],
	(edits, values): (&[EditOf<S::Key>], &[S::Value]),
	out: &mut Records<S>,
	gone: &mut impl FnMut(S::Key, &S::Value) -> Result<(), Error>,
) -> Result<(), Error> {
	let mut records = records.iter().peekable();
	for edit in edits {
		let position = edit.position;
		while let Some(record) = records.next_if(|r| r.0 < position) {
			out.push(*record);
		}
		let there = records.next_if(|r| r.0 == position);
		match (edit.change, there) {
			(Change::Remove, Some((_, value))) => gone(position, value)?,
			(Change::Add(number), None) => {
				out.push((position, values[number as usize]));
			}
			(Change::Set(number), Some((_, value))) => {
				gone(position, value)?;
				out.push((position, values[number as usize]));
			}
			(Change::Remove | Change::Set(_), None) => return Err(S::missing(position)),
			(Change::Add(_), Some(_)) => return Err(S::exists(position)),
		}
	}
	for record in records {
		out.push(*record);
	}
	Ok(())
}

/// Puts the page of the leaf at `base` with `records` in `page`; returns how
/// long it is.
fn put_page<S: Shape>(
	base: S::Key,
	height: u32,
	records: &[RecordOf<S>],
	page: &mut [u8],
) -> usize {
	let size = record_size::<S>(height);
	for (place, (position, value)) in page.chunks_mut(size).zip(records) {
		let (offset, rest) = place.split_at_mut(offset_size(height));
		(*position - base).to_le(offset);
		rest.copy_from_slice(value.as_ref());
	}
	records.len() * size
}

#[cfg(test)]
pub(crate) mod tests {
	use super::ahead::WINDOW;
	use super::*;
	use crate::error::StoreFileProblem;
	use crate::page_file::{create, open};
	use crate::par;
	use crate::read_ahead::ReadAhead;
	use crate::test_support::{FuzzRng, allocations_during, fuzz, temp_dir, wait_until};
	use std::collections::BTreeMap;
	use std::fs::{self, File};
	use std::path::PathBuf;
	use std::sync::atomic::Ordering::Relaxed;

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

	/// Everything in the tree at `root`, by position.
	pub(crate) fn records<D: Disk>(file: &PageFile<D>, root: &Root) -> Model {
		fn all<D: Disk>(file: &PageFile<D>, entry: &Entry<u64>, model: &mut Model) {
			if entry.is_node {
				for below in file.node(entry).unwrap().as_slice() {
					all(file, below, model);
				}
			} else {
				model.extend(
					file.leaf::<Outputs>(entry)
						.unwrap()
						.as_slice()
						.iter()
						.copied(),
				);
			}
		}
		let mut model = Model::new();
		if let Some(top) = &root.0 {
			all(file, top, &mut model);
		}
		model
	}

	pub(crate) fn output(n: u64) -> Output {
		let mut output = [0; OUTPUT];
		output[..8].copy_from_slice(&n.to_le_bytes());
		output[OUTPUT - 1] = 1;
		output
	}

	/// The hash of a part, straight from the definition. `empty` has those of
	/// empty parts by height.
	pub(crate) fn simple_hash(base: u64, height: u32, model: &Model, empty: &[Hash]) -> Hash {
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

	/// The hash of a state of `model`'s outputs, and no names or slots: as the
	/// first header names it.
	pub(crate) fn state_of(model: &Model) -> Hash {
		crate::state::of_outputs(&hash_of(model))
	}

	/// The hash of the state of a chain whose blocks did nothing but spend and
	/// make outputs: `model`'s are left, and `firsts` has the first position of
	/// each block, from the one at height 1.
	pub(crate) fn state_after(model: &Model, firsts: &[u64]) -> Hash {
		let names = crate::names::NamesTree::new().empty(crate::name::HEIGHT);
		let slots = crate::slots::tests::root_of(firsts);
		crate::reach::state_of(&hash_of(model), &names, &slots)
	}

	pub(crate) fn empty_hashes() -> Vec<Hash> {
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
		fn check_layout(&self, entry: &Entry<u64>) {
			let count = |base, height| self.model.range(base..end(base, height)).count();
			let (base, height) = (entry.base, entry.height);
			if entry.is_node {
				assert!(count(base, height) > LEAF);
				for entry in self.file.node(entry).unwrap().as_slice() {
					self.check_layout(entry);
				}
				return;
			}
			let records = self.file.leaf::<Outputs>(entry).unwrap();
			let expected = self.model.range(base..end(base, height));
			assert!(
				expected
					.map(|(p, o)| (*p, *o))
					.eq(records.as_slice().iter().copied())
			);
			assert_eq!(entry.count(OUTPUT), Some(records.len));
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
		assert!(
			leaves
				.as_slice()
				.iter()
				.all(|l| l.count(OUTPUT) == Some(64))
		);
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
		let fails = |store: &Store, top: Entry<u64>| {
			let mut check = store.file.check().unwrap();
			let root = RootOf(Some(top));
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
		let mut contents = vec![0; record_size::<Outputs>(height)];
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
			let mut record = vec![0; record_size::<Outputs>(SLOT_HEIGHT)];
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
			(
				false,
				vec![0; (LEAF + 1) * record_size::<Outputs>(SLOT_HEIGHT)],
			),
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
		fn is_good(pages: &impl TreePages, top: &Entry<u64>) -> bool {
			let result = match top.is_node {
				true => pages.node(top).map(|_| ()),
				false => pages.leaf::<Outputs>(top).map(|_| ()),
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

	/// Any parts' hashes, from the pages, are as defined: whole pages, parts
	/// of leaves, parts of nodes, and empty parts, one at a time and many.
	#[test]
	fn parts_have_their_hashes() {
		let mut store = Store::new("state_part_hash");
		let empty = empty_hashes();
		let hashes_of = |store: &Store, height, bases: &[u64]| {
			let mut hashes = Vec::new();
			store
				.tree
				.part_hashes(&store.file, &store.root, height, bases, &mut hashes)
				.unwrap();
			let expected: Vec<_> = bases
				.iter()
				.map(|base| simple_hash(*base, height, &store.model, &empty))
				.collect();
			assert!(hashes == expected, "{height} {bases:?}");
		};
		hashes_of(&store, HEIGHT, &[0]);
		hashes_of(&store, 10, &[1024, 2048]);
		// A leaf, a part of it, and a node of leaves with sparse ones beside.
		store.change(&[], &run(0..40));
		let far: Vec<_> = (0..300).map(|i| (5000 + i * 37, output(i))).collect();
		store.change(&[], &far);
		store.change(&[], &run(1 << 30..(1 << 30) + 3));
		let mut rng = FuzzRng::new(3);
		for _ in 0..200 {
			let height = rng.below(HEIGHT as usize + 1) as u32;
			let top = 1u64 << (HEIGHT - height);
			let mut bases: Vec<u64> = (0..1 + rng.below(20))
				.map(|_| {
					// Mostly where the outputs are.
					let place = match rng.below(3) {
						0 => rng.below(20_000) as u64,
						1 => (1 << 30) + rng.below(10) as u64,
						_ => rng.next(),
					};
					((place >> height) % top) << height
				})
				.collect();
			bases.sort_unstable();
			bases.dedup();
			hashes_of(&store, height, &bases);
		}
		for height in [0, 6, 10, 14, 22, 34, 41] {
			hashes_of(&store, height, &[0]);
		}
		let all: Vec<u64> = (0..20).map(|i| i << 10).collect();
		hashes_of(&store, 10, &all);
	}

	/// The outputs in any range of positions: in leaves, across them, in
	/// nodes, and where there are none.
	#[test]
	fn a_range_has_the_outputs_in_it() {
		let mut store = Store::new("state_range");
		let range = |store: &Store, range: std::ops::Range<u64>| {
			let mut records = Vec::new();
			let tree = &store.tree;
			tree.range(&store.file, &store.root, range.clone(), &mut records)
				.unwrap();
			let expected: Vec<Record> = store
				.model
				.range(range.clone())
				.map(|(p, o)| (*p, *o))
				.collect();
			assert!(records == expected, "{range:?}");
		};
		range(&store, 0..1 << HEIGHT);
		store.change(&[], &run(0..40));
		range(&store, 3..17);
		range(&store, 40..41);
		let far: Vec<_> = (0..3000).map(|i| (5000 + i * 37, output(i))).collect();
		store.change(&[], &far);
		store.change(&[], &run(1 << 30..(1 << 30) + 3));
		let mut rng = FuzzRng::new(4);
		for _ in 0..200 {
			let from = match rng.below(3) {
				0 => rng.below(120_000) as u64,
				1 => (1 << 30) + rng.below(4) as u64,
				_ => rng.next() % (1 << HEIGHT),
			};
			let to = from + [1, 2, 100, 1024, 1 << 20, 1 << HEIGHT][rng.below(6)];
			range(&store, from..to.min(1 << HEIGHT));
		}
		range(&store, 0..1 << HEIGHT);
		range(&store, 7..7);
	}

	/// A list of parts' hashes comes to the hash of the part they're in, and
	/// a part's outputs to its hash, as the definition has them.
	#[test]
	fn lists_and_outputs_come_to_their_hashes() {
		let tree = StateTree::new();
		let empty = empty_hashes();
		let mut rng = FuzzRng::new(5);
		for _ in 0..100 {
			let mut model = Model::new();
			// Each part of height 14 or below is in one of these.
			let base = rng.below(4) as u64 * (1 << 14);
			for _ in 0..rng.below(50) {
				let position = base + rng.below(1 << 14) as u64;
				model.insert(position, output(rng.next()));
			}
			let below = [0, 3, 10][rng.below(3)];
			let height = below + rng.below(5) as u32;
			// Of the first parts, those up to the last with outputs, or more.
			let first = base >> below;
			let parts = (1 << (height - below)).min(rng.below(20) as u64);
			let hashes: Vec<Hash> = (first..first + parts)
				.map(|i| simple_hash(i << below, below, &model, &empty))
				.collect();
			let mut within = model.clone();
			within.retain(|p, _| *p >= base && *p < (first + parts) << below);
			let hash = simple_hash(base, height, &within, &empty);
			assert_eq!(tree.list_hash(below, height, &hashes), hash);
			let records: Vec<Record> = within.iter().map(|(p, o)| (*p, *o)).collect();
			assert_eq!(tree.records_hash(base, height, &records), hash);
		}
		assert_eq!(tree.list_hash(34, HEIGHT, &[]), empty_hash());
		assert_eq!(tree.empty(HEIGHT), empty_hash());
		assert_eq!(tree.empty(10), empty[10]);
	}

	/// So do more than are hashed at once, and as many as are; and so does a part with
	/// one output in it, at any height.
	#[test]
	fn long_lists_and_lone_outputs_come_to_their_hashes() {
		let tree = StateTree::new();
		let empty = empty_hashes();
		let mut rng = FuzzRng::new(6);
		for count in [LEAF - 1, LEAF, LEAF + 1, 300] {
			let mut model = Model::new();
			while model.len() < count {
				model.insert(rng.below(1 << 9) as u64, output(rng.next()));
			}
			let records: Vec<Record> = model.iter().map(|(p, o)| (*p, *o)).collect();
			let hash = simple_hash(0, 12, &model, &empty);
			assert_eq!(tree.records_hash(0, 12, &records), hash, "{count}");
			let hashes: Vec<Hash> = (0..count as u64)
				.map(|at| simple_hash(at, 0, &model, &empty))
				.collect();
			model.retain(|position, _| *position < count as u64);
			let hash = simple_hash(0, 12, &model, &empty);
			assert_eq!(tree.list_hash(0, 12, &hashes), hash, "{count}");
		}
		for height in 0..=HEIGHT {
			let position = rng.next() % (1 << height);
			let model = Model::from([(position, output(1))]);
			let hash = simple_hash(0, height, &model, &empty);
			let lone = tree.records_hash(0, height, &[(position, output(1))]);
			assert_eq!(lone, hash, "{height}");
		}
	}

	/// Random edits to `model`, which it's changed by: some spent, some
	/// added. The edits and the outputs they add.
	fn some_edits(model: &mut Model, rng: &mut FuzzRng) -> (Vec<Edit>, Vec<Output>) {
		let mut edits = Vec::new();
		let mut outputs = Vec::new();
		let odds = [2, 10, 100][rng.below(3)];
		let spent: Vec<u64> = model.keys().copied().filter(|_| rng.one_in(odds)).collect();
		// Some of those there are replaced, the rest taken out.
		let mut changes: BTreeMap<u64, Change> = BTreeMap::new();
		for p in spent {
			let change = match rng.one_in(4) {
				true => {
					outputs.push(output(rng.next()));
					Change::Set(outputs.len() as u32 - 1)
				}
				false => Change::Remove,
			};
			changes.insert(p, change);
		}
		for _ in 0..rng.below(300) {
			let position = match rng.below(2) {
				0 => rng.below(20_000) as u64,
				_ => rng.below(1 << 20) as u64 * 37,
			};
			if !model.contains_key(&position) && !changes.contains_key(&position) {
				changes.insert(position, Change::Add(outputs.len() as u32));
				outputs.push(output(rng.next()));
			}
		}
		for (position, change) in changes {
			match change {
				Change::Remove => model.remove(&position),
				Change::Add(i) | Change::Set(i) => model.insert(position, outputs[i as usize]),
			};
			edits.push(Edit { position, change });
		}
		(edits, outputs)
	}

	/// Checks the file has the pages of two trees that share some, each once,
	/// and no others; and that each has its outputs and hashes.
	fn check_both(store: &Store, roots: &[Root; 2], models: &[Model; 2]) {
		let tree = &store.tree;
		let mut check = store.file.check().unwrap();
		let first = tree.check(&store.file, &roots[0], &mut check, true);
		assert_eq!(first.unwrap(), models[0].len() as u64);
		let beside = Beside {
			root: &roots[0],
			from: 0,
		};
		let second = tree.check_beside(&store.file, (&roots[1], beside), &mut check, true);
		assert_eq!(second.unwrap(), models[1].len() as u64);
		check.finish().unwrap();
		for (root, model) in roots.iter().zip(models) {
			assert!(records(&store.file, root) == *model);
			assert_eq!(tree.hash(root), hash_of(model));
		}
	}

	/// Checks the file has the pages of `kept`, and of what's left of `going`
	/// from `from` that `kept` doesn't have, each once, and no others.
	fn check_going(store: &Store, kept: &Root, going: &Root, from: u64, model: &Model) {
		let tree = &store.tree;
		let mut check = store.file.check().unwrap();
		let count = tree.check(&store.file, kept, &mut check, true);
		assert_eq!(count.unwrap(), model.len() as u64);
		let beside = Some(Beside {
			root: kept,
			from: 0,
		});
		tree.mark_left(&store.file, (going, beside), from, &mut check)
			.unwrap();
		check.finish().unwrap();
		assert!(records(&store.file, kept) == *model);
	}

	/// Two trees that began as one, each changed with the other beside: each
	/// has its outputs and hashes, and the file has the pages of one or both,
	/// none lost and none freed twice. Then one is freed a batch at a time,
	/// with the other changed between: and then the file has only the
	/// other's pages.
	#[test]
	fn two_trees_can_share_their_pages() {
		// Each changed (the second every fourth round), and the first freed
		// in batches. More rounds of more seeds are `slow_state_trees_…`.
		let batches = share(0, 4);
		assert!(batches > 4, "{batches}");
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_state_trees_sharing_pages() {
		for seed in 0..24 {
			share(seed, 40);
		}
	}

	/// `rounds` of changes to the two, then one freed: how many batches that
	/// took.
	fn share(seed: u64, rounds: usize) -> usize {
		let mut store = Store::new("state_beside");
		let mut rng = FuzzRng::new(seed);
		store.change(&[], &run(0..3000));
		let far: Vec<_> = (0..2000).map(|i| (5000 + i * 37, output(i))).collect();
		store.change(&[], &far);
		let tree = StateTree::new();
		let mut roots = [store.root; 2];
		let mut models = [store.model.clone(), store.model.clone()];
		// The first is changed more, so it has more of its own.
		for round in 0..rounds {
			let which = usize::from(round % 4 == 3);
			let (edits, outputs) = some_edits(&mut models[which], &mut rng);
			let other = roots[1 - which];
			let beside = Beside {
				root: &other,
				from: 0,
			};
			let mut txn = store.file.begin().unwrap();
			let mut ignore = |_: &mut Transaction<File>, _, _: &Output| Ok(());
			roots[which] = tree
				.update_beside(
					&mut txn,
					(&roots[which], beside),
					&edits,
					&outputs,
					&mut ignore,
				)
				.unwrap();
			txn.commit(&[]).unwrap();
			check_both(&store, &roots, &models);
		}
		// One goes, a batch at a time; the other is changed between.
		let (going, mut kept) = (roots[0], roots[1]);
		let mut model = models[1].clone();
		let mut from = 0;
		let mut batches = 0;
		loop {
			let mut txn = store.file.begin().unwrap();
			if rng.one_in(3) {
				let (edits, outputs) = some_edits(&mut model, &mut rng);
				let beside = Beside { root: &going, from };
				let mut ignore = |_: &mut Transaction<File>, _, _: &Output| Ok(());
				kept = tree
					.update_beside(&mut txn, (&kept, beside), &edits, &outputs, &mut ignore)
					.unwrap();
			}
			let mut budget = FREE_MOST + rng.below(2);
			let beside = Some(Beside {
				root: &kept,
				from: 0,
			});
			let done = tree
				.free_some(&mut txn, (&going, beside), &mut from, &mut budget)
				.unwrap();
			txn.commit(&[]).unwrap();
			batches += 1;
			if done {
				break;
			}
			check_going(&store, &kept, &going, from, &model);
		}
		assert!(batches >= 2, "{batches}");
		assert_eq!(from, 1 << HEIGHT);
		check_going(&store, &kept, &going, from, &model);
		batches
	}

	/// A tree with nothing beside it is freed whole, a batch at a time.
	#[test]
	fn a_tree_is_freed_a_batch_at_a_time() {
		let mut store = Store::new("state_free_some");
		// What an empty file has in use: its own map.
		store.file.begin().unwrap().commit(&[]).unwrap();
		let empty = store.file.space().0;
		store.change(&[], &run(0..5000));
		let tree = StateTree::new();
		let (mut from, mut batches) = (0, 0);
		loop {
			let mut txn = store.file.begin().unwrap();
			let mut budget = FREE_MOST;
			let done = tree
				.free_some(&mut txn, (&store.root, None), &mut from, &mut budget)
				.unwrap();
			txn.commit(&[]).unwrap();
			batches += 1;
			if done {
				break;
			}
			let mut check = store.file.check().unwrap();
			tree.mark_left(&store.file, (&store.root, None), from, &mut check)
				.unwrap();
			check.finish().unwrap();
		}
		assert!(batches > 4, "{batches}");
		assert_eq!(store.file.space().0, empty);
		store.file.check().unwrap().finish().unwrap();
		let mut txn = store.file.begin().unwrap();
		let (mut from, mut budget) = (0, FREE_MOST);
		assert!(
			tree.free_some(&mut txn, (&Root::default(), None), &mut from, &mut budget)
				.unwrap()
		);
	}

	/// Which places have no output, all at once.
	#[test]
	fn places_with_nothing_are_found() {
		let mut store = Store::new("state_absent");
		let absent = |store: &Store, positions: &[u64]| {
			let mut absent = Vec::new();
			let root = &store.root;
			store
				.tree
				.absent(&store.file, root, positions, &mut absent)
				.unwrap();
			let expected: Vec<u64> = positions
				.iter()
				.copied()
				.filter(|p| !store.model.contains_key(p))
				.collect();
			assert_eq!(absent, expected);
		};
		absent(&store, &[0, 5, 1 << 40]);
		store.change(&[], &run(0..40));
		absent(&store, &[0, 5, 39, 40, 1 << 40]);
		let far: Vec<_> = (0..3000).map(|i| (5000 + i * 37, output(i))).collect();
		store.change(&[], &far);
		store.change(&[], &run(1 << 30..(1 << 30) + 3));
		let mut rng = FuzzRng::new(4);
		for _ in 0..100 {
			let mut positions: Vec<u64> = (0..rng.below(300))
				.map(|_| match rng.below(3) {
					0 => 5000 + 37 * rng.below(4000) as u64,
					1 => rng.below(200_000) as u64,
					_ => rng.next() >> 23,
				})
				.collect();
			positions.sort_unstable();
			positions.dedup();
			absent(&store, &positions);
		}
	}

	/// A tree freed leaves nothing in the file.
	#[test]
	fn a_tree_is_freed_whole() {
		let mut store = Store::new("state_freed");
		// What an empty file has in use: its own map.
		store.file.begin().unwrap().commit(&[]).unwrap();
		let empty = store.file.space().0;
		store.change(&[], &run(0..3000));
		store.change(&[], &run(1 << 35..(1 << 35) + 10));
		let mut txn = store.file.begin().unwrap();
		store.tree.free(&mut txn, &store.root).unwrap();
		store.tree.free(&mut txn, &Root::default()).unwrap();
		txn.commit(&[]).unwrap();
		assert_eq!(store.file.space().0, empty);
		store.file.check().unwrap().finish().unwrap();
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

	/// The leaves of the tree at `root`, by position; and its nodes.
	fn entries_of(store: &Store) -> [Vec<Entry<u64>>; 2] {
		let (mut leaves, mut nodes) = (Vec::new(), Vec::new());
		let mut entries = vec![store.root.0.unwrap()];
		while let Some(entry) = entries.pop() {
			if entry.is_node {
				entries.extend(store.file.node(&entry).unwrap().as_slice());
				nodes.push(entry);
			} else {
				leaves.push(entry);
			}
		}
		leaves.sort_by_key(|leaf| leaf.base);
		[leaves, nodes]
	}

	/// What's read ahead is what's replaced, each page once: and the leaves
	/// last, in the order they're in the file.
	#[test]
	fn the_pages_a_change_needs_are_read_ahead() {
		let mut store = Store::new("state_ahead");
		let far = 1 << 30;
		let mut outputs = run(0..4000);
		outputs.extend(run(far..far + 300));
		store.change(&[], &outputs);
		// So that they aren't there by position.
		store.change(&[1, 800, 3000], &[]);
		let pages = |entries: &[Entry<u64>]| -> Vec<_> {
			entries.iter().map(|entry| entry.page.to_bytes()).collect()
		};
		let [leaves, nodes] = entries_of(&store);
		let (leaves, nodes) = (pages(&leaves), pages(&nodes));
		let removes = [3, 5, 700, 2000, 2001, 2500, 3999, far + 9];
		let edits = removes.map(|position| Edit {
			position,
			change: Change::Remove,
		});
		store.file.set_read_ahead(ReadAhead::without_threads());
		let mut ahead = Ahead::new(edits.len());
		let txn = store.file.begin().unwrap();
		let allocations = allocations_during(|| {
			ahead.walk(&txn, store.root.0.as_ref(), &edits).unwrap();
		});
		assert_eq!(allocations, 0);
		drop(txn);
		let read = store.file.to_read_ahead();
		store.change(&removes, &[]);
		let after = entries_of(&store).map(|entries| pages(&entries)).concat();
		let replaced = |pages: Vec<_>| -> Vec<_> {
			let gone = pages.into_iter().filter(|page| !after.contains(page));
			gone.collect()
		};
		let (leaves, nodes) = (replaced(leaves), replaced(nodes));
		assert!(leaves.len() == 6 && nodes.len() > 4);
		let (first, last) = read.split_at(nodes.len());
		let same = |read: &[PageRef], mut pages: Vec<[u8; PageRef::SIZE]>| {
			let mut read: Vec<_> = read.iter().map(PageRef::to_bytes).collect();
			read.sort();
			pages.sort();
			read == pages
		};
		assert!(same(first, nodes) && same(last, leaves.clone()));
		assert!(last.is_sorted_by_key(PageRef::offset));
		let by_position: Vec<_> = last.iter().map(PageRef::to_bytes).collect();
		assert!(by_position != leaves, "in the file by position too");
	}

	/// A leaf made ahead is only for the page it was made from.
	#[test]
	fn what_was_made_is_only_for_its_page() {
		let mut store = Store::new("state_ahead_page");
		store.change(&[], &run(0..2000));
		let [leaves, _] = entries_of(&store);
		let edits = [3, 700, 1990].map(|position| Edit {
			position,
			change: Change::Remove,
		});
		let mut ahead = Ahead::new(edits.len());
		let txn = store.file.begin().unwrap();
		ahead.walk(&txn, store.root.0.as_ref(), &edits).unwrap();
		let work = Work {
			empty: &store.tree.empty,
			txn: &txn,
			edits: &edits,
			values: &[],
		};
		let other = Entry {
			page: leaves[1].page,
			..leaves[0]
		};
		for (leaf, is_made) in [
			(other, false),
			(leaves[0], true),
			(leaves[1], false),
			(leaves[700 / LEAF], true),
			(leaves[1990 / LEAF], true),
		] {
			let made = ahead.take(&leaf, &work);
			assert_eq!(made.is_some(), is_made, "{leaf:?}");
			assert!(made.is_none_or(|made| made.gone().len() == 1));
		}
	}

	/// With what can be done ahead, on threads, a change is the same: what's
	/// removed, the root, and every byte of the file.
	#[test]
	fn a_change_made_ahead_is_the_same_change() {
		let mut taken = 0;
		for seed in 0..12 {
			let mut rng = FuzzRng::new(seed);
			let mut plain = Store::new("state_made_plain");
			let mut other = Store::new("state_made_ahead");
			let mut ahead = Ahead::new(4000);
			// Leaves of every height, some with few outputs and some full.
			let gap = [1, 3, 40, 1 << 20][seed as usize % 4];
			let mut next = 0;
			let mut adds = Vec::new();
			for _ in 0..2000 {
				adds.push((next, output(rng.next())));
				next += 1 + rng.below(gap) as u64;
			}
			plain.change(&[], &adds);
			other.change(&[], &adds);
			for _ in 0..3 {
				let odds = [2, 20, 200][rng.below(3)];
				let mut outputs = Vec::new();
				let mut edits = Vec::new();
				let there: Vec<u64> = plain.model.keys().copied().collect();
				let mut edit = |position, change| edits.push(Edit { position, change });
				for at in &there {
					if !rng.one_in(odds) {
						continue;
					}
					match rng.below(4) {
						0 => {
							edit(*at, Change::Set(outputs.len() as u32));
							outputs.push(output(rng.next()));
						}
						1 if !plain.model.contains_key(&(at + 1)) => {
							edit(at + 1, Change::Add(outputs.len() as u32));
							outputs.push(output(rng.next()));
						}
						_ => edit(*at, Change::Remove),
					}
				}
				// Many in one leaf, which is split.
				for _ in 0..100 {
					next += 1;
					edit(next, Change::Add(outputs.len() as u32));
					outputs.push(output(rng.next()));
				}
				edits.sort_by_key(|e| e.position);
				edits.dedup_by_key(|e| e.position);
				let [before, _] = entries_of(&plain);
				let changed = edits.clone();

				let mut gone = [Vec::new(), Vec::new()];
				let [first, second] = &mut gone;
				let mut txn = plain.file.begin().unwrap();
				let mut keep = |txn: &mut Transaction<File>, at, output: &Output| {
					first.push((at, *output));
					// What's removed may be written meanwhile, as undo pages are.
					txn.write(output).map(|_| ())
				};
				let (tree, root) = (&plain.tree, &plain.root);
				let root = tree.update(&mut txn, root, &edits, &outputs, &mut keep);
				plain.root = root.unwrap();
				txn.commit(&plain.root.to_bytes()).unwrap();

				let mut txn = other.file.begin().unwrap();
				let mut keep = |txn: &mut Transaction<File>, at, output: &Output| {
					second.push((at, *output));
					txn.write(output).map(|_| ())
				};
				let (tree, live) = (&other.tree, (&other.root, None));
				let edits = (edits.as_slice(), outputs.as_slice());
				let root = tree.update_ahead(&mut txn, live, edits, &mut keep, &mut ahead);
				other.root = root.unwrap();
				txn.commit(&other.root.to_bytes()).unwrap();

				assert!(gone[0] == gone[1] && plain.root == other.root);
				let bytes = |store: &Store| fs::read(store.dir.join("state.dat")).unwrap();
				assert!(bytes(&plain) == bytes(&other));
				plain.model = records(&plain.file, &plain.root);
				// Every one that's changed and is still the same part was made
				// ahead, a window at a time.
				let [after, _] = entries_of(&plain);
				let is_changed = |leaf: &&Entry<u64>| {
					let its = leaf.base..end(leaf.base, leaf.height);
					changed.iter().any(|e| its.contains(&e.position))
				};
				let is_there = |leaf: &&Entry<u64>| {
					let place = (leaf.base, leaf.height);
					after.iter().any(|leaf| (leaf.base, leaf.height) == place)
				};
				let changed: Vec<_> = before.iter().filter(is_changed).collect();
				let kept = changed.iter().copied().filter(is_there).count();
				let made = ahead.taken - taken;
				assert!(made >= kept, "{made} of {kept}");
				let windows = changed.len().div_ceil(WINDOW);
				assert!(ahead.windows <= windows, "{} windows", ahead.windows);
				ahead.windows = 0;
				taken = ahead.taken;
			}
			other.model = plain.model.clone();
			other.check_hash();
			assert!(taken > 20, "{taken}");
			taken = 0;
		}
	}

	/// One of more edits than there's room to look ahead through is made in parts, and comes
	/// to the same: so a block that changes as much as one can needs no more room.
	#[test]
	fn a_change_in_parts_is_the_same_change() {
		let edit = |position, change| Edit { position, change };
		let outputs = [output(1), output(2)];
		let mut edits = Vec::new();
		for at in 0..3000 {
			match at % 7 {
				0 | 3 => edits.push(edit(at, Change::Remove)),
				5 => edits.push(edit(at, Change::Set(0))),
				_ => {}
			}
		}
		// (And as many again in leaves of their own, where there were none.)
		let far = |n: u64| 3000 + (n << 20);
		edits.extend((0..1300).map(|n| edit(far(n), Change::Add(1))));
		let made = |room: usize| {
			let mut store = Store::new(&format!("state_parts_{room}"));
			store.change(&[], &run(0..3000));
			let mut ahead = Ahead::new(room);
			let mut gone = Vec::with_capacity(edits.len());
			let allocations = allocations_during(|| {
				let mut txn = store.file.begin().unwrap();
				let mut keep = |_: &mut Transaction<File>, at, output: &Output| {
					gone.push((at, *output));
					Ok(())
				};
				let (live, edits) = ((&store.root, None), (edits.as_slice(), &outputs[..]));
				let root = (store.tree).update_ahead(&mut txn, live, edits, &mut keep, &mut ahead);
				store.root = root.unwrap();
				txn.commit(&store.root.to_bytes()).unwrap();
			});
			assert_eq!(allocations, 0);
			assert!(ahead.taken > 0);
			store.model = records(&store.file, &store.root);
			store.check_hash();
			store.check();
			let hash = store.root.0.unwrap().hash;
			(gone, hash, store.model.clone())
		};
		let whole = made(edits.len());
		assert!(whole.0.len() > 1200 && whole.2.len() > 3000);
		for room in [edits.len() - 1, 1000, 100] {
			assert!(made(room) == whole, "{room} at a time");
		}
	}

	/// What can't be done ahead is found by the update, as it is without.
	#[test]
	fn what_is_wrong_is_found_with_leaves_made_ahead() {
		let mut store = Store::new("state_ahead_wrong");
		store.change(&[], &run(0..3000));
		// (The last of these are changes in parts.)
		let mut ahead = Ahead::new(2900);
		let remove = |position| Edit {
			position,
			change: Change::Remove,
		};
		let add = |position| Edit {
			position,
			change: Change::Add(0),
		};
		let fails = |store: &mut Store, edits: &[Edit], ahead: &mut Ahead| {
			let mut txn = store.file.begin().unwrap();
			let mut ignore = |_: &mut Transaction<File>, _, _: &Output| Ok(());
			let live = (&store.root, None);
			let edits = (edits, &[output(1)][..]);
			let made = (store.tree).update_ahead(&mut txn, live, edits, &mut ignore, ahead);
			made.unwrap_err()
		};
		let all = |change: &dyn Fn(u64) -> Edit, to: u64| (0..to).map(change).collect::<Vec<_>>();
		for (edits, code) in [
			// The first that's wrong, of those that are.
			(
				vec![remove(9), remove(700), add(1500), add(2999)],
				Code::OutputExists(1500),
			),
			(vec![remove(9), remove(3000)], Code::OutputMissing(3000)),
			(all(&add, 3000), Code::OutputExists(0)),
			(all(&remove, 3500), Code::OutputMissing(3000)),
		] {
			assert_eq!(*fails(&mut store, &edits, &mut ahead).code(), code);
			store.check();
		}
		// And a leaf whose page isn't what was written.
		let edits: Vec<Edit> = (0..3000).step_by(50).map(remove).collect();
		let mut entry = store.root.0.unwrap();
		while entry.is_node {
			let below = store.file.node(&entry).unwrap();
			entry = below.as_slice()[below.len / 2];
		}
		let path = store.dir.join("state.dat");
		let mut bytes = fs::read(&path).unwrap();
		bytes[entry.page.offset() as usize + 7] ^= 1;
		fs::write(&path, &bytes).unwrap();
		let bad = store.file.bad_page(entry.page);
		assert_eq!(fails(&mut store, &edits, &mut ahead).code(), bad.code());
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
			store.root = root.unwrap();
			txn.commit(&store.root.to_bytes()).unwrap();
		});
		assert_eq!((allocations, removed), (0, 1000));
		// Nor with leaves made ahead, here or on the threads: as other tests
		// have work done there meanwhile, once it's seen that none does.
		let edits: Vec<Edit> = (1..3000)
			.step_by(3)
			.map(|position| Edit {
				position,
				change: Change::Remove,
			})
			.collect();
		let mut ahead = Ahead::new(edits.len());
		par::tests::started();
		wait_until("no thread allocates", || {
			let before = par::WORKER_ALLOCATIONS.load(Relaxed);
			let allocations = allocations_during(|| {
				let mut txn = store.file.begin().unwrap();
				let mut ignore = |_: &mut Transaction<File>, _, _: &Output| Ok(());
				let (live, edits) = ((&store.root, None), (edits.as_slice(), &[][..]));
				(store.tree)
					.update_ahead(&mut txn, live, edits, &mut ignore, &mut ahead)
					.unwrap();
			});
			assert_eq!(allocations, 0);
			par::WORKER_ALLOCATIONS.load(Relaxed) == before
		});
		assert!(ahead.taken > 0);
	}
}
