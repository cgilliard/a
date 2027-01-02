//! What of a change to a tree is done ahead of `update`, on threads.
//!
//! Nearly all of a change's time goes on its leaves: each is read and held to
//! its checksum, has its edits made, and is written with a new checksum and a
//! new hash. No leaf waits on another for that: only the nodes above wait on
//! them. So:
//!
//! 1. **The way to the edits is walked first,** a level of nodes at a time.
//!    That says which leaves will change. Their pages are read ahead, all at
//!    once (see `read_ahead`).
//! 2. **The leaves are made a window at a time** (`WINDOW`), divided among
//!    threads (see `par`): each is all it takes to write it, but for where.
//! 3. **`update` goes over the tree as it would without any of this,** in
//!    order, and is the only one that writes. When it comes to a leaf that
//!    was made, it takes that; when it's past the window, it has the next one
//!    made.
//!
//! What was made is taken only for the very page it was made from, where the
//! leaf stays the same part of the tree. One that's split, or joined with
//! another, or whose edits can't be made, `update` does itself. So it's also
//! where what's wrong is found, as it is without this; and what's written is
//! the same, byte for byte, in the same order.
//!
//! The leaves of a window are all still to come, so their pages are as they
//! were: `update` lets go of a page only as it changes that leaf.

use super::{
	EditOf, Empty, Entry, HEIGHT, LEAF, List, NOTHING, OUTPUT, Outputs, Shape, TreePages, edited,
	end, no_records, offset_size, put_page, record_size, split,
};
use crate::domain::Hash;
use crate::error::Error;
use crate::page_file::{Disk, PageRef, Transaction, page_checksum};
use crate::par;
use crate::touch;
use std::collections::VecDeque;
use std::ops::Range;

/// How many leaves are made at once, at the most: so many that each thread's
/// part takes far longer than waking it, and their room is 3 MB. (In the unit
/// tests few, so that a small tree's changes take several.)
pub(super) const WINDOW: usize = if cfg!(test) { 8 } else { 512 };
/// The fewest leaves a thread is given: so no more than eight threads are
/// taken up, and a small change is made where it is.
const LEAST: usize = if cfg!(test) { 1 } else { WINDOW / 8 };
/// The longest page a leaf made ahead can have: one of outputs.
const PAGE: usize = LEAF * (offset_size(HEIGHT) + OUTPUT);
/// How many pages are handed on at a time, to be read ahead.
const LOT: usize = if cfg!(test) { 4 } else { 256 };

/// A page on the way to some edits.
#[derive(Clone, Copy)]
struct Found<K> {
	page: PageRef,
	/// Where its part of the tree begins, and how high it is.
	base: K,
	height: u32,
	/// Which edit is the first in it.
	edit: u32,
}

/// What a leaf will be, made ahead.
pub(super) struct Made<S: Shape> {
	/// Whether it could be. If not, it's for `update` to say what's wrong.
	done: bool,
	/// Each value taken out of it, or replaced, by position.
	gone: List<S::Value, LEAF>,
	/// Its new page, and how long that is: nothing if no value is left.
	page: [u8; PAGE],
	len: usize,
	sum: [u8; 8],
	hash: Hash,
}

/// A change to a tree: these edits, which put these values.
pub(super) struct Work<'a, 'f, D: Disk, S: Shape> {
	pub(super) empty: &'a Empty<S>,
	pub(super) txn: &'a Transaction<'f, D>,
	pub(super) edits: &'a [EditOf<S::Key>],
	pub(super) values: &'a [S::Value],
}

/// Room for what's done ahead of a change, which keeps the leaves on the way
/// to its edits, and those of a window as they'll be.
pub struct AheadOf<S: Shape> {
	/// Nodes to go through.
	nodes: VecDeque<Found<S::Key>>,
	/// The leaves found: by position, once they all are. (Each page has edits
	/// of its own, so there are never more than edits.)
	leaves: Vec<Found<S::Key>>,
	/// The most edits there's room for.
	most: usize,
	/// The leaf `update` asked for last: it's past all before it.
	past: usize,
	/// Which of the leaves are in `made`.
	window: Range<usize>,
	made: Vec<Made<S>>,
	/// How many leaves were taken as made, and how many windows there were.
	#[cfg(test)]
	pub(super) taken: usize,
	#[cfg(test)]
	pub(super) windows: usize,
}

pub type Ahead = AheadOf<Outputs>;

impl<S: Shape> AheadOf<S> {
	/// For at most `edits` edits at a time. Starts the threads, if they aren't yet.
	pub fn new(edits: usize) -> Self {
		const { assert!(LEAF * record_size::<S>(S::HEIGHT) <= PAGE) };
		par::start_all();
		let found = Found {
			page: PageRef::from_bytes(&[0; PageRef::SIZE]),
			base: S::Key::from(1),
			height: 0,
			edit: 0,
		};
		let mut nodes = Vec::with_capacity(edits);
		touch::vec(&mut nodes, found);
		let mut leaves = Vec::with_capacity(edits);
		touch::vec(&mut leaves, found);
		let made = || Made {
			done: false,
			gone: List::new(S::ZERO),
			page: [0; PAGE],
			len: 0,
			sum: [0; 8],
			hash: NOTHING,
		};
		Self {
			nodes: nodes.into(),
			leaves,
			most: edits,
			past: 0,
			window: 0..0,
			made: (0..WINDOW).map(|_| made()).collect(),
			#[cfg(test)]
			taken: 0,
			#[cfg(test)]
			windows: 0,
		}
	}

	/// The most edits that [`Self::walk`] may be given.
	pub(super) fn most(&self) -> usize {
		self.most
	}

	/// Goes the way from `top` to `edits`, for the leaves it leads to, and has
	/// all the pages on it read ahead. The nodes go first, a level at a time,
	/// since each says where the next one's pages are.
	pub(super) fn walk<D: Disk>(
		&mut self,
		txn: &Transaction<'_, D>,
		top: Option<&Entry<S::Key>>,
		edits: &[EditOf<S::Key>],
	) -> Result<(), Error> {
		assert!(edits.len() <= self.most, "more edits than there's room for");
		self.nodes.clear();
		self.leaves.clear();
		(self.past, self.window) = (0, 0..0);
		// (If the tree is one leaf, or none, there's nothing to do ahead.)
		if let Some(top) = top.filter(|top| top.is_node && !edits.is_empty()) {
			self.nodes.push_back(Found {
				page: top.page,
				base: top.base,
				height: top.height,
				edit: 0,
			});
		}
		while !self.nodes.is_empty() {
			let level = self.nodes.make_contiguous();
			read_ahead(txn, level);
			for _ in 0..level.len() {
				let Some(node) = self.nodes.pop_front() else {
					break;
				};
				let mut next = node.edit as usize;
				for entry in txn.node(&node.entry(true))?.as_slice() {
					next += edits[next..].partition_point(|e| e.position < entry.base);
					let last = end(entry.base, entry.height);
					if edits.get(next).is_none_or(|e| e.position >= last) {
						continue;
					}
					let found = Found {
						page: entry.page,
						base: entry.base,
						height: entry.height,
						edit: next as u32,
					};
					match entry.is_node {
						true => self.nodes.push_back(found),
						false => self.leaves.push(found),
					}
				}
			}
		}
		read_ahead(txn, &mut self.leaves);
		Ok(())
	}

	/// What `leaf` will be after its edits, if it was made. `update` asks for
	/// each it changes, by position: if this one is past the window, it and
	/// those after it are made first.
	pub(super) fn take<D: Disk>(
		&mut self,
		leaf: &Entry<S::Key>,
		work: &Work<'_, '_, D, S>,
	) -> Option<&Made<S>> {
		// (Past those taken, and those it did itself, which aren't asked for.)
		let before = |found: &&Found<S::Key>| found.base < leaf.base;
		self.past += self.leaves[self.past..].iter().take_while(before).count();
		let found = self.leaves.get(self.past)?;
		if found.page != leaf.page {
			return None;
		}
		if !self.window.contains(&self.past) {
			self.make(work);
		}
		let made = &self.made[self.past - self.window.start];
		#[cfg(test)]
		{
			self.taken += usize::from(made.done);
		}
		made.done.then_some(made)
	}

	/// Makes the next window of leaves, on threads.
	fn make<D: Disk>(&mut self, work: &Work<'_, '_, D, S>) {
		let to = self.leaves.len().min(self.past + WINDOW);
		self.window = self.past..to;
		#[cfg(test)]
		{
			self.windows += 1;
		}
		let leaves = &self.leaves[self.window.clone()];
		par::chunks(&mut self.made[..leaves.len()], 1, LEAST, |from, part| {
			for (made, leaf) in part.iter_mut().zip(&leaves[from..]) {
				made.done = made.make(leaf, work).is_ok();
			}
		});
	}
}

impl<K: super::Key> Found<K> {
	/// As what's above it has it, but for its hash.
	fn entry(&self, is_node: bool) -> Entry<K> {
		Entry {
			base: self.base,
			height: self.height,
			is_node,
			hash: NOTHING,
			page: self.page,
		}
	}
}

/// Has these pages read, in the order they're in the file, and leaves them by
/// position.
fn read_ahead<D: Disk, K: super::Key>(txn: &Transaction<'_, D>, found: &mut [Found<K>]) {
	found.sort_unstable_by_key(|found| found.page.offset());
	for lot in found.chunks(LOT) {
		let mut pages = [lot[0].page; LOT];
		for (page, found) in pages.iter_mut().zip(lot) {
			*page = found.page;
		}
		txn.read_ahead(&pages[..lot.len()]);
	}
	found.sort_unstable_by_key(|found| found.base);
}

impl<S: Shape> Made<S> {
	/// Makes what `leaf` will be. (If it will have more than a leaf can, that's
	/// for nothing: `update` splits it, and doesn't ask for this.)
	fn make<D: Disk>(
		&mut self,
		leaf: &Found<S::Key>,
		work: &Work<'_, '_, D, S>,
	) -> Result<(), Error> {
		let (base, height) = (leaf.base, leaf.height);
		let had = work.txn.leaf::<S>(&leaf.entry(false))?;
		let edits = &work.edits[leaf.edit as usize..];
		let (edits, _) = split(edits, end(base, height), |e| e.position);
		let mut left = no_records::<S>();
		self.gone.clear();
		edited::<S>(
			had.as_slice(),
			(edits, work.values),
			&mut left,
			&mut |_, value| {
				self.gone.push(*value);
				Ok(())
			},
		)?;
		let left = left.as_slice();
		self.len = put_page::<S>(base, height, left, &mut self.page);
		if self.len > 0 {
			self.sum = page_checksum(self.page());
			self.hash = work.empty.hash_records(base, height, left);
		}
		Ok(())
	}

	pub(super) fn gone(&self) -> &[S::Value] {
		self.gone.as_slice()
	}

	/// Its new page: nothing if no value is left.
	pub(super) fn page(&self) -> &[u8] {
		&self.page[..self.len]
	}

	pub(super) fn sum(&self) -> [u8; 8] {
		self.sum
	}

	pub(super) fn hash(&self) -> Hash {
		self.hash
	}
}
