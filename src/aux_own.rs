//! Our miner's leaves (`own_leaves.dat`): what the blocks it makes commit to
//! in their headers' `aux` ([`crate::aux_tree`]). See `docs/aux-leaves.md`.
//!
//! Each leaf has a value, a place, a kind and a switch:
//!
//! - **Standing**, at a position: in every block made while it's on.
//! - **Once**, at a position or anywhere under a subtree: in every block
//!   made while it's on, until a block of ours that has it is the chain's;
//!   if that block is undone, it's in the blocks made again.
//!
//! The once leaves under a subtree are laid out anew for each block, in
//! the order they were given, at one depth: as deep under it as they need,
//! one at the subtree itself.
//!
//! What the blocks commit to is the root of the leaves that are on
//! ([`Mine::root`]), laid out each time something changes, not for each
//! block: so a job is made without allocating. The layout before is kept
//! too, for a block made of it as it changed.

use crate::aux_tree::{self, Leaf, MAX_DEPTH, Position};
use crate::domain::Hash;
use crate::error::{Code, Error};
use crate::platform;
use std::fs;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};

/// The file's name, in the data dir.
pub const FILE: &str = "own_leaves.dat";
const VERSION: u8 = 1;
const ENTRY: usize = 32 + 1 + 1 + 4 + 1 + 1 + 1 + 4 + 32 + 1 + 4;

/// Where a leaf goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
	At(Position),
	/// Anywhere under the subtree: once leaves alone.
	Under(Position),
}

impl Place {
	fn position(self) -> Position {
		match self {
			Self::At(at) | Self::Under(at) => at,
		}
	}
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
	Standing,
	Once,
}

/// A block of ours that had a once leaf: its height and id, and where in
/// it the leaf was.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Went {
	pub height: u32,
	pub id: Hash,
	pub at: Position,
}

/// One of our leaves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Own {
	pub value: Hash,
	pub place: Place,
	pub kind: Kind,
	pub on: bool,
	pub went: Option<Went>,
}

impl Own {
	fn standing(at: Position, value: Hash) -> Self {
		Self {
			value,
			place: Place::At(at),
			kind: Kind::Standing,
			on: true,
			went: None,
		}
	}

	/// Whether the blocks made now have it.
	pub fn is_in(&self) -> bool {
		self.on && self.went.is_none()
	}
}

/// Which of our leaves a command is of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Which {
	At(Position),
	Value(Hash),
}

/// Why a leaf can't be had.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
	/// Its place is on another's path, or another's is on its.
	Overlaps(Position),
	/// Its subtree has no room for another.
	Full(Position),
	/// It's had already.
	Known,
	/// There's no such leaf.
	Unknown,
}

/// Our miner's leaves, and their layout.
pub struct Mine {
	path: PathBuf,
	tmp: PathBuf,
	leaves: Vec<Own>,
	/// The leaves of the blocks made now, each with the one of ours it is.
	layout: Vec<(Leaf, usize)>,
	root: Hash,
	before: Option<(Hash, Vec<(Leaf, usize)>)>,
}

fn io_error(e: &io::Error) -> Error {
	Error::new(Code::UnknownIOError {
		kind: e.kind(),
		errno: e.raw_os_error(),
	})
}

/// The BLAKE3 hash of the file at `path`, plain, as `b3sum` gives it: read
/// a piece at a time. Allocates.
pub fn file_hash(path: &Path) -> io::Result<Hash> {
	let mut file = fs::File::open(path)?;
	let mut hasher = crate::blake3::Hasher::new();
	let mut piece = vec![0; 1 << 16];
	loop {
		match file.read(&mut piece)? {
			0 => return Ok(hasher.finalize()),
			n => {
				hasher.update(&piece[..n]);
			}
		}
	}
}

/// How deep under a subtree `count` leaves go: as few levels as have room.
fn levels(count: usize) -> u8 {
	(usize::BITS - count.saturating_sub(1).leading_zeros()) as u8
}

impl Mine {
	/// The leaves kept in `dir`: none if nothing's kept. Allocates.
	pub fn open(dir: &Path) -> Result<Self, Error> {
		let mut mine = Self {
			path: dir.join(FILE),
			tmp: dir.join(format!("{FILE}.tmp")),
			leaves: Vec::new(),
			layout: Vec::new(),
			root: [0; 32],
			before: None,
		};
		if platform::exists(&mine.path) {
			let bytes = fs::read(&mine.path).map_err(|e| io_error(&e))?;
			mine.leaves = decode(&bytes).ok_or(Error::new(Code::OwnLeavesCorrupt))?;
		}
		mine.lay_out();
		mine.before = None;
		Ok(mine)
	}

	pub fn leaves(&self) -> &[Own] {
		&self.leaves
	}

	/// What the blocks made now commit to.
	pub fn root(&self) -> Hash {
		self.root
	}

	/// The leaves of the blocks made now.
	pub fn layout(&self) -> impl Iterator<Item = &Leaf> {
		self.layout.iter().map(|(leaf, _)| leaf)
	}

	/// Whether one of our leaves, on or off, that isn't in a block for good
	/// has the value `value`.
	pub fn names(&self, value: &Hash) -> bool {
		(self.leaves.iter()).any(|own| own.value == *value && own.went.is_none())
	}

	/// Adds `own`, kept, if it can be had. Allocates.
	pub fn add(&mut self, own: Own) -> Result<Result<(), Refusal>, Error> {
		if let Err(refusal) = self.fits(&own) {
			return Ok(Err(refusal));
		}
		self.leaves.push(own);
		self.changed()?;
		Ok(Ok(()))
	}

	fn fits(&self, own: &Own) -> Result<(), Refusal> {
		let at = own.place.position();
		for other in &self.leaves {
			let theirs = other.place.position();
			match (own.place, other.place) {
				_ if other.value == own.value && theirs == at => return Err(Refusal::Known),
				// Under the same subtree: laid out together.
				(Place::Under(_), Place::Under(_)) if theirs == at => {}
				_ if at.overlaps(theirs) => return Err(Refusal::Overlaps(theirs)),
				_ => {}
			}
		}
		if let Place::Under(under) = own.place {
			let count = 1 + self.leaves.iter().filter(|o| o.place == own.place).count();
			if under.depth + levels(count) > MAX_DEPTH {
				return Err(Refusal::Full(under));
			}
		}
		Ok(())
	}

	/// The standing leaf at `at`, if there's one: its index.
	fn standing(&self, at: Position) -> Option<usize> {
		(self.leaves.iter())
			.position(|own| own.kind == Kind::Standing && own.place == Place::At(at))
	}

	/// Whether [`Mine::publish`] can have a leaf at `at`.
	pub fn may_publish(&self, at: Position) -> Result<(), Refusal> {
		match self.standing(at) {
			Some(_) => Ok(()),
			None => self.fits(&Own::standing(at, [0; 32])),
		}
	}

	/// The standing leaf at `at` is `value`, on, kept: in place of the one
	/// there, which is given back, if there's one. Allocates.
	pub fn publish(
		&mut self,
		at: Position,
		value: Hash,
	) -> Result<Result<Option<Hash>, Refusal>, Error> {
		let Some(k) = self.standing(at) else {
			return Ok(self.add(Own::standing(at, value))?.map(|()| None));
		};
		let was = std::mem::replace(&mut self.leaves[k].value, value);
		self.leaves[k].on = true;
		self.changed()?;
		Ok(Ok(Some(was)))
	}

	/// Lets go of the once leaves in blocks below `horizon`, which no reorg
	/// undoes, that `done` says there's no more to do for. Allocates only
	/// if there are any.
	pub fn settle(
		&mut self,
		horizon: u32,
		done: impl Fn(&Hash) -> bool,
	) -> Result<Vec<Hash>, Error> {
		let over = |own: &Own| own.went.is_some_and(|w| w.height < horizon) && done(&own.value);
		let gone: Vec<Hash> = (self.leaves.iter())
			.filter(|own| over(own))
			.map(|own| own.value)
			.collect();
		if !gone.is_empty() {
			self.leaves.retain(|own| !over(own));
			self.changed()?;
		}
		Ok(gone)
	}

	/// The index of the leaf `which` is.
	fn find(&self, which: Which) -> Option<usize> {
		self.leaves.iter().position(|own| match which {
			Which::At(at) => own.place == Place::At(at),
			Which::Value(value) => own.value == value,
		})
	}

	/// Switches the leaf `which` on or off, kept. Allocates.
	pub fn switch(&mut self, which: Which, on: bool) -> Result<Result<(), Refusal>, Error> {
		let Some(k) = self.find(which) else {
			return Ok(Err(Refusal::Unknown));
		};
		self.leaves[k].on = on;
		self.changed()?;
		Ok(Ok(()))
	}

	/// Takes the leaf `which` out, kept: a once leaf's cancelled. Allocates.
	pub fn remove(&mut self, which: Which) -> Result<Result<Own, Refusal>, Error> {
		let Some(k) = self.find(which) else {
			return Ok(Err(Refusal::Unknown));
		};
		let own = self.leaves.remove(k);
		self.changed()?;
		Ok(Ok(own))
	}

	/// The block `id` at `height`, ours, committing to `aux`, is the
	/// chain's: its leaves, if they're known; and its once leaves are in a
	/// block now, kept. Allocates.
	pub fn mined(
		&mut self,
		(height, id): (u32, &Hash),
		aux: &Hash,
	) -> Result<Option<Vec<Leaf>>, Error> {
		let layout = match &self.before {
			_ if *aux == self.root => self.layout.clone(),
			Some((root, layout)) if root == aux => layout.clone(),
			_ => return Ok(None),
		};
		let mut went = false;
		for (leaf, k) in &layout {
			// Ours may have changed as the block was made: the leaf may be
			// another's place now, or gone.
			let is = |own: &Own| {
				own.kind == Kind::Once
					&& own.value == leaf.value
					&& own.is_in()
					&& own.place.position().contains(leaf.at)
			};
			let k = match self.leaves.get(*k).is_some_and(is) {
				true => Some(*k),
				false => self.leaves.iter().position(is),
			};
			if let Some(k) = k {
				let own = &mut self.leaves[k];
				own.went = Some(Went {
					height,
					id: *id,
					at: leaf.at,
				});
				went = true;
			}
		}
		if went {
			self.changed()?;
		}
		Ok(Some(layout.into_iter().map(|(leaf, _)| leaf).collect()))
	}

	/// The once leaves whose blocks aren't the chain's now, by `id_at` (the
	/// id of the chain's block at a height), are in the blocks made again,
	/// kept. Allocates only if any are.
	pub fn undone(&mut self, id_at: impl Fn(u32) -> Option<Hash>) -> Result<(), Error> {
		let mut any = false;
		for own in &mut self.leaves {
			if let Some(went) = own.went
				&& id_at(went.height) != Some(went.id)
			{
				own.went = None;
				any = true;
			}
		}
		if any {
			self.changed()?;
		}
		Ok(())
	}

	fn changed(&mut self) -> Result<(), Error> {
		self.lay_out();
		self.save()
	}

	fn lay_out(&mut self) {
		let mut layout: Vec<(Leaf, usize)> = Vec::new();
		let mut placed: Vec<Position> = Vec::new();
		for (k, own) in self.leaves.iter().enumerate() {
			match own.place {
				_ if !own.is_in() => {}
				Place::At(at) => layout.push((
					Leaf {
						at,
						value: own.value,
					},
					k,
				)),
				Place::Under(under) if !placed.contains(&under) => {
					placed.push(under);
					let ins: Vec<usize> = (self.leaves.iter().enumerate())
						.filter(|(_, o)| o.place == own.place && o.is_in())
						.map(|(k, _)| k)
						.collect();
					let levels = levels(ins.len());
					for (j, &k) in ins.iter().enumerate() {
						let at = Position {
							depth: under.depth + levels,
							index: (under.index << levels) | j as u32,
						};
						layout.push((
							Leaf {
								at,
								value: self.leaves[k].value,
							},
							k,
						));
					}
				}
				Place::Under(_) => {}
			}
		}
		layout.sort_by_key(|(leaf, _)| aux_tree::order(leaf.at));
		let leaves: Vec<Leaf> = layout.iter().map(|(leaf, _)| *leaf).collect();
		debug_assert!(aux_tree::is_tree(&leaves));
		let root = aux_tree::root(&leaves);
		if root != self.root {
			let old = std::mem::replace(&mut self.layout, layout);
			self.before = Some((self.root, old));
			self.root = root;
		} else {
			self.layout = layout;
		}
	}

	fn save(&self) -> Result<(), Error> {
		let bytes = encode(&self.leaves);
		let written = platform::create(&self.tmp)
			.and_then(|mut file| file.write_all(&bytes).and_then(|()| file.sync_all()))
			.and_then(|()| platform::rename(&self.tmp, &self.path));
		written.map_err(|e| {
			let _ = fs::remove_file(&self.tmp);
			io_error(&e)
		})
	}
}

fn encode(leaves: &[Own]) -> Vec<u8> {
	let mut out = vec![VERSION];
	out.extend((leaves.len() as u32).to_le_bytes());
	for own in leaves {
		out.extend(own.value);
		let at = own.place.position();
		out.push(u8::from(matches!(own.place, Place::Under(_))));
		out.push(at.depth);
		out.extend(at.index.to_le_bytes());
		out.push(u8::from(own.kind == Kind::Once));
		out.push(u8::from(own.on));
		let went = own.went.unwrap_or(Went {
			height: 0,
			id: [0; 32],
			at: Position::ROOT,
		});
		out.push(u8::from(own.went.is_some()));
		out.extend(went.height.to_le_bytes());
		out.extend(went.id);
		out.push(went.at.depth);
		out.extend(went.at.index.to_le_bytes());
	}
	out
}

fn decode(bytes: &[u8]) -> Option<Vec<Own>> {
	let (&version, rest) = bytes.split_first()?;
	let (count, mut rest) = rest.split_first_chunk::<4>()?;
	let count = u32::from_le_bytes(*count) as usize;
	if version != VERSION || rest.len() != count.checked_mul(ENTRY)? {
		return None;
	}
	let mut leaves = Vec::with_capacity(count);
	let mut take = |n: usize| {
		let (head, tail) = rest.split_at(n);
		rest = tail;
		head
	};
	let u32_of = |bytes: &[u8]| u32::from_le_bytes(bytes.try_into().expect("4"));
	for _ in 0..count {
		let value: Hash = take(32).try_into().expect("32");
		let under = take(1)[0];
		let depth = take(1)[0];
		let at = Position::new(depth, u32_of(take(4)))?;
		let place = match under {
			0 => Place::At(at),
			1 => Place::Under(at),
			_ => return None,
		};
		let kind = match take(1)[0] {
			0 => Kind::Standing,
			1 => Kind::Once,
			_ => return None,
		};
		let on = take(1)[0] == 1;
		let has_went = take(1)[0] == 1;
		let height = u32_of(take(4));
		let id: Hash = take(32).try_into().expect("32");
		let depth = take(1)[0];
		let went_at = Position::new(depth, u32_of(take(4)))?;
		let went = has_went.then_some(Went {
			height,
			id,
			at: went_at,
		});
		leaves.push(Own {
			value,
			place,
			kind,
			on,
			went,
		});
	}
	Some(leaves)
}

#[cfg(test)]
mod tests {
	use super::*;

	fn dir(name: &str) -> PathBuf {
		let dir = std::env::temp_dir().join(format!("tabminer-{name}-{}", std::process::id()));
		let _ = fs::remove_dir_all(&dir);
		fs::create_dir_all(&dir).unwrap();
		dir
	}

	fn at(depth: u8, index: u32) -> Position {
		Position::new(depth, index).unwrap()
	}

	fn own(value: u8, place: Place, kind: Kind) -> Own {
		Own {
			value: [value; 32],
			place,
			kind,
			on: true,
			went: None,
		}
	}

	#[test]
	fn leaves_are_had_on_no_others_path_and_kept() {
		let dir = dir("aux-own-kept");
		let mut mine = Mine::open(&dir).unwrap();
		assert_eq!(mine.root(), [0; 32]);
		let standing = own(1, Place::At(at(4, 0)), Kind::Standing);
		assert_eq!(mine.add(standing).unwrap(), Ok(()));
		let root = mine.root();
		assert_eq!(
			root,
			aux_tree::root(&[Leaf {
				at: at(4, 0),
				value: [1; 32]
			}])
		);
		// On its path, either way, or under the same subtree: refused.
		let deeper = own(2, Place::At(at(8, 3)), Kind::Standing);
		assert_eq!(mine.add(deeper).unwrap(), Err(Refusal::Overlaps(at(4, 0))));
		let above = own(2, Place::Under(at(2, 0)), Kind::Once);
		assert_eq!(mine.add(above).unwrap(), Err(Refusal::Overlaps(at(4, 0))));
		assert_eq!(mine.add(standing).unwrap(), Err(Refusal::Known));
		// Once leaves under a subtree: laid out together, deeper as more.
		for value in 10..13 {
			let once = own(value, Place::Under(at(4, 15)), Kind::Once);
			assert_eq!(mine.add(once).unwrap(), Ok(()));
		}
		let layout: Vec<Leaf> = mine.layout().copied().collect();
		assert_eq!(layout.len(), 4);
		let places: Vec<Position> = layout.iter().map(|leaf| leaf.at).collect();
		assert_eq!(places, [at(4, 0), at(6, 60), at(6, 61), at(6, 62)]);
		assert_eq!(mine.root(), aux_tree::root(&layout));
		// Off: out of the layout, kept; on again, back.
		assert_eq!(mine.switch(Which::At(at(4, 0)), false).unwrap(), Ok(()));
		assert_eq!(mine.layout().count(), 3);
		let off = mine.root();
		assert_eq!(
			mine.switch(Which::Value([9; 32]), false).unwrap(),
			Err(Refusal::Unknown)
		);
		// Kept as it's opened again.
		let again = Mine::open(&dir).unwrap();
		assert_eq!((again.leaves(), again.root()), (mine.leaves(), off));
		assert_eq!(
			mine.remove(Which::Value([11; 32])).unwrap().unwrap().value,
			[11; 32]
		);
		let places: Vec<Position> = mine.layout().map(|leaf| leaf.at).collect();
		assert_eq!(places, [at(5, 30), at(5, 31)]);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_once_leaf_goes_into_one_block_of_ours_and_back_if_its_undone() {
		let dir = dir("aux-own-once");
		let mut mine = Mine::open(&dir).unwrap();
		let standing = own(1, Place::At(at(4, 0)), Kind::Standing);
		let once = own(2, Place::Under(at(4, 15)), Kind::Once);
		mine.add(standing).unwrap().unwrap();
		mine.add(once).unwrap().unwrap();
		let with = mine.root();
		let leaves = mine.mined((7, &[7; 32]), &with).unwrap().unwrap();
		assert_eq!(leaves.len(), 2);
		// It's in block 7: out of the blocks made now.
		let went = mine.leaves()[1].went.unwrap();
		assert_eq!((went.height, went.id, went.at), (7, [7; 32], at(4, 15)));
		assert_eq!(mine.layout().count(), 1);
		let without = mine.root();
		// A block made of the layout before, as it changed: still known.
		assert_eq!(
			mine.mined((8, &[8; 32]), &with).unwrap().map(|l| l.len()),
			Some(2)
		);
		assert_eq!(mine.mined((8, &[8; 32]), &[5; 32]).unwrap(), None);
		// Block 7 still the chain's: nothing changes. Undone: back in.
		mine.undone(|height| (height == 7).then_some([7; 32]))
			.unwrap();
		assert_eq!(mine.root(), without);
		mine.undone(|_| None).unwrap();
		assert_eq!(mine.root(), with);
		assert!(mine.leaves()[1].went.is_none());
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_block_made_as_ours_changed_is_taken_for_what_it_has() {
		let dir = dir("aux-own-changed");
		let mut mine = Mine::open(&dir).unwrap();
		let at = |depth, index| Position::new(depth, index).unwrap();
		let once = |value: u8| Own {
			value: [value; 32],
			place: Place::Under(at(4, 15)),
			kind: Kind::Once,
			on: true,
			went: None,
		};
		assert_eq!(mine.publish(at(4, 0), [1; 32]).unwrap(), Ok(None));
		mine.add(once(2)).unwrap().unwrap();
		mine.add(once(3)).unwrap().unwrap();
		// A block is being made of these, as the first goes: the last's
		// index is past the end now, and it's still seen to have gone in.
		let aux = mine.root();
		mine.remove(Which::At(at(4, 0))).unwrap().unwrap();
		let leaves = mine.mined((5, &[9; 32]), &aux).unwrap().unwrap();
		assert_eq!(leaves.len(), 3);
		assert!(mine.leaves().iter().all(|own| own.went.is_some()));
		// Settled below the horizon, once there's no more to do.
		assert_eq!(mine.settle(5, |_| true).unwrap(), Vec::<Hash>::new());
		assert_eq!(mine.settle(6, |v| v[0] == 2).unwrap(), [[2; 32]]);
		assert_eq!(mine.leaves().len(), 1);
		// Published in place of another; not on another's path.
		assert_eq!(mine.publish(at(4, 0), [1; 32]).unwrap(), Ok(None));
		mine.switch(Which::At(at(4, 0)), false).unwrap().unwrap();
		assert_eq!(mine.publish(at(4, 0), [4; 32]).unwrap(), Ok(Some([1; 32])));
		assert_eq!(mine.layout().count(), 1);
		let over = Refusal::Overlaps(at(4, 0));
		assert_eq!(mine.may_publish(at(3, 0)), Err(over));
		assert_eq!(mine.publish(at(5, 1), [5; 32]).unwrap(), Err(over));
		assert_eq!(mine.may_publish(at(4, 0)), Ok(()));
		std::fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_files_value_is_its_plain_blake3_hash() {
		let dir = dir("aux-own-file");
		let path = dir.join("stamp.txt");
		fs::write(&path, b"abc").unwrap();
		// BLAKE3's own test vector for "abc".
		let expected = "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85";
		let hex: String = file_hash(&path)
			.unwrap()
			.iter()
			.map(|b| format!("{b:02x}"))
			.collect();
		assert_eq!(hex, expected);
		assert!(file_hash(&dir.join("none")).is_err());
		fs::remove_dir_all(&dir).unwrap();
	}
}
