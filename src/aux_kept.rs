//! The answers for blocks' aux trees that a node holds (`leaves.dat`), to
//! serve (`GET_LEAVES`) and to show: those of the blocks its miner made,
//! all of them; and those it fetched, as they came, by `aux get` or under
//! a follow rule. An answer may be held for each of those at once: it's
//! let go of when none holds it any more. See `docs/aux-leaves.md`.
//!
//! # The file
//!
//! Records of [`RECORD`] bytes, each in a slot of its own: whether it's
//! used (1 byte), a check (8, of the rest), the block's id (32) and height
//! (4, little-endian), the position (depth 1, index 4), why it's held (1,
//! a bit for each [`Why`]), the height it's held to under a follow rule
//! (4), the answer's length (2) and the answer
//! ([`aux_tree::Answer::write`]), padded. A record cut short, or whose check fails, is let go of as the
//! file is opened: nothing here is the chain's, and what's lost can be
//! fetched again. A slot let go of is used again.
//!
//! What's held of a followed block's stamps is apart, a file a block
//! ([`crate::aux_run`]): there may be thousands of answers to each. They're
//! found here as the rest are.
//!
//! # In memory
//!
//! An entry for each record, in the order of the block's id and the
//! position: so an answer is found without reading, and read into room
//! made at the start. And each record by its position and the hash of
//! what's there, which says what the answer is whatever the block: so a
//! subtree held of one block is never fetched again for another
//! ([`Kept::answer_like`]).

use crate::aux_run::Runs;
use crate::aux_tree::{ANSWER_BYTES, Answer, Leaf, Position, STEP};
use crate::domain::Hash;
use crate::error::{Code, Error};
use crate::platform;
use std::fs::File;
use std::io;
use std::path::Path;

/// The file's name, in the data dir. (Not `aux`: Windows keeps that name for
/// a device, whatever follows it.)
pub const FILE: &str = "leaves.dat";

/// A record's bytes.
pub const RECORD: usize = 1 + 8 + 32 + 4 + 1 + 4 + 1 + 4 + 2 + ANSWER_BYTES;
const HEAD: usize = RECORD - ANSWER_BYTES;

/// Why a block's answers are held: each a bit of a record's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Why {
	/// Its block is ours: held as long as the block is.
	Mined = 1,
	/// Fetched, by `aux get`: held until let go of (`aux drop`).
	Fetched = 2,
	/// Fetched under a follow rule: held to a height, the block's and the
	/// rule's `keep` ([`FOREVER`] if that's 0).
	Followed = 4,
}

/// Every reason's bit.
const WHYS: u8 = 7;
/// Held under a follow rule for good.
pub const FOREVER: u32 = u32::MAX;

#[derive(Clone, Copy, Debug)]
struct Entry {
	id: Hash,
	at: Position,
	height: u32,
	/// A bit for each [`Why`] it's held for.
	whys: u8,
	/// Followed: the height it's held to.
	until: u32,
	slot: u32,
	/// The leaves the answer has.
	leaves: u8,
	/// The hash of what's at `at`.
	hash: Hash,
}

impl Entry {
	fn key(&self) -> (Hash, Position) {
		(self.id, self.at)
	}
}

/// What's held of a block: for `aux list`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Held {
	pub id: Hash,
	pub height: u32,
	/// A bit for each [`Why`] any answer is held for.
	pub whys: u8,
	/// Followed: the height the last is held to.
	pub until: u32,
	pub answers: usize,
	pub leaves: usize,
	/// On disk.
	pub bytes: usize,
}

impl Held {
	/// Whether any answer is held for `why`.
	pub fn is(&self, why: Why) -> bool {
		self.whys & why as u8 != 0
	}
}

/// The answers held. Allocates only as answers are put and let go of.
pub struct Kept {
	file: File,
	entries: Vec<Entry>,
	/// Each entry's position, hash and block, in that order.
	like: Vec<(Position, Hash, Hash)>,
	free: Vec<u32>,
	slots: u32,
	record: Box<[u8; RECORD]>,
	runs: Runs,
}

fn io_error(e: &io::Error) -> Error {
	Error::new(Code::UnknownIOError {
		kind: e.kind(),
		errno: e.raw_os_error(),
	})
}

/// A record's check: of all of it after the check.
fn check_of(record: &[u8; RECORD]) -> [u8; 8] {
	let hash = crate::blake3::hash(&record[9..]);
	hash[..8].try_into().expect("8")
}

impl Kept {
	/// What's held in the file at `path`, made if there isn't one.
	/// Allocates: made once.
	pub fn open(path: &Path) -> Result<Self, Error> {
		let file = match platform::exists(path) {
			true => platform::open_read_write(path),
			false => platform::create(path)
				.and_then(|file| file.sync_all().map(|()| file))
				.and_then(|_| platform::open_read_write(path)),
		}
		.map_err(|e| io_error(&e))?;
		let len = file.metadata().map_err(|e| io_error(&e))?.len();
		let mut kept = Self {
			file,
			entries: Vec::new(),
			like: Vec::new(),
			free: Vec::new(),
			slots: (len / RECORD as u64) as u32,
			record: Box::new([0; RECORD]),
			runs: Runs::open(path.parent().expect("in a directory"))?,
		};
		for slot in 0..kept.slots {
			match kept.read_slot(slot)? {
				Some(entry) => kept.entries.push(entry),
				None => kept.free.push(slot),
			}
		}
		kept.entries.sort_by_key(Entry::key);
		kept.entries.dedup_by_key(|entry| entry.key());
		kept.like = kept
			.entries
			.iter()
			.map(|entry| (entry.at, entry.hash, entry.id))
			.collect();
		kept.like.sort();
		kept.free.reverse();
		Ok(kept)
	}

	/// The record in `slot`, read into room: its entry, if it's one.
	fn read_slot(&mut self, slot: u32) -> Result<Option<Entry>, Error> {
		let offset = u64::from(slot) * RECORD as u64;
		let record = &mut *self.record;
		platform::read_exact_at(&self.file, record, offset).map_err(|e| io_error(&e))?;
		if record[0] != 1 || record[1..9] != check_of(record) {
			return Ok(None);
		}
		let id: Hash = record[9..41].try_into().expect("32");
		let height = u32::from_le_bytes(record[41..45].try_into().expect("4"));
		let index = u32::from_le_bytes(record[46..50].try_into().expect("4"));
		let whys = record[50];
		let until = u32::from_le_bytes(record[51..55].try_into().expect("4"));
		let Some(at) = Position::new(record[45], index).filter(|_| whys != 0 && whys & !WHYS == 0)
		else {
			return Ok(None);
		};
		let len = usize::from(u16::from_le_bytes([record[55], record[56]]));
		let answer = (len <= ANSWER_BYTES).then(|| Answer::read(&record[HEAD..HEAD + len]));
		let Some(Some(answer)) = answer else {
			return Ok(None);
		};
		Ok(Some(Entry {
			id,
			at,
			height,
			whys,
			until,
			slot,
			leaves: answer.leaves().len() as u8,
			hash: answer.hash_at(at, at).unwrap_or([0; 32]),
		}))
	}

	fn find(&self, id: &Hash, at: Position) -> Result<usize, usize> {
		self.entries
			.binary_search_by(|entry| entry.key().cmp(&(*id, at)))
	}

	/// The answer for `at` of the block `id` held whole, read: none if it
	/// isn't. Allocates nothing.
	fn read(&mut self, id: &Hash, at: Position) -> Result<Option<Answer>, Error> {
		let Ok(k) = self.find(id, at) else {
			return self.runs.answer(id, at);
		};
		let slot = self.entries[k].slot;
		if self.read_slot(slot)?.is_none() {
			return Ok(None);
		}
		let len = usize::from(u16::from_le_bytes([self.record[55], self.record[56]]));
		Ok(Answer::read(&self.record[HEAD..HEAD + len]))
	}

	/// The answer for `at` of the block `id`: held as it is, or made of the
	/// leaves of one held above it. Allocates nothing.
	pub fn answer(&mut self, id: &Hash, at: Position) -> Result<Option<Answer>, Error> {
		if let Some(answer) = self.read(id, at)? {
			return Ok(Some(answer));
		}
		let mut depth = at.depth;
		while depth >= STEP {
			depth -= STEP;
			if let Some(above) = self.read(id, at.above(depth))?
				&& above.hashes.is_none()
			{
				return Ok(Some(Answer::of(above.leaves(), at)));
			}
		}
		Ok(None)
	}

	/// What's held under a rule of the block `id` at `height` from now on,
	/// to the height `until`, is to be a run of its own, until it's finished
	/// or given up ([`Kept::finish_run`]). False, and nothing done, if it's
	/// held so already.
	pub fn begin_run(&mut self, (id, height): (&Hash, u32), until: u32) -> bool {
		let mut held = self.runs.held().iter();
		if held.any(|run| run.id == *id && run.until >= until) {
			return false;
		}
		self.runs.begin((id, height), until);
		true
	}

	/// Whether a run of the block `id` is held: all of its stamps that are
	/// ever to be.
	pub fn has_run(&self, id: &Hash) -> bool {
		self.runs.held().iter().any(|run| run.id == *id)
	}

	/// The run being taken, if there's one, is held, if it's `whole`, or as
	/// much of it as there's to be; or else let go of. Allocates.
	pub fn finish_run(&mut self, whole: bool) -> Result<(), Error> {
		match whole {
			true => self.runs.finish(),
			false => {
				self.runs.give_up();
				Ok(())
			}
		}
	}

	/// Holds `answer`, for `at` of the block `id` at `height`, checked, for
	/// `why`: if that's [`Why::Followed`], to the height `until`. One held
	/// already is held for this too. Allocates.
	pub fn put(
		&mut self,
		(id, height): (&Hash, u32),
		at: Position,
		(why, until): (Why, u32),
		answer: &Answer,
	) -> Result<(), Error> {
		if why == Why::Followed && self.runs.is_open(id) {
			self.runs.put(at, answer);
			return Ok(());
		}
		let until = match why {
			Why::Followed => until,
			_ => 0,
		};
		let k = match self.find(id, at) {
			Ok(k) => {
				let entry = self.entries[k];
				let whys = entry.whys | why as u8;
				let until = entry.until.max(until);
				if (whys, until) != (entry.whys, entry.until) {
					// What's held stays: it's the same, or as good.
					let Some(held) = self.read(id, at)? else {
						return Ok(());
					};
					self.write(entry.slot, (id, height), at, (whys, until), &held)?;
					(self.entries[k].whys, self.entries[k].until) = (whys, until);
				}
				return Ok(());
			}
			Err(k) => k,
		};
		let slot = self.free.pop().unwrap_or_else(|| {
			self.slots += 1;
			self.slots - 1
		});
		self.write(slot, (id, height), at, (why as u8, until), answer)?;
		let entry = Entry {
			id: *id,
			at,
			height,
			whys: why as u8,
			until,
			slot,
			leaves: answer.leaves().len() as u8,
			hash: answer.hash_at(at, at).unwrap_or([0; 32]),
		};
		self.entries.insert(k, entry);
		let key = (at, entry.hash, *id);
		let j = self.like.binary_search(&key).unwrap_or_else(|j| j);
		self.like.insert(j, key);
		Ok(())
	}

	fn write(
		&mut self,
		slot: u32,
		(id, height): (&Hash, u32),
		at: Position,
		(whys, until): (u8, u32),
		answer: &Answer,
	) -> Result<(), Error> {
		let record = &mut *self.record;
		record.fill(0);
		record[0] = 1;
		record[9..41].copy_from_slice(id);
		record[41..45].copy_from_slice(&height.to_le_bytes());
		record[45] = at.depth;
		record[46..50].copy_from_slice(&at.index.to_le_bytes());
		record[50] = whys;
		record[51..55].copy_from_slice(&until.to_le_bytes());
		let len = answer.write(&mut record[HEAD..]);
		record[55..57].copy_from_slice(&(len as u16).to_le_bytes());
		let check = check_of(record);
		record[1..9].copy_from_slice(&check);
		let offset = u64::from(slot) * RECORD as u64;
		platform::write_all_at(&self.file, record, offset).map_err(|e| io_error(&e))
	}

	/// Holds the answers of the block `id` no longer for `why`: how many
	/// were. Those held for nothing else are let go of.
	pub fn drop_block(&mut self, id: &Hash, why: Why) -> Result<usize, Error> {
		self.clear_where(why, |entry| entry.id == *id)
	}

	/// Holds no longer those of the blocks our miner made below `horizon`,
	/// whose blocks are gone from the store; nor those followed to a height
	/// below `tip`. How many are let go of.
	pub fn expire(&mut self, horizon: u32, tip: u32) -> Result<usize, Error> {
		let before = self.entries.len();
		self.clear_where(Why::Mined, |entry| entry.height < horizon)?;
		self.clear_where(Why::Followed, |entry| entry.until < tip)?;
		Ok(before - self.entries.len() + self.runs.expire(tip)?)
	}

	/// Holds no longer for `why` those that `gone` says: how many were.
	fn clear_where(&mut self, why: Why, gone: impl Fn(&Entry) -> bool) -> Result<usize, Error> {
		let bit = why as u8;
		let mut cleared = 0;
		let mut k = 0;
		while k < self.entries.len() {
			let entry = self.entries[k];
			if entry.whys & bit == 0 || !gone(&entry) {
				k += 1;
				continue;
			}
			cleared += 1;
			let whys = entry.whys & !bit;
			if whys != 0 {
				let until = if why == Why::Followed { 0 } else { entry.until };
				if let Some(held) = self.read(&entry.id, entry.at)? {
					self.write(
						entry.slot,
						(&entry.id, entry.height),
						entry.at,
						(whys, until),
						&held,
					)?;
				}
				(self.entries[k].whys, self.entries[k].until) = (whys, until);
				k += 1;
				continue;
			}
			self.entries.remove(k);
			if let Ok(j) = self.like.binary_search(&(entry.at, entry.hash, entry.id)) {
				self.like.remove(j);
			}
			let offset = u64::from(entry.slot) * RECORD as u64;
			platform::write_all_at(&self.file, &[0], offset).map_err(|e| io_error(&e))?;
			self.free.push(entry.slot);
		}
		Ok(cleared)
	}

	/// The answer for `at` whose hash is `hash`, of any block it's held of:
	/// the same, whatever the block. Allocates nothing.
	pub fn answer_like(&mut self, at: Position, hash: &Hash) -> Result<Option<Answer>, Error> {
		let k = self
			.like
			.partition_point(|(pos, h, _)| (*pos, *h) < (at, *hash));
		match self.like.get(k) {
			Some(&(pos, h, id)) if pos == at && h == *hash => self.read(&id, at),
			_ => self.runs.answer_like(at, hash),
		}
	}

	/// Whether anything is held of the block `id`.
	pub fn holds(&self, id: &Hash) -> bool {
		let k = self.entries.partition_point(|entry| entry.id < *id);
		self.entries.get(k).is_some_and(|entry| entry.id == *id) || self.runs.holds(id)
	}

	/// What's held, block by block: for `aux list`. Allocates.
	pub fn held(&self) -> Vec<Held> {
		let mut held: Vec<Held> = Vec::new();
		for entry in &self.entries {
			match held.last_mut() {
				Some(last) if last.id == entry.id => {
					last.answers += 1;
					last.leaves += usize::from(entry.leaves);
					last.bytes += RECORD;
					last.whys |= entry.whys;
					last.until = last.until.max(entry.until);
				}
				_ => held.push(Held {
					id: entry.id,
					height: entry.height,
					whys: entry.whys,
					until: entry.until,
					answers: 1,
					leaves: usize::from(entry.leaves),
					bytes: RECORD,
				}),
			}
		}
		// (A block of ours that's followed too is there twice: for each.)
		held.extend(self.runs.held().iter().map(|run| Held {
			id: run.id,
			height: run.height,
			whys: Why::Followed as u8,
			until: run.until,
			answers: run.answers as usize,
			leaves: run.leaves as usize,
			bytes: run.bytes as usize,
		}));
		held.sort_by_key(|held| (held.height, held.id));
		held
	}

	/// The leaves held of the block `id`, in order. Allocates.
	pub fn leaves(&mut self, id: &Hash) -> Result<Vec<Leaf>, Error> {
		let k = self.entries.partition_point(|entry| entry.id < *id);
		let ats: Vec<Position> = (self.entries[k..].iter())
			.take_while(|entry| entry.id == *id)
			.map(|entry| entry.at)
			.collect();
		let mut leaves = Vec::new();
		for at in ats {
			if let Some(answer) = self.read(id, at)? {
				leaves.extend_from_slice(answer.leaves());
			}
		}
		(self.runs).each(id, |_, answer| leaves.extend_from_slice(answer.leaves()))?;
		crate::aux_tree::sort(&mut leaves);
		leaves.dedup();
		Ok(leaves)
	}

	/// Where the leaf of `value` under [`crate::stamp::BRANCH`] is in the
	/// block `id`, if it's held. Allocates.
	pub fn leaf_of(&mut self, id: &Hash, value: &Hash) -> Result<Option<Position>, Error> {
		let leaves = self.leaves(id)?;
		let branch = crate::stamp::BRANCH;
		let mut under = leaves.iter().filter(|leaf| branch.contains(leaf.at));
		Ok(under.find(|leaf| leaf.value == *value).map(|leaf| leaf.at))
	}

	/// The value at `at` of the block `id`, and the hashes beside its path
	/// from its level up: its proof, if what's held has it. Allocates.
	pub fn proof(&mut self, id: &Hash, at: Position) -> Result<Option<(Hash, Vec<Hash>)>, Error> {
		let Some(value) = self.value(id, at)? else {
			return Ok(None);
		};
		let mut beside = Vec::with_capacity(usize::from(at.depth));
		for depth in (1..=at.depth).rev() {
			let Some(hash) = self.hash_of(id, at.above(depth).sibling())? else {
				return Ok(None);
			};
			beside.push(hash);
		}
		Ok(Some((value, beside)))
	}

	/// The value of the leaf at `at` of the block `id`, if it's held.
	fn value(&mut self, id: &Hash, at: Position) -> Result<Option<Hash>, Error> {
		for depth in (0..=at.depth)
			.rev()
			.filter(|depth| depth.is_multiple_of(STEP))
		{
			if let Some(answer) = self.read(id, at.above(depth))?
				&& let Some(leaf) = answer.leaves().iter().find(|leaf| leaf.at == at)
			{
				return Ok(Some(leaf.value));
			}
		}
		Ok(None)
	}

	/// The hash of `pos` of the block `id`, if an answer held has it.
	pub fn hash_of(&mut self, id: &Hash, pos: Position) -> Result<Option<Hash>, Error> {
		for depth in (0..=pos.depth)
			.rev()
			.filter(|depth| depth.is_multiple_of(STEP))
		{
			let at = pos.above(depth);
			if let Some(answer) = self.read(id, at)?
				&& let Some(hash) = answer.hash_at(at, pos)
			{
				return Ok(Some(hash));
			}
		}
		Ok(None)
	}

	/// Holds every answer of `leaves`, a tree, as those of the block `id` at
	/// `height` that our miner made. Allocates.
	pub fn put_tree(&mut self, (id, height): (&Hash, u32), leaves: &[Leaf]) -> Result<(), Error> {
		let mut next = vec![Position::ROOT];
		while let Some(at) = next.pop() {
			let answer = Answer::of(leaves, at);
			self.put((id, height), at, (Why::Mined, 0), &answer)?;
			next.extend(answer.below(at).map(|(pos, _)| pos));
		}
		Ok(())
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::aux_tree::{self, root, verify};

	fn dir(name: &str) -> std::path::PathBuf {
		let dir = std::env::temp_dir().join(format!("tabminer-{name}-{}", std::process::id()));
		let _ = std::fs::remove_dir_all(&dir);
		std::fs::create_dir_all(&dir).unwrap();
		dir
	}

	fn leaf(depth: u8, index: u32, value: u8) -> Leaf {
		Leaf {
			at: Position::new(depth, index).unwrap(),
			value: [value; 32],
		}
	}

	/// 70 leaves: more than a list, so answers of hashes and lists.
	fn tree() -> Vec<Leaf> {
		let mut leaves = vec![leaf(2, 3, 250)];
		leaves.extend((0..70).map(|k| leaf(16, 0x1200 + k, k as u8)));
		aux_tree::sort(&mut leaves);
		assert!(aux_tree::is_tree(&leaves));
		leaves
	}

	#[test]
	fn a_miners_tree_is_held_and_served_from_any_position() {
		let dir = dir("aux-kept-tree");
		let path = dir.join(FILE);
		let leaves = tree();
		let top = root(&leaves);
		let mut kept = Kept::open(&path).unwrap();
		kept.put_tree((&[7; 32], 5), &leaves).unwrap();
		assert!(kept.holds(&[7; 32]) && !kept.holds(&[6; 32]));
		// Each answer asked for, from the top down, checks.
		let mut next = vec![(Position::ROOT, top)];
		let mut lists = 0;
		while let Some((at, hash)) = next.pop() {
			let answer = kept.answer(&[7; 32], at).unwrap().unwrap();
			assert!(answer.check(at, &hash));
			lists += usize::from(answer.hashes.is_none());
			next.extend(answer.below(at));
		}
		assert!(lists >= 3);
		// Under a list: made of it.
		let deep = Position::new(16, 0x1200).unwrap();
		assert!(kept.read(&[7; 32], deep).unwrap().is_none());
		let answer = kept.answer(&[7; 32], deep).unwrap().unwrap();
		assert_eq!(answer.leaves(), &leaves[..1]);
		assert_eq!(kept.answer(&[6; 32], Position::ROOT).unwrap(), None);
		// Its leaves, and each one's proof.
		assert_eq!(kept.leaves(&[7; 32]).unwrap(), leaves);
		for leaf in [leaves[0], leaves[1], leaves[40]] {
			let (value, beside) = kept.proof(&[7; 32], leaf.at).unwrap().unwrap();
			assert_eq!(value, leaf.value);
			assert!(verify(&value, leaf.at, &beside, &top));
		}
		assert_eq!(
			kept.proof(&[7; 32], Position::new(3, 0).unwrap()).unwrap(),
			None
		);
		// Kept as the file is opened again; let go of once its block is gone.
		let answers = kept.held()[0].answers;
		drop(kept);
		let mut kept = Kept::open(&path).unwrap();
		let held = kept.held();
		assert_eq!(held.len(), 1);
		assert_eq!(
			(held[0].height, held[0].whys, held[0].answers),
			(5, Why::Mined as u8, answers)
		);
		assert_eq!(held[0].leaves, 71);
		assert_eq!(kept.drop_block(&[7; 32], Why::Fetched).unwrap(), 0);
		assert_eq!(kept.expire(5, 100).unwrap(), 0);
		assert_eq!(kept.expire(6, 100).unwrap(), answers);
		assert!(kept.held().is_empty());
		// Its slots are used again.
		kept.put_tree((&[8; 32], 9), &leaves).unwrap();
		let len = std::fs::metadata(&path).unwrap().len();
		assert_eq!(len, (answers * RECORD) as u64);
		std::fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_run_is_held_apart_once_and_to_its_height() {
		let dir = dir("aux-kept-run");
		let mut kept = Kept::open(&dir.join(FILE)).unwrap();
		let leaf = Leaf {
			at: crate::stamp::BRANCH,
			value: [5; 32],
		};
		let (id, top) = ([1; 32], Answer::of(&[leaf], Position::ROOT));
		let put = |kept: &mut Kept, why| kept.put((&id, 7), Position::ROOT, (why, 9), &top);
		assert!(kept.begin_run((&id, 7), 9));
		assert!(!kept.has_run(&id));
		put(&mut kept, Why::Followed).unwrap();
		kept.finish_run(true).unwrap();
		assert!(kept.has_run(&id) && kept.entries.is_empty());
		assert_eq!(kept.leaves(&id).unwrap(), [leaf]);
		assert_eq!(kept.leaf_of(&id, &[5; 32]).unwrap(), Some(leaf.at));
		assert_eq!(kept.leaf_of(&id, &[6; 32]).unwrap(), None);
		let held = kept.held();
		assert_eq!((held.len(), held[0].until, held[0].leaves), (1, 9, 1));
		// Not again, unless it's to be held for longer.
		assert!(!kept.begin_run((&id, 7), 9) && !kept.begin_run((&id, 7), 8));
		assert!(kept.begin_run((&id, 7), 10));
		// Given up, the one before stands. What's held otherwise is as ever.
		kept.finish_run(false).unwrap();
		assert_eq!(kept.held()[0].until, 9);
		put(&mut kept, Why::Fetched).unwrap();
		assert_eq!(kept.entries.len(), 1);
		kept.expire(0, 9).unwrap();
		assert!(kept.has_run(&id));
		kept.expire(0, 10).unwrap();
		assert!(!kept.has_run(&id) && kept.holds(&id));
		std::fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_fetched_answer_is_held_until_let_go_and_a_damaged_one_is_dropped() {
		let dir = dir("aux-kept-fetched");
		let path = dir.join(FILE);
		let leaves = [leaf(4, 2, 1), leaf(8, 200, 2)];
		let answer = Answer::of(&leaves, Position::ROOT);
		let mut kept = Kept::open(&path).unwrap();
		kept.put((&[1; 32], 3), Position::ROOT, (Why::Fetched, 0), &answer)
			.unwrap();
		kept.put((&[2; 32], 4), Position::ROOT, (Why::Fetched, 0), &answer)
			.unwrap();
		// Held for another reason too as it's mined.
		kept.put((&[2; 32], 4), Position::ROOT, (Why::Mined, 0), &answer)
			.unwrap();
		assert_eq!(kept.held()[1].whys, Why::Mined as u8 | Why::Fetched as u8);
		assert_eq!(kept.leaves(&[1; 32]).unwrap(), leaves);
		// A byte of the first record flipped: dropped as it's opened.
		drop(kept);
		let file = platform::open_read_write(&path).unwrap();
		platform::write_all_at(&file, &[0xff], 100).unwrap();
		drop(file);
		let mut kept = Kept::open(&path).unwrap();
		let held = kept.held();
		assert_eq!(held.len(), 1);
		assert_eq!(held[0].id, [2; 32]);
		// No longer fetched: still mined, so still held.
		assert_eq!(kept.drop_block(&[2; 32], Why::Fetched).unwrap(), 1);
		assert!(kept.holds(&[2; 32]) && kept.held()[0].whys == Why::Mined as u8);
		assert_eq!(kept.drop_block(&[2; 32], Why::Fetched).unwrap(), 0);
		assert_eq!(kept.drop_block(&[2; 32], Why::Mined).unwrap(), 1);
		assert!(!kept.holds(&[2; 32]));
		std::fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn an_answer_held_of_one_block_is_had_for_another_by_its_hash() {
		let dir = dir("aux-kept-like");
		let path = dir.join(FILE);
		let leaves = [leaf(4, 2, 1), leaf(8, 200, 2)];
		let at = Position::new(4, 2).unwrap();
		let answer = Answer::of(&leaves, at);
		let hash = answer.hash_at(at, at).unwrap();
		let mut kept = Kept::open(&path).unwrap();
		assert_eq!(kept.answer_like(at, &hash).unwrap(), None);
		kept.put((&[1; 32], 3), at, (Why::Fetched, 0), &answer)
			.unwrap();
		assert_eq!(kept.answer_like(at, &hash).unwrap(), Some(answer));
		// Not at another position, nor of another hash.
		assert_eq!(kept.answer_like(Position::ROOT, &hash).unwrap(), None);
		assert_eq!(kept.answer_like(at, &[3; 32]).unwrap(), None);
		// As the file is opened again; and gone as its block's let go of.
		drop(kept);
		let mut kept = Kept::open(&path).unwrap();
		assert_eq!(kept.answer_like(at, &hash).unwrap(), Some(answer));
		// Held of two blocks: had as long as either is.
		kept.put((&[2; 32], 4), at, (Why::Fetched, 0), &answer)
			.unwrap();
		kept.drop_block(&[1; 32], Why::Fetched).unwrap();
		assert_eq!(kept.answer_like(at, &hash).unwrap(), Some(answer));
		kept.drop_block(&[2; 32], Why::Fetched).unwrap();
		assert_eq!(kept.answer_like(at, &hash).unwrap(), None);
		std::fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_followed_answer_is_held_to_its_height_and_the_furthest_wins() {
		let dir = dir("aux-kept-followed");
		let path = dir.join(FILE);
		let answer = Answer::of(&[leaf(4, 2, 1)], Position::ROOT);
		let mut kept = Kept::open(&path).unwrap();
		kept.put((&[1; 32], 10), Position::ROOT, (Why::Followed, 20), &answer)
			.unwrap();
		kept.put((&[1; 32], 10), Position::ROOT, (Why::Followed, 15), &answer)
			.unwrap();
		kept.put(
			(&[2; 32], 10),
			Position::ROOT,
			(Why::Followed, FOREVER),
			&answer,
		)
		.unwrap();
		kept.put((&[3; 32], 10), Position::ROOT, (Why::Followed, 12), &answer)
			.unwrap();
		kept.put((&[3; 32], 10), Position::ROOT, (Why::Fetched, 0), &answer)
			.unwrap();
		// Kept as the file is opened again.
		drop(kept);
		let mut kept = Kept::open(&path).unwrap();
		assert_eq!(kept.held()[0].until, 20);
		assert!(kept.held()[0].is(Why::Followed) && !kept.held()[0].is(Why::Fetched));
		// Held through the tip at 20; let go of past it. The one fetched too
		// stays, no longer followed; the one followed for good stays.
		assert_eq!(kept.expire(0, 20).unwrap(), 0);
		assert_eq!(kept.expire(0, 21).unwrap(), 1);
		assert!(!kept.holds(&[1; 32]) && kept.holds(&[2; 32]));
		let held = kept.held();
		let third = held.iter().find(|held| held.id == [3; 32]).unwrap();
		assert_eq!((third.whys, third.until), (Why::Fetched as u8, 0));
		assert!(kept.find(&[2; 32], Position::ROOT).is_ok());
		assert!(kept.find(&[2; 32], Position::new(4, 2).unwrap()).is_err());
		std::fs::remove_dir_all(&dir).unwrap();
	}
}
