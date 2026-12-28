//! The answers for the stamps of blocks ([`crate::stamp::BRANCH`]) that a
//! node follows: every one of a block's in a file of its own, `stamps/` in
//! the data dir's `leaves/`. A block may have some 28,000 stamps, in 3,800
//! answers, for each of 1,008 blocks: in [`crate::aux_kept`]'s records
//! that's millions of entries in memory. Here it's one a block. See
//! `docs/stamps.md`, "What it costs the network".
//!
//! # A file
//!
//! Named by the block's id in hex, with `.leaves`. Numbers are
//! little-endian.
//!
//! ```text
//! version (1) | height (4) | held to the height (4) | answers (4) |
//! leaves (4) | the file's bytes (4) | the tree's hash (32) | that of the
//! stamps' subtree (32) | check (8, of those before)
//! for each answer, by position:   depth (1) | index (4) | where its bytes
//!                                 are (4) | how many (2)
//! then each answer's:             check (8, of the rest) | the answer
//! ```
//!
//! An answer is found by its position with a few short reads, and nothing
//! is read whole to serve one: so an ask costs little, whichever block it's
//! of. The files are written whole beside, and renamed. One that isn't as
//! it says is let go of as the node starts: nothing here is the chain's,
//! and what's lost can be fetched again.

use crate::aux_tree::{ANSWER_BYTES, Answer, Position};
use crate::blake3;
use crate::domain::Hash;
use crate::error::{Code, Error};
use crate::mining::Hex;
use crate::platform;
use crate::stamp::BRANCH;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::{Path, PathBuf};

/// The directory's name, in the data dir.
pub const DIR: &str = "leaves";
const END: &str = ".leaves";
const VERSION: u8 = 1;
const CHECK: usize = 8;
const HEAD: usize = 1 + 5 * 4 + 2 * 32 + CHECK;
const ENTRY: usize = 1 + 4 + 4 + 2;

/// A block's answers, held.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Run {
	pub id: Hash,
	pub height: u32,
	/// The height it's held to.
	pub until: u32,
	pub answers: u32,
	pub leaves: u32,
	pub bytes: u32,
	/// The hashes of the block's tree, and of the stamps' subtree in it:
	/// zeros if there's none.
	pub root: Hash,
	pub branch: Hash,
}

/// Where an answer's bytes are: its position, from where, and how many.
type Place = (Position, u32, u16);

/// A block's answers being taken.
struct Open {
	id: Hash,
	height: u32,
	until: u32,
	leaves: u32,
	/// By position.
	index: Vec<Place>,
	bytes: Vec<u8>,
}

pub struct Runs {
	dir: PathBuf,
	/// By id.
	held: Vec<Run>,
	open: Option<Open>,
	/// Room for the next block's, from the last.
	spare: (Vec<Place>, Vec<u8>),
	/// The head and index of a file as it's written.
	head: Vec<u8>,
	/// The block whose stamps were found last to be those of another.
	like: Option<Hash>,
}

fn io_error(e: &io::Error) -> Error {
	Error::new(Code::UnknownIOError {
		kind: e.kind(),
		errno: e.raw_os_error(),
	})
}

fn check_of(bytes: &[u8]) -> [u8; CHECK] {
	*blake3::hash(bytes).first_chunk().expect("32")
}

fn number(bytes: &[u8], at: usize) -> u32 {
	u32::from_le_bytes(bytes[at..at + 4].try_into().expect("4"))
}

fn place(entry: &[u8; ENTRY]) -> Option<Place> {
	let at = Position::new(entry[0], number(entry, 1))?;
	let len = u16::from_le_bytes([entry[9], entry[10]]);
	let len = (usize::from(len) <= ANSWER_BYTES).then_some(len)?;
	Some((at, number(entry, 5), len))
}

/// The run the file at `path` says it is, if it's whole.
fn read_head(path: &Path, id: Hash) -> io::Result<Option<Run>> {
	let file = File::open(path)?;
	let len = file.metadata()?.len();
	if len < HEAD as u64 {
		return Ok(None);
	}
	let mut head = [0; HEAD];
	platform::read_exact_at(&file, &mut head, 0)?;
	let run = Run {
		id,
		height: number(&head, 1),
		until: number(&head, 5),
		answers: number(&head, 9),
		leaves: number(&head, 13),
		bytes: number(&head, 17),
		root: head[21..53].try_into().expect("32"),
		branch: head[53..85].try_into().expect("32"),
	};
	let index = u64::from(run.answers) * ENTRY as u64;
	let holds = head[0] == VERSION
		&& head[HEAD - CHECK..] == check_of(&head[..HEAD - CHECK])
		&& u64::from(run.bytes) == len
		&& HEAD as u64 + index <= len;
	Ok(holds.then_some(run))
}

/// The id a file's name says.
fn id_of(name: &str) -> Option<Hash> {
	crate::aux_console::hex(name.strip_suffix(END)?)
}

impl Runs {
	/// Those kept in `dir` of the data dir, made if it isn't there.
	/// Allocates.
	pub fn open(data: &Path) -> Result<Self, Error> {
		let dir = data.join(DIR);
		let io = |e: io::Error| io_error(&e);
		fs::create_dir_all(&dir).map_err(io)?;
		let mut held = Vec::new();
		for entry in fs::read_dir(&dir).map_err(io)? {
			let entry = entry.map_err(io)?;
			let name = entry.file_name();
			let name = name.to_string_lossy();
			// (Anything else there isn't ours to touch.)
			if name.ends_with(".leaves.tmp") {
				let _ = platform::remove_file(&entry.path());
				continue;
			}
			let Some(id) = id_of(&name) else {
				continue;
			};
			match read_head(&entry.path(), id).map_err(io)? {
				Some(run) => held.push(run),
				None => platform::remove_file(&entry.path()).map_err(io)?,
			}
		}
		held.sort_by_key(|run| run.id);
		Ok(Self {
			dir,
			held,
			open: None,
			spare: (Vec::new(), Vec::new()),
			head: Vec::new(),
			like: None,
		})
	}

	fn path(&self, id: &Hash) -> PathBuf {
		self.dir.join(format!("{}{END}", Hex(id)))
	}

	/// Those held whole.
	pub fn held(&self) -> &[Run] {
		&self.held
	}

	fn find(&self, id: &Hash) -> Option<&Run> {
		let k = self.held.binary_search_by_key(id, |run| run.id).ok()?;
		Some(&self.held[k])
	}

	/// Whether anything's held of the block `id`.
	pub fn holds(&self, id: &Hash) -> bool {
		self.find(id).is_some() || self.is_open(id)
	}

	/// Whether the answers of the block `id` are being taken.
	pub fn is_open(&self, id: &Hash) -> bool {
		self.open.as_ref().is_some_and(|open| open.id == *id)
	}

	/// The answers of the block `id` at `height` are to be taken, to be held
	/// to the height `until`: in place of any being taken.
	pub fn begin(&mut self, (id, height): (&Hash, u32), until: u32) {
		self.give_up();
		let (mut index, mut bytes) = std::mem::take(&mut self.spare);
		index.clear();
		bytes.clear();
		self.open = Some(Open {
			id: *id,
			height,
			until,
			leaves: 0,
			index,
			bytes,
		});
	}

	/// `answer`, checked, for `at` of the block being taken. Allocates.
	pub fn put(&mut self, at: Position, answer: &Answer) {
		let open = self.open.as_mut().expect("begun");
		let Err(k) = open.index.binary_search_by_key(&at, |(at, _, _)| *at) else {
			return;
		};
		let mut bytes = [0; ANSWER_BYTES];
		let len = answer.write(&mut bytes);
		open.index
			.insert(k, (at, open.bytes.len() as u32, len as u16));
		open.bytes.extend(check_of(&bytes[..len]));
		open.bytes.extend(&bytes[..len]);
		open.leaves += answer.leaves().len() as u32;
	}

	/// Those taken aren't to be held after all.
	pub fn give_up(&mut self) {
		if let Some(open) = self.open.take() {
			self.spare = (open.index, open.bytes);
		}
	}

	/// Those taken are held, written to their file. Allocates little: their
	/// room is the last ones'.
	pub fn finish(&mut self) -> Result<(), Error> {
		let Some(open) = self.open.take() else {
			return Ok(());
		};
		let top = match open.index.first() {
			Some((Position::ROOT, from, len)) => {
				let from = *from as usize + CHECK;
				Answer::read(&open.bytes[from..from + usize::from(*len)])
			}
			_ => None,
		};
		let hash = |at| (top.as_ref()).and_then(|top| top.hash_at(Position::ROOT, at));
		let begin = HEAD + open.index.len() * ENTRY;
		let run = Run {
			id: open.id,
			height: open.height,
			until: open.until,
			answers: open.index.len() as u32,
			leaves: open.leaves,
			bytes: (begin + open.bytes.len()) as u32,
			root: hash(Position::ROOT).unwrap_or([0; 32]),
			branch: hash(BRANCH).unwrap_or([0; 32]),
		};
		let out = &mut self.head;
		out.clear();
		out.push(VERSION);
		for n in [run.height, run.until, run.answers, run.leaves, run.bytes] {
			out.extend(n.to_le_bytes());
		}
		out.extend(run.root);
		out.extend(run.branch);
		let check = check_of(out);
		out.extend(check);
		for (at, from, len) in &open.index {
			out.push(at.depth);
			out.extend(at.index.to_le_bytes());
			out.extend((begin as u32 + from).to_le_bytes());
			out.extend(len.to_le_bytes());
		}
		let path = self.path(&run.id);
		let tmp = path.with_extension("leaves.tmp");
		// Not synced: one a crash cuts short is seen to be, and fetched again.
		let written = platform::create(&tmp)
			.and_then(|mut file| {
				file.write_all(&self.head)
					.and_then(|()| file.write_all(&open.bytes))
			})
			.and_then(|()| platform::rename(&tmp, &path));
		self.spare = (open.index, open.bytes);
		written.map_err(|e| {
			let _ = platform::remove_file(&tmp);
			io_error(&e)
		})?;
		match self.held.binary_search_by_key(&run.id, |run| run.id) {
			Ok(k) => self.held[k] = run,
			Err(k) => self.held.insert(k, run),
		}
		Ok(())
	}

	/// The answer for `at` of the block `id`, if it's held as it is.
	pub fn answer(&self, id: &Hash, at: Position) -> Result<Option<Answer>, Error> {
		if let Some(open) = self.open.as_ref().filter(|open| open.id == *id)
			&& let Ok(k) = open.index.binary_search_by_key(&at, |(at, _, _)| *at)
		{
			let (_, from, len) = open.index[k];
			let from = from as usize + CHECK;
			return Ok(Answer::read(&open.bytes[from..from + usize::from(len)]));
		}
		let Some(run) = self.find(id) else {
			return Ok(None);
		};
		let read = || -> io::Result<Option<Answer>> {
			let file = File::open(self.path(id))?;
			let (mut low, mut high) = (0, run.answers);
			while low < high {
				let middle = low + (high - low) / 2;
				let Some(found) = read_place(&file, middle)? else {
					return Ok(None);
				};
				match found.0.cmp(&at) {
					std::cmp::Ordering::Less => low = middle + 1,
					std::cmp::Ordering::Greater => high = middle,
					std::cmp::Ordering::Equal => return read_answer(&file, found),
				}
			}
			Ok(None)
		};
		read().map_err(|e| io_error(&e))
	}

	/// The answer for `at` of any block held that has `hash` there, if `at` is
	/// the root, the stamps' subtree, or in the subtree of the block found
	/// last: whoever asks checks it.
	pub fn answer_like(&mut self, at: Position, hash: &Hash) -> Result<Option<Answer>, Error> {
		if at.depth <= BRANCH.depth {
			let like = self.held.iter().find(|run| match at {
				Position::ROOT => run.root == *hash,
				BRANCH => run.branch == *hash,
				_ => false,
			});
			self.like = like.map(|run| run.id);
		}
		match self.like {
			Some(id) => self.answer(&id, at),
			None => Ok(None),
		}
	}

	/// `f` of each answer held of the block `id`, by position.
	pub fn each(&self, id: &Hash, mut f: impl FnMut(Position, &Answer)) -> Result<(), Error> {
		if let Some(open) = self.open.as_ref().filter(|open| open.id == *id) {
			for (at, _, _) in &open.index {
				if let Some(answer) = self.answer(id, *at)? {
					f(*at, &answer);
				}
			}
			return Ok(());
		}
		let Some(run) = self.find(id) else {
			return Ok(());
		};
		let mut read = || -> io::Result<()> {
			let file = File::open(self.path(id))?;
			for k in 0..run.answers {
				if let Some(found) = read_place(&file, k)?
					&& let Some(answer) = read_answer(&file, found)?
				{
					f(found.0, &answer);
				}
			}
			Ok(())
		};
		read().map_err(|e| io_error(&e))
	}

	/// Lets go of those held to a height below `tip`: how many.
	pub fn expire(&mut self, tip: u32) -> Result<usize, Error> {
		let before = self.held.len();
		let mut k = 0;
		while k < self.held.len() {
			let run = self.held[k];
			if run.until >= tip {
				k += 1;
				continue;
			}
			self.held.remove(k);
			match platform::remove_file(&self.path(&run.id)) {
				Err(e) if e.kind() != io::ErrorKind::NotFound => return Err(io_error(&e)),
				_ => {}
			}
		}
		Ok(before - self.held.len())
	}
}

/// The place `k` says in a file's index.
fn read_place(file: &File, k: u32) -> io::Result<Option<Place>> {
	let mut entry = [0; ENTRY];
	platform::read_exact_at(file, &mut entry, HEAD as u64 + u64::from(k) * ENTRY as u64)?;
	Ok(place(&entry))
}

/// The answer there, if it's as it was written.
fn read_answer(file: &File, (_, from, len): Place) -> io::Result<Option<Answer>> {
	let mut bytes = [0; CHECK + ANSWER_BYTES];
	let bytes = &mut bytes[..CHECK + usize::from(len)];
	platform::read_exact_at(file, bytes, u64::from(from))?;
	let (check, answer) = bytes.split_at(CHECK);
	Ok((check == check_of(answer))
		.then(|| Answer::read(answer))
		.flatten())
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::aux_tree::{self, Leaf};
	use crate::test_support::temp_dir;

	/// `count` stamps, one leaf each.
	fn stamps(count: u32) -> Vec<Leaf> {
		let levels = count.next_power_of_two().ilog2() as u8;
		let leaf = |k: u32| {
			let mut value = [7; 32];
			value[..4].copy_from_slice(&k.to_le_bytes());
			let index = (BRANCH.index << levels) | k;
			let at = Position::new(BRANCH.depth + levels, index).unwrap();
			Leaf { at, value }
		};
		(0..count).map(leaf).collect()
	}

	/// Takes every answer of `leaves`, as a fetch does: how many.
	fn take(runs: &mut Runs, (id, height): (Hash, u32), until: u32, leaves: &[Leaf]) -> usize {
		runs.begin((&id, height), until);
		let mut next = vec![Position::ROOT];
		let mut count = 0;
		while let Some(at) = next.pop() {
			let answer = Answer::of(leaves, at);
			next.extend(answer.below(at).map(|(at, _)| at));
			runs.put(at, &answer);
			count += 1;
		}
		count
	}

	#[test]
	fn a_blocks_answers_are_held_in_one_file_and_served_from_it() {
		let dir = temp_dir("aux-run");
		let mut runs = Runs::open(&dir).unwrap();
		let leaves = stamps(1000);
		let id = [3; 32];
		let count = take(&mut runs, (id, 5), 9, &leaves);
		let same = |runs: &Runs| {
			let mut seen = 0;
			runs.each(&id, |at, answer| {
				assert_eq!(*answer, Answer::of(&leaves, at));
				assert_eq!(runs.answer(&id, at).unwrap().as_ref(), Some(answer));
				seen += 1;
			})
			.unwrap();
			assert_eq!(seen, count);
			// One that isn't there, before, between and after those that are.
			for at in [(4, 0), (8, 1), (32, u32::MAX)] {
				let at = Position::new(at.0, at.1).unwrap();
				assert_eq!(runs.answer(&id, at).unwrap(), None);
			}
			assert_eq!(runs.answer(&[4; 32], Position::ROOT).unwrap(), None);
		};
		// As they're taken, and once they're written, and after a restart.
		assert!(runs.holds(&id) && runs.held().is_empty());
		same(&runs);
		runs.finish().unwrap();
		assert!(!runs.is_open(&id) && runs.holds(&id));
		same(&runs);
		let runs = Runs::open(&dir).unwrap();
		same(&runs);
		let len = fs::metadata(runs.path(&id)).unwrap().len();
		let expected = Run {
			id,
			height: 5,
			until: 9,
			answers: count as u32,
			leaves: 1000,
			bytes: len as u32,
			root: aux_tree::root(&leaves),
			branch: Answer::of(&leaves, BRANCH).hash_at(BRANCH, BRANCH).unwrap(),
		};
		assert_eq!(runs.held(), [expected]);
		// Another block with the same stamps has them here already, whatever
		// else it has: but no other's.
		let mut runs = runs;
		let mut others = leaves.clone();
		others.push(Leaf {
			at: Position::new(4, 0).unwrap(),
			value: [1; 32],
		});
		aux_tree::sort(&mut others);
		assert_eq!(
			(runs.answer_like(Position::ROOT, &aux_tree::root(&others))).unwrap(),
			None
		);
		assert_eq!(runs.answer_like(BRANCH, &[9; 32]).unwrap(), None);
		assert_eq!(
			runs.answer_like(leaves[9].at.above(8), &[9; 32]).unwrap(),
			None
		);
		let mut next = vec![(BRANCH, expected.branch)];
		let mut same = 0;
		while let Some((at, hash)) = next.pop() {
			let answer = runs.answer_like(at, &hash).unwrap().unwrap();
			assert!(answer.check(at, &hash));
			next.extend(answer.below(at));
			same += 1;
		}
		assert_eq!(same, count - 1);
		let root = runs.answer_like(Position::ROOT, &expected.root).unwrap();
		assert_eq!(root, Some(Answer::of(&leaves, Position::ROOT)));
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn those_past_their_height_go_and_so_does_a_damaged_one() {
		let dir = temp_dir("aux-run-goes");
		let mut runs = Runs::open(&dir).unwrap();
		for (id, until) in [([1; 32], 9), ([2; 32], 10), ([3; 32], 11), ([4; 32], 11)] {
			take(&mut runs, (id, 1), until, &stamps(40));
			runs.finish().unwrap();
		}
		// One given up leaves nothing.
		take(&mut runs, ([5; 32], 1), 11, &stamps(40));
		runs.give_up();
		assert!(!runs.holds(&[5; 32]));
		assert_eq!(runs.expire(10).unwrap(), 1);
		assert_eq!(runs.expire(10).unwrap(), 0);
		assert!(!runs.path(&[1; 32]).exists() && runs.path(&[2; 32]).exists());
		// An answer that's damaged isn't one; a file cut short goes, and what
		// a crash left, but nothing else that's there.
		let path = runs.path(&[2; 32]);
		let mut bytes = fs::read(&path).unwrap();
		*bytes.last_mut().unwrap() ^= 1;
		fs::write(&path, &bytes).unwrap();
		let mut good = 0;
		runs.each(&[2; 32], |_, _| good += 1).unwrap();
		assert_eq!(good, runs.held()[0].answers - 1);
		let path = runs.path(&[3; 32]);
		let bytes = fs::read(&path).unwrap();
		fs::write(&path, &bytes[..bytes.len() - 1]).unwrap();
		let path = runs.path(&[4; 32]);
		let mut bytes = fs::read(&path).unwrap();
		bytes[1] ^= 1;
		fs::write(&path, &bytes).unwrap();
		let tmp = path.with_extension("leaves.tmp");
		fs::write(&tmp, b"half").unwrap();
		let other = runs.dir.join("notes.txt");
		fs::write(&other, b"mine").unwrap();
		let runs = Runs::open(&dir).unwrap();
		let ids: Vec<Hash> = runs.held().iter().map(|run| run.id).collect();
		assert_eq!(ids, [[2; 32]]);
		assert!(!path.exists() && !tmp.exists() && other.exists());
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn the_next_blocks_have_the_room_of_the_last() {
		let dir = temp_dir("aux-run-room");
		let mut runs = Runs::open(&dir).unwrap();
		let rooms = |runs: &Runs| (runs.spare.0.capacity(), runs.spare.1.capacity());
		take(&mut runs, ([1; 32], 1), 9, &stamps(1000));
		runs.finish().unwrap();
		let room = rooms(&runs);
		assert!(room.0 > 0 && room.1 > 0);
		take(&mut runs, ([2; 32], 1), 9, &stamps(900));
		runs.give_up();
		take(&mut runs, ([3; 32], 1), 9, &stamps(40));
		runs.finish().unwrap();
		assert_eq!(rooms(&runs), room);
		// And nothing of the last in the next.
		let mut leaves = 0;
		(runs.each(&[3; 32], |_, answer| leaves += answer.leaves().len())).unwrap();
		assert_eq!((leaves, runs.held().len()), (40, 2));
		fs::remove_dir_all(&dir).unwrap();
	}

	/// The most stamps nodes pass on of a block: what one takes to write,
	/// and an ask of it.
	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_a_week_of_the_fullest_blocks_is_held() {
		let dir = temp_dir("aux-run-week");
		let mut runs = Runs::open(&dir).unwrap();
		let leaves = stamps((1 << 20) / aux_tree::LEAF_BYTES as u32);
		let of = |k: u32| {
			let mut id = [0; 32];
			id[..4].copy_from_slice(&k.to_le_bytes());
			id
		};
		// One is taken whole; the rest are its answers again, of others.
		let count = take(&mut runs, (of(0), 0), 1008, &leaves);
		runs.finish().unwrap();
		let bytes = fs::read(runs.path(&of(0))).unwrap();
		let took = std::time::Instant::now();
		for k in 1..1008 {
			fs::write(runs.path(&of(k)), &bytes).unwrap();
		}
		eprintln!(
			"{count} answers, {} bytes a block; {:?} to write a week",
			bytes.len(),
			took.elapsed()
		);
		assert!(bytes.len() < 3 << 19);
		let took = std::time::Instant::now();
		let runs = Runs::open(&dir).unwrap();
		assert_eq!(runs.held().len(), 1008);
		eprintln!("{:?} to open", took.elapsed());
		let at = leaves[12_345].at.above(16);
		let took = std::time::Instant::now();
		for k in 0..1008 {
			assert!(runs.answer(&of(k), at).unwrap().is_some());
		}
		eprintln!("{:?} an answer", took.elapsed() / 1008);
		fs::remove_dir_all(&dir).unwrap();
	}
}
