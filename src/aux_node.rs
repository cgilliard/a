//! A node's aux leaves (see `docs/aux-leaves.md`): what its miner commits to
//! ([`Mine`]), the answers it holds and serves ([`Kept`]), the fetch its
//! operator asked for, if any ([`Get`]), its follow rules ([`Rules`]) and
//! their fetches, the files it holds ([`Files`]) and fetches, what each
//! peer follows, and how fast each peer is answered.

use crate::aux_file::{ANSWER_MOST, FileGet, Files};
use crate::aux_follow::{Follows, MOST, Rule, Rules};
use crate::aux_get::Get;
use crate::aux_kept::{self, Kept};
use crate::aux_own::Mine;
use crate::aux_tree::Position;
use crate::domain::Hash;
use crate::error::Error;
use crate::fetch::Micros;
use crate::stamp::Stamps;
use std::collections::VecDeque;
use std::path::Path;

/// The most bytes a peer is answered at once (leaves and files), and how
/// many a second after that.
pub const BURST: u64 = 64 << 10;
pub const RATE: u64 = 256 << 10;
/// The files named by a block's leaves fetched under a rule, at most.
pub const FILES_A_BLOCK: usize = 32;
/// How many times every peer is asked for a file a rule names before it's
/// given up: many leaves name no file.
pub const RULE_FILE_ROUNDS: u32 = 3;
/// And for one the operator asked for.
pub const FILE_ROUNDS: u32 = 8;
/// The blocks' subtrees waiting to be fetched under the rules, at most:
/// more are let go of, the oldest first.
pub const QUEUE: usize = 64;
/// How many blocks back from the tip are fetched under the rules, as a
/// rule is made or the node starts: those from before are for `aux get`.
pub const BACK: u32 = 8;
/// But for blocks' stamps, that a node that was off fetches as far back as
/// they're kept: every peer is asked this many times for those of each
/// block, as those from before are on every node or on none.
pub const BACK_ROUNDS: u32 = 2;
/// How often a peer's `GET_FOLLOWERS` is answered, at most.
pub const FOLLOWERS_EVERY: Micros = 1_000_000;

/// A file named by a block's leaf, to be fetched under a rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FileWanted {
	pub hash: Hash,
	/// The block, and its height.
	pub block: (Hash, u32),
	/// The height it's held to.
	pub until: u32,
	/// The bytes left of the rule's budget for the block.
	pub max: u64,
}

/// How many peers following a rule's subtree are enough: more aren't looked
/// for.
pub const ENOUGH: usize = 2;
/// How many of the followers a peer tells of are tried.
pub const TRIED: usize = 2;
/// How long between asking one peer and the next for followers; and once
/// all were, at first, and at most, before they're asked again.
pub const FIND_NEXT: Micros = 5_000_000;
pub const FIND_AGAIN: Micros = 60_000_000;
pub const FIND_MOST: Micros = 3_600_000_000;

/// Looking for peers that follow what we do (`GET_FOLLOWERS`): one peer
/// asked at a time, and seldom if it comes to nothing.
pub struct Finding {
	/// When the next is asked; `None` to begin soon.
	pub at: Option<Micros>,
	/// The peer slot to go on from.
	pub next: usize,
	/// How long to wait once all were asked.
	pub again: Micros,
	/// Who was asked last, for what, until it answers.
	pub asked: Option<(usize, Position)>,
	/// The followers tried so far, to go on to others.
	pub tried: usize,
}

impl Finding {
	pub fn new() -> Self {
		Self {
			at: None,
			next: 0,
			again: FIND_AGAIN,
			asked: None,
			tried: 0,
		}
	}
}

impl Default for Finding {
	fn default() -> Self {
		Self::new()
	}
}

pub struct Aux {
	pub kept: Kept,
	pub files: Files,
	/// The file fetch the operator asked for (`file get`), if any.
	pub file_get: Option<FileGet>,
	/// The file fetch under a rule going on, and what it's for.
	pub file_follow: Option<(FileGet, FileWanted)>,
	/// Files to be fetched under rules next, the oldest first.
	pub file_queue: VecDeque<FileWanted>,
	/// Room for an answer read from a file.
	pub file_answer: Box<[u8; ANSWER_MOST]>,
	pub mine: Mine,
	/// Whether the node mines: if not, no block will have our leaves.
	pub mines: bool,
	pub stamps: Stamps,
	/// The tip stamps were last looked over at.
	pub stamped: Option<Hash>,
	pub finding: Finding,
	pub get: Option<Get>,
	/// Whether the file the leaf fetched names is to be fetched then, and
	/// its most bytes (`aux get ... files`).
	pub get_file: Option<u64>,
	pub rules: Rules,
	/// The fetch under a rule going on, and the height what it takes is
	/// held to.
	pub follow: Option<(Get, u32)>,
	/// The blocks' subtrees to be fetched under the rules next (block,
	/// height, the rule's position), the oldest first.
	pub queue: VecDeque<(Hash, u32, Position)>,
	/// Those queued lately, so each is fetched once: one given up on goes,
	/// so a peer that says it has it is asked.
	pub queued: VecDeque<(Hash, Position)>,
	/// The tip the blocks to fetch were last queued from; `None` to look
	/// back [`BACK`] blocks from the tip.
	pub followed: Option<Hash>,
	/// Our rules are to be told to every peer (`FOLLOWS`).
	pub tell: bool,
	/// What each peer follows.
	pub follows: Vec<Follows>,
	/// When each peer's `GET_FOLLOWERS` was last answered.
	followers_at: Vec<Option<Micros>>,
	/// Each peer's bytes to spare, and when they were last counted.
	served: Pace,
	/// The height reached as the last blocks were queued, and the next to
	/// have its stamps looked for, down from there.
	pub reached: u32,
	pub back: Option<u32>,
	/// The blocks that took a payment of ours and hadn't its stamp among
	/// the leaves nodes keep: each block, and the stamp.
	pub left_out: Vec<(Hash, Hash)>,
	/// What each peer may be asked for yet: as it answers no more than that,
	/// each counted as the largest.
	pub asked: Pace,
	/// The tip's height when what our blocks below the horizon held was
	/// last let go of.
	pub expired: u32,
	/// And when what was followed to below it was, leaves and files: once
	/// the rules' fetches have caught up, so what a new block has again
	/// isn't let go of and fetched again.
	pub files_expired: u32,
}

/// How much more each peer is sent, or may be asked for: [`RATE`] a second,
/// up to [`BURST`]. Its bytes to spare, and when they were last counted.
pub struct Pace(Vec<(u64, Micros)>);

impl Pace {
	pub(crate) fn new(peers: usize) -> Self {
		Self(vec![(BURST, 0); peers])
	}

	/// Whether `peer` has `bytes` to spare at `now`: then they're spent.
	pub fn take(&mut self, peer: usize, now: Micros, bytes: usize) -> bool {
		let Some((spare, at)) = self.0.get_mut(peer) else {
			return false;
		};
		let earned = now.saturating_sub(*at) * RATE / 1_000_000;
		if *spare + earned >= BURST {
			(*spare, *at) = (BURST, now);
		} else if earned > 0 {
			// What's over a whole byte is kept for next time.
			*spare += earned;
			*at += earned * 1_000_000 / RATE;
		}
		let bytes = bytes as u64;
		if *spare < bytes {
			return false;
		}
		*spare -= bytes;
		true
	}

	/// When `peer` has `bytes` (at most [`BURST`]) to spare: `now`, or later.
	pub fn when(&self, peer: usize, now: Micros, bytes: usize) -> Micros {
		let Some((spare, at)) = self.0.get(peer) else {
			return now;
		};
		let short = (bytes as u64).saturating_sub(*spare);
		now.max(at + (short * 1_000_000).div_ceil(RATE))
	}
}

impl Aux {
	/// The node's aux leaves, kept in `dir`, for `peers` peer slots, with
	/// the follow rules `given` at startup. Allocates: made once.
	pub fn open(dir: &Path, peers: usize, given: &[Rule]) -> Result<Self, Error> {
		Ok(Self {
			kept: Kept::open(&dir.join(aux_kept::FILE))?,
			files: Files::open(dir)?,
			file_get: None,
			file_follow: None,
			file_queue: VecDeque::with_capacity(QUEUE),
			file_answer: Box::new([0; ANSWER_MOST]),
			mine: Mine::open(dir)?,
			mines: true,
			stamps: Stamps::open(dir)?,
			stamped: None,
			finding: Finding::new(),
			get: None,
			get_file: None,
			rules: Rules::open(dir, given)?,
			follow: None,
			queue: VecDeque::with_capacity(QUEUE),
			queued: VecDeque::with_capacity(QUEUE),
			followed: None,
			tell: false,
			follows: vec![[None; MOST]; peers],
			followers_at: vec![None; peers],
			served: Pace::new(peers),
			reached: 0,
			back: None,
			left_out: Vec::new(),
			asked: Pace::new(peers),
			expired: 0,
			files_expired: 0,
		})
	}

	/// Queues the subtree `at` of the block `id` at `height` to be fetched
	/// under a rule, unless it was lately. Allocates nothing.
	pub fn queue(&mut self, (id, height): (&Hash, u32), at: Position) {
		if self.queued.contains(&(*id, at)) {
			return;
		}
		if self.queued.len() == QUEUE {
			self.queued.pop_front();
		}
		self.queued.push_back((*id, at));
		if self.queue.len() == QUEUE {
			self.queue.pop_front();
		}
		self.queue.push_back((*id, height, at));
	}

	/// The subtree `at` of the block `id` was given up on: it may be
	/// queued again.
	pub fn given_up(&mut self, id: &Hash, at: Position) {
		self.queued.retain(|queued| *queued != (*id, at));
	}

	/// Whether `peer`'s `GET_FOLLOWERS` is answered at `now`: one each
	/// [`FOLLOWERS_EVERY`].
	pub fn may_answer_followers(&mut self, peer: usize, now: Micros) -> bool {
		let Some(at) = self.followers_at.get_mut(peer) else {
			return false;
		};
		if at.is_some_and(|at| now < at + FOLLOWERS_EVERY) {
			return false;
		}
		*at = Some(now);
		true
	}

	/// `peer` is gone: what it followed with it.
	pub fn disconnect(&mut self, peer: usize) {
		if let Some(follows) = self.follows.get_mut(peer) {
			*follows = [None; MOST];
		}
		if let Some(at) = self.followers_at.get_mut(peer) {
			*at = None;
		}
	}

	/// Whether `peer` follows a subtree overlapping `at`.
	pub fn follows_over(&self, peer: usize, at: Position) -> bool {
		(self.follows.get(peer).into_iter().flatten().flatten())
			.any(|follow| follow.at.overlaps(at))
	}

	/// Whether `peer` is sent an answer of `bytes` at `now`: [`RATE`] a
	/// second is spared, up to [`BURST`].
	pub fn may_serve(&mut self, peer: usize, now: Micros, bytes: usize) -> bool {
		self.served.take(peer, now, bytes)
	}

	/// Queues the file `wanted` names to be fetched under a rule: if it's
	/// queued already, or being fetched, it's held to the later height, in
	/// the larger budget. Allocates nothing.
	pub fn queue_file(&mut self, wanted: FileWanted) {
		let fetching = self.file_follow.as_mut().map(|(_, queued)| queued);
		let mut queued = self.file_queue.iter_mut().chain(fetching);
		if let Some(queued) = queued.find(|queued| queued.hash == wanted.hash) {
			queued.until = queued.until.max(wanted.until);
			queued.max = queued.max.max(wanted.max);
			return;
		}
		if self.file_queue.len() == QUEUE {
			self.file_queue.pop_front();
		}
		self.file_queue.push_back(wanted);
	}

	/// `bytes` of the budget for the block `block`'s files are spent.
	pub fn spent_on(&mut self, block: &Hash, bytes: u64) {
		for queued in self
			.file_queue
			.iter_mut()
			.filter(|queued| queued.block.0 == *block)
		{
			queued.max = queued.max.saturating_sub(bytes);
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn a_peer_is_answered_so_fast_and_no_faster() {
		let dir = std::env::temp_dir().join(format!("tabminer-aux-node-{}", std::process::id()));
		let _ = std::fs::remove_dir_all(&dir);
		std::fs::create_dir_all(&dir).unwrap();
		let mut aux = Aux::open(&dir, 2, &[]).unwrap();
		let now = 10_000_000;
		assert!((0..64).all(|_| aux.may_serve(0, now, 1024)));
		assert!(!aux.may_serve(0, now, 1));
		// The other's its own.
		assert!(aux.may_serve(1, now, 1024));
		// A KiB earned in 1/256 s.
		let every = 1_000_000_u64.div_ceil(256);
		assert!(!aux.may_serve(0, now + every - 1, 1024));
		assert!(aux.may_serve(0, now + every, 1024));
		assert!(!aux.may_serve(0, now + every, 1024));
		assert!(!aux.may_serve(2, now, 1));
		// Followers: once a second.
		assert!(aux.may_answer_followers(1, now));
		assert!(!aux.may_answer_followers(1, now + FOLLOWERS_EVERY - 1));
		assert!(aux.may_answer_followers(1, now + FOLLOWERS_EVERY));
		assert!(!aux.may_answer_followers(2, now));
		// Files a rule names: once each, and what's spent of a block's
		// budget comes off the rest of its.
		let wanted = |hash: u8, block: u8| FileWanted {
			hash: [hash; 32],
			block: ([block; 32], 5),
			until: 9,
			max: 1000,
		};
		aux.queue_file(wanted(1, 1));
		aux.queue_file(wanted(1, 1));
		aux.queue_file(wanted(2, 1));
		aux.queue_file(wanted(3, 2));
		aux.spent_on(&[1; 32], 600);
		let maxes: Vec<u64> = aux.file_queue.iter().map(|w| w.max).collect();
		assert_eq!(maxes, [400, 400, 1000]);
		// Named again, by a later block: held to its height.
		aux.queue_file(FileWanted {
			until: 12,
			..wanted(1, 3)
		});
		assert_eq!(aux.file_queue.len(), 3);
		assert_eq!((aux.file_queue[0].until, aux.file_queue[0].max), (12, 1000));
		std::fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_blocks_subtree_is_queued_once_unless_given_up_on() {
		let dir = std::env::temp_dir().join(format!("tabminer-aux-queue-{}", std::process::id()));
		let _ = std::fs::remove_dir_all(&dir);
		std::fs::create_dir_all(&dir).unwrap();
		let mut aux = Aux::open(&dir, 2, &[]).unwrap();
		let at = Position::new(4, 15).unwrap();
		aux.queue((&[1; 32], 5), at);
		aux.queue((&[1; 32], 5), at);
		aux.queue((&[1; 32], 5), Position::ROOT);
		assert_eq!(aux.queue.len(), 2);
		aux.queue.clear();
		aux.queue((&[1; 32], 5), at);
		assert!(aux.queue.is_empty());
		aux.given_up(&[1; 32], at);
		aux.queue((&[1; 32], 5), at);
		assert_eq!(aux.queue.len(), 1);
		// Bounded: the oldest go.
		for k in 0..QUEUE as u8 + 3 {
			aux.queue((&[k; 32], 5), at);
		}
		assert_eq!(aux.queue.len(), QUEUE);
		assert_eq!(aux.queued.len(), QUEUE);
		assert_eq!(aux.queue.back().unwrap().0, [QUEUE as u8 + 2; 32]);
		std::fs::remove_dir_all(&dir).unwrap();
	}
}
