//! A node's aux leaves (see `docs/aux-leaves.md`): what its miner commits to
//! ([`Mine`]), the answers it holds and serves ([`Kept`]), the fetch its
//! operator asked for, if any ([`Get`]), its follow rules ([`Rules`]) and
//! their fetches, the files it holds ([`Files`]) and fetches, and what each
//! peer follows. Leaves and files are fetched as the blocks are, by
//! [`crate::fetch`], and served as they are, by [`crate::serve`].

use crate::aux_file::{self, FileGet, Files, Whole};
use crate::aux_follow::{Follows, MOST, Rule, Rules};
use crate::aux_get::{self, Get};
use crate::aux_kept::Kept;
use crate::aux_own::Mine;
use crate::aux_tree::{Answer, Position};
use crate::domain::Hash;
use crate::error::Error;
use crate::fetch::{Fetch, Micros};
use crate::stamp::Stamps;
use crate::touch;
use crate::wallet::StampsSent;
use std::cmp::Reverse;
use std::collections::VecDeque;
use std::path::Path;

/// The files named by a block's leaves fetched under a rule, at most.
pub const FILES_A_BLOCK: usize = 32;
/// How many times a file a rule names is asked for, of more peers each time,
/// before it's given up: many leaves name no file.
pub const RULE_FILE_ROUNDS: u32 = 3;
/// And for one the operator asked for.
pub const FILE_ROUNDS: u32 = 8;
/// How long after the peers asked said they haven't what a rule's to fetch it's
/// asked for again. Meanwhile it's on the side: what else there is goes on.
pub const LATER: Micros = crate::aux_get::LATER;
/// The blocks whose leaves wait to be fetched under the rules, at most, and
/// the files: more are let go of, those that would be fetched last.
pub const QUEUE: usize = 64;
pub const FILE_QUEUE: usize = 1024;
/// The blocks queued lately that are known.
const QUEUED: usize = 5 * QUEUE;
/// The blocks and rules some of whose files are to come that are known, to tell of them.
const UNTOLD: usize = MOST * QUEUE;
/// How many blocks back from the tip are queued at each tip.
pub const BACK: u32 = 8;
/// Those from before, as a rule is made, the node starts or was off, are looked at one by
/// one, down as far as the rules say ([`Rule::back`]), once there's nothing newer to
/// fetch. They're asked for this many times each, as they're on every node or on none.
const BACK_ROUNDS: u32 = 2;
/// And so many at a time: most are held, so it's only reading.
pub const BACK_AT_ONCE: u32 = 8;
/// How long after a file couldn't be written, as the disk is full say, none is begun under
/// the rules: each would fail as well, once it's been fetched.
pub const PAUSE: Micros = 600_000_000;
/// How often a peer's `GET_FOLLOWERS` is answered, at most.
pub const FOLLOWERS_EVERY: Micros = 1_000_000;

/// How many of the things a peer said last that it has are remembered: a block's leaves are
/// told of in one or a few, and its files in as many as rules name some.
const SAID: usize = 64;

/// That a peer has a block's leaves under a position, and whether none of the files they
/// name is still to come there (`HAVE_LEAVES`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Said {
	pub block: Hash,
	pub at: Position,
	pub files: bool,
}

/// What each peer said last that it has. That may be before the block itself is here: a
/// miner says so as it finds it.
pub struct Sayings {
	of: Vec<[Option<Said>; SAID]>,
	/// For each peer, the place of its next: round.
	next: Vec<usize>,
}

impl Sayings {
	fn new(peers: usize) -> Self {
		Self {
			of: vec![[None; SAID]; peers],
			next: vec![0; peers],
		}
	}

	/// `peer` says `new`. False if it did before.
	pub fn note(&mut self, peer: usize, new: Said) -> bool {
		let (Some(of), Some(next)) = (self.of.get_mut(peer), self.next.get_mut(peer)) else {
			return false;
		};
		let mut all = of.iter_mut().flatten();
		if let Some(old) = all.find(|old| (old.block, old.at) == (new.block, new.at)) {
			let more = new.files && !old.files;
			old.files |= new.files;
			return more;
		}
		of[*next] = Some(new);
		*next = (*next + 1) % SAID;
		true
	}

	/// Whether `peer` said it has leaves of `block` overlapping `at`: and then, whether
	/// their files too.
	pub fn of(&self, peer: usize, block: &Hash, at: Position) -> Option<bool> {
		let all = self.of.get(peer)?.iter().flatten();
		let its = all.filter(|said| said.block == *block && said.at.overlaps(at));
		its.map(|said| said.files).max()
	}

	fn forget(&mut self, peer: usize) {
		if let Some(of) = self.of.get_mut(peer) {
			*of = [None; SAID];
		}
	}
}

/// The peers that said they have something since it was last asked for: only they are
/// asked then. Those that said so before were.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Tellers {
	peers: [u16; Self::MOST],
	/// How many did: if more than there's room for, it's not known which.
	count: usize,
}

impl Tellers {
	const MOST: usize = 8;

	fn add(&mut self, peer: usize) {
		if self.has(peer) == Some(true) {
			return;
		}
		if let Some(place) = self.peers.get_mut(self.count) {
			*place = peer as u16;
		}
		self.count = (self.count + 1).min(Self::MOST + 1);
	}

	/// Whether `peer` is one: `None` if that's not known, or none is.
	fn has(&self, peer: usize) -> Option<bool> {
		let peers = self
			.peers
			.get(..self.count)
			.filter(|peers| !peers.is_empty())?;
		Some(peers.iter().any(|&one| usize::from(one) == peer))
	}
}

/// How often something to be fetched was asked for, and when it's to be next:
/// at once, unless no peer had it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Tries {
	pub made: u32,
	pub next: Micros,
	/// Whether only those are asked that say they have it, this time; and who said so since
	/// the last.
	pub told: bool,
	pub by: Tellers,
}

impl Tries {
	/// Whether it may be asked for at `now`.
	pub fn is_due(&self, now: Micros) -> bool {
		self.next <= now
	}

	/// No peer had it, asked at `now`: it's on the side till it's asked for
	/// again. False if it was `most` times. (If no peer was there to say so, as
	/// `asked` says, that's not one.)
	/// Nor is it, but the first, if only those were asked that said they have it: else the
	/// more of them, the sooner it would be given up.
	#[must_use]
	pub fn again(&mut self, (now, asked): (Micros, bool), most: u32) -> bool {
		self.made = match std::mem::take(&mut self.told) {
			true => self.made.max(1),
			false => self.made + u32::from(asked),
		};
		self.by = Tellers::default();
		self.next = now + LATER;
		self.made < most
	}

	/// `peer` says it has it: it's asked for at once.
	pub fn wake(&mut self, peer: usize) {
		(self.next, self.told) = (0, true);
		self.by.add(peer);
	}

	/// Not to be asked for any more, unless a peer says it has it.
	pub fn sleep(&mut self) {
		self.next = Micros::MAX;
	}

	fn is_asleep(&self) -> bool {
		self.next == Micros::MAX
	}

	/// How many peers are asked, this time, before it's taken that none has it: `each` at
	/// first, and as many more each time. Who says it has it is asked in any case.
	fn of_how_many(&self, each: usize) -> usize {
		match self.told {
			true => 1,
			false => each.saturating_mul(self.made as usize + 1),
		}
	}
}

/// A block whose leaves are to be fetched under the rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LeavesWanted {
	/// The block, and its height.
	pub block: (Hash, u32),
	/// The rules' positions it's to be fetched under.
	pub under: [Option<Position>; MOST],
	/// How many times they're asked for before they're given up.
	pub most: u32,
	/// It's no new block: what of it is held already, peers were told of when it came.
	pub told: bool,
	pub tries: Tries,
}

impl LeavesWanted {
	pub fn new(block: (Hash, u32), most: u32) -> Self {
		Self {
			block,
			under: [None; MOST],
			most,
			told: false,
			tries: Tries::default(),
		}
	}

	/// A block from before, that's looked at again.
	pub fn from_before(block: (Hash, u32)) -> Self {
		Self {
			told: true,
			..Self::new(block, BACK_ROUNDS)
		}
	}

	/// The order they're fetched in, the least first: what no peer had after all
	/// that wasn't asked for yet, and the newest block's first.
	fn order(&self) -> (u32, Reverse<u32>) {
		(self.tries.made, Reverse(self.block.1))
	}

	/// It's to be fetched under `at` too. False if there are [`MOST`] already.
	fn add(&mut self, at: Position) -> bool {
		let mut free = self.under.iter_mut().filter(|under| under.is_none());
		free.next().map(|free| *free = Some(at)).is_some()
	}
}

/// A file named by a block's leaf, to be fetched under a rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FileWanted {
	pub hash: Hash,
	/// The block, and its height.
	pub block: (Hash, u32),
	/// The rule's position, and which of the files named under it this is.
	pub rule: Position,
	pub nth: usize,
	/// The height it's held to.
	pub until: u32,
	/// The bytes left of the rule's budget for the block.
	pub max: u64,
	pub tries: Tries,
}

impl FileWanted {
	/// The order they're fetched in, the least first: as blocks' leaves are, and
	/// in a block the first of each rule before any's second.
	fn order(&self) -> (u32, Reverse<u32>, usize, Position) {
		let height = Reverse(self.block.1);
		(self.tries.made, height, self.nth, self.rule)
	}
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
	/// Files to be fetched under rules ([`Aux::next_file`]).
	pub file_queue: Vec<FileWanted>,
	/// Those that are all here, one of each fetch at most, to be named as held.
	pub whole: Vec<Whole>,
	pub mine: Mine,
	/// Whether the node mines: if not, no block will have our leaves.
	pub mines: bool,
	/// Whether it has a wallet: if not, no stamp is sent with a payment.
	pub pays: bool,
	/// The stamps that were, as the wallet told last; and whether that's not been looked
	/// at yet.
	pub sent: StampsSent,
	pub sent_new: bool,
	pub stamps: Stamps,
	/// The tip stamps were last looked over at.
	pub stamped: Option<Hash>,
	pub finding: Finding,
	pub get: Option<Get>,
	/// Whether the file the leaf fetched names is to be fetched then, and
	/// its most bytes (`aux get ... files`).
	pub get_file: Option<u64>,
	pub rules: Rules,
	/// The fetch under the rules going on, and what it's for.
	pub follow: Option<(Get, LeavesWanted)>,
	/// What the next fetch under the rules is in, of leaves and of a file, while none goes
	/// on. (What the operator asks for is in rooms of its own.)
	leaves_room: Option<aux_get::Room>,
	file_room: Option<aux_file::Room>,
	/// Room for an answer, as it's looked at.
	pub answer: Answer,
	/// A file fetched under a rule couldn't be written; and when the next may be begun.
	pub file_failed: bool,
	pub files_at: Micros,
	/// The blocks to be fetched under the rules ([`Aux::next_leaves`]).
	pub queue: Vec<LeavesWanted>,
	/// Those queued lately, so each is fetched once: one given up on goes,
	/// so a peer that says it has it is asked.
	pub queued: VecDeque<(Hash, [Option<Position>; MOST])>,
	/// The tip the blocks to fetch were last queued from; `None` to look
	/// back [`BACK`] blocks from the tip.
	pub followed: Option<Hash>,
	/// Our rules are to be told to every peer (`FOLLOWS`).
	pub tell: bool,
	/// What each peer follows, and what it said it has.
	pub follows: Vec<Follows>,
	pub said: Sayings,
	/// The last block our miner found whose leaves every follower was told of.
	pub mined: Option<Hash>,
	/// The blocks, and the rules for each, some of whose files were to come as we told that
	/// we have the leaves: whether we have any. It's told again once none is to come.
	untold: Vec<(Hash, Position, bool)>,
	/// Whether that, or what files are to come, changed since it was last looked at; and
	/// room for those.
	changed: bool,
	to_come: Vec<(Hash, Position)>,
	/// Those of them for which none is to come any more, to be told.
	over: Vec<(Hash, Position)>,
	/// When each peer's `GET_FOLLOWERS` was last answered.
	followers_at: Vec<Option<Micros>>,
	/// The height reached as the last blocks were queued, and the next to
	/// have its stamps looked for, down from there.
	pub reached: u32,
	pub back: Option<u32>,
	/// The blocks that took a payment of ours and hadn't its stamp among
	/// the leaves nodes keep: each block, and the stamp.
	pub left_out: Vec<(Hash, Hash)>,
	/// The tip's height when what our blocks below the horizon held was
	/// last let go of.
	pub expired: u32,
	/// And when what was followed to below it was, leaves and files: once
	/// the rules' fetches have caught up, so what a new block has again
	/// isn't let go of and fetched again.
	pub files_expired: u32,
}

impl Aux {
	/// The node's aux leaves, kept in `dir`, for `peers` peer slots, with
	/// the follow rules `given` at startup, and the defaults if `defaults`. Allocates:
	/// made once.
	pub fn open(
		dir: &Path,
		peers: usize,
		(given, defaults): (&[Rule], bool),
	) -> Result<Self, Error> {
		let files = Files::open(dir)?;
		let wanted = FileWanted {
			hash: [0; 32],
			block: ([0; 32], 0),
			rule: Position::ROOT,
			nth: 0,
			until: 0,
			max: 0,
			tries: Tries::default(),
		};
		Ok(Self {
			kept: Kept::open(dir)?,
			file_get: None,
			file_follow: None,
			leaves_room: Some(aux_get::Room::new()),
			file_room: Some(aux_file::Room::new(files.dir())),
			answer: Answer::with_room(),
			files,
			file_queue: touch::room(FILE_QUEUE, wanted),
			whole: Vec::with_capacity(2),
			mine: Mine::open(dir)?,
			mines: true,
			pays: true,
			sent: StampsSent::default(),
			sent_new: false,
			stamps: Stamps::open(dir)?,
			stamped: None,
			finding: Finding::new(),
			get: None,
			get_file: None,
			rules: Rules::open(dir, given, defaults)?,
			follow: None,
			file_failed: false,
			files_at: 0,
			queue: touch::room(QUEUE, LeavesWanted::new(([0; 32], 0), 0)),
			queued: touch::deque(QUEUED, ([0; 32], [None; MOST])),
			followed: None,
			tell: false,
			follows: vec![[None; MOST]; peers],
			said: Sayings::new(peers),
			mined: None,
			untold: touch::room(UNTOLD, ([0; 32], Position::ROOT, false)),
			changed: false,
			to_come: touch::room(FILE_QUEUE + 1, ([0; 32], Position::ROOT)),
			over: touch::room(UNTOLD, ([0; 32], Position::ROOT)),
			followers_at: vec![None; peers],
			reached: 0,
			back: None,
			left_out: Vec::new(),
			expired: 0,
			files_expired: 0,
		})
	}

	/// The fetch `get` came to nothing: what there is of it is to be removed.
	pub fn let_go(&mut self, get: FileGet) {
		self.changed = true;
		let hash = get.hash;
		let (room, some) = get.over();
		if some {
			self.files.remove_part(&hash);
		}
		self.file_room = Some(room);
	}

	/// The fetch `get` is done, and what its file was named by is back.
	pub fn is_named(&mut self, get: FileGet, names: aux_file::Names) {
		self.changed = true;
		let (mut room, _) = get.over();
		room.named(names);
		self.file_room = Some(room);
	}

	/// What a fetch of leaves is to be in, under the rules, which is given back once it's
	/// over.
	pub fn room_for_leaves(&mut self) -> aux_get::Room {
		self.leaves_room.take().unwrap_or_default()
	}

	pub fn leaves_over(&mut self, get: Get) {
		self.leaves_room = Some(get.into_room());
	}

	/// The same for a file's: [`Aux::let_go`] and [`Aux::is_named`] give it back.
	pub fn room_for_a_file(&mut self) -> aux_file::Room {
		let dir = self.files.dir();
		self.file_room
			.take()
			.unwrap_or_else(|| aux_file::Room::new(dir))
	}

	/// Queues the subtree `at` of the block `id` at `height` to be fetched
	/// under a rule, unless it was lately. Allocates nothing.
	pub fn queue(&mut self, (id, height): (&Hash, u32), at: Position) {
		// (From the last: most often it's among the newest.)
		let mut known = self.queued.iter_mut().rev();
		if let Some((_, ats)) = known.find(|(queued, _)| queued == id) {
			match ats.iter().position(Option::is_none) {
				_ if ats.contains(&Some(at)) => return,
				Some(free) => ats[free] = Some(at),
				None => return,
			}
		} else {
			if self.queued.len() == QUEUED {
				self.queued.pop_front();
			}
			let mut ats = [None; MOST];
			ats[0] = Some(at);
			self.queued.push_back((*id, ats));
		}
		let mut its = (self.queue.iter_mut()).filter(|wanted| wanted.block.0 == *id);
		if its.any(|wanted| wanted.add(at)) {
			return;
		}
		let mut wanted = LeavesWanted::new((*id, height), aux_get::ROUNDS);
		wanted.add(at);
		self.put_back(wanted);
	}

	/// Queues `wanted`. Allocates nothing.
	pub fn put_back(&mut self, wanted: LeavesWanted) {
		push(&mut self.queue, QUEUE, wanted, LeavesWanted::order);
	}

	/// The next block to be fetched under the rules at `now`, if any's due.
	pub fn next_leaves(&mut self, now: Micros) -> Option<LeavesWanted> {
		let due = self.queue.iter().enumerate();
		let due = due.filter(|(_, wanted)| wanted.tries.is_due(now));
		let (at, _) = due.min_by_key(|(_, wanted)| wanted.order())?;
		Some(self.queue.swap_remove(at))
	}

	/// The next file to be fetched under a rule at `now`, if any's due: not one
	/// the operator's fetching.
	pub fn next_file(&mut self, now: Micros) -> Option<FileWanted> {
		let theirs = self.file_get.as_ref().map(|get| get.hash);
		let due = self.file_queue.iter().enumerate();
		let due = due.filter(|(_, file)| file.tries.is_due(now) && Some(file.hash) != theirs);
		let (at, _) = due.min_by_key(|(_, file)| file.order())?;
		self.changed = true;
		Some(self.file_queue.swap_remove(at))
	}

	/// When what's on the side at `now` is next to be asked for: leaves, files.
	pub fn due_next(&self, now: Micros) -> [Option<Micros>; 2] {
		let later =
			|tries: &Tries| Some(tries.next).filter(|next| (now + 1..Micros::MAX).contains(next));
		let leaves = self.queue.iter().filter_map(|wanted| later(&wanted.tries));
		let files = (self.file_queue.iter()).filter_map(|file| later(&file.tries));
		[leaves.min(), files.min()]
	}

	/// Whether nothing's to be fetched under the rules at `now` but what's on
	/// the side. (If files can't be written, those that are old aren't to be held on to for
	/// that.)
	pub fn is_caught_up(&self, now: Micros) -> bool {
		let mut files = self.file_queue.iter().filter(|_| self.files_at <= now);
		self.follow.is_none()
			&& self.file_follow.is_none()
			&& !(self.queue.iter()).any(|wanted| wanted.tries.is_due(now))
			&& !files.any(|file| file.tries.is_due(now))
	}

	/// The file `wanted` names couldn't be written: it's asked for again, and the others,
	/// after a while ([`PAUSE`]).
	pub fn couldnt_write(&mut self, wanted: FileWanted) {
		self.file_failed = true;
		self.queue_file(wanted);
	}

	/// The subtree `at` of the block `id` was given up on: it may be
	/// queued again.
	pub fn given_up(&mut self, id: &Hash, at: Position) {
		let its = self.queued.iter_mut().filter(|(queued, _)| queued == id);
		for under in its.flat_map(|(_, ats)| ats) {
			under.take_if(|under| *under == at);
		}
	}

	/// It's looked back from the tip again, for what the rules follow. (What's held isn't
	/// fetched again.)
	fn look_again(&mut self) {
		self.followed = None;
		self.queue.clear();
		self.queued.clear();
	}

	/// The operator refuses the file `hash`: it's let go of, whatever it was held for, and
	/// isn't fetched any more. How long it is, if it was held. Allocates.
	pub fn refuse(&mut self, hash: &Hash) -> Option<u64> {
		// (One that's being named is let go of once that's done: see `keeper::file_named`.)
		let is = |get: &FileGet| get.hash == *hash && !get.is_naming();
		let asked = self.file_get.take_if(|get| is(get));
		let followed = self.file_follow.take_if(|(get, _)| is(get));
		for get in asked.into_iter().chain(followed.map(|(get, _)| get)) {
			self.let_go(get);
		}
		self.file_queue.retain(|file| file.hash != *hash);
		self.changed = true;
		self.files.refuse(hash)
	}

	/// The operator refuses it no longer: whether that was so. If one of the last blocks
	/// names it, where a rule takes files, it's fetched.
	pub fn allow(&mut self, hash: &Hash) -> bool {
		let was = self.files.refused.remove(hash);
		if was {
			self.look_again();
		}
		was
	}

	/// The rules are others now: what was queued for the old ones is let go of, and it's
	/// looked back from the tip again.
	pub fn rules_changed(&mut self) {
		self.tell = true;
		self.look_again();
		self.finding = Finding::new();
		let rules = &self.rules;
		let follows = |at: Position| rules.all().any(|rule| rule.files && rule.at == at);
		self.file_queue.retain(|file| follows(file.rule));
		self.untold.retain(|(_, at, _)| follows(*at));
		// (One that's being named is held all the same, as what was fetched before is.)
		let over =
			|(get, file): &mut (FileGet, FileWanted)| !get.is_naming() && !follows(file.rule);
		if let Some((get, _)) = self.file_follow.take_if(over) {
			self.let_go(get);
		}
		self.changed = true;
	}

	/// Whether blocks from before may be looked at now ([`LeavesWanted::from_before`]): not
	/// while so much is waiting that some of it would be let go of for what they name.
	pub fn may_look_back(&self) -> bool {
		let waiting = self
			.file_queue
			.iter()
			.filter(|file| !file.tries.is_asleep());
		self.queue.len() < QUEUE / 2 && waiting.count() < FILE_QUEUE / 2
	}

	/// Whether, at `tip`, blocks are still to be looked at that may name a file that's held
	/// to no later than now.
	pub fn is_looking_back(&self, tip: u32) -> bool {
		let files = self.rules.all().filter(|rule| rule.files);
		let back = files.map(Rule::back).max().unwrap_or(0);
		self.back.is_some_and(|height| height + back > tip)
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
		self.said.forget(peer);
	}

	/// Whether `peer` said it has the files the leaves of `block` overlapping `at` name:
	/// false if it said it has the leaves, and is to say so. Nothing if it said neither, or
	/// fetches no files there.
	pub fn files_of(&self, peer: usize, block: &Hash, at: Position) -> Option<bool> {
		let mut follows = self.follows.get(peer)?.iter().flatten();
		match follows.any(|follow| follow.at.overlaps(at) && !follow.files) {
			true => None,
			false => self.said.of(peer, block, at),
		}
	}

	/// When to ask first for the files that `block` names under `at`, at `now`: at once, if
	/// a peer said it has them; later, if some have the leaves, as they'll say so once they
	/// have the files; and at once if nobody said anything of that block.
	pub fn files_due(&self, block: &Hash, at: Position, now: Micros) -> Micros {
		let said = (0..self.follows.len()).filter_map(|peer| self.files_of(peer, block, at));
		match said.max() {
			Some(false) => now + LATER,
			_ => 0,
		}
	}

	/// Tells `fetch` who to ask first for the pieces of `of`: the leaves of `block` under
	/// one of `ats`, or a file they name if `files`. Those that said they have it, since it
	/// was last asked for if any did; then those that are to, as they follow it. Of how many
	/// it's asked at most, if none of the first is left ([`Tries::of_how_many`]).
	pub fn point_out(
		&self,
		of: &Hash,
		(block, ats): (&Hash, &[Position]),
		files: bool,
		(tries, fetch): (&mut Tries, &mut Fetch),
	) -> usize {
		let mut told = false;
		for (peer, follows) in self.follows.iter().enumerate() {
			let says = |&at: &Position| match files {
				true => self.files_of(peer, block, at) == Some(true),
				false => self.said.of(peer, block, at).is_some(),
			};
			let follows = |&at: &Position| {
				let mut all = follows.iter().flatten();
				all.any(|follow| follow.at.overlaps(at) && (follow.files || !files))
			};
			if (tries.by.has(peer)).unwrap_or_else(|| ats.iter().any(says)) {
				fetch.has_pieces(of, peer);
				told = true;
			} else if ats.iter().any(follows) {
				fetch.may_have_pieces(of, peer);
			}
		}
		tries.told |= told && tries.made == 0;
		tries.of_how_many(fetch.crew())
	}

	/// Files that `block` names under the rule `rule` are to come, or one has: whether some
	/// are `held`. Allocates nothing.
	pub fn to_tell(&mut self, block: &Hash, rule: Position, held: bool) {
		self.changed = true;
		let mut all = self.untold.iter_mut();
		if let Some((_, _, any)) = all.find(|(id, at, _)| (id, *at) == (block, rule)) {
			*any |= held;
		} else if self.untold.len() < UNTOLD {
			self.untold.push((*block, rule, held));
		}
	}

	/// The next block, and the rule, for which no file's to come any more, and we have some:
	/// that's to be told.
	///
	/// (There may be a thousand of each, and it's looked at as often as anything comes: so
	/// only if something changed, and by search.)
	pub fn next_told(&mut self) -> Option<(Hash, Position)> {
		if std::mem::take(&mut self.changed) {
			// To come: fetched, or not asked for yet.
			let waiting = (self.file_queue.iter()).filter(|file| file.tries.made == 0);
			let follow = self.file_follow.iter().map(|(_, file)| file);
			let to_come = &mut self.to_come;
			to_come.clear();
			to_come.extend(follow.chain(waiting).map(|file| (file.block.0, file.rule)));
			to_come.sort_unstable();
			let over = &mut self.over;
			self.untold.retain(|&(block, rule, held)| {
				let comes = to_come.binary_search(&(block, rule)).is_ok();
				over.extend((!comes && held).then_some((block, rule)));
				comes
			});
		}
		self.over.pop()
	}

	/// Whether `peer` follows a subtree overlapping `at`.
	pub fn follows_over(&self, peer: usize, at: Position) -> bool {
		(self.follows.get(peer).into_iter().flatten().flatten())
			.any(|follow| follow.at.overlaps(at))
	}

	/// Queues the file `wanted` names to be fetched under a rule: if it's
	/// queued already, or being fetched, it's held to the later height, in
	/// the larger budget; and it's the newest block's that names it. Allocates
	/// nothing.
	pub fn queue_file(&mut self, wanted: FileWanted) {
		self.changed = true;
		let same = |other: &&mut FileWanted| other.hash == wanted.hash;
		let (until, max) = (wanted.until, wanted.max);
		if let Some((_, other)) = &mut self.file_follow
			&& other.hash == wanted.hash
		{
			(other.until, other.max) = (other.until.max(until), other.max.max(max));
		} else if let Some(other) = self.file_queue.iter_mut().find(same) {
			let (until, max) = (other.until.max(until), other.max.max(max));
			if wanted.block.1 > other.block.1 {
				*other = wanted;
			}
			(other.until, other.max) = (until, max);
		} else {
			push(&mut self.file_queue, FILE_QUEUE, wanted, FileWanted::order);
		}
	}

	/// `bytes` of the budget the rule `rule` has for the block `block` are spent.
	pub fn spent_on(&mut self, (block, rule): (&Hash, Position), bytes: u64) {
		let its = |file: &&mut FileWanted| file.block.0 == *block && file.rule == rule;
		for file in self.file_queue.iter_mut().filter(its) {
			file.max = file.max.saturating_sub(bytes);
		}
	}

	/// A file of the block `block` that had begun to come was given up on: what
	/// else it names comes after what wasn't asked for yet.
	pub fn after_others(&mut self, block: &Hash) {
		self.changed = true;
		let its = |file: &&mut FileWanted| file.block.0 == *block;
		for file in self.file_queue.iter_mut().filter(its) {
			file.tries.made = file.tries.made.max(1);
		}
	}
}

/// `new` into `queue`, of at most `most`: if it's full, the last in `order` is let go of.
fn push<T, K: Ord>(queue: &mut Vec<T>, most: usize, new: T, order: impl Fn(&T) -> K) {
	if queue.len() < most {
		queue.push(new);
	} else if let Some(last) = queue.iter_mut().max_by_key(|wanted| order(wanted))
		&& order(&new) < order(last)
	{
		*last = new;
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	/// A node's aux leaves, in a directory of their own, for `test` to try.
	fn with_aux(name: &str, test: impl FnOnce(&mut Aux)) {
		with_aux_of(name, 2, test);
	}

	/// The same, of a node with room for `peers`.
	fn with_aux_of(name: &str, peers: usize, test: impl FnOnce(&mut Aux)) {
		let dir = std::env::temp_dir().join(format!("tabminer-{name}-{}", std::process::id()));
		let _ = std::fs::remove_dir_all(&dir);
		std::fs::create_dir_all(&dir).unwrap();
		test(&mut Aux::open(&dir, peers, (&[], true)).unwrap());
		std::fs::remove_dir_all(&dir).unwrap();
	}

	fn at(index: u32) -> Position {
		Position::new(4, index).unwrap()
	}

	/// The file `hash`, named first by the block `block` under (4, 0).
	fn file(hash: u8, block: u8) -> FileWanted {
		FileWanted {
			hash: [hash; 32],
			block: ([block; 32], u32::from(block)),
			rule: at(0),
			nth: 0,
			until: 9,
			max: 1000,
			tries: Tries::default(),
		}
	}

	/// Blocks from before are looked at while there's room for what they'd name: what was
	/// given up, and waits for a peer to say it has it, is the first to go, so it doesn't
	/// count. And one rule's given up by itself.
	#[test]
	fn its_looked_back_while_theres_room_for_what_that_finds() {
		with_aux("aux-node-back", |aux| {
			assert!(aux.may_look_back());
			for n in 0..FILE_QUEUE / 2 {
				let mut wanted = file(1, 2);
				wanted.hash[..8].copy_from_slice(&(n as u64).to_le_bytes());
				aux.queue_file(wanted);
			}
			assert!(!aux.may_look_back());
			aux.file_queue[0].tries.sleep();
			assert!(aux.may_look_back());
			for n in 0..QUEUE as u8 / 2 {
				assert!(aux.may_look_back());
				aux.queue((&[n; 32], 1), at(0));
			}
			assert!(!aux.may_look_back());
			// As far back as a rule with files goes, something may be named again.
			assert!(!aux.is_looking_back(200));
			aux.back = Some(101);
			assert!(aux.is_looking_back(200) && !aux.is_looking_back(201));
			let waiting = |aux: &Aux| {
				let mut its = aux.queue.iter().filter(|wanted| wanted.block.0 == [99; 32]);
				its.next()
					.map(|wanted| wanted.under.iter().flatten().count())
			};
			aux.queue.clear();
			aux.queue((&[99; 32], 1), at(0));
			aux.queue((&[99; 32], 1), at(1));
			assert_eq!(waiting(aux), Some(2));
			aux.queue.clear();
			aux.given_up(&[99; 32], at(1));
			aux.queue((&[99; 32], 1), at(0));
			assert_eq!(waiting(aux), None);
			aux.queue((&[99; 32], 1), at(1));
			assert_eq!(waiting(aux), Some(1));
		});
	}

	/// A file that's refused isn't fetched any more, whoever it was for; and what else there
	/// is goes on.
	#[test]
	fn a_file_refused_is_fetched_no_more() {
		with_aux("aux-node-refused", |aux| {
			let (bad, other) = (file(1, 1), file(2, 1));
			for wanted in [other, bad] {
				let get = || FileGet::new(aux.files.dir(), &wanted.hash, 9, 1);
				let gets = (get(), get());
				aux.file_get = Some(gets.0);
				aux.file_follow = Some((gets.1, wanted));
				aux.file_queue = vec![bad, other];
				assert_eq!(aux.refuse(&bad.hash), None);
				let goes_on = wanted.hash != bad.hash;
				assert_eq!(aux.file_get.is_some(), goes_on);
				assert_eq!(aux.file_follow.is_some(), goes_on);
				let waits: Vec<Hash> = aux.file_queue.iter().map(|file| file.hash).collect();
				assert_eq!(waits, [other.hash]);
			}
		});
	}

	#[test]
	fn followers_are_told_once_a_second() {
		with_aux("aux-node", |aux| {
			let now = 10_000_000;
			assert!(aux.may_answer_followers(1, now));
			assert!(!aux.may_answer_followers(1, now + FOLLOWERS_EVERY - 1));
			assert!(aux.may_answer_followers(1, now + FOLLOWERS_EVERY));
			assert!(!aux.may_answer_followers(2, now));
		});
	}

	#[test]
	fn a_file_is_queued_once_and_whats_spent_is_its_rules_alone() {
		with_aux("aux-files", |aux| {
			aux.queue_file(file(1, 1));
			aux.queue_file(file(1, 1));
			aux.queue_file(FileWanted {
				rule: at(1),
				..file(2, 1)
			});
			aux.queue_file(file(3, 2));
			// Off the rest of the same rule's for the same block, and no other's.
			aux.spent_on((&[1; 32], at(0)), 600);
			let maxes: Vec<u64> = aux.file_queue.iter().map(|w| w.max).collect();
			assert_eq!(maxes, [400, 1000, 1000]);
			// Named again, by a later block: it's that one's, to the later height, and
			// asked for anew; by an earlier one, it's only held on.
			assert!(aux.file_queue[0].tries.again((5, true), 3));
			aux.queue_file(FileWanted {
				until: 12,
				max: 300,
				..file(1, 3)
			});
			assert_eq!(aux.file_queue.len(), 3);
			let first = aux.file_queue[0];
			assert_eq!((first.until, first.max, first.block.1), (12, 400, 3));
			assert_eq!(first.tries, Tries::default());
			aux.queue_file(FileWanted {
				until: 20,
				..file(1, 2)
			});
			let first = aux.file_queue[0];
			assert_eq!((first.until, first.max, first.block.1), (20, 1000, 3));
			// Full, the last to be fetched goes: not what's newer.
			aux.file_queue.clear();
			for nth in 0..FILE_QUEUE {
				let mut hash = [0; 32];
				hash[..8].copy_from_slice(&(nth as u64 + 1).to_le_bytes());
				aux.queue_file(FileWanted {
					hash,
					nth,
					..file(0, 5)
				});
			}
			aux.queue_file(file(7, 4));
			let has = |aux: &Aux, hash: u8| aux.file_queue.iter().any(|f| f.hash == [hash; 32]);
			assert!(aux.file_queue.len() == FILE_QUEUE && !has(aux, 7));
			aux.queue_file(file(8, 6));
			assert!(aux.file_queue.len() == FILE_QUEUE && has(aux, 8));
			assert!(!aux.file_queue.iter().any(|f| f.nth == FILE_QUEUE - 1));
		});
	}

	/// The newest block's first, its rules in turn; what no peer had after all that
	/// wasn't asked for yet, and not before it's time.
	#[test]
	fn files_are_fetched_the_newest_first_and_whats_missing_after_all_others() {
		with_aux("aux-order", |aux| {
			let named = |hash, block, rule, nth| FileWanted {
				rule: at(rule),
				nth,
				..file(hash, block)
			};
			for wanted in [
				named(1, 7, 0, 0),
				named(2, 8, 0, 1),
				named(3, 8, 1, 0),
				named(4, 8, 0, 0),
			] {
				aux.queue_file(wanted);
			}
			let mut first = aux.next_file(0).unwrap();
			assert_eq!(first.hash, [4; 32]);
			// No peer has it: on the side for a while.
			assert!(first.tries.again((0, true), 3));
			aux.queue_file(first);
			assert_eq!(aux.due_next(0), [None, Some(LATER)]);
			assert!(!aux.is_caught_up(0));
			let next = |aux: &mut Aux, now| aux.next_file(now).map(|file| file.hash[0]);
			assert_eq!(next(aux, 0), Some(3));
			// Once it's time, it's after the others still.
			assert_eq!(next(aux, LATER), Some(2));
			aux.after_others(&[7; 32]);
			assert_eq!(next(aux, 0), Some(1));
			assert_eq!(next(aux, LATER - 1), None);
			assert!(aux.is_caught_up(LATER - 1) && !aux.is_caught_up(LATER));
			assert_eq!(next(aux, LATER), Some(4));
			// Tried so often, it's given up; but not for as long as nobody's there to
			// be asked.
			let mut tries = Tries::default();
			assert!((0..10).all(|_| tries.again((0, false), 2)));
			assert!(tries.again((0, true), 2) && !tries.again((0, true), 2));
		});
	}

	/// What a peer said it has is remembered, the last of it, and as long as it's there.
	#[test]
	fn what_a_peer_says_it_has_is_remembered_and_says_when_to_ask() {
		with_aux("aux-said", |aux| {
			let block = |k: u8| [k; 32];
			let said = |k: u8, at, files| Said {
				block: block(k),
				at,
				files,
			};
			assert_eq!(aux.files_due(&block(1), at(0), 7), 0);
			assert!(aux.said.note(0, said(1, at(0), false)));
			assert!(!aux.said.note(0, said(1, at(0), false)));
			assert!(!aux.said.note(2, said(1, at(0), false)));
			// It has the leaves, and will say when it has the files: they're asked for
			// then, or later if it doesn't.
			assert_eq!(aux.said.of(0, &block(1), Position::ROOT), Some(false));
			assert_eq!(aux.files_due(&block(1), at(0), 7), 7 + LATER);
			assert_eq!(aux.files_due(&block(1), at(1), 7), 0);
			assert_eq!(aux.files_due(&block(2), at(0), 7), 0);
			// One that has no files there says nothing of them; one that has is enough.
			let follow = |files| Some(crate::aux_follow::Follow { at: at(0), files });
			aux.follows[0][0] = follow(false);
			assert_eq!(aux.files_of(0, &block(1), at(0)), None);
			assert_eq!(aux.files_due(&block(1), at(0), 7), 0);
			aux.follows[0][0] = follow(true);
			assert_eq!(aux.files_of(0, &block(1), at(0)), Some(false));
			assert!(aux.said.note(1, said(1, Position::ROOT, true)));
			assert_eq!(aux.files_due(&block(1), at(0), 7), 0);
			assert!(aux.said.note(0, said(1, at(0), true)));
			// Having said it has the files, it's not taken back; and it's said once.
			assert!(!aux.said.note(0, said(1, at(0), true)));
			assert!(!aux.said.note(0, said(1, at(0), false)));
			assert_eq!(aux.files_of(0, &block(1), at(0)), Some(true));
			// The oldest is let go of for the newest; and all once it's gone.
			for k in 0..SAID as u8 {
				assert_eq!(aux.said.of(0, &block(1), at(0)), Some(true));
				assert!(aux.said.note(0, said(k + 2, at(0), false)));
			}
			assert_eq!(aux.said.of(0, &block(1), at(0)), None);
			assert!(aux.said.of(0, &block(2), at(0)).is_some());
			aux.disconnect(0);
			assert_eq!(aux.said.of(0, &block(2), at(0)), None);
			assert_eq!(aux.said.of(1, &block(1), at(0)), Some(true));
		});
	}

	/// Of more peers each time; but only of those that say they have it, if that's why
	/// it's asked for: which is no try, but the first. Given up, it sleeps till one does.
	#[test]
	fn what_no_peer_had_is_asked_of_more_or_of_who_says_it_has_it() {
		let mut tries = Tries::default();
		assert_eq!(tries.of_how_many(8), 8);
		assert!(tries.again((0, true), 3));
		assert_eq!(
			(tries.made, tries.next, tries.of_how_many(8)),
			(1, LATER, 16)
		);
		for _ in 0..5 {
			tries.wake(3);
			assert!(tries.is_due(0) && tries.of_how_many(8) == 1);
			assert!(tries.again((0, true), 3) && !tries.is_due(0));
			assert_eq!((tries.made, tries.of_how_many(8)), (1, 16));
		}
		assert!(tries.again((0, true), 3) && !tries.again((0, true), 3));
		tries.sleep();
		assert!(!tries.is_due(Micros::MAX - 1));
		tries.wake(3);
		assert!(tries.is_due(0) && !tries.again((0, true), 3));
		// The first is one, whoever was asked.
		let mut tries = Tries::default();
		tries.wake(3);
		assert!(!tries.again((0, true), 1));
		// Who woke it is known, if not too many did, till it's asked for.
		for peer in [4, 2, 4, 2] {
			tries.wake(peer);
		}
		let by = |tries: &Tries| [2, 3, 4].map(|peer| tries.by.has(peer));
		assert_eq!(by(&tries), [Some(true), Some(false), Some(true)]);
		(5..11).for_each(|peer| tries.wake(peer));
		assert_eq!(by(&tries), [Some(true), Some(false), Some(true)]);
		(11..40).for_each(|peer| tries.wake(peer));
		assert_eq!(by(&tries), [None; 3]);
		assert!(!tries.again((0, true), 1) && tries.by == Tellers::default());
		assert_eq!(by(&tries), [None; 3]);
		// Asleep, it's not what there's to wait for.
		with_aux("aux-asleep", |aux| {
			let mut asleep = file(1, 1);
			asleep.tries.sleep();
			aux.queue_file(asleep);
			assert!(aux.is_caught_up(5) && aux.due_next(5) == [None, None]);
			assert_eq!(aux.next_file(5), None);
			aux.file_queue[0].tries.next = 9;
			assert_eq!(aux.due_next(5), [None, Some(9)]);
		});
	}

	/// All that say they have a file are told of, in whatever place they are, and more of them
	/// than are asked at once: which of those, it's for the fetching to say. And if any does,
	/// only those are asked.
	#[test]
	fn all_that_say_they_have_it_are_told_of() {
		let sizes = crate::fetch::Sizes {
			rooms: 4,
			peers: 10,
			crew: 2,
			wants: 8,
		};
		with_aux_of("aux-told-of", sizes.peers, |aux| {
			let (id, block) = ([1; 32], [2; 32]);
			let told_of = |having: std::ops::Range<usize>| {
				let mut fetch = Fetch::new(sizes, [5; 32]);
				let mut tries = Tries::default();
				having.for_each(|peer| tries.by.add(peer));
				if tries.by == Tellers::default() {
					// (Some did, and none of these.)
					tries.by.add(99);
				}
				let who = (&mut tries, &mut fetch);
				let most = aux.point_out(&id, (&block, &[at(0)]), true, who);
				let said = |peer: &usize| fetch.said_it_has(&id, *peer);
				(most, (0..sizes.peers).filter(said).collect::<Vec<_>>())
			};
			assert_eq!(told_of(0..0), (2, vec![]));
			assert_eq!(told_of(0..1), (1, vec![0]));
			assert_eq!(told_of(5..9), (1, vec![5, 6, 7, 8]));
		});
	}

	/// That a block's files are here is told once none under the rule is to come, if there
	/// are any: again if one comes after all.
	#[test]
	fn a_blocks_files_are_told_of_once_none_is_to_come() {
		with_aux("aux-told", |aux| {
			let block = [1; 32];
			aux.queue_file(file(1, 1));
			aux.queue_file(file(2, 1));
			aux.to_tell(&block, at(0), false);
			assert_eq!(aux.next_told(), None);
			// The first is here; the second's fetched; then no peer has it.
			aux.file_queue.remove(0);
			aux.to_tell(&block, at(0), true);
			assert_eq!(aux.next_told(), None);
			let hash = aux.file_queue[0].hash;
			let mut second = aux.next_file(0).unwrap();
			let get = FileGet::new(aux.files.dir(), &hash, 9, 1);
			aux.file_follow = Some((get, second));
			assert_eq!(aux.next_told(), None);
			aux.file_follow = None;
			assert!(second.tries.again((0, true), 3));
			aux.queue_file(second);
			// (Another rule's, or block's, is nothing to it.)
			aux.queue_file(FileWanted {
				rule: at(1),
				..file(3, 1)
			});
			aux.queue_file(file(4, 2));
			assert_eq!(aux.next_told(), Some((block, at(0))));
			assert_eq!(aux.next_told(), None);
			aux.to_tell(&block, at(0), true);
			assert_eq!(aux.next_told(), Some((block, at(0))));
			// With none of them here, there's nothing to tell.
			aux.to_tell(&block, at(0), false);
			assert_eq!(aux.next_told(), None);
			assert!(aux.untold.is_empty());
		});
	}

	#[test]
	fn a_blocks_subtree_is_queued_once_unless_given_up_on() {
		with_aux("aux-queue", |aux| {
			// A block is one fetch, whatever it's wanted under.
			aux.queue((&[1; 32], 5), at(15));
			aux.queue((&[1; 32], 5), at(15));
			aux.queue((&[1; 32], 5), at(3));
			assert_eq!(aux.queue.len(), 1);
			let under = aux.queue[0].under;
			assert_eq!(under[..3], [Some(at(15)), Some(at(3)), None]);
			aux.queue.clear();
			aux.queue((&[1; 32], 5), at(15));
			assert!(aux.queue.is_empty());
			aux.given_up(&[1; 32], at(15));
			aux.queue((&[1; 32], 5), at(15));
			assert_eq!(aux.queue.len(), 1);
			// What no peer had is after all that wasn't asked for yet, however new.
			aux.queue((&[2; 32], 9), at(15));
			let mut newest = aux.next_leaves(0).unwrap();
			assert_eq!(newest.block.1, 9);
			assert!(newest.tries.again((0, true), 8));
			aux.put_back(newest);
			let heights: Vec<u32> = std::iter::from_fn(|| aux.next_leaves(LATER))
				.map(|wanted| wanted.block.1)
				.collect();
			assert_eq!(heights, [5, 9]);
			// On the side alone, it keeps nothing else waiting.
			aux.put_back(newest);
			assert!(aux.is_caught_up(LATER - 1) && !aux.is_caught_up(LATER));
			assert_eq!(aux.due_next(0), [Some(LATER), None]);
			// The newest first; and bounded: the oldest go.
			aux.queue.clear();
			let height = |k: usize| k as u32 + 10;
			for k in 0..QUEUE + 3 {
				aux.queue((&[k as u8 + 3; 32], height(k)), at(15));
			}
			assert_eq!(aux.queue.len(), QUEUE);
			let next = std::iter::from_fn(|| aux.next_leaves(0));
			let heights: Vec<u32> = next.map(|wanted| wanted.block.1).collect();
			assert_eq!(
				heights,
				(3..QUEUE + 3).rev().map(height).collect::<Vec<_>>()
			);
			for k in 0..2 * QUEUED {
				let mut id = [9; 32];
				id[..8].copy_from_slice(&(k as u64).to_le_bytes());
				aux.queue((&id, 5), at(15));
			}
			assert_eq!(aux.queued.len(), QUEUED);
		});
	}
}
