//! Fetching a block's aux leaves, or one subtree's: only ever because the
//! node's operator asked, by `aux get` or a follow rule. See `docs/aux-leaves.md`.
//!
//! The positions overlapping the subtree are asked for from the top down
//! (`GET_LEAVES`), each answer checked against the hash its asker holds:
//! the header's `aux` at the root, then those of the answers above. Each is
//! a piece the block downloader takes whole, of any peer, at the pace each
//! peer's way bears ([`crate::fetch`]): here is only which are wanted
//! ([`Pieces`], for files' too), and when to give up. Nothing here has a
//! clock or a socket.
//!
//! A block is fetched once for all the follow rules ([`Get::under`]): each
//! subtree is done as soon as what's of it is here, or its byte budget is
//! spent, whatever the others wait for. And it's brief: what no peer has is
//! passed over, and it's over once there's nothing else to fetch, so it holds
//! up no other block. It's for whoever began it to begin it again.

use crate::aux_follow::{MOST, PerRule};
use crate::aux_kept::Answers;
use crate::aux_tree::{Answer, HASHES, LEAF_BYTES, Position};
use crate::domain::Hash;
use crate::fetch::{Fetch, Micros};
use crate::packet::Asked;
use crate::touch;

/// How long after every peer said it hasn't a piece they're asked again.
pub const LATER: Micros = 10_000_000;
/// How long with nothing coming, from peers that don't say, is as if they
/// had said they haven't it.
pub const STALL: Micros = 20_000_000;
/// How many times every peer is asked before it's given up.
pub const ROUNDS: u32 = 8;
/// How many of a tree's positions are fetched at once: so what comes past a
/// budget is bounded too.
pub const FLIGHT: usize = 16;
/// The pieces there's room for that wait to be fetched: those of a file of 16 MiB, or of the
/// most leaves the default rules take, many times over.
const PIECES: usize = 256;
/// What an answer that's only leaves counts for in a budget, at the least. A tree can be made of
/// very many of one leaf each: they'd be nearly nothing of it, and take as long as any
/// others to ask for, to check and to write. (Of a tree that's spread evenly each has over a
/// hundred, or it's the only one.)
pub const LEAST: usize = 1024;

/// A piece to fetch: what's asked, its bytes (0 if not known), and the hash
/// it's to have.
#[derive(Clone, Copy, Debug)]
struct Piece {
	asked: Asked,
	len: usize,
	hash: Hash,
	/// It was looked for among what's held, and isn't.
	looked: bool,
}

/// The pieces of one thing (a block's leaves, a file) being fetched.
#[derive(Debug, Default)]
pub struct Pieces {
	id: Hash,
	/// Those to be fetched next, the last first; and those being fetched.
	wants: Vec<Piece>,
	out: Vec<Piece>,
	flight: usize,
	rounds: u32,
	most_rounds: u32,
	/// When peers that said they haven't it are asked again.
	later: Option<Micros>,
	/// When a piece last came, or they were last asked again.
	heard: Option<Micros>,
	came: bool,
	/// Those no peer has are passed over, not waited for: none of so many as were asked.
	brief: Option<usize>,
	/// Those that were.
	missing: Vec<Piece>,
}

/// What pieces wait for.
#[derive(Debug, PartialEq, Eq)]
pub enum Step {
	/// For them to come: looked at again then, at the latest.
	Wait(Micros),
	/// None is wanted.
	Done,
	/// No peer has them.
	GivenUp,
}

impl Pieces {
	/// None, with room for [`PIECES`], so many at once at the most.
	pub fn with_room(flight: usize) -> Self {
		let none = Piece {
			asked: Asked::Block,
			len: 0,
			hash: [0; 32],
			looked: false,
		};
		Self {
			wants: touch::room(PIECES, none),
			out: touch::room(flight, none),
			missing: touch::room(PIECES, none),
			..Self::default()
		}
	}

	/// Those of `id` from now on, so many at once, every peer asked `rounds` times; none is
	/// wanted yet. In the room there is: what was needed beyond that at first isn't kept.
	pub fn begin(&mut self, id: &Hash, flight: usize, rounds: u32) {
		for pieces in [&mut self.wants, &mut self.out, &mut self.missing] {
			pieces.clear();
			pieces.shrink_to(PIECES);
		}
		*self = Self {
			id: *id,
			wants: std::mem::take(&mut self.wants),
			out: std::mem::take(&mut self.out),
			missing: std::mem::take(&mut self.missing),
			flight,
			most_rounds: rounds,
			..Self::default()
		};
	}

	/// Whether those no peer has are to be passed over, and it's given up once
	/// there's nothing else to fetch: not waited for, and asked for again. No peer
	/// has one if none of so many has, or says it has.
	pub fn brief(&mut self, most: Option<usize>) {
		self.brief = most;
	}

	/// `asked`, of `len` bytes (0 if that's not known), that's to have
	/// `hash`, is wanted.
	pub fn want(&mut self, asked: Asked, len: usize, hash: Hash) {
		self.wants.push(Piece {
			asked,
			len,
			hash,
			looked: false,
		});
	}

	/// The next to be fetched that wasn't looked for among what's held yet, and
	/// its hash.
	pub fn next_want(&self) -> Option<(Asked, Hash)> {
		let piece = self.wants.iter().rev().find(|piece| !piece.looked)?;
		Some((piece.asked, piece.hash))
	}

	/// `asked`, that's wanted, is held already; or it isn't.
	pub fn had(&mut self, asked: Asked, held: bool) {
		match held {
			true => self.wants.retain(|piece| piece.asked != asked),
			false => (self.wants.iter_mut())
				.filter(|piece| piece.asked == asked)
				.for_each(|piece| piece.looked = true),
		}
	}

	pub fn is_empty(&self) -> bool {
		self.all().next().is_none()
	}

	/// Those not here yet.
	fn all(&self) -> impl Iterator<Item = &Piece> {
		(self.wants.iter().chain(&self.out)).chain(&self.missing)
	}

	/// Those `needed` says aren't, aren't wanted any more.
	fn keep(&mut self, needed: impl Fn(Asked) -> bool, fetch: &mut Fetch) {
		for piece in self.out.iter().filter(|piece| !needed(piece.asked)) {
			fetch.forget_piece(piece.asked, &self.id);
		}
		for pieces in [&mut self.wants, &mut self.out, &mut self.missing] {
			pieces.retain(|piece| needed(piece.asked));
		}
	}

	/// Those being fetched.
	#[cfg(test)]
	pub fn out(&self) -> Vec<Asked> {
		self.out.iter().map(|piece| piece.asked).collect()
	}

	/// The hash `asked` is to have, if it's being fetched.
	pub fn expects(&self, asked: Asked) -> Option<Hash> {
		let piece = self.out.iter().find(|piece| piece.asked == asked)?;
		Some(piece.hash)
	}

	/// `asked` came, and holds.
	pub fn took(&mut self, asked: Asked) {
		self.out.retain(|piece| piece.asked != asked);
		(self.rounds, self.came) = (0, true);
	}

	/// `peer` says it holds what's wanted: it's asked, at once.
	pub fn hint(&mut self, peer: usize, fetch: &mut Fetch) {
		fetch.has_pieces(&self.id, peer);
		(self.later, self.heard) = (None, None);
		self.wants.append(&mut self.missing);
	}

	/// None is wanted any more.
	pub fn clear(&mut self, fetch: &mut Fetch) {
		for piece in &self.out {
			fetch.forget_piece(piece.asked, &self.id);
		}
		self.out.clear();
		self.wants.clear();
		self.missing.clear();
	}

	/// Has `fetch` fetch them, at `now`.
	pub fn step(&mut self, now: Micros, fetch: &mut Fetch) -> Step {
		if self.is_empty() {
			return Step::Done;
		}
		if std::mem::take(&mut self.came) {
			self.heard = Some(now);
		}
		if self.later.is_some_and(|later| now >= later) {
			self.later = None;
			self.heard = Some(now);
			fetch.ask_again(&self.id);
		}
		let heard = *self.heard.get_or_insert(now);
		let mut lacking = false;
		loop {
			while self.out.len() < self.flight
				&& let Some(piece) = self.wants.pop()
			{
				self.out.push(piece);
			}
			let (id, brief) = (self.id, self.brief);
			let passed = self.out.extract_if(.., |piece| {
				// (If there's no room for it now, it's wanted again next time.)
				if !fetch.want_piece(piece.asked, &id, piece.len) {
					return false;
				}
				let lacks = fetch.is_lacking(piece.asked, &id);
				lacking |= lacks;
				let pass = brief
					.is_some_and(|most| lacks || fetch.is_unanswered(piece.asked, &id, now, most));
				if pass {
					fetch.forget_piece(piece.asked, &id);
				}
				pass
			});
			let before = self.missing.len();
			self.missing.extend(passed);
			if self.missing.len() == before || self.wants.is_empty() {
				break;
			}
		}
		if self.brief.is_some() {
			if !self.out.is_empty() && now < heard + STALL {
				return Step::Wait(heard + STALL);
			}
			self.clear(fetch);
			return Step::GivenUp;
		}
		if let Some(later) = self.later {
			return Step::Wait(later);
		}
		if !lacking && now < heard + STALL {
			return Step::Wait(heard + STALL);
		}
		self.rounds += 1;
		if self.rounds >= self.most_rounds {
			self.clear(fetch);
			return Step::GivenUp;
		}
		self.later = Some(now + LATER);
		Step::Wait(now + LATER)
	}
}

/// A subtree a block is fetched under, and how far that's come.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Under {
	pub at: Position,
	/// The leaves found in it.
	pub leaves: usize,
	/// The bytes of it that were taken: 37 a leaf, and 32 a hash between them. (The hashes
	/// above it aren't its: how many there are is up to what else the block has, which is
	/// others'.)
	pub spent: u64,
	/// The same, but [`LEAST`] at the least for each answer that's only leaves: no more's
	/// fetched once that's as much as the budget.
	cost: u64,
	budget: u64,
	/// It stopped at the budget, with more to fetch: what came is kept.
	pub over: bool,
}

impl Under {
	pub const NONE: Self = Self {
		at: Position::ROOT,
		leaves: 0,
		spent: 0,
		cost: 0,
		budget: 0,
		over: false,
	};

	/// The subtree `at`; once `budget` bytes of it are taken, no more of it is
	/// fetched.
	pub fn new(at: Position, budget: u64) -> Self {
		Self {
			at,
			budget,
			..Self::NONE
		}
	}
}

/// A fetch of the block `id`'s leaves, under some subtrees.
#[derive(Debug)]
pub struct Get {
	pub id: Hash,
	pub height: u32,
	/// Those not done; and those done since they were last taken.
	unders: Vec<Under>,
	ended: Vec<Under>,
	pieces: Pieces,
	/// The answers taken, to be held; and whether any came from a peer.
	pub taken: Answers,
	pub is_fetched: bool,
}

/// What a fetch has all it has in, one after another.
#[derive(Debug, Default)]
pub struct Room {
	pieces: Pieces,
	taken: Answers,
	unders: Vec<Under>,
	ended: Vec<Under>,
}

impl Room {
	/// For a block that's as full as the default rules take it. Allocates: made once.
	pub fn new() -> Self {
		Self {
			pieces: Pieces::with_room(FLIGHT),
			taken: Answers::with_room(),
			unders: Vec::with_capacity(MOST),
			ended: Vec::with_capacity(MOST),
		}
	}
}

/// What a fetch does next.
#[derive(Debug, PartialEq, Eq)]
pub enum Next {
	/// Nothing until then, or a piece comes.
	Wait(Micros),
	/// It's all here, or as much as the budgets let be.
	Done,
	/// No peer has the rest.
	GivenUp,
}

impl Get {
	/// A fetch of `target` of the block `id` at `height`, whose header's
	/// `aux` is `aux`. Allocates.
	pub fn new(block: (Hash, u32), aux: Hash, target: Position) -> Self {
		Self::of(Room::default(), block, aux, &[Under::new(target, u64::MAX)])
	}

	/// The same of `unders`, for the rules, in `room`: what none of `most` peers has is
	/// passed over ([`Pieces::brief`]). Allocates nothing, if the block's no fuller than
	/// there's room for.
	pub fn under(room: Room, block: (Hash, u32), aux: Hash, unders: &[Under], most: usize) -> Self {
		let mut get = Self::of(room, block, aux, unders);
		get.pieces.brief(Some(most));
		get
	}

	fn of(room: Room, (id, height): (Hash, u32), aux: Hash, unders: &[Under]) -> Self {
		let Room {
			mut pieces,
			mut taken,
			unders: mut all,
			mut ended,
		} = room;
		pieces.begin(&id, FLIGHT, ROUNDS);
		taken.clear();
		all.clear();
		all.extend_from_slice(unders);
		ended.clear();
		if aux != [0; 32] && !unders.is_empty() {
			pieces.want(Asked::Leaves(Position::ROOT), 0, aux);
		}
		Self {
			id,
			height,
			unders: all,
			ended,
			pieces,
			taken,
			is_fetched: false,
		}
	}

	/// It's over: what it was in, for the next.
	pub fn into_room(self) -> Room {
		Room {
			pieces: self.pieces,
			taken: self.taken,
			unders: self.unders,
			ended: self.ended,
		}
	}

	/// Every peer is asked so many times before it's given up, not
	/// [`ROUNDS`].
	#[cfg(test)]
	fn rounds(mut self, most: u32) -> Self {
		self.pieces.most_rounds = most;
		self
	}

	/// The subtrees not done.
	pub fn left(&self) -> &[Under] {
		&self.unders
	}

	/// Those done since this was last called, once [`Get::next`] was.
	pub fn ended(&mut self) -> PerRule<Under> {
		let mut ended = PerRule::new(Under::NONE);
		(self.ended.drain(..)).for_each(|under| ended.push(under));
		ended
	}

	/// `peer` says it holds what's wanted: it's asked, at once.
	pub fn hint(&mut self, peer: usize, fetch: &mut Fetch) {
		self.pieces.hint(peer, fetch);
	}

	/// The position to be looked for next among what's held, and the hash it's
	/// to have: it is ([`Get::had`]), or it isn't ([`Get::hasnt`]).
	pub fn want(&self) -> Option<(Position, Hash)> {
		match self.pieces.next_want()? {
			(Asked::Leaves(at), hash) => Some((at, hash)),
			_ => None,
		}
	}

	/// What to do at `now`.
	pub fn next(&mut self, now: Micros, fetch: &mut Fetch) -> Next {
		// What only those past their budgets wanted, and was being fetched.
		let (pieces, unders) = (&mut self.pieces, &mut self.unders);
		pieces.keep(|asked| is_needed(unders, asked), fetch);
		let ended = &mut self.ended;
		unders.retain(|under| {
			let more = !under.over && pieces.all().any(|piece| is_of(piece, under.at));
			if !more {
				ended.push(*under);
			}
			more
		});
		match self.pieces.step(now, fetch) {
			Step::Wait(at) => Next::Wait(at),
			Step::Done => Next::Done,
			Step::GivenUp => Next::GivenUp,
		}
	}

	/// `answer` came for `at`: whether it holds, and then it's taken; `None`
	/// if it isn't being fetched.
	pub fn came(&mut self, at: Position, answer: &Answer) -> Option<bool> {
		let hash = self.pieces.expects(Asked::Leaves(at))?;
		if !answer.check(at, &hash) {
			return Some(false);
		}
		self.pieces.took(Asked::Leaves(at));
		self.is_fetched = true;
		self.add(at, hash, answer);
		Some(true)
	}

	/// `answer`, checked, for the position `at` that's wanted: held already.
	pub fn had(&mut self, at: Position, hash: Hash, answer: &Answer) {
		self.pieces.had(Asked::Leaves(at), true);
		self.add(at, hash, answer);
	}

	/// What's wanted at `at` isn't held.
	pub fn hasnt(&mut self, at: Position) {
		self.pieces.had(Asked::Leaves(at), false);
	}

	/// `answer`, for `at`: its positions that overlap the subtrees are wanted,
	/// and its leaves in each counted. None's taken that no subtree needs any more.
	fn add(&mut self, at: Position, hash: Hash, answer: &Answer) {
		if !is_needed(&self.unders, Asked::Leaves(at)) {
			return;
		}
		let (hashes, least) = match answer.hashes {
			Some(_) => (HASHES * 32, 0),
			None => (0, LEAST),
		};
		let to = |under: &&mut Under| !under.over && under.at.overlaps(at);
		for under in self.unders.iter_mut().filter(to) {
			let leaves = (answer.leaves().iter())
				.filter(|leaf| leaf.at.overlaps(under.at))
				.count();
			under.leaves += leaves;
			let (hashes, least) = match under.at.contains(at) {
				true => (hashes, least),
				false => (0, 0),
			};
			let bytes = hashes + leaves * LEAF_BYTES;
			under.spent += bytes as u64;
			under.cost += bytes.max(least) as u64;
		}
		for (pos, hash) in answer.below(at) {
			if is_needed(&self.unders, Asked::Leaves(pos)) {
				self.pieces.want(Asked::Leaves(pos), 0, hash);
			}
		}
		self.taken.push(at, hash, answer);
		for under in self.unders.iter_mut() {
			let more = self.pieces.all().any(|piece| is_of(piece, under.at));
			under.over |= under.cost >= under.budget && more;
		}
		let unders = &self.unders;
		(self.pieces.wants).retain(|piece| is_needed(unders, piece.asked));
	}
}

/// Whether `piece` has any of the subtree `at`.
fn is_of(piece: &Piece, at: Position) -> bool {
	matches!(piece.asked, Asked::Leaves(pos) if pos.overlaps(at))
}

/// Whether any of `unders` is to have more of `asked`.
fn is_needed(unders: &[Under], asked: Asked) -> bool {
	let Asked::Leaves(at) = asked else {
		return false;
	};
	(unders.iter()).any(|under| !under.over && under.at.overlaps(at))
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::aux_tree::{self, Leaf};
	use crate::fetch::Sizes;

	const ID: Hash = [1; 32];

	fn fetch(peers: usize) -> Fetch {
		let sizes = Sizes {
			rooms: 1,
			peers: 4,
			crew: 1,
			wants: 2 * FLIGHT,
		};
		let mut fetch = Fetch::new(sizes, [5; 32]);
		for peer in 0..peers {
			fetch.connect(peer, [1; 16], true, 1);
		}
		fetch
	}

	/// 40,000 leaves under (4, 3), and one at (4, 9): so 16 lists of 2,048
	/// at depth 8 at most, under hashes at (4, 3), under those at the root.
	fn tree() -> Vec<Leaf> {
		let leaf = |depth, index, value: u32| {
			let mut bytes = [0; 32];
			bytes[..4].copy_from_slice(&value.to_le_bytes());
			Leaf {
				at: Position::new(depth, index).unwrap(),
				value: bytes,
			}
		};
		let mut leaves: Vec<Leaf> = (0..40_000).map(|k| leaf(20, (3 << 16) | k, k)).collect();
		leaves.push(leaf(4, 9, 99));
		aux_tree::sort(&mut leaves);
		leaves
	}

	/// The positions being fetched.
	fn out(get: &Get) -> Vec<Position> {
		let at = |asked: &Asked| match asked {
			Asked::Leaves(at) => *at,
			_ => panic!("{asked:?}"),
		};
		get.pieces.out().iter().map(at).collect()
	}

	#[test]
	fn a_subtree_is_fetched_from_the_top_down_many_at_once() {
		let leaves = tree();
		let aux = aux_tree::root(&leaves);
		let target = Position::new(4, 3).unwrap();
		let mut fetch = fetch(1);
		let mut get = Get::new((ID, 5), aux, target);
		let mut flights = Vec::new();
		let mut now = 0;
		loop {
			match get.next(now, &mut fetch) {
				Next::Wait(at) => assert_eq!(at, now + STALL),
				Next::Done => break,
				next => panic!("{next:?}"),
			}
			let asked = out(&get);
			assert!(asked.iter().all(|at| at.overlaps(target)));
			flights.push(asked.len());
			for at in asked {
				let answer = Answer::of(&leaves, at);
				assert_eq!(get.came(at, &answer), Some(true));
				assert_eq!(get.came(at, &answer), None);
			}
			now += 1;
		}
		// The root, (4, 3), then ten at depth 8, of 4,096 each: hashes; then
		// 16 lists under each, so many at once.
		assert_eq!(flights[..3], [1, 1, 10]);
		assert!(flights[3..flights.len() - 1].iter().all(|&n| n == FLIGHT));
		let [under] = get.ended()[..] else {
			panic!("one");
		};
		assert_eq!(
			(under.at, under.leaves, under.over),
			(target, 40_000, false)
		);
		let all = get.taken.all();
		let taken: usize = all.iter().map(|(_, _, answer)| answer.leaves().len()).sum();
		assert_eq!(taken, 40_000);
		assert!(all.iter().all(|(at, hash, answer)| answer.check(*at, hash)));
	}

	#[test]
	fn an_answer_that_isnt_so_isnt_taken() {
		let leaves = tree();
		let aux = aux_tree::root(&leaves);
		let mut fetch = fetch(1);
		let mut get = Get::new((ID, 5), aux, Position::ROOT);
		let answer = Answer::of(&leaves, Position::ROOT);
		// Not before it's asked for.
		assert_eq!(get.came(Position::ROOT, &answer), None);
		get.next(0, &mut fetch);
		let wrong = Answer::of(&leaves[1..], Position::ROOT);
		assert_eq!(get.came(Position::ROOT, &wrong), Some(false));
		assert_eq!(out(&get), [Position::ROOT]);
		assert_eq!(get.came(Position::ROOT, &answer), Some(true));
	}

	#[test]
	fn a_fetch_nobody_can_answer_is_given_up_in_time() {
		let aux = aux_tree::root(&tree());
		// Nobody there: each round as soon as it's known, then later.
		let mut none = fetch(0);
		let mut get = Get::new((ID, 5), aux, Position::ROOT).rounds(3);
		assert_eq!(get.next(0, &mut none), Next::Wait(LATER));
		assert_eq!(get.next(1, &mut none), Next::Wait(LATER));
		assert_eq!(get.next(LATER, &mut none), Next::Wait(2 * LATER));
		assert_eq!(get.next(2 * LATER, &mut none), Next::GivenUp);
		assert!(out(&get).is_empty() && !none.wants_any(&ID));
		assert_eq!(get.next(2 * LATER, &mut none), Next::Done);
		// One that never says: once it's stalled. What comes begins it anew.
		let mut silent = fetch(1);
		let mut get = Get::new((ID, 5), aux, Position::ROOT).rounds(2);
		assert_eq!(get.next(5, &mut silent), Next::Wait(5 + STALL));
		assert_eq!(get.next(4 + STALL, &mut silent), Next::Wait(5 + STALL));
		let answer = Answer::of(&tree(), Position::ROOT);
		assert_eq!(get.came(Position::ROOT, &answer), Some(true));
		let now = 6 + STALL;
		assert_eq!(get.next(now, &mut silent), Next::Wait(now + STALL));
		let stalled = now + STALL;
		assert_eq!(get.next(stalled, &mut silent), Next::Wait(stalled + LATER));
		// A peer says it has them: at once.
		get.hint(0, &mut silent);
		let next = get.next(stalled + 1, &mut silent);
		assert_eq!(next, Next::Wait(stalled + 1 + STALL));
		let again = stalled + 1 + STALL;
		assert_eq!(get.next(again, &mut silent), Next::GivenUp);
		// What comes between two rounds has them counted from the first.
		let mut slow = fetch(1);
		let mut get = Get::new((ID, 5), aux, Position::ROOT).rounds(2);
		get.next(0, &mut slow);
		assert_eq!(get.next(STALL, &mut slow), Next::Wait(STALL + LATER));
		assert_eq!(get.came(Position::ROOT, &answer), Some(true));
		let again = STALL + LATER;
		assert_eq!(get.next(again, &mut slow), Next::Wait(again + STALL));
		let again = again + STALL;
		assert_eq!(get.next(again, &mut slow), Next::Wait(again + LATER));
	}

	/// A rule's fetch of `tree` under `at`, of `budget` bytes.
	fn under(at: Position, budget: u64) -> Get {
		let aux = aux_tree::root(&tree());
		Get::under(Room::default(), (ID, 5), aux, &[Under::new(at, budget)], 8)
	}

	/// A tree may have very many leaves that are answered for one by one. They don't come to
	/// much of a budget, but there's an end to them: each counts for [`LEAST`].
	#[test]
	fn a_tree_of_lone_leaves_stops_at_its_budget_too() {
		// Beside each of a path's positions there's one leaf; and at its end as many as
		// aren't answered for at once.
		let leaf = |at, n: u32| Leaf {
			at,
			value: crate::blake3::hash(&n.to_le_bytes()),
		};
		let mut leaves: Vec<Leaf> = (0..16 * 16)
			.map(|n| leaf(Position::new(8, n).unwrap(), n))
			.collect();
		for under in 0..16 {
			let at = Position::new(8, 16 * under).unwrap();
			leaves.retain(|leaf| leaf.at != at);
			let many = (0..3_000).map(|n| Position::new(24, (at.index << 16) | n).unwrap());
			leaves.extend(many.map(|at| leaf(at, at.index)));
		}
		aux_tree::sort(&mut leaves);
		let fetched = |budget: u64| {
			let mut fetch = fetch(1);
			let aux = aux_tree::root(&leaves);
			let unders = [Under::new(Position::ROOT, budget)];
			let mut get = Get::under(Room::default(), (ID, 5), aux, &unders, 8);
			while get.next(0, &mut fetch) != Next::Done {
				for at in out(&get) {
					get.came(at, &Answer::of(&leaves, at));
				}
			}
			let ended = get.ended();
			(ended[0], get.taken.len())
		};
		let budget = 64 << 10;
		let (under, answers) = fetched(budget);
		assert!(under.over && under.spent < budget && answers < 2 * budget as usize / LEAST);
		assert!(!fetched(u64::MAX).0.over);
	}

	#[test]
	fn a_fetch_stops_at_its_budget() {
		let leaves = tree();
		// The root's answer is 16 hashes, 512 bytes, one of them the leaf at
		// (4, 9)'s: a budget of that stops there.
		for (budget, over) in [(512, true), (513, false)] {
			let mut fetch = fetch(1);
			let mut get = under(Position::ROOT, budget);
			get.next(0, &mut fetch);
			let answer = Answer::of(&leaves, Position::ROOT);
			assert_eq!(get.came(Position::ROOT, &answer), Some(true));
			assert_eq!(get.want().is_none(), over);
			let next = get.next(1, &mut fetch);
			assert_eq!(next == Next::Done, over, "{next:?}");
			let ended = get.ended();
			assert_eq!(ended.len(), usize::from(over));
			assert!(ended.iter().all(|under| under.over && under.spent == 512));
			assert_eq!(get.taken.len(), 1);
		}
		// Stopped with some still being fetched: they're let go of, and one
		// that comes before isn't held against its sender.
		let mut fetch = fetch(1);
		let mut get = under(Position::ROOT, 1000);
		get.next(0, &mut fetch);
		get.came(Position::ROOT, &Answer::of(&leaves, Position::ROOT));
		get.next(1, &mut fetch);
		// (The hashes under (4, 3) first: they spend it.)
		let mut asked = out(&get);
		asked.sort_by_key(|at| at.index);
		assert_eq!(asked.len(), 2);
		for at in &asked {
			assert_eq!(get.came(*at, &Answer::of(&leaves, *at)), Some(true));
		}
		// (The second isn't taken: it was past the budget.)
		assert_eq!(get.taken.len(), 2);
		assert_eq!(get.next(2, &mut fetch), Next::Done);
		assert!(get.ended()[0].over && get.ended().is_empty());
		// (As fetching does of those that hold.)
		for at in asked.into_iter().chain([Position::ROOT]) {
			fetch.forget_piece(Asked::Leaves(at), &ID);
		}
		assert!(!fetch.wants_any(&ID));
		// One still out as its budget is spent isn't fetched on.
		let mut get = under(Position::ROOT, 1000);
		get.next(0, &mut fetch);
		get.came(Position::ROOT, &Answer::of(&leaves, Position::ROOT));
		get.next(1, &mut fetch);
		let at = Position::new(4, 3).unwrap();
		assert_eq!(get.came(at, &Answer::of(&leaves, at)), Some(true));
		assert_eq!(get.next(2, &mut fetch), Next::Done);
		for at in [Position::ROOT, at] {
			fetch.forget_piece(Asked::Leaves(at), &ID);
		}
		assert!(!fetch.wants_any(&ID));
	}

	/// A block is asked for once for all its subtrees: what two have in common comes
	/// once, each has its own budget, and is done by itself.
	#[test]
	fn a_block_is_fetched_once_for_many_subtrees_each_done_by_itself() {
		let leaves = tree();
		let at = |index| Position::new(4, index).unwrap();
		let unders = [(3, 3_000), (9, 3_000), (12, 3_000)];
		let unders = unders.map(|(index, budget)| Under::new(at(index), budget));
		let mut fetch = fetch(1);
		let mut get = Get::under(
			Room::default(),
			(ID, 5),
			aux_tree::root(&leaves),
			&unders,
			8,
		);
		get.next(0, &mut fetch);
		assert_eq!(out(&get), [Position::ROOT]);
		assert_eq!((get.ended().len(), get.left().len()), (0, 3));
		get.came(Position::ROOT, &Answer::of(&leaves, Position::ROOT));
		get.next(1, &mut fetch);
		// Nothing's at (4, 12), so that's done, and not asked for.
		assert_eq!(out(&get), [at(9), at(3)]);
		let done = get.ended();
		assert_eq!((done.len(), done[0].at, done[0].leaves), (1, at(12), 0));
		// (4, 9) is, while (4, 3) is fetched on, to its budget.
		get.came(at(9), &Answer::of(&leaves, at(9)));
		get.next(2, &mut fetch);
		let done = get.ended();
		assert_eq!((done.len(), done[0].at, done[0].leaves), (1, at(9), 1));
		get.came(at(3), &Answer::of(&leaves, at(3)));
		assert!(matches!(get.next(3, &mut fetch), Next::Wait(_)));
		assert_eq!(out(&get).len(), 10);
		for at in out(&get) {
			get.came(at, &Answer::of(&leaves, at));
		}
		assert_eq!(get.next(4, &mut fetch), Next::Done);
		let done = get.ended();
		assert_eq!((done.len(), done[0].at, done[0].over), (1, at(3), true));
		assert!(done[0].spent >= 3_000 && get.left().is_empty());
	}

	/// What a subtree's budget has left is up to what's in it alone: with so much else in
	/// the block that the root's answer is hashes, it's as much as without.
	#[test]
	fn what_else_a_block_has_costs_a_subtree_nothing() {
		let at = |index| Position::new(4, index).unwrap();
		let leaf = |at, n: u32| Leaf {
			at,
			value: crate::blake3::hash(&n.to_le_bytes()),
		};
		let few = vec![leaf(at(0), 0), leaf(at(1), 1)];
		let many = (0..3_000).map(|n| leaf(Position::new(16, (15 << 12) | n).unwrap(), n));
		let many: Vec<Leaf> = few.iter().copied().chain(many).collect();
		for leaves in [few, many] {
			let mut fetch = fetch(1);
			let unders = [0, 1, 15].map(|index| Under::new(at(index), 1 << 20));
			let aux = aux_tree::root(&leaves);
			let mut get = Get::under(Room::default(), (ID, 5), aux, &unders, 8);
			while get.next(0, &mut fetch) != Next::Done {
				for at in out(&get) {
					get.came(at, &Answer::of(&leaves, at));
				}
			}
			let mut done = get.ended();
			done.sort_by_key(|under| under.at);
			let spent = done.iter().map(|under| under.spent as usize);
			let stamps = match leaves.len() {
				2 => 0,
				_ => HASHES * 32 + 3_000 * LEAF_BYTES,
			};
			assert!(spent.eq([LEAF_BYTES, LEAF_BYTES, stamps]));
		}
	}

	/// What no peer has of a rule's is passed over, and the rest fetched: then it's
	/// given up at once, and says what wasn't done.
	#[test]
	fn what_no_peer_has_is_passed_over_for_what_they_have() {
		let leaves = tree();
		let aux = aux_tree::root(&leaves);
		let at = |index| Position::new(4, index).unwrap();
		let begun = || {
			let mut fetch = fetch(1);
			let unders = [3, 9].map(|index| Under::new(at(index), u64::MAX));
			let mut get = Get::under(Room::default(), (ID, 5), aux, &unders, 8);
			get.next(0, &mut fetch);
			get.came(Position::ROOT, &Answer::of(&leaves, Position::ROOT));
			get.next(1, &mut fetch);
			(get, fetch)
		};
		// The one peer there hasn't what's under (4, 3).
		let (mut get, mut fetch) = begun();
		fetch.refuse_piece(Asked::Leaves(at(3)), &ID, 0);
		assert!(matches!(get.next(2, &mut fetch), Next::Wait(_)));
		assert_eq!(out(&get), [at(9)]);
		// It says it has it: it's asked again.
		get.hint(0, &mut fetch);
		get.next(3, &mut fetch);
		assert_eq!(out(&get), [at(9), at(3)]);
		fetch.refuse_piece(Asked::Leaves(at(3)), &ID, 0);
		get.next(4, &mut fetch);
		get.came(at(9), &Answer::of(&leaves, at(9)));
		assert_eq!(get.next(5, &mut fetch), Next::GivenUp);
		let done: Vec<_> = get.ended().iter().map(|under| under.at).collect();
		assert_eq!((done, get.left()[0].at), (vec![at(9)], at(3)));
		assert_eq!(get.left().len(), 1);
		// With nobody there, at once.
		let mut none = self::fetch(0);
		let mut get = under(Position::ROOT, u64::MAX);
		assert_eq!(get.next(0, &mut none), Next::GivenUp);
		assert!(!none.wants_any(&ID) && get.ended().is_empty());
		// One that sends nothing, and isn't known to be silent: once it's stalled.
		let (mut get, mut fetch) = begun();
		assert_eq!(get.next(2, &mut fetch), Next::Wait(1 + STALL));
		assert_eq!(get.next(1 + STALL, &mut fetch), Next::GivenUp);
		assert_eq!(get.left().len(), 2);
	}

	/// Each of a block's subtrees is looked for among what's held, and only those that
	/// aren't there are asked for.
	#[test]
	fn whats_held_of_a_block_isnt_asked_for() {
		let leaves = tree();
		let mut fetch = fetch(1);
		let mut get = under(Position::ROOT, u64::MAX);
		let (root, hash) = get.want().unwrap();
		get.had(root, hash, &Answer::of(&leaves, root));
		let (first, _) = get.want().unwrap();
		get.hasnt(first);
		let (second, hash) = get.want().unwrap();
		assert_ne!(first, second);
		get.had(second, hash, &Answer::of(&leaves, second));
		while let Some((at, _)) = get.want() {
			get.hasnt(at);
		}
		get.next(0, &mut fetch);
		assert!(out(&get).contains(&first) && !out(&get).contains(&second));
	}

	#[test]
	fn a_block_with_no_leaves_needs_nothing_fetched() {
		let mut get = Get::new((ID, 5), [0; 32], Position::ROOT);
		assert_eq!(get.want(), None);
		assert_eq!(get.next(0, &mut fetch(1)), Next::Done);
	}
}
