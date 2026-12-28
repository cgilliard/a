//! Fetching a block's aux leaves, or one subtree's: only ever because the
//! node's operator asked, by `aux get` or a follow rule. See `docs/aux-leaves.md`.
//!
//! The positions overlapping the subtree are asked for from the top down
//! (`GET_LEAVES`), each answer checked against the hash its asker holds:
//! the header's `aux` at the root, then those of the answers above. Each is
//! a piece the block downloader takes whole, of any peer, at the pace each
//! peer's way bears ([`crate::fetch`]): here is only which are wanted
//! ([`Pieces`], for files' too), and when to give up. A rule's fetch stops
//! at its byte budget ([`Get::budget`]). Nothing here has a clock or a
//! socket.

use crate::aux_tree::{Answer, HASHES, LEAF_BYTES, Position};
use crate::domain::Hash;
use crate::fetch::{Fetch, Micros};
use crate::packet::Asked;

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

/// A piece to fetch: what's asked, its bytes (0 if not known), and the hash
/// it's to have.
#[derive(Clone, Copy, Debug)]
struct Piece {
	asked: Asked,
	len: usize,
	hash: Hash,
}

/// The pieces of one thing (a block's leaves, a file) being fetched.
#[derive(Debug)]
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
	/// Those of `id`, so many at once, every peer asked `rounds` times.
	pub fn new(id: &Hash, flight: usize, rounds: u32) -> Self {
		Self {
			id: *id,
			wants: Vec::new(),
			out: Vec::with_capacity(flight),
			flight,
			rounds: 0,
			most_rounds: rounds,
			later: None,
			heard: None,
			came: false,
		}
	}

	/// `asked`, of `len` bytes (0 if that's not known), that's to have
	/// `hash`, is wanted.
	pub fn want(&mut self, asked: Asked, len: usize, hash: Hash) {
		self.wants.push(Piece { asked, len, hash });
	}

	/// The next to be fetched, and its hash; and it's here already.
	pub fn next_want(&self) -> Option<(Asked, Hash)> {
		self.wants.last().map(|piece| (piece.asked, piece.hash))
	}

	pub fn had(&mut self) {
		self.wants.pop();
	}

	pub fn is_empty(&self) -> bool {
		self.wants.is_empty() && self.out.is_empty()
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
	}

	/// None is wanted any more.
	pub fn clear(&mut self, fetch: &mut Fetch) {
		for piece in &self.out {
			fetch.forget_piece(piece.asked, &self.id);
		}
		self.out.clear();
		self.wants.clear();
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
		while self.out.len() < self.flight
			&& let Some(piece) = self.wants.pop()
		{
			self.out.push(piece);
		}
		let mut lacking = false;
		for piece in &self.out {
			// (If there's no room for it now, it's wanted again next time.)
			if fetch.want_piece(piece.asked, &self.id, piece.len) {
				lacking |= fetch.is_lacking(piece.asked, &self.id);
			}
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

/// An answer taken: for the position, whose hash is this.
pub type Taken = (Position, Hash, Answer);

/// A fetch of the subtree `target` of the block `id`.
#[derive(Debug)]
pub struct Get {
	pub id: Hash,
	pub height: u32,
	pub target: Position,
	pieces: Pieces,
	/// The answers taken, to be held once it's over.
	pub taken: Vec<Taken>,
	/// The leaves found in the subtree.
	pub leaves: usize,
	/// The bytes of the answers taken: 37 a leaf in the subtree, 32 a hash;
	/// and the most that are.
	pub spent: u64,
	budget: u64,
	/// It stopped at the budget, with more to fetch.
	over: bool,
}

/// What a fetch does next.
#[derive(Debug, PartialEq, Eq)]
pub enum Next {
	/// Nothing until then, or a piece comes.
	Wait(Micros),
	/// It's all here.
	Done,
	/// No peer has it.
	GivenUp,
	/// The budget's spent, with more to fetch: what came is kept.
	Over,
}

impl Get {
	/// A fetch of `target` of the block `id` at `height`, whose header's
	/// `aux` is `aux`. Allocates.
	pub fn new((id, height): (Hash, u32), aux: Hash, target: Position) -> Self {
		let mut pieces = Pieces::new(&id, FLIGHT, ROUNDS);
		if aux != [0; 32] {
			pieces.want(Asked::Leaves(Position::ROOT), 0, aux);
		}
		Self {
			id,
			height,
			target,
			pieces,
			taken: Vec::new(),
			leaves: 0,
			spent: 0,
			budget: u64::MAX,
			over: false,
		}
	}

	/// It stops once `bytes` of answers are taken, if there's more.
	pub fn budget(mut self, bytes: u64) -> Self {
		self.budget = bytes;
		self
	}

	/// Every peer is asked so many times before it's given up, not
	/// [`ROUNDS`].
	pub fn rounds(mut self, most: u32) -> Self {
		self.pieces.most_rounds = most;
		self
	}

	/// `peer` says it holds what's wanted: it's asked, at once.
	pub fn hint(&mut self, peer: usize, fetch: &mut Fetch) {
		self.pieces.hint(peer, fetch);
	}

	/// The position to be fetched next, and the hash it's to have: to be
	/// looked for among what's held first ([`Get::had`]).
	pub fn want(&self) -> Option<(Position, Hash)> {
		match self.pieces.next_want()? {
			(Asked::Leaves(at), hash) if !self.over => Some((at, hash)),
			_ => None,
		}
	}

	/// What to do at `now`.
	pub fn next(&mut self, now: Micros, fetch: &mut Fetch) -> Next {
		if std::mem::take(&mut self.over) {
			self.pieces.clear(fetch);
			return Next::Over;
		}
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
		if !self.over {
			self.pieces.took(Asked::Leaves(at));
			self.add(at, hash, answer.clone());
		}
		Some(true)
	}

	/// `answer`, checked, for the position wanted next, `at`: held already.
	pub fn had(&mut self, at: Position, hash: Hash, answer: Answer) {
		self.pieces.had();
		self.add(at, hash, answer);
	}

	/// `answer`, for `at`: its positions that overlap the subtree are wanted,
	/// and its leaves in the subtree counted.
	fn add(&mut self, at: Position, hash: Hash, answer: Answer) {
		let target = self.target;
		let leaves = (answer.leaves().iter())
			.filter(|leaf| leaf.at.overlaps(target))
			.count();
		self.leaves += leaves;
		for (pos, hash) in answer.below(at).filter(|(pos, _)| pos.overlaps(target)) {
			self.pieces.want(Asked::Leaves(pos), 0, hash);
		}
		let hashes = answer.hashes.map_or(0, |_| HASHES * 32);
		self.spent += (hashes + leaves * LEAF_BYTES) as u64;
		self.taken.push((at, hash, answer));
		self.over = self.spent >= self.budget && !self.pieces.is_empty();
	}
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
		assert_eq!(get.leaves, 40_000);
		let taken: usize = get
			.taken
			.iter()
			.map(|(_, _, answer)| answer.leaves().len())
			.sum();
		assert_eq!(taken, 40_000);
		assert!(
			get.taken
				.iter()
				.all(|(at, hash, answer)| answer.check(*at, hash))
		);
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

	#[test]
	fn a_fetch_stops_at_its_budget() {
		let leaves = tree();
		let aux = aux_tree::root(&leaves);
		// The root's answer is 16 hashes, 512 bytes, one of them the leaf at
		// (4, 9)'s: a budget of that stops there.
		for (budget, over) in [(512, true), (513, false)] {
			let mut fetch = fetch(1);
			let mut get = Get::new((ID, 5), aux, Position::ROOT).budget(budget);
			get.next(0, &mut fetch);
			let answer = Answer::of(&leaves, Position::ROOT);
			assert_eq!(get.came(Position::ROOT, &answer), Some(true));
			assert_eq!(get.spent, 512);
			assert_eq!(get.want().is_none(), over);
			let next = get.next(1, &mut fetch);
			assert_eq!(next == Next::Over, over, "{next:?}");
			if over {
				assert_eq!(get.next(1, &mut fetch), Next::Done);
				assert_eq!(get.taken.len(), 1);
			}
		}
		// Stopped with some still being fetched: they're let go of, and one
		// that comes before isn't held against its sender.
		let mut fetch = fetch(1);
		let mut get = Get::new((ID, 5), aux, Position::ROOT).budget(1000);
		get.next(0, &mut fetch);
		get.came(Position::ROOT, &Answer::of(&leaves, Position::ROOT));
		get.next(1, &mut fetch);
		// (The hashes under (4, 3) first: they spend it.)
		let mut asked = out(&get);
		asked.sort_by_key(|at| at.index);
		assert_eq!(asked.len(), 2);
		assert_eq!(
			get.came(asked[0], &Answer::of(&leaves, asked[0])),
			Some(true)
		);
		assert_eq!(get.next(2, &mut fetch), Next::Over);
		assert_eq!(get.came(asked[1], &Answer::of(&leaves, asked[1])), None);
		// (As fetching does of those that hold.)
		for at in [Position::ROOT, asked[0]] {
			fetch.forget_piece(Asked::Leaves(at), &ID);
		}
		assert!(!fetch.wants_any(&ID));
	}

	#[test]
	fn a_block_with_no_leaves_needs_nothing_fetched() {
		let mut get = Get::new((ID, 5), [0; 32], Position::ROOT);
		assert_eq!(get.want(), None);
		assert_eq!(get.next(0, &mut fetch(1)), Next::Done);
	}
}
