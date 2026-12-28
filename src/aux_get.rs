//! Fetching a block's aux leaves, or one subtree's: only ever because the
//! node's operator asked, by `aux get` or a follow rule. See `docs/aux-leaves.md`.
//!
//! The positions overlapping the subtree are asked for from the top down
//! (`GET_LEAVES`), each answer checked against the hash its asker holds:
//! the header's `aux` at the root, then those of the answers above. One is
//! asked of one peer at a time. A peer that doesn't hold it (`NO_LEAVES`),
//! or doesn't answer within [`WAIT`], is passed over for the next; once
//! every peer has been, they're asked again after [`LATER`], for so many
//! rounds ([`ROUNDS`]), and then it's given up. A peer that says it holds
//! them (`HAVE_LEAVES`) is asked next, at once ([`Get::hint`]). A peer
//! whose answer doesn't rebuild is banned. A rule's fetch stops at its
//! byte budget ([`Get::budget`]). Nothing here has a clock or a socket.

use crate::aux_tree::{Answer, HASHES, LEAF_BYTES, Position, STEP};
use crate::domain::Hash;
use crate::fetch::Micros;

/// How long an asked peer has to answer.
pub const WAIT: Micros = 2_000_000;
/// How long after every peer was asked they're asked again.
pub const LATER: Micros = 10_000_000;
/// How many times every peer is asked before it's given up.
pub const ROUNDS: u32 = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Asking {
	at: Position,
	peer: usize,
	since: Micros,
}

/// A fetch of the subtree `target` of the block `id`.
#[derive(Debug)]
pub struct Get {
	pub id: Hash,
	pub height: u32,
	pub target: Position,
	/// Positions still to be asked for, with the hashes they're to have.
	wants: Vec<(Position, Hash)>,
	asking: Option<Asking>,
	/// The peers asked for the first want, this round.
	asked: Vec<bool>,
	next: usize,
	rounds: u32,
	later: Option<Micros>,
	/// The leaves found in the subtree, and the answers taken.
	pub leaves: usize,
	pub answers: usize,
	/// The bytes of the answers taken (37 a leaf, 32 a hash), and the most
	/// that are.
	pub spent: u64,
	budget: u64,
	/// It stopped at the budget, with more to fetch.
	over: bool,
}

/// What came of an answer.
#[derive(Debug, PartialEq, Eq)]
pub enum Came {
	/// It wasn't asked for.
	Unasked,
	/// The peer hasn't it: the next is asked.
	No,
	/// It holds: to be kept.
	Took,
	/// It doesn't rebuild: the peer's to be banned.
	Ban,
}

/// What a fetch does next.
#[derive(Debug, PartialEq, Eq)]
pub enum Next {
	/// Ask `peer` for `at`.
	Ask(usize, Position),
	/// Nothing until then.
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
	/// `aux` is `aux`, from among `peers` peer slots. Allocates.
	pub fn new((id, height): (Hash, u32), aux: Hash, target: Position, peers: usize) -> Self {
		let wants = match aux == [0; 32] {
			true => Vec::new(),
			false => vec![(Position::ROOT, aux)],
		};
		Self {
			id,
			height,
			target,
			wants,
			asking: None,
			asked: vec![false; peers],
			next: 0,
			rounds: 0,
			later: None,
			leaves: 0,
			answers: 0,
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

	/// `peer` says it holds what's wanted: it's asked next, at once, unless
	/// it's being asked or another is.
	pub fn hint(&mut self, peer: usize) {
		let Some(asked) = self.asked.get_mut(peer) else {
			return;
		};
		*asked = false;
		self.next = peer;
		self.later = None;
	}

	/// The position to be asked for next, and the hash it's to have: to be
	/// looked for among what's held first ([`Get::took`]).
	pub fn want(&self) -> Option<(Position, Hash)> {
		self.wants.last().copied()
	}

	/// What to do at `now`, with `on` telling which peers are connected.
	pub fn next(&mut self, now: Micros, on: impl Fn(usize) -> bool) -> Next {
		if self.over {
			self.over = false;
			return Next::Over;
		}
		if let Some(asking) = self.asking {
			if now < asking.since + WAIT {
				return Next::Wait(asking.since + WAIT);
			}
			self.asking = None;
		}
		let Some(&(at, _)) = self.wants.last() else {
			return Next::Done;
		};
		if let Some(later) = self.later {
			if now < later {
				return Next::Wait(later);
			}
			self.later = None;
		}
		let count = self.asked.len();
		for k in 0..count {
			let peer = (self.next + k) % count;
			if on(peer) && !self.asked[peer] {
				self.asked[peer] = true;
				self.next = peer;
				self.asking = Some(Asking {
					at,
					peer,
					since: now,
				});
				return Next::Ask(peer, at);
			}
		}
		// Every peer asked, this round.
		self.rounds += 1;
		self.asked.fill(false);
		if self.rounds >= ROUNDS {
			self.wants.clear();
			return Next::GivenUp;
		}
		self.later = Some(now + LATER);
		Next::Wait(now + LATER)
	}

	/// Whether `peer` is asked for `at` of the block `id`.
	pub fn asks(&self, peer: usize, (id, at): (&Hash, Position)) -> bool {
		*id == self.id && self.asking.is_some_and(|a| a.peer == peer && a.at == at)
	}

	/// The answer from `peer` for `at` of the block `id`: `None` if it hasn't
	/// one. What came of it: if it holds, it's to be kept.
	pub fn answered(
		&mut self,
		peer: usize,
		(id, at): (&Hash, Position),
		answer: Option<&Answer>,
	) -> Came {
		if !self.asks(peer, (id, at)) {
			return Came::Unasked;
		}
		self.asking = None;
		let Some(answer) = answer else {
			return Came::No;
		};
		let hash = self.wants.last().expect("asked for").1;
		if !answer.check(at, &hash) {
			return Came::Ban;
		}
		self.took(at, answer);
		Came::Took
	}

	/// `answer`, checked, for the position wanted next, `at`: its positions
	/// that overlap the subtree are wanted, and its leaves in the subtree
	/// counted. Every peer may be asked again.
	pub fn took(&mut self, at: Position, answer: &Answer) {
		self.wants.pop();
		self.answers += 1;
		let target = self.target;
		self.leaves += (answer.leaves().iter())
			.filter(|leaf| leaf.at.overlaps(target))
			.count();
		let below = answer.below(at).filter(|(pos, _)| pos.overlaps(target));
		self.wants.extend(below);
		self.asked.fill(false);
		(self.rounds, self.later) = (0, None);
		let hashes = answer.hashes.map_or(0, |_| HASHES * 32);
		self.spent += (hashes + answer.leaves().len() * LEAF_BYTES) as u64;
		if self.spent >= self.budget && !self.wants.is_empty() {
			self.wants.clear();
			self.over = true;
		}
	}
}

/// The positions answers are given for that the fetch of `target` asks for,
/// at most: those of depths a multiple of [`STEP`] above it.
pub fn path(target: Position) -> impl Iterator<Item = Position> {
	(0..=target.depth)
		.filter(|depth| depth.is_multiple_of(STEP))
		.map(move |depth| target.above(depth))
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::aux_tree::{self, Leaf};

	fn leaf(depth: u8, index: u32, value: u8) -> Leaf {
		Leaf {
			at: Position::new(depth, index).unwrap(),
			value: [value; 32],
		}
	}

	/// 40 leaves under (4, 3), and one at (4, 9).
	fn tree() -> Vec<Leaf> {
		let mut leaves: Vec<Leaf> = (0..40).map(|k| leaf(12, (3 << 8) | k, k as u8)).collect();
		leaves.push(leaf(4, 9, 99));
		aux_tree::sort(&mut leaves);
		leaves
	}

	#[test]
	fn a_subtree_is_fetched_from_the_top_down_from_whoever_has_it() {
		let leaves = tree();
		let aux = aux_tree::root(&leaves);
		let target = Position::new(4, 3).unwrap();
		let mut get = Get::new(([1; 32], 5), aux, target, 3);
		let on = |peer: usize| peer != 1;
		let mut now = 0;
		let mut asked = Vec::new();
		loop {
			match get.next(now, on) {
				Next::Ask(peer, at) => {
					asked.push((peer, at));
					// Peer 0 holds nothing; peer 2, all of it.
					let answer = Answer::of(&leaves, at);
					let came = match peer {
						0 => get.answered(peer, (&[1; 32], at), None),
						_ => get.answered(peer, (&[1; 32], at), Some(&answer)),
					};
					assert!(matches!(came, Came::No | Came::Took), "{came:?}");
				}
				Next::Done => break,
				next => panic!("{next:?}"),
			}
			now += 1;
		}
		// The root, (4, 3), then three lists at depth 8; never of peer 1,
		// which isn't connected.
		assert!(asked.iter().all(|(peer, _)| *peer != 1));
		assert_eq!(get.answers, 5);
		assert_eq!(get.leaves, 40);
		assert!(asked.iter().all(|(_, at)| at.overlaps(target)));
		assert_eq!(path(target).collect::<Vec<_>>(), [Position::ROOT, target]);
	}

	#[test]
	fn a_peer_that_doesnt_answer_is_passed_over_and_one_that_lies_is_banned() {
		let leaves = tree();
		let aux = aux_tree::root(&leaves);
		let mut get = Get::new(([1; 32], 5), aux, Position::ROOT, 2);
		let on = |_| true;
		assert_eq!(get.next(0, on), Next::Ask(0, Position::ROOT));
		assert_eq!(get.next(WAIT - 1, on), Next::Wait(WAIT));
		// Not answered in time: the next.
		assert_eq!(get.next(WAIT, on), Next::Ask(1, Position::ROOT));
		// An answer from the wrong peer, or of the wrong block, isn't taken.
		let answer = Answer::of(&leaves, Position::ROOT);
		let of = (&[1; 32], Position::ROOT);
		assert_eq!(get.answered(0, of, Some(&answer)), Came::Unasked);
		assert_eq!(
			get.answered(1, (&[2; 32], Position::ROOT), Some(&answer)),
			Came::Unasked
		);
		// Of something else: banned.
		let wrong = Answer::of(&leaves[1..], Position::ROOT);
		assert_eq!(get.answered(1, of, Some(&wrong)), Came::Ban);
		// Every peer asked: again later, so many times; then given up.
		let mut now = WAIT;
		for _ in 0..ROUNDS - 1 {
			assert_eq!(get.next(now, on), Next::Wait(now + LATER));
			now += LATER;
			for _ in 0..2 {
				let Next::Ask(peer, at) = get.next(now, on) else {
					panic!("not asked");
				};
				assert_eq!(at, Position::ROOT);
				assert_eq!(get.answered(peer, of, None), Came::No);
			}
		}
		assert_eq!(get.next(now, on), Next::GivenUp);
		assert_eq!(get.next(now, on), Next::Done);
	}

	#[test]
	fn a_fetch_stops_at_its_budget_and_a_peer_that_has_it_is_asked_at_once() {
		let leaves = tree();
		let aux = aux_tree::root(&leaves);
		// The root's answer is 16 hashes (512 bytes; the leaf at (4, 9) is
		// one): a budget of that stops there.
		let mut get = Get::new(([1; 32], 5), aux, Position::ROOT, 3).budget(512);
		let on = |_| true;
		let of = (&[1; 32], Position::ROOT);
		assert_eq!(get.next(0, on), Next::Ask(0, Position::ROOT));
		let answer = Answer::of(&leaves, Position::ROOT);
		assert_eq!(get.answered(0, of, Some(&answer)), Came::Took);
		assert_eq!(get.spent, 512);
		assert_eq!(get.next(1, on), Next::Over);
		assert_eq!(get.next(1, on), Next::Done);
		// One spared a byte more goes on.
		let mut get = Get::new(([1; 32], 5), aux, Position::ROOT, 3).budget(513);
		assert_eq!(get.next(0, on), Next::Ask(0, Position::ROOT));
		assert_eq!(get.answered(0, of, Some(&answer)), Came::Took);
		let Next::Ask(_, at) = get.next(1, on) else {
			panic!("not asked");
		};
		// Nobody has it: every peer asked, so later. Peer 2 says it has it:
		// asked at once.
		let at_of = (&[1; 32], at);
		for peer in 0..3 {
			if peer > 0 {
				assert_eq!(get.next(2, on), Next::Ask(peer, at));
			}
			assert_eq!(get.answered(peer, at_of, None), Came::No);
		}
		assert_eq!(get.next(3, on), Next::Wait(3 + LATER));
		get.hint(2);
		assert_eq!(get.next(4, on), Next::Ask(2, at));
		// A peer slot that isn't one: nothing.
		get.hint(9);
	}

	#[test]
	fn a_block_with_no_leaves_needs_nothing_fetched() {
		let mut get = Get::new(([1; 32], 5), [0; 32], Position::ROOT, 2);
		assert_eq!(get.want(), None);
		assert_eq!(get.next(0, |_| true), Next::Done);
	}
}
