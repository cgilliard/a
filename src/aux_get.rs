//! Fetching a block's aux leaves, or one subtree's: only ever because the
//! node's operator asked, by `aux get` or a follow rule. See `docs/aux-leaves.md`.
//!
//! The positions overlapping the subtree are asked for from the top down
//! (`GET_LEAVES`), each answer checked against the hash its asker holds:
//! the header's `aux` at the root, then those of the answers above. Up to
//! [`FLIGHT`] are asked for at once, of the peers that have answered first. A
//! peer that doesn't hold one (`NO_LEAVES`), or doesn't answer within
//! [`WAIT`], is passed over; once every peer has been, they're asked again
//! after [`LATER`], for so many rounds ([`ROUNDS`]), and then it's given
//! up. A peer that says it holds them (`HAVE_LEAVES`) is asked next, at
//! once ([`Get::hint`]). A peer whose answer doesn't rebuild is banned. A
//! rule's fetch stops at its byte budget ([`Get::budget`]). Nothing here
//! has a clock or a socket, nor says how fast a peer's to be asked:
//! whoever drives it does ([`Ready`]).

use crate::aux_tree::{Answer, HASHES, LEAF_BYTES, Position, STEP};
use crate::domain::Hash;
use crate::fetch::Micros;

/// How long an asked peer has to answer.
pub const WAIT: Micros = 2_000_000;
/// How long after every peer was asked they're asked again.
pub const LATER: Micros = 10_000_000;
/// How many times every peer is asked before it's given up.
pub const ROUNDS: u32 = 8;

/// How many positions are asked for at once.
pub const FLIGHT: usize = 16;

/// Whether a peer may be asked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ready {
	/// It isn't connected.
	Off,
	/// Not until then: it's been asked for as much as it answers.
	At(Micros),
	Now,
}

#[derive(Clone, Copy, Debug)]
struct Ask {
	at: Position,
	hash: Hash,
	peer: usize,
	since: Micros,
}

#[derive(Clone, Copy, Debug, Default)]
struct Peer {
	/// It said it hasn't one, or didn't answer, this round.
	lacks: bool,
	/// It answered with one, or said it could.
	has: bool,
	asked: u8,
}

/// A fetch of the subtree `target` of the block `id`.
#[derive(Debug)]
pub struct Get {
	pub id: Hash,
	pub height: u32,
	pub target: Position,
	/// Positions still to be asked for, with the hashes they're to have;
	/// and those asked for.
	wants: Vec<(Position, Hash)>,
	asks: Vec<Ask>,
	peers: Vec<Peer>,
	rounds: u32,
	most_rounds: u32,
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
			asks: Vec::with_capacity(FLIGHT),
			peers: vec![Peer::default(); peers],
			rounds: 0,
			most_rounds: ROUNDS,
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

	/// Every peer is asked so many times before it's given up, not
	/// [`ROUNDS`].
	pub fn rounds(mut self, most: u32) -> Self {
		self.most_rounds = most;
		self
	}

	/// `peer` says it holds what's wanted: it's asked next, at once.
	pub fn hint(&mut self, peer: usize) {
		let Some(peer) = self.peers.get_mut(peer) else {
			return;
		};
		(peer.lacks, peer.has) = (false, true);
		self.later = None;
	}

	/// The position to be asked for next, and the hash it's to have: to be
	/// looked for among what's held first ([`Get::took`]).
	pub fn want(&self) -> Option<(Position, Hash)> {
		self.wants.last().copied()
	}

	/// What to do at `now`, with `ready` telling which peers may be asked.
	pub fn next(&mut self, now: Micros, ready: impl Fn(usize) -> Ready) -> Next {
		if self.over {
			self.over = false;
			return Next::Over;
		}
		// Not answered in time: asked again, of another.
		let mut k = 0;
		while k < self.asks.len() {
			let ask = self.asks[k];
			if now < ask.since + WAIT {
				k += 1;
				continue;
			}
			// (One that's answered others may have lost a packet: it's passed
			// over only if the next is lost too.)
			let has = self.peers[ask.peer].has;
			self.lacks(k);
			self.peers[ask.peer].lacks = !has;
		}
		if self.wants.is_empty() && self.asks.is_empty() {
			return Next::Done;
		}
		if let Some(later) = self.later {
			if now < later {
				return Next::Wait(later);
			}
			self.later = None;
		}
		let mut wait: Option<Micros> = self.asks.iter().map(|ask| ask.since + WAIT).min();
		if self.asks.len() < FLIGHT && !self.wants.is_empty() {
			let mut pick: Option<(bool, u8, usize)> = None;
			for (k, peer) in self.peers.iter().enumerate().filter(|(_, p)| !p.lacks) {
				match ready(k) {
					Ready::Off => {}
					Ready::At(at) => wait = Some(wait.map_or(at, |wait| wait.min(at))),
					Ready::Now => {
						let this = (!peer.has, peer.asked, k);
						pick = Some(pick.map_or(this, |pick| pick.min(this)));
					}
				}
			}
			if let Some((_, _, peer)) = pick {
				let (at, hash) = self.wants.pop().expect("a want");
				self.asks.push(Ask {
					at,
					hash,
					peer,
					since: now,
				});
				self.peers[peer].asked += 1;
				return Next::Ask(peer, at);
			}
		}
		if let Some(wait) = wait {
			return Next::Wait(wait);
		}
		// Every peer asked, this round.
		self.rounds += 1;
		for peer in &mut self.peers {
			peer.lacks = false;
		}
		if self.rounds >= self.most_rounds {
			self.wants.clear();
			return Next::GivenUp;
		}
		self.later = Some(now + LATER);
		Next::Wait(now + LATER)
	}

	/// The ask `k` came to nothing: it's wanted still, and not of its peer.
	fn lacks(&mut self, k: usize) {
		let ask = self.asks.swap_remove(k);
		self.wants.push((ask.at, ask.hash));
		let peer = &mut self.peers[ask.peer];
		peer.asked -= 1;
		(peer.lacks, peer.has) = (true, false);
	}

	fn find(&self, peer: usize, (id, at): (&Hash, Position)) -> Option<usize> {
		(self.asks.iter()).position(|ask| *id == self.id && ask.peer == peer && ask.at == at)
	}

	/// Whether `peer` is asked for `at` of the block `id`.
	pub fn asks(&self, peer: usize, of: (&Hash, Position)) -> bool {
		self.find(peer, of).is_some()
	}

	/// The answer from `peer` for `at` of the block `id`: `None` if it hasn't
	/// one. What came of it: if it holds, it's to be kept.
	pub fn answered(
		&mut self,
		peer: usize,
		(id, at): (&Hash, Position),
		answer: Option<&Answer>,
	) -> Came {
		let Some(k) = self.find(peer, (id, at)) else {
			return Came::Unasked;
		};
		let Some(answer) = answer else {
			self.lacks(k);
			return Came::No;
		};
		if !answer.check(at, &self.asks[k].hash) {
			self.lacks(k);
			return Came::Ban;
		}
		self.asks.swap_remove(k);
		let peer = &mut self.peers[peer];
		(peer.asked, peer.has) = (peer.asked - 1, true);
		self.add(at, answer);
		Came::Took
	}

	/// `answer`, checked, for the position wanted next, `at`: held already.
	pub fn took(&mut self, at: Position, answer: &Answer) {
		self.wants.pop();
		self.add(at, answer);
	}

	/// `answer`, for `at`: its positions that overlap the subtree are wanted,
	/// and its leaves in the subtree counted.
	fn add(&mut self, at: Position, answer: &Answer) {
		self.answers += 1;
		let target = self.target;
		self.leaves += (answer.leaves().iter())
			.filter(|leaf| leaf.at.overlaps(target))
			.count();
		let below = answer.below(at).filter(|(pos, _)| pos.overlaps(target));
		self.wants.extend(below);
		(self.rounds, self.later) = (0, None);
		let hashes = answer.hashes.map_or(0, |_| HASHES * 32);
		self.spent += (hashes + answer.leaves().len() * LEAF_BYTES) as u64;
		let more = !self.wants.is_empty() || !self.asks.is_empty();
		if self.spent >= self.budget && more {
			self.wants.clear();
			self.asks.clear();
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
		let on = |peer: usize| match peer {
			1 => Ready::Off,
			_ => Ready::Now,
		};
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
		let on = |_| Ready::Now;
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
		let on = |_| Ready::Now;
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
	fn several_are_asked_for_at_once_and_no_faster_than_a_peer_answers() {
		// 4096 leaves under (4, 3): 16 subtrees of 16 lists of 16.
		let leaf = |k: u32| leaf(16, (3 << 12) | k, k as u8);
		let leaves: Vec<Leaf> = (0..4096).map(leaf).collect();
		let aux = aux_tree::root(&leaves);
		let id = [1; 32];
		let mut get = Get::new((id, 5), aux, Position::new(4, 3).unwrap(), 3);
		// Peer 1 answers; peer 0 hasn't any; peer 2 isn't connected.
		let on = |peer| match peer {
			2 => Ready::Off,
			_ => Ready::Now,
		};
		assert_eq!(get.next(0, on), Next::Ask(0, Position::ROOT));
		assert_eq!(get.answered(0, (&id, Position::ROOT), None), Came::No);
		for depth in [0, 4] {
			let Next::Ask(1, at) = get.next(0, on) else {
				panic!("not asked of 1");
			};
			assert_eq!(at.depth, depth);
			let answer = Answer::of(&leaves, at);
			assert_eq!(get.answered(1, (&id, at), Some(&answer)), Came::Took);
		}
		let mut asked = Vec::new();
		while let Next::Ask(peer, at) = get.next(5, on) {
			assert_eq!((peer, at.depth), (1, 8));
			asked.push(at);
		}
		assert_eq!(asked.len(), FLIGHT);
		assert_eq!(get.next(5, on), Next::Wait(5 + WAIT));
		// In any order; and one answered makes room for another, once the
		// peer may be asked: which isn't every peer asked.
		let answer = Answer::of(&leaves, asked[3]);
		assert_eq!(get.answered(1, (&id, asked[3]), Some(&answer)), Came::Took);
		let busy = |peer| match peer {
			1 => Ready::At(9),
			_ => Ready::Off,
		};
		assert_eq!(get.next(6, busy), Next::Wait(9));
		assert!(matches!(get.next(9, on), Next::Ask(1, _)));
		// All answered but one, that's waited for: then it's asked again.
		loop {
			let of = get.asks.iter().map(|ask| ask.at).find(|at| *at != asked[0]);
			let Some(at) = of else { break };
			let answer = Answer::of(&leaves, at);
			assert_eq!(get.answered(1, (&id, at), Some(&answer)), Came::Took);
			while let Next::Ask(..) = get.next(10, on) {}
		}
		assert_eq!((get.leaves, get.answers), (4096 - 256, 2 + 15 * 17));
		// Of the same peer, that's answered: at once. Lost again, it's passed
		// over till the next round.
		assert_eq!(get.next(5 + WAIT, on), Next::Ask(1, asked[0]));
		let later = 5 + 2 * WAIT;
		assert_eq!(get.next(later, on), Next::Wait(later + LATER));
		let again = get.next(later + LATER, on);
		assert_eq!(again, Next::Ask(0, asked[0]));
		assert_eq!(get.answered(0, (&id, asked[0]), None), Came::No);
		assert_eq!(get.next(later + LATER, on), Next::Ask(1, asked[0]));
		let answer = Answer::of(&leaves, asked[0]);
		assert_eq!(get.answered(1, (&id, asked[0]), Some(&answer)), Came::Took);
		while let Next::Ask(1, at) = get.next(later + LATER, on) {
			let answer = Answer::of(&leaves, at);
			assert_eq!(get.answered(1, (&id, at), Some(&answer)), Came::Took);
		}
		assert_eq!(get.next(later + LATER, on), Next::Done);
		assert_eq!(get.leaves, 4096);
		// At its budget, what's asked for still isn't waited for.
		let mut get = Get::new((id, 5), aux, Position::new(4, 3).unwrap(), 1).budget(1100);
		for _ in 0..2 {
			let Next::Ask(0, at) = get.next(0, on) else {
				panic!("not asked");
			};
			let answer = Answer::of(&leaves, at);
			assert_eq!(get.answered(0, (&id, at), Some(&answer)), Came::Took);
		}
		let mut asked = Vec::new();
		while let Next::Ask(_, at) = get.next(0, on) {
			asked.push(at);
		}
		let answer = Answer::of(&leaves, asked[0]);
		assert_eq!(get.answered(0, (&id, asked[0]), Some(&answer)), Came::Took);
		assert_eq!(get.next(0, on), Next::Over);
		let late = get.answered(0, (&id, asked[1]), Some(&answer));
		assert_eq!(late, Came::Unasked);
		assert_eq!(get.next(0, on), Next::Done);
	}

	/// The most stamps nodes pass on of a block, from one peer 100 ms away,
	/// with one packet in a hundred lost.
	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_the_fullest_blocks_stamps_are_fetched_well_within_a_block() {
		use crate::aux_node::Pace;
		use crate::packet::MAX_PACKET_SIZE;
		const TRIP: Micros = 100_000;
		let count = (1 << 20) / LEAF_BYTES as u32;
		let stamp = |k: u32| {
			let mut value = [7; 32];
			value[..4].copy_from_slice(&k.to_le_bytes());
			let at = Position::new(19, (15 << 15) | k).unwrap();
			Leaf { at, value }
		};
		let leaves: Vec<Leaf> = (0..count).map(stamp).collect();
		let aux = aux_tree::root(&leaves);
		let id = [1; 32];
		let mut get = Get::new((id, 5), aux, crate::stamp::BRANCH, 1);
		let (mut pace, mut served) = (Pace::new(1), Pace::new(1));
		let mut coming = std::collections::VecDeque::new();
		let (mut now, mut asked, mut unserved) = (0, 0, 0);
		loop {
			while let Some(&(at, pos)) = coming.front()
				&& at <= now
			{
				coming.pop_front();
				let answer = Answer::of(&leaves, pos);
				let bytes = HASHES * 32 + answer.leaves().len() * LEAF_BYTES;
				if served.take(0, now, bytes) {
					get.answered(0, (&id, pos), Some(&answer));
				} else {
					unserved += 1;
				}
			}
			let ready = |peer| match pace.when(peer, now, MAX_PACKET_SIZE) {
				at if at > now => Ready::At(at),
				_ => Ready::Now,
			};
			let next = get.next(now, ready);
			match next {
				Next::Ask(0, pos) => {
					pace.take(0, now, MAX_PACKET_SIZE);
					asked += 1;
					if asked % 100 != 0 {
						coming.push_back((now + TRIP, pos));
					}
				}
				Next::Wait(at) => {
					now = coming.front().map_or(at, |(first, _)| at.min(*first));
				}
				Next::Done => break,
				next => panic!("{next:?}"),
			}
		}
		eprintln!("{count} stamps, {asked} asks, {} s", now / 1_000_000);
		assert_eq!((get.leaves, unserved), (count as usize, 0));
		assert!(now < 60_000_000, "{now}");
	}

	#[test]
	fn a_block_with_no_leaves_needs_nothing_fetched() {
		let mut get = Get::new(([1; 32], 5), [0; 32], Position::ROOT, 2);
		assert_eq!(get.want(), None);
		assert_eq!(get.next(0, |_| Ready::Now), Next::Done);
	}
}
