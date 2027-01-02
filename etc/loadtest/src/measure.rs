//! What's measured, the same way of a log and of its replay: how long the
//! node took to answer each thing it was asked, and to pass each block on.

use crate::traffic::{Id, Told, blocks_id};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::time::Duration;
use tabminer::domain::Hash;
use tabminer::packet::{self, Header, Run, Type};

/// How many hosts are to have a block for it to be out: the node serves so
/// many at once.
const FIRST: usize = 8;

/// Something a host asked of the node.
#[derive(Debug)]
struct Ask {
	host: usize,
	kind: Type,
	/// The block, if it's one that's asked for.
	block: Option<Hash>,
	at: Duration,
	runs: Vec<Run>,
	/// The parts still to come, once the first has said how many there are.
	left: Option<HashSet<u16>>,
	first: Option<Duration>,
	/// When the last came: then it's answered.
	last: Option<Duration>,
	/// The node said it doesn't have it.
	refused: bool,
}

/// A block the hosts gave the node.
#[derive(Debug, Default)]
struct Block {
	parts: HashSet<u16>,
	/// When the last of its parts was given.
	given: Option<Duration>,
	/// When the node first told of it.
	told: Option<Duration>,
}

#[derive(Debug, Default)]
pub struct Measured {
	asks: Vec<Ask>,
	/// Those that may still be answered, by their host and what the answer
	/// repeats.
	open: HashMap<(usize, u8, Id), usize>,
	blocks: HashMap<Hash, Block>,
	/// Transactions, files, and what there is to ask for of blocks' leaves.
	passed: HashMap<Told, Passed>,
}

/// A transaction, a file or some leaves: when a host first told the node of it, and when the
/// node first told of it.
#[derive(Debug, Default)]
struct Passed {
	offered: Option<Duration>,
	told: Option<Duration>,
}

/// Which of the asks with one ID an answer is to: `PING` and `GET_PEERS` both
/// have the node's number for theirs.
fn class(kind: Type) -> u8 {
	match kind {
		Type::Ping | Type::Pong => 1,
		Type::GetPeers | Type::Peers => 2,
		_ => 0,
	}
}

impl Measured {
	/// `host` asked `packet` of the node, whose header is `header`.
	pub fn asked(&mut self, host: usize, at: Duration, (header, packet): (&Header, &[u8])) {
		let ask = packet::read_get_block(packet);
		let runs = ask.map_or(vec![Run { first: 0, count: 1 }], |ask| ask.runs().to_vec());
		let key = (host, class(header.kind), header.id);
		self.open.insert(key, self.asks.len());
		self.asks.push(Ask {
			host,
			kind: header.kind,
			block: blocks_id(packet),
			at,
			runs,
			left: None,
			first: None,
			last: None,
			refused: false,
		});
	}

	/// The node sent `host` a packet with the header `header`: an answer to
	/// what it asked, or nothing of ours. Whether that's all of an answer.
	pub fn answered(&mut self, host: usize, at: Duration, header: &Header) -> bool {
		let key = (host, class(header.kind), header.id);
		let Some(&n) = self.open.get(&key) else {
			return false;
		};
		let ask = &mut self.asks[n];
		ask.first.get_or_insert(at);
		ask.refused = header.kind == Type::NoBlock;
		// (An ask can be for more parts than there are.)
		let runs = &ask.runs;
		let left = ask.left.get_or_insert_with(|| {
			let parts = runs
				.iter()
				.flat_map(|run| (run.first..).take(run.count.into()));
			parts.filter(|&seq| seq < header.count).collect()
		});
		left.remove(&header.seq);
		let over = left.is_empty() || ask.refused;
		if over {
			ask.last = Some(at);
			self.open.remove(&key);
		}
		over
	}

	/// Whether everything asked has been answered.
	pub fn is_done(&self) -> bool {
		self.open.is_empty()
	}

	/// A host gave the node the part `seq` of the `count` of `block`.
	pub fn gave(&mut self, block: Hash, at: Duration, (seq, count): (u16, u16)) {
		let block = self.blocks.entry(block).or_default();
		if block.parts.insert(seq) && block.parts.len() == usize::from(count) {
			block.given = Some(at);
		}
	}

	/// The node told of `block`.
	pub fn told(&mut self, block: Hash, at: Duration) {
		self.blocks.entry(block).or_default().told.get_or_insert(at);
	}

	/// A host told the node of `what`, anything but a block.
	pub fn offered(&mut self, what: Told, at: Duration) {
		let passed = self.passed.entry(what).or_default();
		passed.offered.get_or_insert(at);
	}

	/// The node told a host of `what`, anything but a block.
	pub fn passed_on(&mut self, what: Told, at: Duration) {
		let passed = self.passed.entry(what).or_default();
		passed.told.get_or_insert(at);
	}

	/// How many transactions the hosts told of, and of each that the node
	/// passed on, how long until it did.
	pub fn transactions(&self) -> (usize, Times) {
		self.all_passed(|what| matches!(what, Told::Tx(_)))
	}

	/// The same of files. (A node takes one only once it has applied the block that
	/// names it: so that's in how long it took.)
	pub fn files(&self) -> (usize, Times) {
		self.all_passed(|what| matches!(what, Told::File(_)))
	}

	/// The same of blocks' leaves, by what there is to ask for of them.
	pub fn leaves(&self) -> (usize, Times) {
		self.all_passed(|what| matches!(what, Told::Leaves(..)))
	}

	fn all_passed(&self, is: impl Fn(&Told) -> bool) -> (usize, Times) {
		let these = self.passed.iter().filter(|(what, _)| is(what));
		let offered = these.filter_map(|(_, passed)| passed.offered.is_some().then_some(passed));
		let took = |passed: &Passed| Some(passed.told?.saturating_sub(passed.offered?));
		let mut told = Times(offered.clone().filter_map(took).collect());
		told.0.sort_unstable();
		(offered.count(), told)
	}

	/// How many transactions of the hosts' this node passed on that `other`
	/// didn't.
	pub fn lost(&self, other: &Self) -> usize {
		self.all_lost(other, |what| matches!(what, Told::Tx(_)))
	}

	/// The same of files, and of what there is to ask for of leaves.
	pub fn lost_files(&self, other: &Self) -> usize {
		self.all_lost(other, |what| {
			matches!(what, Told::File(_) | Told::Leaves(..))
		})
	}

	fn all_lost(&self, other: &Self, is: impl Fn(&Told) -> bool) -> usize {
		let told = |passed: &Passed| passed.told.is_some();
		let ours = self.passed.iter().filter(|(what, _)| is(what));
		ours.filter(|(_, passed)| passed.offered.is_some() && told(passed))
			.filter(|(what, _)| !other.passed.get(what).is_some_and(told))
			.count()
	}

	/// Every ask, a line each: when it was sent, in milliseconds, its kind, which host's
	/// it was, and how long until the first part came and until the last, in
	/// microseconds: `-`, if it didn't.
	pub fn waits(&self) -> String {
		let asks = self.asks.iter().map(|ask| {
			let took = |at: Option<Duration>| match at {
				Some(at) => at.saturating_sub(ask.at).as_micros().to_string(),
				None => "-".to_string(),
			};
			let (at, first, last) = (ask.at.as_millis(), took(ask.first), took(ask.last));
			format!("{at} {} {} {first} {last}\n", ask.kind, ask.host)
		});
		asks.collect()
	}

	/// Of each kind of ask: how they went.
	pub fn by_kind(&self) -> BTreeMap<String, Kind> {
		let mut kinds: BTreeMap<String, Kind> = BTreeMap::new();
		for ask in &self.asks {
			let kind = kinds.entry(ask.kind.to_string()).or_default();
			kind.asked += 1;
			kind.refused += usize::from(ask.refused);
			kind.unanswered += usize::from(ask.first.is_none());
			kind.partly += usize::from(ask.first.is_some() && ask.last.is_none());
			kind.first
				.0
				.extend(ask.first.map(|at| at.saturating_sub(ask.at)));
			kind.last
				.0
				.extend(ask.last.map(|at| at.saturating_sub(ask.at)));
		}
		for kind in kinds.values_mut() {
			kind.first.0.sort_unstable();
			kind.last.0.sort_unstable();
		}
		kinds
	}

	/// Of each block the hosts gave: how long until the node told of it, and
	/// until the first hosts that asked for it had what they asked for.
	pub fn blocks(&self) -> (Times, Times) {
		let mut takers: HashMap<Hash, HashMap<usize, Option<Duration>>> = HashMap::new();
		for ask in &self.asks {
			if let (Some(block), false) = (ask.block, ask.refused) {
				let has = takers.entry(block).or_default().entry(ask.host);
				// (One that isn't answered is later than any.)
				let has = has.or_insert(Some(Duration::ZERO));
				*has = has.zip(ask.last).map(|(has, last)| has.max(last));
			}
		}
		let (mut told, mut out) = (Times::default(), Times::default());
		for (id, block) in &self.blocks {
			let Some(given) = block.given else {
				continue;
			};
			told.0.extend(block.told.map(|at| at.saturating_sub(given)));
			let mut have: Vec<_> = takers.get(id).into_iter().flatten().collect();
			have.sort_by_key(|(_, at)| at.unwrap_or(Duration::MAX));
			have.truncate(FIRST);
			let last = have.last().and_then(|(_, at)| **at);
			out.0.extend(last.map(|at| at.saturating_sub(given)));
		}
		told.0.sort_unstable();
		out.0.sort_unstable();
		(told, out)
	}
}

/// How the asks of a kind went.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Kind {
	pub asked: usize,
	/// Answered that the node doesn't have it.
	pub refused: usize,
	/// Nothing came, or not all of it.
	pub unanswered: usize,
	pub partly: usize,
	/// From asking until the first part came, and the last.
	pub first: Times,
	pub last: Times,
}

/// How long things took, the shortest first.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Times(pub Vec<Duration>);

impl Times {
	/// What `part` in `of` of them took no longer than.
	pub fn within(&self, part: usize, of: usize) -> Option<Duration> {
		let n = (self.0.len() * part).div_ceil(of);
		self.0.get(n.checked_sub(1)?).copied()
	}

	pub fn longest(&self) -> Option<Duration> {
		self.0.last().copied()
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use tabminer::packet::{Asked, GetBlock, MAX_PACKET_SIZE, MAX_RUNS};

	const BLOCK: Hash = [7; 32];

	fn ms(n: u64) -> Duration {
		Duration::from_millis(n)
	}

	fn ask(measured: &mut Measured, host: usize, at: u64, id: u8, (first, count): (u16, u16)) {
		let mut runs = [Run::default(); MAX_RUNS];
		runs[0] = Run { first, count };
		let ask = GetBlock {
			asked: Asked::Block,
			challenge: [0; 16],
			block: BLOCK,
			height: 1,
			rate: 1,
			burst: 1,
			runs,
			len: 1,
		};
		let mut out = [0; MAX_PACKET_SIZE];
		let len = packet::get_block([id; 16], &ask, &mut out);
		let header = Header::parse(&out).unwrap();
		measured.asked(host, ms(at), (&header, &out[..len]));
	}

	fn part(id: u8, seq: u16, count: u16) -> Header {
		Header {
			kind: Type::BlockFragment,
			id: [id; 16],
			seq,
			count,
		}
	}

	#[test]
	fn answers_are_timed_to_the_first_part_and_the_last() {
		let mut measured = Measured::default();
		// More than there is, of which it gets two; and one part of two.
		ask(&mut measured, 0, 10, 1, (1, 9));
		ask(&mut measured, 1, 10, 1, (0, 2));
		measured.answered(0, ms(13), &part(1, 1, 3));
		let waits = "10 GET_BLOCK 0 3000 -\n10 GET_BLOCK 1 - -\n";
		assert_eq!(measured.waits(), waits);
		measured.answered(0, ms(14), &part(1, 1, 3));
		measured.answered(0, ms(17), &part(1, 2, 3));
		measured.answered(1, ms(20), &part(1, 0, 3));
		// Nothing of ours.
		measured.answered(2, ms(20), &part(1, 0, 3));
		// The node's number is the ID of both of these.
		for (kind, asked, answered) in [
			(Type::Ping, 30, 31),
			(Type::GetPeers, 30, 35),
			(Type::GetTx, 30, 30),
		] {
			let ask = Header::single(kind, [5; 16]);
			measured.asked(0, ms(asked), (&ask, &ask.to_bytes()));
			let kind = match kind {
				Type::Ping => Type::Pong,
				Type::GetPeers => Type::Peers,
				_ => Type::NoBlock,
			};
			measured.answered(0, ms(answered), &Header::single(kind, [5; 16]));
		}
		assert!(!measured.is_done());
		let kinds = measured.by_kind();
		let is = |asked, refused, partly, first: &[u64], last: &[u64]| Kind {
			asked,
			refused,
			unanswered: 0,
			partly,
			first: Times(first.iter().copied().map(ms).collect()),
			last: Times(last.iter().copied().map(ms).collect()),
		};
		assert_eq!(kinds["GET_BLOCK"], is(2, 0, 1, &[3, 10], &[7]));
		assert_eq!(kinds["PING"], is(1, 0, 0, &[1], &[1]));
		assert_eq!(kinds["GET_PEERS"], is(1, 0, 0, &[5], &[5]));
		assert_eq!(kinds["GET_TX"], is(1, 1, 0, &[0], &[0]));
		measured.answered(1, ms(21), &part(1, 1, 3));
		assert!(measured.is_done());
	}

	#[test]
	fn a_transaction_is_passed_on_or_lost() {
		let (mut log, mut now) = (Measured::default(), Measured::default());
		for (id, at) in [(1, 100), (2, 100), (3, 100), (1, 150)] {
			for what in [Told::Tx([id; 32]), Told::File([id; 32])] {
				log.offered(what, ms(at));
				now.offered(what, ms(at));
			}
		}
		// The third isn't by either, and the fourth was the node's own.
		for (id, at) in [(1, 300), (2, 200), (4, 200), (1, 400)] {
			log.passed_on(Told::Tx([id; 32]), ms(at));
			log.passed_on(Told::File([id; 32]), ms(at + 5));
		}
		now.passed_on(Told::Tx([2; 32]), ms(130));
		assert_eq!(log.transactions(), (3, Times(vec![ms(100), ms(200)])));
		assert_eq!(now.transactions(), (3, Times(vec![ms(30)])));
		assert_eq!((log.lost(&now), now.lost(&log)), (1, 0));
		// Files by themselves, though one be named as a transaction is.
		assert_eq!(log.files(), (3, Times(vec![ms(105), ms(205)])));
		assert_eq!(now.files(), (3, Times::default()));
		assert_eq!((log.lost_files(&now), now.lost_files(&log)), (2, 0));
	}

	#[test]
	fn a_block_is_out_when_the_first_hosts_have_it() {
		let mut measured = Measured::default();
		for (seq, at) in [(0, 5), (1, 8), (1, 9)] {
			measured.gave(BLOCK, ms(at), (seq, 2));
		}
		measured.told(BLOCK, ms(10));
		measured.told(BLOCK, ms(12));
		// Ten hosts, each a millisecond after the one before; the first asks
		// twice, and is last. The eighth of them has it at 21 + 8.
		for host in 0..10 {
			ask(&mut measured, host, 20, 1, (0, 1));
			let at = if host == 0 { 90 } else { 21 + host as u64 };
			measured.answered(host, ms(at), &part(1, 0, 2));
		}
		ask(&mut measured, 0, 20, 2, (1, 1));
		measured.answered(0, ms(22), &part(2, 1, 2));
		assert_eq!(measured.blocks(), (Times(vec![ms(2)]), Times(vec![ms(21)])));
		// One of them never has the rest, and there are ten without it.
		ask(&mut measured, 1, 20, 3, (1, 1));
		assert_eq!(measured.blocks().1, Times(vec![ms(22)]));
	}

	#[test]
	fn times_are_told_by_their_order() {
		let times = Times((1..=200).map(ms).collect());
		assert_eq!(times.within(1, 2), Some(ms(100)));
		assert_eq!(times.within(99, 100), Some(ms(198)));
		assert_eq!(times.longest(), Some(ms(200)));
		assert_eq!(Times(vec![ms(3)]).within(1, 2), Some(ms(3)));
		assert_eq!(Times::default().within(1, 2), None);
	}
}
