//! A log being made: what hosts and a node would say to each other, if the
//! node did all it's to do at once.
//!
//! What the node says is there for the hosts to go by. They ask it for what it
//! has told of, and are to do so as long after it as real ones would. How
//! quick it really is, is for the replay to find out: so what it would answer
//! isn't in the log.

use crate::chain::Block;
use crate::files::Named;
use crate::log::{Line, Log, Way};
use crate::traffic::Id;
use std::collections::BTreeMap;
use std::net::{Ipv4Addr, SocketAddrV4};
use std::ops::RangeInclusive;
use std::slice;
use tabminer::aux_follow::{DEFAULTS, Follows};
use tabminer::aux_tree::Position;
use tabminer::domain::Hash;
use tabminer::packet::{
	self, Asked, GetBlock, HAVE_MOST, MAX_ASKED, MAX_PACKET_SIZE, MAX_RUNS, NO_ECHO, Run,
	STATE_PARTS, TX_PARTS,
};

/// How far hosts are away: so many milliseconds each way.
const AWAY: RangeInclusive<u64> = 5..=100;
/// How often a node tells of new transactions, in milliseconds, and in how many
/// packets at once it tells a new peer of those it has: as `src/relay.rs` of
/// the node has it.
const TELLS_EVERY: u64 = 250;
const TELLS_AT_ONCE: usize = 8;
/// How long a new transaction takes to get to all the hosts that aren't to have it from
/// the node, in milliseconds.
const SPREADS: u64 = 2_000;
/// How fast a block and a transaction are asked for, in bytes a second, and how
/// many packets back to back.
pub const BLOCK_PACE: (u32, u16) = (1 << 20, 4);
const TX_PACE: (u32, u16) = (1 << 20, 8);
const FILE_PACE: (u32, u16) = BLOCK_PACE;

/// Numbers that look random, the same each time.
pub struct Dice(u64);

impl Dice {
	pub fn new(seed: u64) -> Self {
		Self(seed)
	}

	/// Any number (SplitMix64).
	pub fn roll(&mut self) -> u64 {
		self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
		let mut z = self.0;
		z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
		z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
		z ^ (z >> 31)
	}

	/// One of `these`.
	pub fn of(&mut self, these: RangeInclusive<u64>) -> u64 {
		these.start() + self.roll() % (these.end() - these.start() + 1)
	}

	pub fn bytes<const N: usize>(&mut self) -> [u8; N] {
		std::array::from_fn(|_| self.roll() as u8)
	}

	/// `count` of the numbers below `below`, or all, in any order.
	pub fn some(&mut self, count: usize, below: usize) -> Vec<usize> {
		let mut all: Vec<usize> = (0..below).collect();
		let count = count.min(below);
		for at in 0..count {
			let other = self.of(at as u64..=below as u64 - 1) as usize;
			all.swap(at, other);
		}
		all.truncate(count);
		all
	}
}

/// A host that's connected.
struct Host {
	addr: SocketAddrV4,
	/// Its number for the connection, and the node's.
	ours: Id,
	node: Id,
	/// How far away, in milliseconds.
	away: u64,
}

/// All times are in milliseconds since the log began.
pub struct Stage {
	/// (Its lines aren't in order until it ends.)
	log: Log,
	pub dice: Dice,
	hosts: Vec<Host>,
	/// What the hosts are to tell the node of having: when, which host, and the
	/// transactions' ids and lengths.
	haves: BTreeMap<(u64, usize), Vec<(Hash, u32)>>,
}

impl Stage {
	pub fn new(seed: u64) -> Self {
		Self {
			log: Log::default(),
			dice: Dice::new(seed),
			hosts: Vec::new(),
			haves: BTreeMap::new(),
		}
	}

	pub fn hosts(&self) -> usize {
		self.hosts.len()
	}

	fn line(&mut self, at: u64, host: usize, way: Way, packet: &[u8]) {
		let (host, bytes) = (self.hosts[host].addr, packet.to_vec());
		self.log.lines.push(Line {
			at,
			host,
			way,
			bytes,
		});
	}

	fn came(&mut self, at: u64, host: usize, packet: &[u8]) {
		self.line(at, host, Way::Came, packet);
	}

	fn sent(&mut self, at: u64, host: usize, packet: &[u8]) {
		self.line(at, host, Way::Sent, packet);
	}

	/// Another host connects, and asks for peers a second later, as nodes do.
	/// Which it is.
	pub fn joins(&mut self, at: u64) -> usize {
		let n = self.hosts.len();
		let ip = Ipv4Addr::new(10, 0, (n / 250) as u8, (n % 250) as u8 + 1);
		let (ours, node, away) = (self.dice.bytes(), self.dice.bytes(), self.dice.of(AWAY));
		self.hosts.push(Host {
			addr: SocketAddrV4::new(ip, 3737),
			ours,
			node,
			away,
		});
		self.came(at, n, &packet::hello(ours, NO_ECHO));
		self.sent(at, n, &packet::hello(node, ours));
		self.came(at + 2 * away, n, &packet::hello(ours, node));
		self.came(at + 2 * away + 1000, n, &packet::get_peers(node));
		n
	}

	/// The `tellers` tell the node of `block`, and it takes it from the first of
	/// them, and tells of it. When.
	pub fn gives_block(&mut self, at: u64, tellers: &[usize], block: &Block) -> u64 {
		self.gives_blocks(at, tellers, slice::from_ref(block))
	}

	/// The same of the chain that ends with `blocks`, one after the other: they tell of the
	/// last, and the node, when it has them all.
	pub fn gives_blocks(&mut self, at: u64, tellers: &[usize], blocks: &[Block]) -> u64 {
		let last = blocks.last().expect("a block");
		for (n, &host) in tellers.iter().enumerate() {
			let to = self.hosts[host].node;
			let after = if n == 0 { 0 } else { self.dice.of(0..=500) };
			self.came(at + after, host, &last.tip(to));
		}
		let host = tellers[0];
		let mut now = at;
		for block in blocks {
			now = self.fetches(now, host, block);
		}
		// (One host's enough: what the tool goes by is when it first did.)
		let told = now + 1;
		self.sent(told, host, &last.tip(self.hosts[host].ours));
		told
	}

	/// The node takes `block` from `host`, from `at` on. When it has it.
	fn fetches(&mut self, at: u64, host: usize, block: &Block) -> u64 {
		let mut out = [0; MAX_PACKET_SIZE];
		let mut now = at + 1;
		for runs in runs(packet::parts_of(block.bytes.len())) {
			let (id, to) = (self.dice.bytes(), self.hosts[host].ours);
			let of = (block.id(), block.header.height);
			self.sent(now, host, &ask(id, to, Asked::Block, of, BLOCK_PACE, runs));
			let first = now + 2 * self.hosts[host].away;
			for seq in runs.first..runs.first + runs.count {
				let len = packet::block_fragment(id, &block.bytes, seq, &mut out);
				now = first + u64::from(seq - runs.first) / 4;
				self.came(now, host, &out[..len]);
			}
		}
		now
	}

	/// The `takers` ask for all of `block`, which the node told of at `told`.
	pub fn takes_block(&mut self, told: u64, takers: &[usize], block: &Block) {
		for &host in takers {
			let to = self.hosts[host].node;
			let at = told + 2 * self.hosts[host].away + self.dice.of(0..=20);
			for runs in runs(packet::parts_of(block.bytes.len())) {
				let (id, of) = (self.dice.bytes(), (block.id(), block.header.height));
				self.came(at, host, &ask(id, to, Asked::Block, of, BLOCK_PACE, runs));
			}
		}
	}

	/// `host` follows what nodes do by default, and tells the node so at `at`: so it's told
	/// what the node has of that.
	pub fn follows(&mut self, at: u64, host: usize) {
		let mut follows: Follows = [None; _];
		for (slot, rule) in follows.iter_mut().zip(&DEFAULTS) {
			*slot = Some(rule.follow());
		}
		let mut out = [0; MAX_PACKET_SIZE];
		let len = packet::follows(self.hosts[host].node, &follows, &mut out);
		self.came(at, host, &out[..len]);
	}

	/// The `tellers` tell the node at `at` that they have what the block `id` commits to,
	/// `named`. It takes the leaves and the files from the first of them, all at once, when
	/// it has the block, at `has`, and tells of them: when of the leaves, and of each file.
	pub fn gives_named(
		&mut self,
		(at, has): (u64, u64),
		tellers: &[usize],
		id: Hash,
		named: &Named,
	) -> (u64, Vec<u64>) {
		let mut out = [0; MAX_PACKET_SIZE];
		for (n, &host) in tellers.iter().enumerate() {
			let has = (&id, Position::ROOT, true);
			let len = packet::have_leaves(self.hosts[host].node, has, &mut out);
			let after = if n == 0 { 0 } else { self.dice.of(0..=500) };
			self.came(at + after, host, &out[..len]);
		}
		let host = tellers[0];
		let ours = self.hosts[host].ours;
		let mut told = has;
		for (at, answer) in &named.parts() {
			told = self.gives_piece(has, host, (Asked::Leaves(*at), id), answer);
		}
		let len = packet::have_leaves(ours, (&id, Position::ROOT, false), &mut out);
		self.sent(told, host, &out[..len]);
		let mut had = Vec::new();
		for (file, leaf) in named.files.iter().zip(&named.leaves) {
			let mut now = told;
			for (part, answer) in &file.parts {
				now = self.gives_piece(told, host, (Asked::File(*part), file.hash), answer);
			}
			let len = packet::have_leaves(ours, (&id, leaf.at, true), &mut out);
			self.sent(now, host, &out[..len]);
			had.push(now);
		}
		(told, had)
	}

	/// The node asks `host` for a piece of leaves or a file at `at`, which is `answer`. When
	/// it has it.
	fn gives_piece(
		&mut self,
		at: u64,
		host: usize,
		(asked, of): (Asked, Hash),
		answer: &[u8],
	) -> u64 {
		let (id, to) = (self.dice.bytes(), self.hosts[host].ours);
		let count = packet::parts_of(answer.len());
		let run = Run { first: 0, count };
		self.sent(at, host, &ask(id, to, asked, (of, 0), FILE_PACE, run));
		let has = at + 2 * self.hosts[host].away;
		let mut out = [0; MAX_PACKET_SIZE];
		for seq in 0..count {
			let len = packet::piece_fragment((asked.parts(), id), answer, seq, &mut out);
			self.came(has, host, &out[..len]);
		}
		has + 1
	}

	/// So many of the first `hosts` as `takes` ask for each of `parts`, all there are of
	/// `of`, a block's leaves or a file, which the node told of at `told`: for each part
	/// others, as a node takes either from several at once.
	pub fn takes_parts(
		&mut self,
		told: u64,
		(takes, hosts): (usize, usize),
		of: Hash,
		parts: impl Iterator<Item = Asked>,
	) {
		for (n, asked) in parts.enumerate() {
			for host in self.dice.some(takes, hosts) {
				// (What's below the first part is asked for once that's here.)
				let after = if n == 0 { 0 } else { self.dice.of(0..=400) };
				self.takes_piece(told + after, host, (asked, of));
			}
		}
	}

	fn takes_piece(&mut self, told: u64, host: usize, (asked, of): (Asked, Hash)) {
		let (id, to) = (self.dice.bytes(), self.hosts[host].node);
		let at = told + 2 * self.hosts[host].away + self.dice.of(0..=20);
		let run = Run {
			first: 0,
			count: STATE_PARTS,
		};
		self.came(at, host, &ask(id, to, asked, (of, 0), FILE_PACE, run));
	}

	/// The `tellers` tell the node of the transaction `tx`, whose id is `id`: the first at
	/// `at`, and the others as it gets to them, each with what else is new to it then. The
	/// node takes it from the first of them, and tells of it. When.
	pub fn gives_tx(&mut self, at: u64, tellers: &[usize], (id, tx): (Hash, &[u8])) -> u64 {
		let mut out = [0; MAX_PACKET_SIZE];
		let host = tellers[0];
		let len = packet::have(self.hosts[host].node, &[(id, tx.len() as u32)], &mut out);
		self.came(at, host, &out[..len]);
		for &host in &tellers[1..] {
			let after = self.dice.of(0..=SPREADS);
			let when = (at + after).next_multiple_of(TELLS_EVERY) + host as u64 % TELLS_EVERY;
			let haves = self.haves.entry((when, host)).or_default();
			haves.push((id, tx.len() as u32));
		}
		let asked = self.dice.bytes();
		let packet = ask(
			asked,
			self.hosts[host].ours,
			Asked::Tx,
			(id, 0),
			TX_PACE,
			ALL,
		);
		self.sent(at + 1, host, &packet);
		let has = at + 1 + 2 * self.hosts[host].away;
		for seq in 0..packet::parts_of(tx.len()) {
			let len = packet::tx_fragment(asked, tx, seq, &mut out);
			self.came(has, host, &out[..len]);
		}
		let told = (has + 1).next_multiple_of(TELLS_EVERY);
		// (To one that didn't tell of it, if there's one.)
		let mut others = (0..self.hosts.len()).filter(|host| !tellers.contains(host));
		let other = others.next().unwrap_or(host);
		self.tells_txs(told, other, &[(id, tx.len() as u32)]);
		told
	}

	/// The `takers` ask for the transaction `id`, which the node told of at
	/// `told`.
	pub fn takes_tx(&mut self, told: u64, takers: &[usize], id: Hash) {
		for &host in takers {
			let (asked, to) = (self.dice.bytes(), self.hosts[host].node);
			let at = told + 2 * self.hosts[host].away + self.dice.of(0..=20);
			self.came(at, host, &ask(asked, to, Asked::Tx, (id, 0), TX_PACE, ALL));
		}
	}

	/// The node tells `host` of `held`, transactions' ids and lengths, as it
	/// tells whoever connects of all it has. When it's done.
	pub fn tells_txs(&mut self, at: u64, host: usize, held: &[(Hash, u32)]) -> u64 {
		let mut out = [0; MAX_PACKET_SIZE];
		let mut now = at;
		for (n, held) in held.chunks(HAVE_MOST).enumerate() {
			now = at + (n / TELLS_AT_ONCE) as u64 * TELLS_EVERY;
			let len = packet::have(self.hosts[host].ours, held, &mut out);
			self.sent(now, host, &out[..len]);
		}
		now
	}

	/// The log, which ends at `at` with every host still there.
	pub fn ends(mut self, at: u64) -> Log {
		let mut out = [0; MAX_PACKET_SIZE];
		for ((when, host), held) in std::mem::take(&mut self.haves) {
			for held in held.chunks(HAVE_MOST) {
				let len = packet::have(self.hosts[host].node, held, &mut out);
				self.came(when, host, &out[..len]);
			}
		}
		for host in 0..self.hosts.len() {
			let nonce = self.dice.bytes();
			self.came(at, host, &packet::ping(self.hosts[host].node, nonce));
			self.sent(at, host, &packet::pong(self.hosts[host].node, nonce));
		}
		self.log.lines.sort_by_key(|line| line.at);
		self.log
	}
}

/// All the parts a transaction may have.
const ALL: Run = Run {
	first: 0,
	count: TX_PARTS,
};

/// The parts of a block that has `parts`, as many in a run as may be asked for
/// at once.
fn runs(parts: u16) -> impl Iterator<Item = Run> {
	let firsts = (0..parts).step_by(MAX_ASKED.into());
	firsts.map(move |first| Run {
		first,
		count: MAX_ASKED.min(parts - first),
	})
}

/// The ask `id` for the parts `run` of a thing, by its hash and height, of
/// whoever has the number `to`, at the `pace`.
pub fn ask(
	id: Id,
	to: Id,
	asked: Asked,
	(block, height): (Hash, u32),
	(rate, burst): (u32, u16),
	run: Run,
) -> Vec<u8> {
	let mut runs = [Run::default(); MAX_RUNS];
	runs[0] = run;
	let ask = GetBlock {
		asked,
		challenge: to,
		block,
		height,
		rate,
		burst,
		runs,
		len: 1,
	};
	let mut out = [0; MAX_PACKET_SIZE];
	let len = packet::get_block(id, &ask, &mut out);
	out[..len].to_vec()
}
