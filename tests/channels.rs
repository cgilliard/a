//! Payment channels between real nodes, on the dev network (`src/dev.rs`):
//! what `docs/policies.md` says other wallets can make of policies, made. No
//! node knows what a channel is. Its rules are all here, as a wallet for them
//! would have them, and of the crate only what any wallet needs.
//!
//! There are three nodes, each its own process, in a row: Alice's, Bob's and
//! the miner's. Alice's and Bob's wallets each talk to their own node alone,
//! as a peer of it does, over UDP, and Carol's to the miner's. So what Alice
//! sends has to be passed on by two nodes to be mined, and what she sees of
//! the chain has come back the same way.
//!
//! All at once, on one chain:
//!
//! - a channel paid in many times, and closed by both;
//! - one that Alice tries to close with an old state, from when it was all
//!   hers: Bob sees it in a block, and puts the last state in its place;
//! - one whose other side is gone: closed by Bob alone, with nothing more
//!   signed;
//! - payments routed from Alice through Bob to Carol, by two channels: many
//!   that go through, none of them on the chain; one that Carol has to take on
//!   the chain, where Bob finds the secret he needs to be paid; and one that's
//!   never taken, which goes back.
//!
//! Slow, so ignored; CI has a job for it. To run it:
//!
//! ```text
//! cargo test --release --features dev --test channels -- \
//!     --ignored --nocapture --test-threads=1
//! ```
//!
//! The first test has blocks without proofs, one every few seconds: about two
//! minutes. The other has every block proven, as on the main network, and so
//! every signature and every policy: some 5 GB of memory, and as long as
//! proving takes. `TABMINER_CHANNELS_PORT` is the first of the six ports the
//! nodes listen on, at 127.0.0.1: 62080 if not set.
//! `TABMINER_CHANNELS_MINUTES` is how long each may take: 60 if not set.

mod nodes;

use nodes::{Node, TestDir, setting};
use std::collections::{BTreeMap, HashSet};
use std::net::{Ipv4Addr, SocketAddr, SocketAddrV4, UdpSocket};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::thread;
use std::time::{Duration, Instant};
use tabminer::coins::COIN;
use tabminer::domain::Hash;
use tabminer::network::MAIN;
use tabminer::packet::{self, Asked, GetBlock, Header, MAX_PACKET_SIZE, MAX_RUNS, Run, Type};
use tabminer::policy::{self, Outputs, Policy, Way};
use tabminer::rand::Rng;
use tabminer::sphincs::{Blake3, SIGNATURE_SIZE, SecretKey};
use tabminer::state::MAX_CHANGES;
use tabminer::state_tree::Output;
use tabminer::transaction::{
	Address, Draft, Input, Transaction, Using, address, output, sign_state, value, verify_state,
};
use tabminer::{block_bytes, phrase, wallet};

/// The fee of every transaction here: over the floor for one of 40 KB.
const FEE: u64 = 1_000_000;

/// What Bob asks for passing a payment on.
const TOLL: u64 = COIN / 100;

fn report(what: &str, value: impl std::fmt::Display) {
	println!("CHANNELS {what}: {value}");
}

// ---- What a wallet knows of the chain, from its node.

/// A block, as a wallet keeps it.
struct Seen {
	id: Hash,
	before: Hash,
	/// Where its first output is.
	first: u64,
	outputs: Vec<Output>,
	spent: Vec<u64>,
	secrets: Vec<Hash>,
}

/// The chain so far: every output, and what became of it.
#[derive(Default)]
struct View {
	/// From the first block, at height 1.
	blocks: Vec<Seen>,
	/// Each output, and the height of its block.
	made: BTreeMap<u64, (Output, u32)>,
	/// The height each was spent at.
	spent: BTreeMap<u64, u32>,
}

impl View {
	fn height(&self) -> u32 {
		self.blocks.len() as u32
	}

	fn add(&mut self, block: Seen) {
		if let Some(tip) = self.blocks.last() {
			assert_eq!(block.before, tip.id, "one miner, so one chain");
		}
		let height = self.height() + 1;
		for (position, output) in (block.first..).zip(&block.outputs) {
			self.made.insert(position, (*output, height));
		}
		for position in &block.spent {
			assert!(
				self.made.contains_key(position),
				"{position} was never made"
			);
			assert_eq!(self.spent.insert(*position, height), None, "spent twice");
		}
		self.blocks.push(block);
	}

	/// The outputs `to` has.
	fn unspent(&self, to: &Address) -> impl Iterator<Item = (u64, Output)> {
		let made = self.made.iter();
		let left = made.filter(|(position, _)| !self.spent.contains_key(position));
		left.filter(move |(_, (output, _))| address(output) == to)
			.map(|(position, (output, _))| (*position, *output))
	}

	fn balance(&self, of: &Address) -> u64 {
		self.unspent(of).map(|(_, output)| value(&output)).sum()
	}
}

// ---- A wallet's line to its node.

/// A transaction its node is to have.
struct Offer {
	id: Hash,
	bytes: Vec<u8>,
	/// Whether the node asked for it: then it isn't offered again.
	asked: bool,
}

#[derive(Default)]
struct Shared {
	view: View,
	offers: Vec<Offer>,
	/// All's done, or something failed: nothing more is to be waited for.
	stop: bool,
}

/// What a wallet and its line both have. Whoever waits is woken by blocks.
#[derive(Default)]
struct Ends(Mutex<Shared>, Condvar);

impl Ends {
	fn lock(&self) -> MutexGuard<'_, Shared> {
		// Whoever panicked holding it says why; the rest needn't.
		self.0.lock().unwrap_or_else(|held| held.into_inner())
	}
}

/// Has nobody wait on for what won't come, if the thread that has it fails.
struct OrStop<'a>(&'a [&'a Ends]);

impl Drop for OrStop<'_> {
	fn drop(&mut self) {
		if thread::panicking() {
			for ends in self.0 {
				ends.lock().stop = true;
				ends.1.notify_all();
			}
		}
	}
}

/// A block that's being fetched.
struct Fetch {
	id: Hash,
	height: u32,
	/// The position after its last output.
	next: u64,
	parts: Vec<Option<Vec<u8>>>,
	request: [u8; 16],
	heard: Instant,
}

/// The peer that a wallet is to its node: it says which transactions it
/// has, and gives those it's asked for; and asks for each block it's told of.
struct Line {
	socket: UdpSocket,
	node: SocketAddr,
	rng: Rng,
	ends: Arc<Ends>,
	/// Our challenge to the node.
	ours: [u8; 16],
	/// Its to us, once it said.
	theirs: Option<[u8; 16]>,
	/// Whether it told us of its tip: so it has us as a peer.
	heard: bool,
	fetch: Option<Fetch>,
	/// Blocks that came before one below them did.
	ahead: BTreeMap<u32, Seen>,
}

impl Line {
	fn new(node: SocketAddr, ends: Arc<Ends>) -> Self {
		let mut rng = Rng::new().unwrap();
		// The side with the larger challenge only answers pings.
		let mut ours: [u8; 16] = rng.bytes();
		ours[..4].fill(0xff);
		let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
		let wait = Some(Duration::from_millis(20));
		socket.set_read_timeout(wait).unwrap();
		Self {
			socket,
			node,
			rng,
			ends,
			ours,
			theirs: None,
			heard: false,
			fetch: None,
			ahead: BTreeMap::new(),
		}
	}

	fn run(mut self) {
		let ends = Arc::clone(&self.ends);
		let ends: &[&Ends] = &[&ends];
		let _or_stop = OrStop(ends);
		let mut bytes = [0; 2048];
		let mut tick = Instant::now();
		while !self.ends.lock().stop {
			if Instant::now() >= tick {
				tick = Instant::now() + Duration::from_millis(500);
				self.tick();
			}
			// (An error is a node that isn't up yet, or nothing in time.)
			match self.socket.recv_from(&mut bytes) {
				Ok((len, from)) if from == self.node => self.packet(&bytes[..len]),
				_ => {}
			}
			let stale = |fetch: &Fetch| fetch.heard.elapsed() > Duration::from_millis(300);
			if self.fetch.as_ref().is_some_and(stale) {
				self.ask();
			}
		}
	}

	fn send(&self, bytes: &[u8]) {
		let _ = self.socket.send_to(bytes, self.node);
	}

	/// What's to be said again, as it may have been lost.
	fn tick(&mut self) {
		if !self.heard {
			self.send(&packet::hello(self.ours, packet::NO_ECHO));
		}
		let Some(theirs) = self.theirs else {
			return;
		};
		let shared = self.ends.lock();
		let offers = shared.offers.iter().filter(|offer| !offer.asked);
		for offer in offers {
			let mut out = [0; MAX_PACKET_SIZE];
			let entry = (offer.id, offer.bytes.len() as u32);
			let len = packet::have(theirs, &[entry], &mut out);
			self.send(&out[..len]);
		}
	}

	fn packet(&mut self, bytes: &[u8]) {
		let Ok(header) = Header::parse(bytes) else {
			return;
		};
		match header.kind {
			Type::Hello if packet::hello_echo(bytes) == Some(self.ours) => {
				self.theirs = Some(header.id);
				self.send(&packet::hello(self.ours, header.id));
			}
			Type::Reset | Type::Goodbye => (self.theirs, self.heard) = (None, false),
			Type::Ping if header.id == self.ours => {
				let nonce = packet::nonce(bytes).unwrap();
				self.send(&packet::pong(header.id, nonce));
			}
			Type::GetTx => self.give(&header, bytes),
			Type::Tip if header.id == self.ours => {
				self.heard = true;
				let tip = packet::read_tip(bytes).unwrap();
				self.want(tip.header.id(), tip.header.height, tip.next);
			}
			Type::BlockFragment => self.part(&header, bytes),
			_ => {}
		}
	}

	/// The parts asked for of a transaction we have.
	fn give(&mut self, header: &Header, bytes: &[u8]) {
		let asked = packet::read_get_block(bytes).unwrap();
		if asked.challenge != self.ours {
			return;
		}
		let ends = Arc::clone(&self.ends);
		let mut shared = ends.lock();
		let mut offers = shared.offers.iter_mut();
		let offer = offers.find(|offer| offer.id == asked.block);
		let offer = offer.expect("asked for what we offered");
		offer.asked = true;
		// It asks for as many as there can be, not knowing how many there are.
		let parts = packet::parts_of(offer.bytes.len());
		for run in asked.runs() {
			for seq in run.first..parts.min(run.first + run.count) {
				let mut out = [0; MAX_PACKET_SIZE];
				let len = packet::tx_fragment(header.id, &offer.bytes, seq, &mut out);
				self.send(&out[..len]);
			}
		}
	}

	/// A block there is: to be fetched, if we don't have it.
	fn want(&mut self, id: Hash, height: u32, next: u64) {
		let has = self.ends.lock().view.height();
		let fetching = self.fetch.as_ref().is_some_and(|fetch| fetch.id == id);
		if height <= has || self.ahead.contains_key(&height) || fetching {
			return;
		}
		self.fetch = Some(Fetch {
			id,
			height,
			next,
			// How many there are, the first says.
			parts: vec![None],
			request: self.rng.bytes(),
			heard: Instant::now(),
		});
		self.ask();
	}

	/// Asks for what's missing of the block being fetched.
	fn ask(&mut self) {
		let (Some(fetch), Some(theirs)) = (&mut self.fetch, self.theirs) else {
			return;
		};
		fetch.heard = Instant::now();
		let mut runs: Vec<Run> = Vec::new();
		let missing = (0..).zip(&fetch.parts).filter(|(_, part)| part.is_none());
		for (seq, _) in missing.take(usize::from(packet::MAX_ASKED)) {
			match runs.last_mut() {
				Some(run) if run.first + run.count == seq => run.count += 1,
				_ => runs.push(Run {
					first: seq,
					count: 1,
				}),
			}
		}
		runs.truncate(MAX_RUNS);
		let len = runs.len() as u8;
		runs.resize(MAX_RUNS, Run::default());
		let ask = GetBlock {
			asked: Asked::Block,
			challenge: theirs,
			block: fetch.id,
			height: fetch.height,
			rate: 20 << 20,
			burst: 16,
			runs: runs.try_into().unwrap(),
			len,
		};
		let mut out = [0; MAX_PACKET_SIZE];
		let len = packet::get_block(fetch.request, &ask, &mut out);
		self.send(&out[..len]);
	}

	fn part(&mut self, header: &Header, bytes: &[u8]) {
		let Some(fetch) = &mut self.fetch else {
			return;
		};
		if fetch.request != header.id {
			return;
		}
		let first = fetch.parts.len() == 1 && header.count > 1;
		fetch.parts.resize(usize::from(header.count), None);
		let part = packet::fragment_bytes(header, bytes).unwrap();
		fetch.parts[usize::from(header.seq)] = Some(part.to_vec());
		fetch.heard = Instant::now();
		if fetch.parts.iter().all(Option::is_some) {
			let fetch = self.fetch.take().unwrap();
			self.came(&fetch);
		} else if first || header.seq + 1 == header.count {
			self.ask();
		}
	}

	/// A whole block: taken, once those before it are.
	fn came(&mut self, fetch: &Fetch) {
		let bytes: Vec<u8> = fetch.parts.iter().flatten().flatten().copied().collect();
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		let block = block_bytes::read(&bytes, &mut spent).expect("a block");
		assert_eq!(block.header.id(), fetch.id, "another block than asked for");
		let first = fetch.next - block.outputs.len() as u64;
		let seen = Seen {
			id: fetch.id,
			before: block.header.before,
			first,
			outputs: block.outputs.to_vec(),
			spent,
			secrets: block.secrets.to_vec(),
		};
		self.ahead.insert(fetch.height, seen);
		let ends = Arc::clone(&self.ends);
		let mut shared = ends.lock();
		while let Some(seen) = self.ahead.remove(&(shared.view.height() + 1)) {
			shared.view.add(seen);
		}
		let has = shared.view.height();
		drop(shared);
		ends.1.notify_all();
		// The one before the lowest of those that wait.
		if let Some((&height, seen)) = self.ahead.first_key_value() {
			assert!(height > has + 1);
			let (before, first) = (seen.before, seen.first);
			self.want(before, height - 1, first);
		}
	}
}

// ---- A wallet: one key, and its line to a node.

struct Wallet {
	name: &'static str,
	key: SecretKey,
	address: Address,
	ends: Arc<Ends>,
	/// Outputs of its own that it has spent, or is about to.
	used: Mutex<HashSet<u64>>,
	/// When it has waited too long, for anything.
	deadline: Instant,
}

/// A transaction as it was sent.
struct Sent {
	id: Hash,
	spends: Vec<u64>,
	outputs: Vec<Output>,
}

/// Where a transaction is in the chain.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Landed {
	height: u32,
	/// Where its first output is.
	first: u64,
}

impl Wallet {
	/// The wallet of `key`, and the thread of its line to the node at `node`.
	fn new(
		name: &'static str,
		key: SecretKey,
		node: SocketAddr,
		deadline: Instant,
	) -> (Self, thread::JoinHandle<()>) {
		let ends = Arc::<Ends>::default();
		let line = Line::new(node, Arc::clone(&ends));
		let wallet = Self {
			name,
			address: key.public_key().to_bytes(),
			key,
			ends,
			used: Mutex::default(),
			deadline,
		};
		(wallet, thread::spawn(move || line.run()))
	}

	/// What `look` finds in the chain, waited for.
	fn wait<T>(&self, what: &str, mut look: impl FnMut(&View) -> Option<T>) -> T {
		let mut shared = self.ends.lock();
		loop {
			if let Some(found) = look(&shared.view) {
				return found;
			}
			let height = shared.view.height();
			assert!(!shared.stop, "{}: no use waiting for {what}", self.name);
			let left = self.deadline.saturating_duration_since(Instant::now());
			assert!(
				!left.is_zero(),
				"{}: too long waiting for {what}, at {height}",
				self.name
			);
			let waited = self.ends.1.wait_timeout(shared, left);
			shared = waited.unwrap_or_else(|held| held.into_inner()).0;
		}
	}

	fn height(&self) -> u32 {
		self.ends.lock().view.height()
	}

	/// Its output at `position`, as an input.
	fn input(&self, position: u64) -> Input {
		self.wait("an output", |view| {
			let (output, _) = view.made.get(&position)?;
			Some(Input::of(position, output))
		})
	}

	/// The least of its own outputs that `need` and a fee can be paid from,
	/// and what's left of it then.
	fn coin(&self, need: u64) -> (Input, u64) {
		self.wait("a coin", |view| {
			let mut used = self.used.lock().unwrap();
			let (position, output) = (view.unspent(&self.address))
				.filter(|(position, output)| value(output) > need + FEE && !used.contains(position))
				.min_by_key(|(_, output)| value(output))?;
			used.insert(position);
			let left = value(&output) - need - FEE;
			Some((Input::of(position, &output), left))
		})
	}

	/// Gives its node `draft`, all signed.
	fn send(&self, draft: &Draft) -> Sent {
		let bytes = draft.as_bytes().to_vec();
		let read = Transaction::read(&bytes).unwrap();
		read.verify(&MAIN).expect("all signed");
		let sent = Sent {
			id: read.commitment(&MAIN),
			spends: read.positions().collect(),
			outputs: read.outputs().to_vec(),
		};
		self.ends.lock().offers.push(Offer {
			id: sent.id,
			bytes,
			asked: false,
		});
		sent
	}

	/// Whether its node asked for `sent`, and so has it, or had.
	fn gave(&self, sent: &Sent) -> bool {
		let shared = self.ends.lock();
		let mut offers = shared.offers.iter();
		offers.any(|offer| offer.id == sent.id && offer.asked)
	}

	/// Where `sent` is, once it's in a block. Another there in its place is a
	/// failure.
	fn landed(&self, sent: &Sent) -> Landed {
		self.wait("a transaction", |view| {
			let height = *sent.spends.iter().find_map(|spent| view.spent.get(spent))?;
			let block = &view.blocks[height as usize - 1];
			let mut made = block.outputs.windows(sent.outputs.len());
			let at = made.position(|outputs| outputs == sent.outputs);
			let Some(at) = at else {
				panic!("{}: another spent {:?}", self.name, sent.spends);
			};
			assert!(sent.spends.iter().all(|spent| block.spent.contains(spent)));
			Some(Landed {
				height,
				first: block.first + at as u64,
			})
		})
	}
}

fn paid(address: &Address, value: u64) -> Output {
	output(address, value, &[0; 16])
}

// ---- A channel, as two wallets keep it.

/// A payment on its way through a channel to someone else: the second side's
/// if they show the secret of `lock`, and the first's again after `until`.
#[derive(Clone, Copy)]
struct OnItsWay {
	value: u64,
	lock: Hash,
	until: u32,
}

/// What both sides have of a state: what its settlement makes, and what both
/// signed, before there was anything to spend with it.
struct State {
	settled: Vec<Output>,
	signatures: [[u8; SIGNATURE_SIZE]; 2],
}

struct Channel<'a> {
	id: Hash,
	sides: [&'a Wallet; 2],
	keys: [Address; 2],
	value: u64,
	/// How long whoever is cheated has, in blocks.
	wait: u16,
	/// What each has, and what's on its way.
	has: [u64; 2],
	through: Vec<OnItsWay>,
	/// The first is the state 1.
	states: Vec<State>,
}

impl<'a> Channel<'a> {
	/// A channel of `value`, all of it the first side's, but for `fee`, which
	/// a settlement of it pays.
	fn new(sides: [&'a Wallet; 2], value: u64, fee: u64, wait: u16) -> Self {
		let mut channel = Self {
			id: Rng::new().unwrap().bytes(),
			sides,
			keys: sides.map(|side| side.address),
			value,
			wait,
			has: [value - fee, 0],
			through: Vec::new(),
			states: Vec::new(),
		};
		// The first state is agreed before the channel is opened: were the
		// other side to go, the money would be stuck.
		channel.agree();
		channel
	}

	/// The number of the last state.
	fn last(&self) -> u32 {
		self.states.len() as u32
	}

	/// The ways to spend the channel's output, when the state `state` is on
	/// the chain (0 as it's opened), and it's settled by outputs of the hash
	/// `settled`: by both; by a later state; or after the wait, as settled.
	fn ways(&self, state: u32, settled: Option<Hash>) -> Vec<Way<'_>> {
		let both = Way::signed(2, &self.keys);
		let later = Outputs::Channel {
			channel: self.id,
			above: state,
		};
		let mut ways = vec![
			both,
			Way {
				outputs: later,
				..both
			},
		];
		ways.extend(settled.map(|settled| Way {
			older: self.wait,
			outputs: Outputs::These(settled),
			..Way::OPEN
		}));
		ways
	}

	fn ways_of(&self, state: u32) -> Vec<Way<'_>> {
		let at = (state as usize).checked_sub(1);
		let settled = at.map(|at| policy::cover(&self.states[at].settled));
		self.ways(state, settled)
	}

	/// The channel's output, with the state `state` on the chain.
	fn output(&self, state: u32) -> Output {
		paid(&Policy(&self.ways_of(state)).address(), self.value)
	}

	/// Both agree on what each has now: a new state. Each signs, and checks
	/// what the other signed.
	fn agree(&mut self) {
		let sides = self.keys.iter().zip(self.has);
		let theirs = sides.filter(|(_, has)| *has > 0);
		let mut settled: Vec<Output> = theirs.map(|(key, has)| paid(key, has)).collect();
		for on_its_way in &self.through {
			let ways = self.ways_through(on_its_way);
			settled.push(paid(&Policy(&ways).address(), on_its_way.value));
		}
		let state = self.last() + 1;
		let ways = self.ways(state, Some(policy::cover(&settled)));
		let made = paid(&Policy(&ways).address(), self.value);
		let cover = policy::cover(&[made]);
		let signatures = self.sides.map(|side| {
			let signature = sign_state(&side.key, &MAIN, &self.id, state, &cover);
			let holds =
				verify_state::<Blake3>(&side.address, &MAIN, &self.id, state, &cover, &signature);
			assert!(holds, "{}'s signature", side.name);
			signature
		});
		self.states.push(State {
			settled,
			signatures,
		});
	}

	/// `from` pays the other side `value`, with nothing on the chain.
	fn pay(&mut self, from: usize, value: u64) {
		self.has[from] -= value;
		self.has[1 - from] += value;
		self.agree();
	}

	/// A payment of the first side's sets out.
	fn sends(&mut self, on_its_way: OnItsWay) {
		self.has[0] -= on_its_way.value;
		self.through.push(on_its_way);
		self.agree();
	}

	/// The second side has shown the first the secret of the payment that set
	/// out last: it's theirs.
	fn arrives(&mut self, secret: &Hash) {
		let arrived = self.through.pop().unwrap();
		assert_eq!(policy::lock(secret), arrived.lock);
		self.has[1] += arrived.value;
		self.agree();
	}

	/// The ways to spend a payment on its way: by the secret, and back.
	fn ways_through(&self, on_its_way: &OnItsWay) -> [Way<'_>; 2] {
		let [first, second] = &self.keys;
		[
			Way {
				lock: Some(on_its_way.lock),
				..Way::signed(1, std::slice::from_ref(second))
			},
			Way {
				after: on_its_way.until,
				..Way::signed(1, std::slice::from_ref(first))
			},
		]
	}

	/// The first side pays the channel's value in. Where its output is, once
	/// both see it.
	fn open(&self) -> Landed {
		let [opener, other] = self.sides;
		let (coin, left) = opener.coin(self.value);
		let outputs = [self.output(0), paid(&opener.address, left)];
		let mut draft = Draft::new(&[(opener.address, coin)], &outputs).unwrap();
		assert!(draft.sign(&MAIN, &opener.key));
		let sent = opener.send(&draft);
		let landed = opener.landed(&sent);
		assert_eq!(other.landed(&sent), landed);
		landed
	}

	/// Spends the channel's output at `from`, with the state `on` on the
	/// chain, by the state `state`; `by` pays the fee.
	fn put(&self, by: &Wallet, (on, from): (u32, Landed), state: u32) -> Sent {
		let ways = self.ways_of(on);
		let inputs = [by.input(from.first)];
		let using = Using {
			policy: Policy(&ways),
			way: 1,
			inputs: &inputs,
			updates: &[],
			signing: 0b11,
			secret: None,
			state,
			covered: 1,
		};
		let (coin, left) = by.coin(0);
		let outputs = [self.output(state), paid(&by.address, left)];
		let mut draft = Draft::with_policies(&[(by.address, coin)], &[using], &outputs).unwrap();
		let signatures = &self.states[state as usize - 1].signatures;
		for (key, signature) in self.keys.iter().zip(signatures) {
			assert!(draft.put(key, signature));
		}
		assert!(draft.sign(&MAIN, &by.key));
		by.send(&draft)
	}

	/// Settles the state `state`, whose output is at `at`: which nobody has to
	/// sign. `by` pays the fee, unless the channel does.
	fn settle(&self, by: &Wallet, state: u32, at: Landed) -> Sent {
		let ways = self.ways_of(state);
		let settled = &self.states[state as usize - 1].settled;
		let inputs = [by.input(at.first)];
		let using = Using {
			policy: Policy(&ways),
			way: 2,
			inputs: &inputs,
			updates: &[],
			signing: 0,
			secret: None,
			state: 0,
			covered: settled.len() as u16,
		};
		if settled.iter().map(value).sum::<u64>() < self.value {
			return by.send(&Draft::with_policies(&[], &[using], settled).unwrap());
		}
		let (coin, left) = by.coin(0);
		let mut outputs = settled.clone();
		outputs.push(paid(&by.address, left));
		let mut draft = Draft::with_policies(&[(by.address, coin)], &[using], &outputs).unwrap();
		assert!(draft.sign(&MAIN, &by.key));
		by.send(&draft)
	}

	/// Which state `by`'s node sees take the channel's output at `from`: and
	/// where its output is.
	fn watch(&self, by: &Wallet, from: Landed) -> (u32, Landed) {
		let states: Vec<Output> = (0..=self.last()).map(|state| self.output(state)).collect();
		by.wait("the channel's output to be spent", |view| {
			let height = *view.spent.get(&from.first)?;
			let block = &view.blocks[height as usize - 1];
			let found = (block.first..).zip(&block.outputs).find_map(|(at, made)| {
				let state = states.iter().position(|output| output == made)?;
				Some((state as u32, Landed { height, first: at }))
			});
			Some(found.expect("a state of the channel"))
		})
	}

	/// Spends the payment `at` in what was settled at `settled`: the second
	/// side by `secret`, or the first as it goes back. Whoever does pays the
	/// fee from it.
	fn take(&self, settled: Landed, at: usize, secret: Option<Hash>) -> Sent {
		let side = usize::from(secret.is_some());
		let by = self.sides[side];
		let on_its_way = &self.through[at];
		let ways = self.ways_through(on_its_way);
		let (last, others) = (self.states.last().unwrap(), self.through.len());
		let place = last.settled.len() - others + at;
		let inputs = [by.input(settled.first + place as u64)];
		let using = Using {
			policy: Policy(&ways),
			way: 1 - side as u8,
			inputs: &inputs,
			updates: &[],
			signing: 1,
			secret,
			state: 0,
			covered: 0,
		};
		let outputs = [paid(&by.address, on_its_way.value - FEE)];
		let mut draft = Draft::with_policies(&[], &[using], &outputs).unwrap();
		assert!(draft.sign(&MAIN, &by.key));
		by.send(&draft)
	}
}

// ---- What happens to each channel.

/// How the tests differ.
#[derive(Clone, Copy)]
struct Plan {
	name: &'static str,
	/// Whether blocks are proven.
	proofs: bool,
	/// How long whoever is cheated has, in blocks.
	wait: u16,
	/// How many times each channel is paid in.
	times: u32,
	/// The first port, after the setting's.
	port: u64,
}

/// What each of Alice, Bob and Carol is to have more than before, or less.
type Gains = [i64; 3];

const VALUE: u64 = 100 * COIN;

fn gain(gets: u64, puts: u64) -> i64 {
	gets as i64 - puts as i64
}

/// Paid in back and forth, and closed by both: only its opening and its
/// closing are on the chain, and nobody waits.
fn closed_together(alice: &Wallet, bob: &Wallet, plan: Plan) -> Gains {
	let mut channel = Channel::new([alice, bob], VALUE, 0, plan.wait);
	let funding = channel.open();
	for n in 0..plan.times {
		match n % 3 {
			2 => channel.pay(1, COIN),
			_ => channel.pay(0, 2 * COIN),
		}
	}
	let back = plan.times / 3;
	let bobs = u64::from(2 * (plan.times - back) - back) * COIN;
	assert_eq!(channel.has, [VALUE - bobs, bobs]);
	let ways = channel.ways_of(0);
	let inputs = [bob.input(funding.first)];
	let using = Using {
		policy: Policy(&ways),
		way: 0,
		inputs: &inputs,
		updates: &[],
		signing: 0b11,
		secret: None,
		state: 0,
		covered: 0,
	};
	// They share the fee.
	let ends = [VALUE - bobs - FEE / 2, bobs - FEE / 2];
	let outputs = [paid(&alice.address, ends[0]), paid(&bob.address, ends[1])];
	let mut draft = Draft::with_policies(&[], &[using], &outputs).unwrap();
	assert!(draft.sign(&MAIN, &alice.key) && draft.sign(&MAIN, &bob.key));
	let sent = bob.send(&draft);
	assert_eq!(alice.landed(&sent), bob.landed(&sent));
	[gain(ends[0], VALUE + FEE), gain(ends[1], 0), 0]
}

/// Alice puts the first state on the chain, when it was all hers, and would
/// have it settled as soon as can be. Bob's wallet sees it, and puts the last
/// in its place: she only loses her fee.
fn cheated(alice: &Wallet, bob: &Wallet, plan: Plan) -> Gains {
	let mut channel = Channel::new([alice, bob], VALUE, 0, plan.wait);
	let funding = channel.open();
	for _ in 0..plan.times {
		channel.pay(0, 3 * COIN);
	}
	let bobs = u64::from(3 * plan.times) * COIN;
	let (first, last) = (1, channel.last());
	assert_eq!(channel.states[0].settled, [paid(&alice.address, VALUE)]);
	let old = channel.put(alice, (0, funding), first);
	let old_at = alice.landed(&old);
	// Her node has this from now on, and it isn't time yet.
	let hers = channel.settle(alice, first, old_at);

	let (state, at) = channel.watch(bob, funding);
	assert_eq!((state, at), (first, old_at), "what Bob sees on the chain");
	let put = channel.put(bob, (first, at), last);
	let last_at = bob.landed(&put);
	assert!(last_at.height < old_at.height + u32::from(plan.wait));
	assert_eq!(channel.watch(alice, old_at), (last, last_at));
	// It's sent before its time, and the nodes keep it till then.
	let settled = channel.settle(bob, last, last_at);
	let end = bob.landed(&settled);
	assert!(end.height >= last_at.height + u32::from(plan.wait));
	assert_eq!(alice.landed(&settled), end);
	assert!(alice.gave(&hers));
	[gain(VALUE - bobs, VALUE + 2 * FEE), gain(bobs, 2 * FEE), 0]
}

/// Alice is gone, after many payments: Bob closes it with the last state, and
/// its settlement, which nobody signs, and which pays its fee itself.
fn closed_alone(alice: &Wallet, bob: &Wallet, plan: Plan) -> Gains {
	let mut channel = Channel::new([alice, bob], VALUE, FEE, plan.wait);
	let funding = channel.open();
	for _ in 0..plan.times {
		channel.pay(0, COIN);
	}
	let bobs = u64::from(plan.times) * COIN;
	let last = channel.last();
	let put = channel.put(bob, (0, funding), last);
	let at = bob.landed(&put);
	let settled = channel.settle(bob, last, at);
	assert!(settled.spends.len() == 1 && settled.outputs.len() == 2);
	let end = bob.landed(&settled);
	assert!(end.height >= at.height + u32::from(plan.wait));
	// When Alice is back, it's all as it should be.
	assert_eq!(channel.watch(alice, funding), (last, at));
	assert_eq!(alice.landed(&settled), end);
	let alices = VALUE - FEE - bobs;
	[gain(alices, VALUE + FEE), gain(bobs, FEE), 0]
}

/// Alice has a channel with Bob, and Bob one with Carol: she pays Carol by
/// both.
fn routed([alice, bob, carol]: [&Wallet; 3], plan: Plan) -> Gains {
	let mut near = Channel::new([alice, bob], VALUE, 0, plan.wait);
	let mut far = Channel::new([bob, carol], VALUE, 0, plan.wait);
	let (near_opened, far_opened) = thread::scope(|s| {
		let far = s.spawn(|| far.open());
		(near.open(), far.join().unwrap())
	});
	let mut rng = Rng::new().unwrap();
	let mut secrets = || -> (Hash, Hash) {
		let secret = rng.bytes();
		(secret, policy::lock(&secret))
	};
	// Each secret is Carol's, and its hash is what she asks to be paid by.
	let on_its_way = |value, lock, until| OnItsWay { value, lock, until };
	let sets_out = |near: &mut Channel, far: &mut Channel, value, lock, until: u32| {
		near.sends(on_its_way(value + TOLL, lock, until + 4));
		far.sends(on_its_way(value, lock, until));
	};
	let through = plan.times / 4;
	for _ in 0..through {
		let (secret, lock) = secrets();
		let until = bob.height() + 100;
		sets_out(&mut near, &mut far, 2 * COIN, lock, until);
		far.arrives(&secret);
		near.arrives(&secret);
	}

	// Of the last two, one's to be Carol's, but Bob doesn't answer her: she
	// has to take it on the chain. She has no secret for the other.
	let (secret, lock) = secrets();
	let (_, lost) = secrets();
	let until = bob.height().max(carol.height()) + u32::from(plan.wait) + 10;
	sets_out(&mut near, &mut far, 5 * COIN, lock, until);
	sets_out(&mut near, &mut far, 7 * COIN, lost, until);
	let (near_last, far_last) = (near.last(), far.last());
	let far_put = far.put(carol, (0, far_opened), far_last);
	let far_at = carol.landed(&far_put);
	let far_settled = far.settle(carol, far_last, far_at);
	// Bob sees that, with payments on their way: he closes the other too.
	assert_eq!(far.watch(bob, far_opened), (far_last, far_at));
	let near_put = near.put(bob, (0, near_opened), near_last);
	let near_at = bob.landed(&near_put);
	let near_settled = near.settle(bob, near_last, near_at);

	let far_end = carol.landed(&far_settled);
	let claimed = far.take(far_end, 0, Some(secret));
	// What goes back is sent at once, and the nodes keep it till its time.
	assert_eq!(bob.landed(&far_settled), far_end);
	let far_back = far.take(far_end, 1, None);
	// The secret comes to Bob by his node, in a block.
	let shown = bob.wait("the secret", |view| {
		let mut shown = view.blocks.iter().flat_map(|block| &block.secrets);
		shown.find(|shown| policy::lock(shown) == lock).copied()
	});
	assert!(carol.landed(&claimed).height < until);
	let near_end = bob.landed(&near_settled);
	assert_eq!(alice.landed(&near_settled), near_end);
	// Alice would have both back; but it's too early for the first, and
	// then it's gone.
	let hers = near.take(near_end, 0, None);
	let near_back = near.take(near_end, 1, None);
	let claimed = near.take(near_end, 0, Some(shown));
	let claimed_at = bob.landed(&claimed);
	assert!(claimed_at.height < until + 4);
	assert!(bob.landed(&far_back).height >= until);
	assert!(alice.landed(&near_back).height >= until + 4);
	assert!(alice.gave(&hers) && hers.spends == claimed.spends);

	let through = u64::from(through);
	let near_paid = through * (2 * COIN + TOLL) + 5 * COIN + TOLL;
	let far_paid = through * 2 * COIN + 5 * COIN;
	// Alice opened one, and had her payment back; Bob opened the other,
	// closed the first, took one and had one back; Carol closed and took.
	[
		-gain(near_paid, 0) - gain(2 * FEE, 0),
		gain(near_paid, far_paid) - gain(5 * FEE, 0),
		gain(far_paid, 3 * FEE),
	]
}

// ---- The network they're on.

struct Network {
	nodes: Vec<Node>,
	/// Removed once they've stopped.
	_dir: TestDir,
}

impl Drop for Network {
	fn drop(&mut self) {
		if thread::panicking() {
			for node in &self.nodes {
				println!("{}'s log ends:\n{}\n", node.name, node.tail());
			}
		}
	}
}

fn channels(plan: Plan) {
	let began = Instant::now();
	let minutes = setting("TABMINER_CHANNELS_MINUTES", 60);
	let deadline = began + Duration::from_secs(60 * minutes);
	let port = setting("TABMINER_CHANNELS_PORT", 62_080) + plan.port;
	let at = |n: u64| SocketAddrV4::new(Ipv4Addr::LOCALHOST, (port + n) as u16);
	let mut rng = Rng::new().unwrap();

	// The miner's node pays a wallet whose words we know.
	let dir = TestDir::new(plan.name);
	let miners = dir.path().join("miner");
	std::fs::create_dir_all(&miners).unwrap();
	let entropy = rng.bytes();
	let file = miners.join(wallet::FILE);
	wallet::restore::<Blake3>(&file, &MAIN, 1, &entropy, "", &mut rng).unwrap();

	let args = |n: u64, peer: Option<u64>| {
		let mut args = vec!["--network", "dev", "--max-addresses", "1"];
		if !plan.proofs {
			args.push("--no-proofs");
		}
		let mut args: Vec<String> = args.into_iter().map(String::from).collect();
		args.extend(["--listener".into(), at(n).to_string()]);
		if let Some(peer) = peer {
			let rest = ["--no-mine", "--no-wallet", "--peer"];
			args.extend(rest.map(String::from));
			args.push(at(peer).to_string());
		} else if !plan.proofs {
			args.extend(["--debug-block-every", "3s"].map(String::from));
		}
		args
	};
	let start = |name, n, peer| Node::start(name, dir.path().join(name), &args(n, peer));
	let nodes = vec![
		start("miner", 0, None),
		start("bob", 1, Some(0)),
		start("alice", 2, Some(1)),
	];
	let mut network = Network { nodes, _dir: dir };
	for node in &mut network.nodes {
		node.wait("Server is ready!", deadline);
	}

	let wallet = |name, key, n| Wallet::new(name, key, at(n).into(), deadline);
	let key = wallet::key(&phrase::seed(&entropy, &MAIN), 0);
	let (miner, miners) = wallet("miner", key, 0);
	let (alice, alices) = wallet("alice", SecretKey::generate(&mut rng), 2);
	let (bob, bobs) = wallet("bob", SecretKey::generate(&mut rng), 1);
	let (carol, carols) = wallet("carol", SecretKey::generate(&mut rng), 0);

	// The first block's coins: for each channel they open, and for fees.
	let coins = [(&alice, 4), (&bob, 1), (&carol, 0)];
	let mut outputs = Vec::new();
	for (wallet, channels) in coins {
		outputs.extend(vec![paid(&wallet.address, VALUE + COIN); channels]);
		outputs.extend(vec![paid(&wallet.address, COIN); 6]);
	}
	let (coin, left) = miner.coin(outputs.iter().map(value).sum());
	outputs.push(paid(&miner.address, left));
	let mut draft = Draft::new(&[(miner.address, coin)], &outputs).unwrap();
	assert!(draft.sign(&MAIN, &miner.key));
	let sent = miner.send(&draft);
	let given = [&alice, &bob, &carol].map(|wallet| {
		wallet.landed(&sent);
		wallet.ends.lock().view.balance(&wallet.address)
	});
	report("ready in s", began.elapsed().as_secs());

	let began_at = miner.height();
	let ends = [&alice, &bob, &carol].map(|wallet| &*wallet.ends);
	let gains = thread::scope(|s| {
		let all = [
			s.spawn(|| {
				let _or_stop = OrStop(&ends);
				closed_together(&alice, &bob, plan)
			}),
			s.spawn(|| {
				let _or_stop = OrStop(&ends);
				cheated(&alice, &bob, plan)
			}),
			s.spawn(|| {
				let _or_stop = OrStop(&ends);
				closed_alone(&alice, &bob, plan)
			}),
			s.spawn(|| {
				let _or_stop = OrStop(&ends);
				routed([&alice, &bob, &carol], plan)
			}),
		];
		all.map(|one| one.join().unwrap())
	});

	// Everyone has what they're to have, and all see the same chain.
	let wallets = [&alice, &bob, &carol];
	let height = wallets.map(Wallet::height).into_iter().max().unwrap();
	for (n, wallet) in wallets.into_iter().enumerate() {
		let id = miner.wait("the last block", |view| {
			view.blocks.get(height as usize - 1).map(|block| block.id)
		});
		let balance = wallet.wait("the last block", |view| {
			let block = view.blocks.get(height as usize - 1)?;
			assert_eq!(block.id, id);
			Some(view.balance(&wallet.address))
		});
		let gained: i64 = gains.iter().map(|gains| gains[n]).sum();
		assert_eq!(gain(balance, given[n]), gained, "{}", wallet.name);
	}
	for node in &network.nodes {
		for wrong in ["Banned ", "panicked"] {
			assert_eq!(node.line(wrong), None, "{}", node.name);
		}
	}
	report("blocks", height);
	report("blocks from the first channel's opening", height - began_at);
	report("in all, in s", began.elapsed().as_secs());
	for wallet in [&miner, &alice, &bob, &carol] {
		wallet.ends.lock().stop = true;
	}
	for line in [miners, alices, bobs, carols] {
		line.join().unwrap();
	}
}

#[test]
#[ignore = "slow: has its own CI job"]
fn channels_without_proofs() {
	channels(Plan {
		name: "channels",
		proofs: false,
		wait: 5,
		times: 24,
		port: 0,
	});
}

/// The same, with every block proven.
#[test]
#[ignore = "slow: has its own CI job"]
fn channels_with_proofs() {
	channels(Plan {
		name: "channels-proven",
		proofs: true,
		wait: 3,
		times: 24,
		port: 3,
	});
}
