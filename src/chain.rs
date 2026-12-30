//! The chain thread: it runs the keeper ([`crate::keeper`]) on the packets
//! the reader hands it, the peer table's connections, a clock, and its own
//! copy of the socket; and, when the node mines, hands the miner its jobs and
//! takes its blocks ([`crate::mining::Exchange`]).
//!
//! - **Packets** come by a queue of [`QUEUE`] slots, a packet each, made
//!   once: the reader never waits on it, and drops what doesn't fit.
//!   Transactions' (`HAVE`, `GET_TX`, `TX_FRAGMENT`) come by one of their
//!   own, of [`TX_QUEUE`], so they never crowd out blocks': it's emptied
//!   after the other, 64 at a time.
//! - **Peers** are the peer table's connected ones, looked at every
//!   [`LINKS_EVERY`] under its lock (a copy, [`Peers::links_into`]), and as
//!   a packet comes from an address not known yet: each has a slot while
//!   it's connected, and a peer whose challenges changed (it restarted) is
//!   a new one.
//! - **Its wait** is on the queue, for as long as the keeper has nothing
//!   due, and no longer than `LINKS_EVERY`.
//!
//! A read or write of the chain's files that fails stops it, as it can't
//! go on: it's logged, and the node goes on without a chain.

use crate::aux_node::Aux;
use crate::block_bytes;
use crate::block_check::Rules;
use crate::chained::{self, Chained, Checking, main_nodes};
use crate::console;
use crate::domain::Hash;
use crate::error::Error;
use crate::fetch::Micros;
use crate::keeper::{self, Keeper, Mined, Sizes};
use crate::logger::{ERROR_INTERVAL, Logger, Throttle};
use crate::mining::{self, Exchange, Job};
use crate::packet::{MAX_PACKET_SIZE, Type};
use crate::panic_log::named_thread;
use crate::peers::{Link, Peers};
use crate::request_log::PacketLog;
use crate::serve::{self, host_of};
use crate::store::Store;
use crate::sync_file::SyncFile;
use crate::touch;
use crate::wallet::Wallet;
use std::collections::HashMap;
use std::fs::File;
use std::net::{SocketAddr, SocketAddrV4, UdpSocket};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{
	Receiver, RecvTimeoutError, Sender, SyncSender, TrySendError, channel, sync_channel,
};
use std::sync::{Arc, Mutex, Weak};
use std::thread;
use std::time::{Duration, Instant};

/// Packets that can wait for the chain thread: 1,400 bytes each, so about
/// 3 MB.
pub const QUEUE: usize = 2048;
/// Transactions' packets that can wait: about 1.4 MB.
pub const TX_QUEUE: usize = 1024;
/// Transactions' packets taken between looks at the other queue.
const TX_BATCH: usize = 64;

/// How often the peer table's connections are looked at.
pub const LINKS_EVERY: Duration = Duration::from_millis(250);

/// A packet from an address with no slot looks at them again, but no more
/// often than this.
const UNKNOWN_EVERY: Micros = 50_000;

/// What the chain thread is handed. A packet is in the queue's slot, as
/// boxing it would allocate.
#[allow(clippy::large_enum_variant)]
pub enum Message {
	/// A packet, from a peer that was connected as it came.
	Packet(Inbound),
	/// The miner handed a block in.
	Mined,
	/// A transaction's packet is in its queue.
	Tx,
	/// What's typed at the prompt, or done there: the answer goes back by
	/// the sender.
	Ask(console::Request, Sender<console::Reply>),
}

/// A packet: the first `len` bytes.
pub struct Inbound {
	pub from: SocketAddrV4,
	pub len: u16,
	pub bytes: [u8; MAX_PACKET_SIZE],
}

/// The reader's end of the queue to the chain thread.
#[derive(Clone)]
pub struct Queue {
	blocks: SyncSender<Message>,
	txs: SyncSender<Inbound>,
	/// Whether the chain thread is woken for transactions' already, and
	/// hasn't looked: so one wake waits in the other queue at the most.
	woken: Arc<AtomicBool>,
}

/// The queues to the chain thread, and their other ends.
fn queues() -> (Queue, Receiver<Message>, Receiver<Inbound>) {
	let (blocks, from_blocks) = sync_channel(QUEUE);
	let (txs, from_txs) = sync_channel(TX_QUEUE);
	let woken = Arc::new(AtomicBool::new(false));
	(Queue { blocks, txs, woken }, from_blocks, from_txs)
}

impl Queue {
	/// Hands over `packet` from `from`, if there's room: whether there was,
	/// or why not. A transaction's goes by its own queue.
	pub fn packet(&self, packet: &[u8], from: SocketAddrV4) -> Result<(), &'static str> {
		let mut inbound = Inbound {
			from,
			len: packet.len() as u16,
			bytes: [0; MAX_PACKET_SIZE],
		};
		inbound.bytes[..packet.len()].copy_from_slice(packet);
		let tx = [Type::Have, Type::GetTx, Type::TxFragment].map(|t| t as u8);
		if packet.get(1).is_some_and(|kind| tx.contains(kind)) {
			return match self.txs.try_send(inbound) {
				Ok(()) => {
					// If the other's full, it's looked at soon anyway.
					if !self.woken.swap(true, Ordering::AcqRel) {
						let _ = self.blocks.try_send(Message::Tx);
					}
					Ok(())
				}
				Err(TrySendError::Full(_)) => Err("the chain's queue of transactions is full"),
				Err(TrySendError::Disconnected(_)) => Err("the chain has stopped"),
			};
		}
		match self.blocks.try_send(Message::Packet(inbound)) {
			Ok(()) => Ok(()),
			Err(TrySendError::Full(_)) => Err("the chain's queue is full"),
			Err(TrySendError::Disconnected(_)) => Err("the chain has stopped"),
		}
	}

	/// Says the miner handed a block in. If the queue is full, it's seen
	/// within `LINKS_EVERY` anyway.
	pub fn mined(&self) {
		let _ = self.blocks.try_send(Message::Mined);
	}

	/// The chain thread's answer to `request`, waited for: none if it's
	/// stopped. For the prompt, which allocates as it likes.
	pub fn ask(&self, request: console::Request) -> Option<console::Reply> {
		let (reply, answer) = channel();
		self.blocks.send(Message::Ask(request, reply)).ok()?;
		answer.recv().ok()
	}
}

/// Everything the chain thread needs, until it starts.
pub struct ChainThread {
	store: Store<File>,
	sync: SyncFile,
	rules: Rules,
	sizes: Sizes,
	key: [u8; 32],
	queue: Receiver<Message>,
	txs: Receiver<Inbound>,
	woken: Arc<AtomicBool>,
	socket: UdpSocket,
	peers: Weak<Mutex<Peers>>,
	logger: Logger,
	verbose: Option<PacketLog>,
	#[cfg(any(test, feature = "dev"))]
	no_proofs: bool,
	exchange: Option<Arc<Exchange>>,
	wallet: Option<Wallet>,
	aux: Option<Aux>,
	give_out: u32,
}

/// What a `ChainThread` is made of: the chain, and how it's checked;
/// the room it's given; and where it sends and logs.
pub struct Parts {
	pub store: Store<File>,
	pub sync: SyncFile,
	pub rules: Rules,
	pub sizes: Sizes,
	pub key: [u8; 32],
	pub socket: UdpSocket,
	pub peers: Weak<Mutex<Peers>>,
	pub logger: Logger,
	/// With `--verbose-request-log`: where each packet it sends goes too.
	pub verbose: Option<PacketLog>,
	/// `--no-proofs`: blocks are taken whether or not they're proven (dev
	/// builds only: see `dev`).
	#[cfg(any(test, feature = "dev"))]
	pub no_proofs: bool,
	/// When the node mines: where the miner's jobs and blocks go.
	pub exchange: Option<Arc<Exchange>>,
	/// The node's wallet, if it has one; and how many of its addresses are
	/// given out (`--max-addresses`).
	pub wallet: Option<Wallet>,
	/// The node's aux leaves, kept in its data dir.
	pub aux: Option<Aux>,
	pub give_out: u32,
}

impl ChainThread {
	/// The chain thread of `parts`, and the queue to it. The queue's slots
	/// are made here.
	pub fn new(parts: Parts) -> (Self, Queue) {
		let (send, queue, txs) = queues();
		let thread = Self {
			txs,
			woken: send.woken.clone(),
			store: parts.store,
			sync: parts.sync,
			rules: parts.rules,
			sizes: parts.sizes,
			key: parts.key,
			queue,
			socket: parts.socket,
			peers: parts.peers,
			logger: parts.logger,
			verbose: parts.verbose,
			#[cfg(any(test, feature = "dev"))]
			no_proofs: parts.no_proofs,
			exchange: parts.exchange,
			wallet: parts.wallet,
			aux: parts.aux,
			give_out: parts.give_out,
		};
		(thread, send)
	}

	/// Starts it. It runs until every end of its queue is gone, or the
	/// chain's files fail.
	pub fn spawn(self) -> thread::JoinHandle<()> {
		named_thread("chain", move || self.run())
	}

	fn run(self) {
		let mut logger = self.logger.try_clone().expect("a logger that's open");
		if let Err(error) = self.keep() {
			logger.log(format_args!("Chain stopped: {error}"));
		}
	}

	fn keep(self) -> Result<(), Error> {
		let nodes = main_nodes();
		let mut checking = Checking::new(&nodes, &chained::MAIN);
		let mut into = Chained::of(&nodes);
		#[cfg(any(test, feature = "dev"))]
		let no_proofs = self.no_proofs;
		let proof = |proof: &[u8], begin: &Hash, end: &Hash| {
			#[cfg(any(test, feature = "dev"))]
			if no_proofs {
				return true;
			}
			checking.received(proof, begin, end, &mut into)
		};
		let peers = self.sizes.peers;
		let mut keeper = Keeper::new(
			(self.store, self.sync),
			(self.rules, proof),
			self.sizes,
			self.key,
		)?;
		let mut wire = Wire {
			socket: self.socket,
			addrs: vec![None; peers],
			peers: self.peers.clone(),
			logger: self.logger,
			verbose: self.verbose,
			send_errors: Throttle::new(ERROR_INTERVAL),
		};
		if let Some(mut aux) = self.aux {
			aux.mines = self.exchange.is_some();
			keeper.with_aux(aux);
		}
		if let Some(wallet) = self.wallet {
			keeper.with_wallet(wallet, mining::now(), &mut wire)?;
		}
		let give_out = self.give_out;
		let mut links = Links::new(peers);
		let started = Instant::now();
		let clock = || started.elapsed().as_micros() as Micros;
		let mut job = Job::new();
		let mut mined = Vec::with_capacity(block_bytes::MOST);
		touch::vec(&mut mined, 0);
		let mut exchange = self.exchange;
		let mut moves = None;
		let (mut wake, mut links_at, mut unknown_at): (Micros, Micros, Micros) = (0, 0, 0);
		let mut txs_left = false;
		loop {
			let now = clock();
			let until = match txs_left {
				true => 0,
				false => wake.min(links_at).saturating_sub(now),
			};
			let message = match self.queue.recv_timeout(Duration::from_micros(until)) {
				Ok(message) => Some(message),
				Err(RecvTimeoutError::Timeout) => None,
				Err(RecvTimeoutError::Disconnected) => return Ok(()),
			};
			let now = clock();
			let at = (now, mining::now());
			if now >= links_at {
				links.refresh(&self.peers, &mut keeper, &mut wire);
				links_at = now + LINKS_EVERY.as_micros() as Micros;
			}
			let mut soon = false;
			let mut next = message;
			let mut give = |packet: &Inbound, keeper: &mut Keeper<_, _>, wire: &mut Wire| {
				let mut slot = links.slot(&packet.from);
				if slot.is_none() && now >= unknown_at {
					links.refresh(&self.peers, keeper, wire);
					unknown_at = now + UNKNOWN_EVERY;
					slot = links.slot(&packet.from);
				}
				match slot {
					Some(slot) => {
						let bytes = &packet.bytes[..usize::from(packet.len)];
						keeper.packet(slot, bytes, at, wire)
					}
					None => Ok(false),
				}
			};
			while let Some(message) = next.take() {
				match message {
					Message::Packet(packet) => soon |= give(&packet, &mut keeper, &mut wire)?,
					Message::Ask(request, reply) => {
						let peers = self.peers.upgrade();
						let answer =
							console::answer(&mut keeper, request, at.1, give_out, peers.as_deref());
						let _ = reply.send(answer);
						soon = true;
					}
					Message::Mined | Message::Tx => {}
				}
				// A few at a time, between polls.
				if !soon {
					next = self.queue.try_recv().ok();
				}
			}
			// Then transactions', a few.
			self.woken.store(false, Ordering::Release);
			txs_left = false;
			for _ in 0..TX_BATCH {
				let Ok(packet) = self.txs.try_recv() else {
					break;
				};
				soon |= give(&packet, &mut keeper, &mut wire)?;
				txs_left = true;
			}
			if let Some(on) = &exchange
				&& let Some(made) = on.take_block(&mut mined)
				&& let Mined::Refused(_) = keeper.mined(&mined, made, at.1, &mut wire)?
			{
				// Mining stops: a block it made isn't one.
				on.withdraw();
				exchange = None;
			}
			if soon || now >= wake {
				wake = keeper.poll(at, &mut wire)?;
			}
			if let Some(on) = &exchange
				&& moves != Some(keeper.moves())
			{
				moves = Some(keeper.moves());
				match keeper.job(&mut job)? {
					true => on.post(&job),
					false => on.withdraw(),
				}
			}
		}
	}
}

/// The peers the keeper has slots for: each slot's link, and each
/// address's slot.
struct Links {
	slots: Vec<Option<Link>>,
	of: HashMap<SocketAddrV4, usize>,
	/// Room for the peer table's copy.
	copy: Vec<Link>,
}

impl Links {
	fn new(peers: usize) -> Self {
		let mut of = HashMap::with_capacity(peers);
		touch::map(&mut of, peers, |n| {
			(SocketAddrV4::new(std::net::Ipv4Addr::from(n), 0), 0)
		});
		Self {
			slots: vec![None; peers],
			of,
			copy: Vec::with_capacity(peers),
		}
	}

	fn slot(&self, addr: &SocketAddrV4) -> Option<usize> {
		self.of.get(addr).copied()
	}

	/// As the peer table has them: those gone, or changed, are let go, and
	/// those new are given slots, as many as there are.
	fn refresh<D, P>(
		&mut self,
		peers: &Weak<Mutex<Peers>>,
		keeper: &mut Keeper<D, P>,
		wire: &mut Wire,
	) where
		D: crate::page_file::Disk,
		P: FnMut(&[u8], &Hash, &Hash) -> bool,
	{
		let Some(peers) = peers.upgrade() else {
			return;
		};
		peers.lock().unwrap().links_into(&mut self.copy);
		self.update(|change| apply(change, keeper, wire));
	}

	/// As `copy` has them, each change told to `change`: those gone, or
	/// changed, first.
	fn update(&mut self, mut change: impl FnMut(Change)) {
		let same = |a: &Link, b: &Link| {
			(a.addr, a.ours, a.theirs, a.outbound) == (b.addr, b.ours, b.theirs, b.outbound)
		};
		for slot in 0..self.slots.len() {
			if let Some(had) = self.slots[slot]
				&& !self.copy.iter().any(|link| same(link, &had))
			{
				self.of.remove(&had.addr);
				self.slots[slot] = None;
				change(Change::Gone(slot));
			}
		}
		for link in &self.copy {
			if self.of.contains_key(&link.addr) {
				continue;
			}
			let Some(slot) = self.slots.iter().position(Option::is_none) else {
				return;
			};
			self.of.insert(link.addr, slot);
			self.slots[slot] = Some(*link);
			change(Change::New(slot, *link));
		}
	}
}

/// `change`, told to `keeper`, and where `wire` sends to each slot.
fn apply<D, P>(change: Change, keeper: &mut Keeper<D, P>, wire: &mut Wire)
where
	D: crate::page_file::Disk,
	P: FnMut(&[u8], &Hash, &Hash) -> bool,
{
	match change {
		Change::Gone(slot) => {
			keeper.disconnect(slot);
			wire.addrs[slot] = None;
		}
		Change::New(slot, link) => {
			wire.addrs[slot] = Some(link.addr);
			let host = host_of(&SocketAddr::V4(link.addr));
			keeper.connect(slot, (&link, host), wire);
		}
	}
}

/// What changed of the peers with slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Change {
	Gone(usize),
	New(usize, Link),
}

/// Where the keeper sends and logs: the socket, to each slot's address.
struct Wire {
	socket: UdpSocket,
	addrs: Vec<Option<SocketAddrV4>>,
	/// The peer table, where bans are kept.
	peers: Weak<Mutex<Peers>>,
	logger: Logger,
	verbose: Option<PacketLog>,
	send_errors: Throttle,
}

impl serve::Out for Wire {
	fn send(&mut self, peer: usize, packet: &[u8]) {
		let Some(to) = self.addrs[peer] else {
			return;
		};
		if let Some(log) = &self.verbose {
			log.sends(packet, to);
		}
		if let Err(e) = self.socket.send_to(packet, to)
			&& let Some(held_back) = self.send_errors.check(Instant::now())
		{
			self.logger.log(format_args!(
				"send to {to} failed: {}{held_back}",
				crate::server::unknown_io_error(&e)
			));
		}
	}
}

/// How long a ban is, as it's told.
fn length(ban: Duration) -> (u64, &'static str) {
	let (hours, minutes) = (ban.as_secs() / 3600, ban.as_secs() / 60);
	match hours {
		0 => (minutes, "minutes"),
		1 => (1, "hour"),
		_ => (hours, "hours"),
	}
}

impl keeper::Out for Wire {
	fn ban(&mut self, peer: usize) {
		let (Some(addr), Some(peers)) = (self.addrs[peer], self.peers.upgrade()) else {
			return;
		};
		let lasts = peers.lock().unwrap().ban(addr, Instant::now());
		let (n, unit) = length(lasts);
		(self.logger).log(format_args!(
			"Banned {addr} for {n} {unit}: it sent what isn't"
		));
	}

	fn dial(&mut self, from: usize, addr: SocketAddrV4) {
		if let (Some(from), Some(peers)) = (self.addrs[from], self.peers.upgrade()) {
			peers.lock().unwrap().suggest(&from, addr, Instant::now());
		}
	}

	fn log(&mut self, line: std::fmt::Arguments) {
		self.logger.log(line);
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use std::net::Ipv4Addr;

	#[test]
	fn transactions_go_by_a_queue_of_their_own() {
		// So however many come, blocks' have their room: the other queue
		// is only woken, once till it's looked at.
		let (queue, blocks, txs) = queues();
		let from = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 9);
		let packet = |kind: Type| crate::packet::Header::single(kind, [1; 16]).to_bytes();
		for kind in [Type::Have, Type::GetTx, Type::TxFragment] {
			for _ in 0..TX_QUEUE / 3 {
				queue.packet(&packet(kind), from).unwrap();
			}
		}
		let full = TX_QUEUE - 3 * (TX_QUEUE / 3);
		for _ in 0..full {
			queue.packet(&packet(Type::Have), from).unwrap();
		}
		assert_eq!(
			queue.packet(&packet(Type::Have), from),
			Err("the chain's queue of transactions is full")
		);
		queue.packet(&packet(Type::Tip), from).unwrap();
		assert!(matches!(blocks.try_recv(), Ok(Message::Tx)));
		assert!(
			matches!(blocks.try_recv(), Ok(Message::Packet(p)) if p.bytes[1] == Type::Tip as u8)
		);
		assert!(blocks.try_recv().is_err());
		assert_eq!(txs.try_iter().count(), TX_QUEUE);
		// Looked at, it's woken again.
		queue.woken.store(false, Ordering::Release);
		queue.packet(&packet(Type::GetTx), from).unwrap();
		queue.packet(&packet(Type::GetTx), from).unwrap();
		assert!(matches!(blocks.try_recv(), Ok(Message::Tx)));
		assert!(blocks.try_recv().is_err());
	}

	fn link(n: u8, theirs: u8) -> Link {
		Link {
			addr: SocketAddrV4::new(Ipv4Addr::new(10, 0, 0, n), 3737),
			ours: [n; 16],
			theirs: [theirs; 16],
			outbound: true,
			rtt: None,
		}
	}

	#[test]
	fn a_queue_that_is_full_or_whose_chain_has_stopped_says_so() {
		let (queue, blocks, txs) = queues();
		let from = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 9);
		let packet = |kind: Type| crate::packet::Header::single(kind, [1; 16]).to_bytes();
		for _ in 0..QUEUE {
			queue.packet(&packet(Type::Tip), from).unwrap();
		}
		let full = Err("the chain's queue is full");
		assert_eq!(queue.packet(&packet(Type::Tip), from), full);
		// A transaction's has its own; and what's mined is seen anyway.
		queue.packet(&packet(Type::Have), from).unwrap();
		queue.mined();
		assert_eq!(blocks.try_iter().count(), QUEUE);
		drop((blocks, txs));
		let stopped = Err("the chain has stopped");
		assert_eq!(queue.packet(&packet(Type::Tip), from), stopped);
		assert_eq!(queue.packet(&packet(Type::Have), from), stopped);
		let line = console::Request::Line("status".into());
		assert!(queue.ask(line).is_none());
	}

	#[test]
	fn a_bans_length_is_told_in_minutes_and_then_hours() {
		let told = |minutes: u64| length(Duration::from_secs(60 * minutes));
		assert_eq!(
			[10, 60, 240].map(told),
			[(10, "minutes"), (1, "hour"), (4, "hours")]
		);
	}

	#[test]
	fn peers_are_given_slots_and_let_go() {
		let mut links = Links::new(2);
		let update = |links: &mut Links, copy: &[Link]| {
			links.copy.clear();
			links.copy.extend_from_slice(copy);
			let mut changes = Vec::new();
			links.update(|change| changes.push(change));
			changes
		};
		let (a, b, c, d) = (link(1, 1), link(2, 2), link(3, 3), link(4, 4));
		assert_eq!(
			update(&mut links, &[a, b]),
			[Change::New(0, a), Change::New(1, b)]
		);
		assert_eq!(
			(links.slot(&a.addr), links.slot(&b.addr)),
			(Some(0), Some(1))
		);
		// The same again: nothing.
		assert_eq!(update(&mut links, &[b, a]), []);
		// One gone: its slot is the next's.
		assert_eq!(
			update(&mut links, &[b, c]),
			[Change::Gone(0), Change::New(0, c)]
		);
		assert_eq!(links.slot(&a.addr), None);
		// One restarted, of a new challenge: a new peer, in the slot free.
		let restarted = link(2, 9);
		let changes = update(&mut links, &[c, restarted]);
		assert_eq!(changes, [Change::Gone(1), Change::New(1, restarted)]);
		// Its round trip measured: the same peer.
		let measured = Link {
			rtt: Some(Duration::from_millis(3)),
			..restarted
		};
		assert_eq!(update(&mut links, &[c, measured]), []);
		// No more than there are slots.
		assert_eq!(update(&mut links, &[c, measured, d]), []);
		assert_eq!(links.slot(&d.addr), None);
		assert_eq!(update(&mut links, &[]), [Change::Gone(0), Change::Gone(1)]);
	}

	#[test]
	fn the_thread_hands_out_jobs_and_takes_what_s_mined_as_any_block() {
		// The chain's proof is checked for real: one of the quick provers'
		// isn't one, so mining stops.
		let line = "A block this node made isn't one: Proof";
		mined("chain-mined", false, |_| {}, line);
	}

	#[test]
	fn without_proofs_all_else_of_a_block_is_checked() {
		let mined = |change: fn(&mut Vec<u8>), line| mined("chain-unproven", true, change, line);
		mined(|_| {}, "Mined block 1 ");
		mined(|block| block.truncate(500), "Mined block 1 ");
		// Its work, what it says of itself, what it makes, and its layout.
		const BODY: usize = crate::header::BYTES;
		mined(|block| block[BODY - 1] ^= 1, "isn't one: Header(Work)");
		mined(|block| block[40] ^= 1, "isn't one: Header(Late)");
		mined(|block| block[BODY + 40] ^= 1, "isn't one: Unread");
		mined(|block| block.truncate(BODY + 9), "isn't one: Unread");
	}

	/// Has a chain thread, checking proofs or not, take a block that the
	/// quick provers made, changed by `change`; and it's to have logged
	/// `line`. A job of the tip comes as it starts, the block's made on it
	/// and handed back, and another job comes if it's taken. A packet from
	/// an address that isn't a peer's is let go. With its queue gone, the
	/// thread ends.
	fn mined(name: &str, no_proofs: bool, change: impl FnOnce(&mut Vec<u8>), line: &str) {
		use crate::mine::Miner;
		use crate::mining::tests::{Quick, begins};
		use crate::mining::{Proves, mine_on};
		let dir = crate::test_support::temp_dir(name);
		let begins = begins();
		let rules = begins.rules();
		let stats = Arc::new(crate::stats::Counters::default());
		let limits = crate::config::NodeConfig::default().peer_limits();
		let table = Arc::new(Mutex::new(Peers::new(
			limits,
			std::iter::empty(),
			Instant::now(),
			&stats,
		)));
		let log = dir.join("main.log");
		let config = crate::logger::LogConfig {
			path: Some(log.clone()),
			..crate::logger::LogConfig::default()
		};
		let exchange = Arc::new(Exchange::new());
		let (thread, queue) = ChainThread::new(Parts {
			store: crate::store::open(&dir, &begins.first(), &rules).unwrap(),
			sync: crate::sync_file::open(&dir).unwrap(),
			rules,
			sizes: Sizes {
				peers: 2,
				rooms: 1,
				crew: 1,
				serving: 1,
				serve_rate: None,
				pool: 1 << 20,
				relay: crate::pool::Rules::DEFAULT,
				mine_leaves: 4,
			},
			key: [1; 32],
			socket: UdpSocket::bind("127.0.0.1:0").unwrap(),
			peers: Arc::downgrade(&table),
			logger: Logger::without_stderr(config).unwrap(),
			verbose: None,
			no_proofs,
			exchange: Some(Arc::clone(&exchange)),
			wallet: None,
			aux: None,
			give_out: 20,
		});
		let running = thread.spawn();
		let mut job = Job::new();
		exchange.take(&mut job);
		assert_eq!(job.header, begins.first());
		let mut quick = Quick::new(false);
		let mut chained = quick.chained();
		let mut miner = Miner::new(crate::network::DEV, 1024);
		let mut bytes = Vec::with_capacity(block_bytes::MOST);
		let mut rng = crate::rand::Rng::new().unwrap();
		let to = ([7; 32], &mut rng);
		let made = mine_on(
			&job,
			(&rules, &mut miner),
			&mut quick,
			&mut chained,
			to,
			&mut bytes,
			|| false,
		);
		change(&mut bytes);
		assert!(exchange.hand_in(&bytes, made.unwrap().unwrap()));
		queue
			.packet(&[0; 22], SocketAddrV4::new(Ipv4Addr::LOCALHOST, 9))
			.unwrap();
		queue.mined();
		// It goes through what's queued, and then ends.
		drop(queue);
		running.join().unwrap();
		let log = std::fs::read_to_string(&log).unwrap();
		assert!(log.contains(line), "not logged: {line}: {log}");
		assert_eq!(exchange.fresh(), line.starts_with("Mined"));
		std::fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn whether_the_node_mines_is_said_as_a_file_s_published() {
		for mines in [true, false] {
			let dir = crate::test_support::temp_dir("chain-mines");
			let begins = crate::mining::tests::begins();
			let rules = begins.rules();
			let config = crate::logger::LogConfig {
				path: Some(dir.join("main.log")),
				..crate::logger::LogConfig::default()
			};
			let (thread, queue) = ChainThread::new(Parts {
				store: crate::store::open(&dir, &begins.first(), &rules).unwrap(),
				sync: crate::sync_file::open(&dir).unwrap(),
				rules,
				sizes: Sizes {
					peers: 2,
					rooms: 1,
					crew: 1,
					serving: 1,
					serve_rate: None,
					pool: 1 << 20,
					relay: crate::pool::Rules::DEFAULT,
					mine_leaves: 4,
				},
				key: [1; 32],
				socket: UdpSocket::bind("127.0.0.1:0").unwrap(),
				peers: std::sync::Weak::new(),
				logger: Logger::without_stderr(config).unwrap(),
				verbose: None,
				no_proofs: false,
				exchange: mines.then(|| Arc::new(Exchange::new())),
				wallet: None,
				aux: Some(crate::aux_node::Aux::open(&dir, 2, &[]).unwrap()),
				give_out: 20,
			});
			let running = thread.spawn();
			let Some(console::Reply::Text(said)) =
				queue.ask(console::Request::Line("publish".into()))
			else {
				panic!("no answer");
			};
			assert_eq!(said.contains("This node doesn't mine"), !mines, "{said}");
			drop(queue);
			running.join().unwrap();
			std::fs::remove_dir_all(&dir).unwrap();
		}
	}

	#[test]
	fn changes_are_the_keeper_s_and_the_wire_s() {
		let dir = crate::test_support::temp_dir("chain-apply");
		let begins = crate::mining::tests::begins();
		let rules = begins.rules();
		let store = crate::store::open(&dir, &begins.first(), &rules).unwrap();
		let sync = crate::sync_file::open(&dir).unwrap();
		let sizes = Sizes {
			peers: 2,
			rooms: 1,
			crew: 1,
			serving: 1,
			serve_rate: None,
			pool: 1 << 20,
			relay: crate::pool::Rules::DEFAULT,
			mine_leaves: 4,
		};
		let any = |_: &[u8], _: &Hash, _: &Hash| true;
		let mut keeper = Keeper::new((store, sync), (rules, any), sizes, [1; 32]).unwrap();
		let config = crate::logger::LogConfig {
			path: Some(dir.join("main.log")),
			..crate::logger::LogConfig::default()
		};
		let limits = crate::config::NodeConfig::default().peer_limits();
		let stats = Arc::new(crate::stats::Counters::default());
		let table = Arc::new(Mutex::new(Peers::new(
			limits,
			std::iter::empty(),
			Instant::now(),
			&stats,
		)));
		let mut wire = Wire {
			socket: UdpSocket::bind("127.0.0.1:0").unwrap(),
			addrs: vec![None; 2],
			peers: Arc::downgrade(&table),
			logger: Logger::without_stderr(config).unwrap(),
			verbose: None,
			send_errors: Throttle::new(ERROR_INTERVAL),
		};
		let peer = link(1, 1);
		apply(Change::New(1, peer), &mut keeper, &mut wire);
		assert!(keeper.connected(1) && !keeper.connected(0));
		assert_eq!(wire.addrs, [None, Some(peer.addr)]);
		// A ban is the peer table's, and logged: 10 minutes, then an hour.
		keeper::Out::ban(&mut wire, 1);
		keeper::Out::ban(&mut wire, 1);
		keeper::Out::ban(&mut wire, 0);
		// What a peer says to dial is known of then; what nobody does isn't.
		let told = |port| SocketAddrV4::new(Ipv4Addr::LOCALHOST, port);
		keeper::Out::dial(&mut wire, 1, told(997));
		keeper::Out::dial(&mut wire, 0, told(998));
		let knows = |port| {
			table
				.lock()
				.unwrap()
				.address_book()
				.get(&told(port))
				.is_some()
		};
		assert!(knows(997) && !knows(998));
		assert!(table.lock().unwrap().is_banned(&peer.addr, Instant::now()));
		// With a verbose request log, what it sends is there; but nothing to
		// who isn't a peer.
		let verbose = crate::logger::LogConfig {
			path: Some(dir.join("request.log")),
			..crate::logger::LogConfig::default()
		};
		let verbose = Logger::without_stderr(verbose).unwrap();
		let (packets, writing) = PacketLog::with_thread(verbose, 4, &stats);
		wire.verbose = Some(packets);
		serve::Out::send(&mut wire, 1, &crate::packet::no_block([3; 16]));
		serve::Out::send(&mut wire, 0, &crate::packet::no_block([4; 16]));
		apply(Change::Gone(1), &mut keeper, &mut wire);
		assert!(!keeper.connected(1));
		assert_eq!(wire.addrs, [None, None]);
		drop(keeper);
		drop(wire);
		writing.join().unwrap();
		let log = std::fs::read_to_string(dir.join("main.log")).unwrap();
		let lines: Vec<&str> = log.lines().filter(|l| l.contains("Banned ")).collect();
		assert_eq!(lines.len(), 2, "{log}");
		let of = |what: &str| format!("Banned {} for {what}: it sent what isn't", peer.addr);
		assert!(lines[0].ends_with(&of("10 minutes")), "{log}");
		assert!(lines[1].ends_with(&of("1 hour")), "{log}");
		let bytes = crate::packet::no_block([3; 16]);
		let hex: String = bytes.iter().map(|byte| format!("{byte:02x}")).collect();
		let kind = Type::NoBlock;
		let line = format!("] {} <- {kind} {} data={hex}\n", peer.addr, kind as u8);
		let sent = std::fs::read_to_string(dir.join("request.log")).unwrap();
		assert!(sent.ends_with(&line) && sent.lines().count() == 1, "{sent}");
		std::fs::remove_dir_all(&dir).unwrap();
	}
}
