//! The chain thread: it runs the keeper ([`crate::keeper`]) on the packets
//! the reader hands it, the peer table's connections, a clock, and its own
//! copy of the socket; and, when the node mines, hands the miner its jobs and
//! takes its blocks ([`crate::mining::Exchange`]).
//!
//! - **Packets** come by a queue of [`QUEUE`] slots, a packet each, made
//!   once: the reader never waits on it, and drops what doesn't fit. What peers
//!   ask for goes to the serving thread instead ([`crate::serving`]), and
//!   transactions' (`HAVE`, `TX_FRAGMENT`) to the mempool thread
//!   ([`crate::mempool`]). This one starts them both.
//! - **Peers** each have a slot while they're connected ([`Links`]).
//! - **Its wait** is on the queue, for as long as the keeper has nothing
//!   due, and no longer than [`links::LINKS_EVERY`].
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
use crate::links::{self, Change, Inbound, Links};
use crate::logger::Logger;
use crate::mempool;
use crate::mining::{self, Exchange, Job};
use crate::packet::Type;
use crate::panic_log::named_thread;
use crate::peers::Peers;
use crate::pool::Refusal;
use crate::request_log::PacketLog;
use crate::serve;
use crate::serving;
use crate::store::Store;
use crate::sync_file::SyncFile;
use crate::touch;
use crate::wallet::Wallet;
use std::fs::File;
use std::net::{SocketAddrV4, UdpSocket};
use std::sync::mpsc::{
	Receiver, RecvTimeoutError, Sender, SyncSender, TrySendError, channel, sync_channel,
};
use std::sync::{Arc, Mutex, Weak};
use std::thread;
use std::time::{Duration, Instant};

/// Packets that can wait for the chain thread: 1,400 bytes each, so about
/// 3 MB.
pub const QUEUE: usize = 2048;

/// What the chain thread is handed.
#[allow(clippy::large_enum_variant)]
pub enum Message {
	/// A packet, from a peer that was connected as it came.
	Packet(Inbound),
	/// The miner handed a block in.
	Mined,
	/// The mempool has what's for the block after the tip.
	Followed,
	/// Another thread can't read the chain: its files fail.
	Failed(Error),
	/// What's typed at the prompt, or done there: the answer goes back by
	/// the sender.
	Ask(console::Request, Sender<console::Reply>),
}

/// The reader's end of the queue to the chain thread.
#[derive(Clone)]
pub struct Queue {
	blocks: SyncSender<Message>,
	/// The mempool thread's, and the serving thread's.
	txs: mempool::Queue,
	asks: serving::Queue,
}

/// The other ends of the queues.
struct Queues {
	blocks: Receiver<Message>,
	txs: mempool::Inbox,
	asks: serving::Asks,
}

/// The queues to the chain thread, the mempool thread and the serving thread, and
/// their other ends.
fn queues() -> (Queue, Queues) {
	let (blocks, from_blocks) = sync_channel(QUEUE);
	let (txs, from_txs) = mempool::queue();
	let (asks, from_asks) = serving::queue();
	let queue = Queue { blocks, txs, asks };
	let others = Queues {
		blocks: from_blocks,
		txs: from_txs,
		asks: from_asks,
	};
	(queue, others)
}

impl Queue {
	/// Hands over `packet` from `from`, if there's room: whether there was,
	/// or why not. A transaction's goes to the mempool thread, and an ask to the
	/// serving thread.
	pub fn packet(&self, packet: &[u8], from: SocketAddrV4) -> Result<(), &'static str> {
		let kind = packet.get(1).copied().and_then(Type::from_u8);
		if kind.is_some_and(serving::Queue::takes) {
			return self.asks.ask(packet, from);
		}
		if kind.is_some_and(mempool::Queue::takes) {
			return self.txs.packet(Inbound::new(packet, from));
		}
		// (Only who asked can say whether it's theirs.)
		let told = match kind {
			Some(Type::NoBlock) => self.txs.packet(Inbound::new(packet, from)),
			_ => Ok(()),
		};
		let packet = Message::Packet(Inbound::new(packet, from));
		match self.blocks.try_send(packet) {
			Ok(()) => told,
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
	serving: serving::Sizes,
	key: [u8; 32],
	queues: Queues,
	/// For the threads it starts to say that the chain can't be read, or that the
	/// mempool has followed it.
	blocks: SyncSender<Message>,
	mempool: mempool::Handle,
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
	pub serving: serving::Sizes,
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
		let (send, queues) = queues();
		let thread = Self {
			blocks: send.blocks.clone(),
			mempool: send.txs.handle(),
			store: parts.store,
			sync: parts.sync,
			rules: parts.rules,
			sizes: parts.sizes,
			serving: parts.serving,
			key: parts.key,
			queues,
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
		let mut others = Vec::with_capacity(2);
		if let Err(error) = self.keep(&mut others) {
			logger.log(format_args!("Chain stopped: {error}"));
		}
		// (If this stopped alone, what's there goes on being served.)
		for other in others {
			let _ = other.join();
		}
	}

	/// The thread's loop. The serving thread and the mempool thread, which it
	/// starts, are left in `others`.
	fn keep(self, others: &mut Vec<thread::JoinHandle<()>>) -> Result<(), Error> {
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
		if let Some(mut aux) = self.aux {
			aux.mines = self.exchange.is_some();
			keeper.with_aux(aux);
		}
		let Queues { blocks, txs, asks } = self.queues;
		// Before all else, as catching up a wallet may take minutes.
		let disk = (0..self.serving.disk_readers).map(|_| keeper.reads());
		let another = |e: std::io::Error| crate::server::unknown_io_error(&e);
		let parts = serving::Parts {
			asks,
			sizes: self.serving,
			peers,
			links: Links::new(peers, self.peers.clone()),
			wire: links::Wire::new(
				peers,
				self.socket.try_clone().map_err(another)?,
				self.logger.try_clone()?,
				self.verbose.as_ref().map(PacketLog::another),
			),
			reads: keeper.reads()?,
			disk: disk.collect::<Result<_, _>>()?,
		};
		let chain = self.blocks.clone();
		others.push(serving::spawn(parts, move |error| {
			let _ = chain.send(Message::Failed(error));
		}));
		let parts = mempool::Parts {
			inbox: txs,
			mempool: keeper.mempool(&self.key)?,
			links: Links::new(peers, self.peers.clone()),
			wire: links::Wire::new(
				peers,
				self.socket.try_clone().map_err(another)?,
				self.logger.try_clone()?,
				self.verbose.as_ref().map(PacketLog::another),
			),
			peers: self.peers.clone(),
		};
		let (chain, failed) = (self.blocks.clone(), self.blocks);
		// (If the queue's full, that's seen soon anyway.)
		let followed = move || {
			let _ = chain.try_send(Message::Followed);
		};
		others.push(mempool::spawn(parts, followed, move |error| {
			let _ = failed.send(Message::Failed(error));
		}));
		let mempool = self.mempool;
		let mut wire = Wire {
			to: links::Wire::new(peers, self.socket, self.logger, self.verbose),
			peers: self.peers.clone(),
			mempool: mempool.clone(),
		};
		if let Some(wallet) = self.wallet {
			keeper.with_wallet(wallet, mining::now(), &mut wire)?;
		}
		let give_out = self.give_out;
		let mut links = Links::new(peers, self.peers.clone());
		let started = Instant::now();
		let clock = || started.elapsed().as_micros() as Micros;
		let mut job = Job::new();
		let mut mined = Vec::with_capacity(block_bytes::MOST);
		touch::vec(&mut mined, 0);
		let mut exchange = self.exchange;
		let (mut moves, mut told) = (None, keeper.moves());
		let mut wake: Micros = 0;
		loop {
			let until = wake.min(links.next()).saturating_sub(clock());
			let message = match blocks.recv_timeout(Duration::from_micros(until)) {
				Ok(message) => Some(message),
				Err(RecvTimeoutError::Timeout) => None,
				Err(RecvTimeoutError::Disconnected) => return Ok(()),
			};
			let now = clock();
			let at = (now, mining::now());
			links.look(now, |change| apply(change, &mut keeper, &mut wire));
			let mut soon = false;
			let mut next = message;
			let mut give = |packet: &Inbound, keeper: &mut Keeper<_, _>, wire: &mut Wire| {
				let change = |change: Change| apply(change, keeper, wire);
				match links.slot(&packet.from, now, change) {
					Some(slot) => keeper.packet(slot, packet.bytes(), at, wire),
					None => Ok(false),
				}
			};
			while let Some(message) = next.take() {
				match message {
					Message::Packet(packet) => soon |= give(&packet, &mut keeper, &mut wire)?,
					Message::Ask(request, reply) => {
						let peers = self.peers.upgrade();
						let to = (&mut keeper, &mut wire);
						let answer = console::answer(to, request, at.1, give_out, peers.as_deref());
						let _ = reply.send(answer);
						soon = true;
					}
					Message::Mined | Message::Followed => {}
					Message::Failed(error) => return Err(error),
				}
				// A few at a time, between polls.
				if !soon {
					next = blocks.try_recv().ok();
				}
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
			if told != keeper.moves() {
				told = keeper.moves();
				mempool.moved();
			}
			// Once the mempool has what's for the block after the tip.
			if let Some(on) = &exchange
				&& moves != Some(keeper.moves())
				&& keeper.may_choose()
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

/// `change`, told to `keeper`, and where `wire` sends to each slot.
fn apply<D, P>(change: Change, keeper: &mut Keeper<D, P>, wire: &mut Wire)
where
	D: crate::page_file::Disk,
	P: FnMut(&[u8], &Hash, &Hash) -> bool,
{
	wire.to.change(&change);
	match change {
		Change::Gone(slot) => keeper.disconnect(slot),
		Change::New(slot, link) => keeper.connect(slot, &link, wire),
	}
}

/// Where the keeper sends and logs; the peer table, where bans are kept; and the
/// mempool, for the wallet's own transactions.
struct Wire {
	to: links::Wire,
	peers: Weak<Mutex<Peers>>,
	mempool: mempool::Handle,
}

impl serve::Out for Wire {
	fn send(&mut self, peer: usize, packet: &[u8]) {
		self.to.send(peer, packet);
	}
}

impl mempool::Out for Wire {
	fn ban(&mut self, peer: usize) {
		self.to.ban(peer, &self.peers);
	}
}

impl keeper::Out for Wire {
	fn dial(&mut self, from: usize, addr: SocketAddrV4) {
		if let (Some(from), Some(peers)) = (self.to.addr(from), self.peers.upgrade()) {
			peers.lock().unwrap().suggest(&from, addr, Instant::now());
		}
	}

	fn offer(&mut self, bytes: &[u8]) -> Option<Result<Hash, Refusal>> {
		self.mempool.offer(bytes)
	}

	fn log(&mut self, line: std::fmt::Arguments) {
		self.to.logger.log(line);
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::packet::Asked;
	use crate::peers::Link;
	use std::net::Ipv4Addr;

	#[test]
	fn asks_go_to_the_serving_thread_s_queue() {
		// So they're answered whatever the chain thread does, and never crowd
		// out what it's sent.
		let (queue, queues) = queues();
		let from = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 9);
		let packet = |kind: Type| crate::packet::Header::single(kind, [1; 16]).to_bytes();
		let asks = [
			Type::GetBlock,
			Type::GetHeaders,
			Type::GetState,
			Type::GetTx,
			Type::GetLeaves,
			Type::GetFile,
		];
		for _ in 0..serving::QUEUE.div_ceil(asks.len()) {
			for kind in asks {
				let _ = queue.packet(&packet(kind), from);
			}
		}
		let full = Err("the queue of asks is full");
		assert_eq!(queue.packet(&packet(Type::GetTx), from), full);
		assert_eq!(queue.packet(&[2; 200], from), Ok(()));
		let long = [&packet(Type::GetBlock)[..], &[0; 200]].concat();
		assert_eq!(queue.packet(&long, from), Err("longer than any ask"));
		assert_eq!(queues.blocks.try_iter().count(), 1);
		assert_eq!(queues.txs.count(), 0);
		// Whether or not the chain thread is there.
		let Queues { blocks, txs, asks } = queues;
		drop((blocks, txs));
		assert_eq!(queue.packet(&packet(Type::GetTx), from), full);
		drop(asks);
		let stopped = Err("serving has stopped");
		assert_eq!(queue.packet(&packet(Type::GetTx), from), stopped);
	}

	#[test]
	fn transactions_go_by_a_queue_of_their_own() {
		// So however many come, blocks' have their room; and the chain thread
		// has nothing to do with them.
		let (
			queue,
			Queues {
				blocks,
				txs,
				asks: _asks,
			},
		) = queues();
		let from = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 9);
		let packet = |kind: Type| crate::packet::Header::single(kind, [1; 16]).to_bytes();
		for kind in [Type::Have, Type::TxFragment] {
			for _ in 0..mempool::QUEUE / 2 {
				queue.packet(&packet(kind), from).unwrap();
			}
		}
		assert_eq!(
			queue.packet(&packet(Type::Have), from),
			Err("the mempool's queue is full")
		);
		queue.packet(&packet(Type::Tip), from).unwrap();
		let is = |message, kind: Type| matches!(message, Ok(Message::Packet(p)) if p.bytes()[1] == kind as u8);
		assert!(is(blocks.try_recv(), Type::Tip));
		assert!(blocks.try_recv().is_err());
		// That something asked for isn't had is for whoever asked: only that
		// one can say.
		let none = queue.packet(&packet(Type::NoBlock), from);
		assert_eq!(none, Err("the mempool's queue is full"));
		assert!(is(blocks.try_recv(), Type::NoBlock));
		assert_eq!(txs.count(), mempool::QUEUE);
		queue.packet(&packet(Type::NoBlock), from).unwrap();
		assert!(is(blocks.try_recv(), Type::NoBlock));
		assert_eq!(txs.count(), 1);
	}

	const SERVING: serving::Sizes = serving::Sizes {
		at_once: 1,
		rate: None,
		disk_readers: 1,
	};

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
		let (
			queue,
			Queues {
				blocks,
				txs,
				asks: _asks,
			},
		) = queues();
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
		let without = Err("the mempool has stopped");
		assert_eq!(queue.packet(&packet(Type::Have), from), without);
		let line = console::Request::Line("status".into());
		assert!(queue.ask(line).is_none());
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
				pool: 1 << 20,
				relay: crate::pool::Rules::DEFAULT,
				mine_leaves: 4,
			},
			serving: SERVING,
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
		// The next job is of it, once the mempool is there too.
		let taken = line.starts_with("Mined");
		if taken {
			exchange.take(&mut job);
			assert_eq!(job.header.before, begins.first().id());
		}
		// It goes through what's queued, and then ends.
		drop(queue);
		running.join().unwrap();
		let log = std::fs::read_to_string(&log).unwrap();
		assert!(log.contains(line), "not logged: {line}: {log}");
		assert!(!exchange.fresh());
		std::fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn peers_are_served_and_payments_taken_whatever_the_chain_thread_does() {
		use crate::serving::tests::{Asker, asking};
		let dir = crate::test_support::temp_dir("chain-serves");
		let begins = crate::mining::tests::begins();
		let rules = begins.rules();
		let asker = Asker::new();
		let exchange = Arc::new(Exchange::new());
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
				pool: 1 << 20,
				relay: crate::pool::Rules::DEFAULT,
				mine_leaves: 4,
			},
			serving: SERVING,
			key: [1; 32],
			socket: asker.ours.try_clone().unwrap(),
			peers: Arc::downgrade(&asker.table),
			logger: Logger::without_stderr(config).unwrap(),
			verbose: None,
			no_proofs: true,
			exchange: Some(Arc::clone(&exchange)),
			wallet: None,
			aux: None,
			give_out: 20,
		});
		// It can't get past its first job for the miner, before it has taken
		// any packet at all.
		let held = exchange.hold();
		let running = thread.spawn();
		// (There's no block yet: that's an answer too, and `serving`'s tests have
		// the others.)
		for (n, asked) in [(1, Asked::Block), (2, Asked::Headers), (3, Asked::Tx)] {
			let (id, height) = ([n; 32], u32::from(asked == Asked::Block));
			let ask = asking(&serve::What { asked, id, height }, n, Asker::OURS);
			queue.packet(&ask, asker.address()).unwrap();
			assert_eq!(asker.next(), crate::packet::no_block([n; 16]));
		}
		// Told of a transaction, it asks for it, and sees what it's sent: here,
		// what isn't one, whose sender it bans.
		let sent = [3; 200];
		let mut packet = [0; crate::packet::MAX_PACKET_SIZE];
		let told = [([4; 32], sent.len() as u32)];
		let len = crate::packet::have(Asker::OURS, &told, &mut packet);
		queue.packet(&packet[..len], asker.address()).unwrap();
		let ask = asker.next();
		let get = crate::packet::read_get_block(&ask).expect("an ask");
		assert_eq!((get.asked, get.block), (Asked::Tx, [4; 32]));
		let id = crate::packet::Header::parse(&ask).unwrap().id;
		let len = crate::packet::tx_fragment(id, &sent, 0, &mut packet);
		queue.packet(&packet[..len], asker.address()).unwrap();
		crate::test_support::wait_until("the ban", || {
			let table = asker.table.lock().unwrap();
			table.is_banned(&asker.address(), Instant::now())
		});
		drop((held, queue));
		running.join().unwrap();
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
					pool: 1 << 20,
					relay: crate::pool::Rules::DEFAULT,
					mine_leaves: 4,
				},
				serving: SERVING,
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
		// With a verbose request log, what it sends is there; but nothing to
		// who isn't a peer.
		let verbose = crate::logger::LogConfig {
			path: Some(dir.join("request.log")),
			..crate::logger::LogConfig::default()
		};
		let verbose = Logger::without_stderr(verbose).unwrap();
		let (packets, writing) = PacketLog::with_thread(verbose, 4, &stats);
		let mut wire = Wire {
			to: links::Wire::new(
				2,
				UdpSocket::bind("127.0.0.1:0").unwrap(),
				Logger::without_stderr(config).unwrap(),
				Some(packets),
			),
			peers: Arc::downgrade(&table),
			mempool: mempool::queue().0.handle(),
		};
		let peer = link(1, 1);
		apply(Change::New(1, peer), &mut keeper, &mut wire);
		assert!(keeper.connected(1) && !keeper.connected(0));
		assert_eq!((wire.to.addr(0), wire.to.addr(1)), (None, Some(peer.addr)));
		// A ban is the peer table's, and logged: 10 minutes, then an hour.
		mempool::Out::ban(&mut wire, 1);
		mempool::Out::ban(&mut wire, 1);
		mempool::Out::ban(&mut wire, 0);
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
		serve::Out::send(&mut wire, 1, &crate::packet::no_block([3; 16]));
		serve::Out::send(&mut wire, 0, &crate::packet::no_block([4; 16]));
		// (There's no mempool: it has stopped.)
		assert_eq!(keeper::Out::offer(&mut wire, &[1]), None);
		apply(Change::Gone(1), &mut keeper, &mut wire);
		assert!(!keeper.connected(1));
		assert_eq!((wire.to.addr(0), wire.to.addr(1)), (None, None));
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
