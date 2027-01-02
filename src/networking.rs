//! The network thread: it runs the keeper ([`crate::keeper`]) on the packets
//! the reader hands it, the peer table's connections, a clock, and its own
//! copy of the socket; and, when the node mines, tells the miner what to mine on
//! and takes its blocks ([`crate::mining::Exchange`]).
//!
//! - **Packets** come by a queue of [`QUEUE`] slots, a packet each, made
//!   once: the reader never waits on it, and drops what doesn't fit. What peers
//!   ask for goes to the serving thread instead ([`crate::serving`]), and
//!   transactions' (`HAVE`, `TX_FRAGMENT`) to the mempool thread
//!   ([`crate::mempool`]). This one starts them both.
//! - **Blocks** are applied by the chain thread ([`crate::chain`]), which this one
//!   starts too. It's handed one thing to do at a time, with the store, and gives
//!   that back by the same queue; meanwhile all else goes on here. Only the miner waits
//!   for it, as its next block goes after that one.
//! - **What's asked at the prompt** of the chain, the peers and aux leaves is answered
//!   here; and of the wallet, the state and the pool by the wallet thread
//!   ([`crate::wallet_thread`]), started here as well.
//! - **The miner** ([`crate::mining`]) is started here too. It chooses what its
//!   blocks have by itself: all it's told is the tip.
//! - **Peers** each have a slot while they're connected ([`Links`]).
//! - **Its wait** is on the queue, for as long as the keeper has nothing
//!   due, and no longer than [`links::LINKS_EVERY`].
//!
//! A read or write of the chain's files that fails, on whichever thread, stops it,
//! as it can't go on: it's logged, and the node goes on without a chain.

use crate::aux_node::Aux;
use crate::aux_own::STAMPS_MOST;
use crate::block_bytes;
use crate::block_check::Rules;
use crate::chain::{self, Done, Order};
use crate::chained::{self, Chained, Checking, main_nodes};
use crate::console;
#[cfg(any(test, feature = "dev"))]
use crate::dev::Filler;
use crate::domain::Hash;
use crate::error::Error;
use crate::fetch::Micros;
use crate::filing::{self, Filed, Job};
use crate::keeper::{self, Keeper, Sizes};
use crate::links::{self, Change, Inbound, Links};
use crate::logger::Logger;
use crate::mempool;
use crate::mining::{self, Exchange, Mining};
use crate::packet::Type;
use crate::panic_log::named_thread;
use crate::peers::{Gave, Peers};
use crate::request_log::PacketLog;
use crate::serve;
use crate::serving;
use crate::store::Store;
use crate::sync_file::SyncFile;
use crate::touch;
use crate::wallet::{StampsSent, Wallet};
use crate::wallet_thread;
use crate::work;
use std::collections::VecDeque;
use std::fs::File;
use std::net::{SocketAddrV4, UdpSocket};
use std::sync::mpsc::{
	Receiver, RecvTimeoutError, Sender, SyncSender, TrySendError, channel, sync_channel,
};
use std::sync::{Arc, Mutex, Weak};
use std::thread;
use std::time::{Duration, Instant};

/// Packets that can wait for the network thread: 1,400 bytes each, so about
/// 3 MB.
pub const QUEUE: usize = 2048;

/// What the network thread is handed.
#[allow(clippy::large_enum_variant)]
pub enum Message {
	/// A packet, from a peer that was connected as it came.
	Packet(Inbound),
	/// The miner handed a block in.
	Mined,
	/// The chain thread has done what it was ordered to.
	Done(Done),
	/// And the files thread.
	Filed(Filed),
	/// The mempool has what's for the block after the tip.
	Followed,
	/// The wallet told which of its payments send stamps.
	StampsSent(StampsSent),
	/// Another thread can't read the chain: its files fail.
	Failed(Error),
	/// What's typed at the prompt, or done there: the answer goes back by
	/// the sender.
	Ask(console::Request, Sender<console::Reply>),
}

/// The reader's end of the queue to the network thread.
#[derive(Clone)]
pub struct Queue {
	blocks: Arc<SyncSender<Message>>,
	/// The mempool thread's, the serving thread's, and the wallet thread's.
	txs: mempool::Queue,
	asks: serving::Queue,
	wallet: wallet_thread::Queue,
}

/// The other ends of the queues.
struct Queues {
	blocks: Receiver<Message>,
	txs: mempool::Inbox,
	asks: serving::Asks,
	wallet: wallet_thread::Inbox,
}

/// The queues to the network thread and to those it starts that others hand things to,
/// and their other ends.
fn queues() -> (Queue, Queues) {
	let (blocks, from_blocks) = sync_channel(QUEUE);
	let (txs, from_txs) = mempool::queue();
	let (asks, from_asks) = serving::queue();
	let (wallet, from_wallet) = wallet_thread::queue();
	let queue = Queue {
		blocks: Arc::new(blocks),
		txs,
		asks,
		wallet,
	};
	let others = Queues {
		blocks: from_blocks,
		txs: from_txs,
		asks: from_asks,
		wallet: from_wallet,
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
			Err(TrySendError::Full(_)) => Err("the network thread's queue is full"),
			Err(TrySendError::Disconnected(_)) => Err("the chain has stopped"),
		}
	}

	/// Says a block was handed in, as the miner does. If the queue is full, it's
	/// seen within `LINKS_EVERY` anyway.
	#[cfg(test)]
	fn mined(&self) {
		let _ = self.blocks.try_send(Message::Mined);
	}

	/// The answer to `request`, of the thread it's for, waited for: none if that has
	/// stopped. For the prompt, which allocates as it likes.
	pub fn ask(&self, request: console::Request) -> Option<console::Reply> {
		if request.is_for_wallet() {
			return self.wallet.ask(request);
		}
		let (reply, answer) = channel();
		self.blocks.send(Message::Ask(request, reply)).ok()?;
		answer.recv().ok()
	}
}

/// Everything the network thread needs, until it starts.
pub struct NetworkThread {
	store: Store<File>,
	sync: SyncFile,
	rules: Rules,
	sizes: Sizes,
	serving: serving::Sizes,
	key: [u8; 32],
	queues: Queues,
	/// For the threads it starts: to say that the chain can't be read, or that the
	/// mempool has followed it, and to give the store back.
	blocks: Arc<SyncSender<Message>>,
	mempool: mempool::Handle,
	socket: UdpSocket,
	peers: Weak<Mutex<Peers>>,
	logger: Logger,
	verbose: Option<PacketLog>,
	#[cfg(any(test, feature = "dev"))]
	no_proofs: bool,
	#[cfg(any(test, feature = "dev"))]
	filler: Option<Filler>,
	exchange: Option<Arc<Exchange>>,
	mining: Option<(Mining, usize)>,
	wallet: Option<Wallet>,
	aux: Option<Aux>,
	give_out: u32,
}

/// What a `NetworkThread` is made of: the chain, and how it's checked;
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
	/// `--debug-full-blocks` of one that mines: what makes the blocks that `mining` hands in.
	#[cfg(any(test, feature = "dev"))]
	pub filler: Option<Filler>,
	/// When the node mines: where the miner is told what to mine on, and hands in
	/// its blocks.
	pub exchange: Option<Arc<Exchange>>,
	/// The miner, to be started, and the most leaves a block's proof may take
	/// (`--mine-leaves`). (None in tests that hand blocks in themselves.)
	pub mining: Option<(Mining, usize)>,
	/// The node's wallet, if it has one; and how many of its addresses are
	/// given out (`--max-addresses`).
	pub wallet: Option<Wallet>,
	/// The node's aux leaves, kept in its data dir.
	pub aux: Option<Aux>,
	pub give_out: u32,
}

impl NetworkThread {
	/// The network thread of `parts`, and the queue to it. The queue's slots
	/// are made here.
	pub fn new(parts: Parts) -> (Self, Queue) {
		let (send, queues) = queues();
		let thread = Self {
			blocks: Arc::clone(&send.blocks),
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
			#[cfg(any(test, feature = "dev"))]
			filler: parts.filler,
			exchange: parts.exchange,
			mining: parts.mining,
			wallet: parts.wallet,
			aux: parts.aux,
			give_out: parts.give_out,
		};
		(thread, send)
	}

	/// Whether it starts a miner.
	#[cfg(test)]
	pub(crate) fn mines(&self) -> bool {
		self.mining.is_some()
	}

	/// Starts it. It runs until every end of its queue is gone, or the
	/// chain's files fail.
	pub fn spawn(self) -> thread::JoinHandle<()> {
		named_thread("network", move || self.run())
	}

	fn run(self) {
		let mut logger = self.logger.try_clone().expect("a logger that's open");
		let mut others = Vec::with_capacity(6);
		let exchange = self.exchange.clone();
		if let Err(error) = self.keep(&mut others) {
			logger.log(format_args!("Chain stopped: {error}"));
		}
		if let Some(exchange) = exchange {
			exchange.close();
		}
		// (If this stopped alone, what's there goes on being served.)
		for other in others {
			let _ = other.join();
		}
	}

	/// The thread's loop. The serving thread, the mempool thread, the chain thread, the
	/// files thread, the wallet thread and the miner, which it starts, are left in
	/// `others`.
	fn keep(self, others: &mut Vec<thread::JoinHandle<()>>) -> Result<(), Error> {
		// What checking a header's work takes: made now, not when the first one comes, so
		// that the node has all its memory from the start.
		work::cache(self.rules.work.log_cache);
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
		let (peers, rules) = (self.sizes.peers, self.rules);
		#[cfg(any(test, feature = "dev"))]
		let (mut store, mut filler) = (self.store, self.filler);
		#[cfg(any(test, feature = "dev"))]
		if let Some(filler) = &mut filler {
			filler.look(&mut store)?;
		}
		#[cfg(not(any(test, feature = "dev")))]
		let store = self.store;
		let mut keeper = Keeper::new((store, self.sync), (rules, proof), self.sizes, self.key)?;
		if let Some(mut aux) = self.aux {
			(aux.mines, aux.pays) = (self.exchange.is_some(), self.wallet.is_some());
			keeper.with_aux(aux);
		}
		let Queues {
			blocks,
			txs,
			asks,
			wallet,
		} = self.queues;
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
		let chain = Arc::clone(&self.blocks);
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
		// It ends with this thread, and doesn't keep it going.
		let back = Arc::downgrade(&self.blocks);
		let (to_miner, from_files) = (Weak::clone(&back), Weak::clone(&back));
		let of_wallet = [Weak::clone(&back), Weak::clone(&back)];
		let (chain, failed) = (Arc::clone(&self.blocks), self.blocks);
		// (If the queue's full, that's seen soon anyway.)
		let followed = move || {
			let _ = chain.try_send(Message::Followed);
		};
		others.push(mempool::spawn(parts, followed, move |error| {
			let _ = failed.send(Message::Failed(error));
		}));
		let (orders, from_orders) = sync_channel(1);
		#[cfg(any(test, feature = "dev"))]
		let back = move |mut done: chain::Done| {
			let filled = filler.as_mut().map(|filler| filler.look(&mut done.store));
			let message = match filled {
				Some(Err(error)) => Message::Failed(error),
				_ => Message::Done(done),
			};
			let network = back.upgrade();
			network.is_some_and(|network| network.send(message).is_ok())
		};
		#[cfg(not(any(test, feature = "dev")))]
		let back = move |done| {
			let network = back.upgrade();
			network.is_some_and(|network| network.send(Message::Done(done)).is_ok())
		};
		others.push(chain::spawn(rules, from_orders, back));
		let (jobs, from_jobs) = sync_channel(filing::QUEUE);
		others.push(filing::spawn(from_jobs, move |filed| {
			if let Some(network) = from_files.upgrade() {
				let _ = network.send(Message::Filed(filed));
			}
		}));
		let [told, failed] = of_wallet;
		let parts = wallet_thread::Parts {
			inbox: wallet,
			teller: keeper.teller(self.wallet, self.give_out)?,
			mempool: self.mempool.clone(),
			stamps_sent: move |sent| {
				if let Some(network) = told.upgrade() {
					let _ = network.send(Message::StampsSent(sent));
				}
			},
			logger: self.logger.try_clone()?,
		};
		others.push(wallet_thread::spawn(parts, move |error| {
			if let Some(network) = failed.upgrade() {
				let _ = network.send(Message::Failed(error));
			}
		}));
		if let (Some((mining, leaves)), Some(exchange)) = (self.mining, &self.exchange) {
			let of_failed = Weak::clone(&to_miner);
			// (If the queue's full, that's seen soon anyway.)
			let handed_in = move || {
				if let Some(network) = to_miner.upgrade() {
					let _ = network.try_send(Message::Mined);
				}
			};
			let failed = move |error| {
				if let Some(network) = of_failed.upgrade() {
					let _ = network.send(Message::Failed(error));
				}
			};
			let choosing = keeper.choosing(leaves)?;
			let (handed_in, failed) = (Box::new(handed_in), Box::new(failed));
			others.push(mining.spawn(Arc::clone(exchange), choosing, handed_in, failed));
		}
		let mempool = self.mempool;
		let mut wire = Wire {
			to: links::Wire::new(peers, self.socket, self.logger, self.verbose),
			peers: self.peers.clone(),
			orders,
			jobs,
		};
		let mut links = Links::new(peers, self.peers.clone());
		let started = Instant::now();
		let clock = || started.elapsed().as_micros() as Micros;
		let mut mined = Vec::with_capacity(block_bytes::MOST);
		touch::vec(&mut mined, 0);
		let mut leaves = Vec::with_capacity(STAMPS_MOST);
		let mut exchange = self.exchange;
		let (mut moves, mut told) = (None, keeper.moves());
		let mut prompt = Prompt::default();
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
			let mut give = |packet: &Inbound, keeper: &mut Keeper<_>, wire: &mut Wire| {
				let change = |change: Change| apply(change, keeper, wire);
				match links.slot(&packet.from, now, change) {
					Some(slot) => keeper.packet(slot, packet.bytes(), at, wire),
					None => Ok(false),
				}
			};
			while let Some(message) = next.take() {
				match message {
					Message::Packet(packet) => soon |= give(&packet, &mut keeper, &mut wire)?,
					Message::Ask(request, reply) => prompt.asked.push_back((request, reply)),
					Message::Done(done) => {
						keeper.done(done, at, &mut wire)?;
						soon = true;
					}
					Message::Filed(filed) => {
						keeper.filed(filed, at, &mut wire);
						soon = true;
					}
					Message::StampsSent(sent) => {
						keeper.stamps_sent(sent);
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
				&& let Some(made) = on.take_block(&mut mined, &mut leaves)
			{
				// Told of at once, if it's taken.
				keeper.mined((&mined, &leaves), made, at.1, &mut wire)?;
				soon = true;
			}
			soon |= prompt.answer(&mut keeper, &self.peers);
			if let Some(on) = exchange.take_if(|_| keeper.is_unmade()) {
				// Mining stops: a block it made isn't one.
				on.withdraw();
			}
			if soon || now >= wake {
				wake = keeper.poll(at, &mut wire)?;
			}
			if prompt.tell(&keeper) {
				wake = 0;
			}
			if told != keeper.moves() {
				told = keeper.moves();
				mempool.moved();
			}
			// Once the mempool has what's for the block after the tip.
			if let Some(on) = &exchange
				&& moves != Some(keeper.moves())
				&& keeper.may_post()
			{
				moves = Some(keeper.moves());
				match keeper.post()? {
					Some(post) => on.post(post),
					None => on.withdraw(),
				}
			}
		}
	}
}

/// What's asked at the prompt, one thing after another.
#[derive(Default)]
struct Prompt {
	/// What isn't answered yet, as the answer before this waits.
	asked: VecDeque<(console::Request, Sender<console::Reply>)>,
	/// An answer that waits till what it says is on the disk.
	said: Option<(console::Reply, Sender<console::Reply>)>,
}

impl Prompt {
	/// Answers what's asked, if it can be now: whether it did. What it changed is yet to
	/// be written, so then the keeper is to be polled, and [`Prompt::tell`] called.
	fn answer<P>(&mut self, keeper: &mut Keeper<P>, peers: &Weak<Mutex<Peers>>) -> bool
	where
		P: FnMut(&[u8], &Hash, &Hash) -> bool,
	{
		let mut any = false;
		while self.said.is_none()
			&& let Some((request, reply)) = self.asked.pop_front()
		{
			let changes = keeper.changes();
			let answer = console::answer(keeper, request, peers.upgrade().as_deref());
			match keeper.changes() == changes {
				true => drop(reply.send(answer)),
				false => self.said = Some((answer, reply)),
			}
			any = true;
		}
		any
	}

	/// The answer that waits goes, if what it says is on the disk; or can't be, as it then
	/// says. Whether there's more to answer after it.
	fn tell<P>(&mut self, keeper: &Keeper<P>) -> bool
	where
		P: FnMut(&[u8], &Hash, &Hash) -> bool,
	{
		let Some((answer, reply)) = self.said.take_if(|_| keeper.is_filed()) else {
			return false;
		};
		let _ = reply.send(answer.and(&keeper.unfiled()));
		!self.asked.is_empty()
	}
}

/// `change`, told to `keeper`, and where `wire` sends to each slot.
fn apply<P>(change: Change, keeper: &mut Keeper<P>, wire: &mut Wire)
where
	P: FnMut(&[u8], &Hash, &Hash) -> bool,
{
	wire.to.change(&change);
	match change {
		Change::Gone(slot) => keeper.disconnect(slot),
		Change::New(slot, link) => keeper.connect(slot, &link, wire),
	}
}

/// Where the keeper sends and logs; the peer table, where bans are kept; and the chain
/// thread, and the files thread.
struct Wire {
	to: links::Wire,
	peers: Weak<Mutex<Peers>>,
	orders: SyncSender<Order>,
	jobs: SyncSender<Job>,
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

	fn gave(&mut self, peer: usize, what: Gave) {
		self.to.gave(peer, what, &self.peers);
	}
}

impl keeper::Out for Wire {
	fn dial(&mut self, from: usize, addr: SocketAddrV4) {
		if let (Some(from), Some(peers)) = (self.to.addr(from), self.peers.upgrade()) {
			peers.lock().unwrap().suggest(&from, addr, Instant::now());
		}
	}

	fn order(&mut self, order: Order) {
		// (There's room, as there's one at a time. And it's there as long as this is.)
		let _ = self.orders.try_send(order);
	}

	fn file(&mut self, job: Job) {
		// (There's room for as many as there can be. And it's there as long as this is.)
		let _ = self.jobs.try_send(job);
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
		let Queues {
			blocks, txs, asks, ..
		} = queues;
		drop((blocks, txs));
		assert_eq!(queue.packet(&packet(Type::GetTx), from), full);
		drop(asks);
		let stopped = Err("serving has stopped");
		assert_eq!(queue.packet(&packet(Type::GetTx), from), stopped);
	}

	#[test]
	fn who_gave_a_block_is_told_of_to_the_table() {
		let counts = links::counts(|to, peers| {
			let (orders, jobs) = (sync_channel(1).0, sync_channel(1).0);
			let mut wire = Wire {
				to,
				peers,
				orders,
				jobs,
			};
			mempool::Out::gave(&mut wire, 0, Gave::Block);
		});
		assert!(counts);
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
				wallet: _wallet,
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
				wallet: _wallet,
			},
		) = queues();
		let from = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 9);
		let packet = |kind: Type| crate::packet::Header::single(kind, [1; 16]).to_bytes();
		for _ in 0..QUEUE {
			queue.packet(&packet(Type::Tip), from).unwrap();
		}
		let full = Err("the network thread's queue is full");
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

	/// What the network thread says to `status`: the wallet's part comes after that.
	fn status(queue: &Queue) -> String {
		match queue.ask(console::Request::Line("status".into())) {
			Some(console::Reply::Ask(console::Request::Status(said))) => said,
			_ => panic!("no answer"),
		}
	}

	#[test]
	fn the_thread_says_what_to_mine_on_and_takes_what_s_mined_as_any_block() {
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

	/// What a block does to the state is only known as it's applied, by another thread:
	/// if a block made here does what it doesn't say, no more are made.
	#[test]
	fn a_block_made_here_that_is_false_stops_the_mining() {
		use crate::mining::tests::{begins, state_and_work};
		let change = |block: &mut Vec<u8>| {
			let (bytes, _) = block.split_first_chunk_mut().unwrap();
			let mut header = crate::header::Header::from_bytes(bytes);
			header.state = [9; 32];
			// (It makes one output, the first there is.)
			state_and_work(&mut header, 1, (&begins().rules(), &begins().first()));
			*bytes = header.to_bytes();
		};
		mined("chain-false", true, change, "isn't one: Change");
	}

	/// Has a chain thread, checking proofs or not, take a block that the
	/// quick provers made, changed by `change`; and it's to have logged
	/// `line`. It says to mine on the tip as it starts, the block's made on that
	/// and handed back, and it says the next tip if it's taken. A packet from
	/// an address that isn't a peer's is let go. With its queue gone, the
	/// thread ends.
	fn mined(name: &str, no_proofs: bool, change: impl FnOnce(&mut Vec<u8>), line: &str) {
		use crate::mine::Miner;
		use crate::mining::tests::{Quick, begins, job_on};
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
		let store = crate::store::open(&dir, &begins.first(), &rules).unwrap();
		// What its miner would read, once it's told of the tip.
		let job = job_on(&store);
		let (thread, queue) = NetworkThread::new(Parts {
			store,
			sync: crate::sync_file::open(&dir).unwrap(),
			rules,
			sizes: Sizes {
				peers: 2,
				rooms: 1,
				crew: 1,
				pool: 1 << 20,
				relay: crate::pool::Rules::DEFAULT,
			},
			serving: SERVING,
			key: [1; 32],
			socket: UdpSocket::bind("127.0.0.1:0").unwrap(),
			peers: Arc::downgrade(&table),
			logger: Logger::without_stderr(config).unwrap(),
			verbose: None,
			no_proofs,
			filler: None,
			exchange: Some(Arc::clone(&exchange)),
			mining: None,
			wallet: None,
			aux: None,
			give_out: 20,
		});
		let running = thread.spawn();
		let tip = || exchange.take().expect("a post").header;
		assert_eq!(tip(), job.header);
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
		assert!(exchange.hand_in(&bytes, &[], made.unwrap().unwrap()));
		queue
			.packet(&[0; 22], SocketAddrV4::new(Ipv4Addr::LOCALHOST, 9))
			.unwrap();
		queue.mined();
		// The next job is of it, once the mempool is there too.
		let taken = line.starts_with("Mined");
		let logged = || std::fs::read_to_string(&log).unwrap().contains(line);
		crate::test_support::wait_until(line, logged);
		assert_eq!(status(&queue).starts_with("Block 1 "), taken);
		if taken {
			assert_eq!(tip().before, begins.first().id());
		}
		// It goes through what's queued, and then ends.
		drop(queue);
		running.join().unwrap();
		// Nor is there any more to mine on.
		assert!(exchange.take().is_none());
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
		let (thread, queue) = NetworkThread::new(Parts {
			store: crate::store::open(&dir, &begins.first(), &rules).unwrap(),
			sync: crate::sync_file::open(&dir).unwrap(),
			rules,
			sizes: Sizes {
				peers: 2,
				rooms: 1,
				crew: 1,
				pool: 1 << 20,
				relay: crate::pool::Rules::DEFAULT,
			},
			serving: SERVING,
			key: [1; 32],
			socket: asker.ours.try_clone().unwrap(),
			peers: Arc::downgrade(&asker.table),
			logger: Logger::without_stderr(config).unwrap(),
			verbose: None,
			no_proofs: true,
			filler: None,
			exchange: Some(Arc::clone(&exchange)),
			mining: None,
			wallet: None,
			aux: None,
			give_out: 20,
		});
		// It can't get past what it first has to say to the miner, before it has taken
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
		// Nor does what's asked of the pool, the state or the wallet wait for it.
		for (asked, said) in [
			("pool", "The pool holds 0 transactions, 0 bytes"),
			("name whose", "whose isn't registered"),
			("balance", crate::console::NO_WALLET),
		] {
			let answer = queue.ask(console::Request::Line(asked.into()));
			let is_so = matches!(answer, Some(console::Reply::Text(text)) if text == said);
			assert!(is_so, "{asked}");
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
	fn what_the_wallet_sent_for_stamps_is_known_to_the_network_thread() {
		use crate::sphincs::tests::Quick;
		use crate::wallet::{FILE, Keys};
		let dir = crate::test_support::temp_dir("chain-stamps");
		let begins = crate::mining::tests::begins();
		let rules = begins.rules();
		let config = crate::logger::LogConfig {
			path: Some(dir.join("main.log")),
			..crate::logger::LogConfig::default()
		};
		// A stamp was sent for, before.
		let main = &crate::network::MAIN;
		let keys = Keys::<Quick>::new(&[3; 16], main, 1);
		let to_us = crate::transaction::output(&keys.addresses()[0], 1 << 40, &[0; 16]);
		let mut wallet = Wallet::new(
			&dir.join(FILE),
			main,
			vec![0; 17],
			keys.addresses(),
			[6; 32],
		);
		wallet.scan((1, &[1; 32]), [(0, to_us)]);
		let pool = crate::pool::Rules::DEFAULT;
		let plan = wallet.plan_stamp(&[5; 32], 25, &pool).unwrap();
		wallet.sent(&plan, keys.sign(&plan, main), mining::now());
		let (thread, queue) = NetworkThread::new(Parts {
			store: crate::store::open(&dir, &begins.first(), &rules).unwrap(),
			sync: crate::sync_file::open(&dir).unwrap(),
			rules,
			sizes: Sizes {
				peers: 2,
				rooms: 1,
				crew: 1,
				pool: 1 << 20,
				relay: pool,
			},
			serving: SERVING,
			key: [1; 32],
			socket: UdpSocket::bind("127.0.0.1:0").unwrap(),
			peers: std::sync::Weak::new(),
			logger: Logger::without_stderr(config).unwrap(),
			verbose: None,
			no_proofs: false,
			filler: None,
			exchange: None,
			mining: None,
			wallet: Some(wallet),
			aux: Some(crate::aux_node::Aux::open(&dir, 2, (&[], true)).unwrap()),
			give_out: 20,
		});
		let running = thread.spawn();
		// (The chain is another than it followed: so that was dropped.)
		let hash = crate::mining::Hex(&[5; 32]).to_string();
		crate::test_support::wait_until("the stamp", || {
			let stamps = queue.ask(console::Request::Line("stamp".into()));
			let Some(console::Reply::Text(said)) = stamps else {
				panic!("no answer");
			};
			said.contains(&hash) && said.contains("its payment was dropped")
		});
		drop(queue);
		running.join().unwrap();
		std::fs::remove_dir_all(&dir).unwrap();
	}

	/// The miner, on a thread of its own, is told each tip and hands in the block
	/// after it, to the height it mines to: and ends with the thread that told it.
	#[test]
	fn the_miner_goes_from_block_to_block() {
		use crate::serving::tests::Asker;
		let dir = crate::test_support::temp_dir("chain-miner");
		let begins = crate::mining::tests::begins();
		let rules = begins.rules();
		let asker = Asker::new();
		let log = crate::logger::LogConfig {
			path: Some(dir.join("main.log")),
			..crate::logger::LogConfig::default()
		};
		let logger = Logger::without_stderr(log).unwrap();
		let how = mining::How {
			last: Some(5),
			every: None,
			unproven: true,
		};
		let (rng, to) = (crate::rand::Rng::new().unwrap(), [7; 32]);
		let miner = Mining::new(to, (begins, how), logger.try_clone().unwrap(), rng);
		let exchange = Arc::new(Exchange::new());
		let (thread, queue) = NetworkThread::new(Parts {
			store: crate::store::open(&dir, &begins.first(), &rules).unwrap(),
			sync: crate::sync_file::open(&dir).unwrap(),
			rules,
			sizes: Sizes {
				peers: 2,
				rooms: 1,
				crew: 1,
				pool: 1 << 20,
				relay: crate::pool::Rules::DEFAULT,
			},
			serving: SERVING,
			key: [1; 32],
			socket: asker.ours.try_clone().unwrap(),
			peers: Arc::downgrade(&asker.table),
			logger,
			verbose: None,
			no_proofs: true,
			filler: None,
			exchange: Some(Arc::clone(&exchange)),
			mining: Some((miner, 1)),
			wallet: None,
			aux: Some(crate::aux_node::Aux::open(&dir, 2, (&[], true)).unwrap()),
			give_out: 20,
		});
		assert!(thread.mines());
		let running = thread.spawn();
		let is_last = || status(&queue).starts_with("Block 5 ");
		crate::test_support::wait_until("the last block", is_last);
		drop(queue);
		running.join().unwrap();
		assert!(exchange.take().is_none());
		let log = std::fs::read_to_string(dir.join("main.log")).unwrap();
		for height in 1..=5 {
			assert!(log.contains(&format!("Mined block {height}")), "{log}");
		}
		assert!(!log.contains("stopped"), "{log}");
		drop(asker);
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
			let (thread, queue) = NetworkThread::new(Parts {
				store: crate::store::open(&dir, &begins.first(), &rules).unwrap(),
				sync: crate::sync_file::open(&dir).unwrap(),
				rules,
				sizes: Sizes {
					peers: 2,
					rooms: 1,
					crew: 1,
					pool: 1 << 20,
					relay: crate::pool::Rules::DEFAULT,
				},
				serving: SERVING,
				key: [1; 32],
				socket: UdpSocket::bind("127.0.0.1:0").unwrap(),
				peers: std::sync::Weak::new(),
				logger: Logger::without_stderr(config).unwrap(),
				verbose: None,
				no_proofs: false,
				filler: None,
				exchange: mines.then(|| Arc::new(Exchange::new())),
				mining: None,
				wallet: None,
				aux: Some(crate::aux_node::Aux::open(&dir, 2, (&[], true)).unwrap()),
				give_out: 20,
			});
			let running = thread.spawn();
			let Some(console::Reply::Text(said)) =
				queue.ask(console::Request::Line("publish".into()))
			else {
				panic!("no answer");
			};
			assert_eq!(said.contains("This node doesn't mine"), !mines, "{said}");
			// Nor has it a wallet: so what can be done for a stamp is said, if it mines.
			let stamp = format!("stamp {}", crate::mining::Hex(&[7; 32]));
			let Some(console::Reply::Text(said)) = queue.ask(console::Request::Line(stamp)) else {
				panic!("no answer");
			};
			assert!(said.starts_with(console::NO_WALLET), "{said}");
			assert_eq!(said.contains("This node mines"), mines, "{said}");
			drop(queue);
			running.join().unwrap();
			std::fs::remove_dir_all(&dir).unwrap();
		}
	}

	/// What changes a file is answered once that's on the disk, or can't be; and what's
	/// asked after it, after it.
	#[test]
	fn an_answer_waits_till_what_it_says_is_on_the_disk() {
		let dir = crate::test_support::temp_dir("chain-answers");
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
		};
		let proof = |_: &[u8], _: &Hash, _: &Hash| true;
		let mut keeper = Keeper::new((store, sync), (rules, proof), sizes, [1; 32]).unwrap();
		keeper.with_aux(Aux::open(&dir, 2, (&[], true)).unwrap());
		let config = crate::logger::LogConfig {
			path: Some(dir.join("main.log")),
			..crate::logger::LogConfig::default()
		};
		let (jobs, given) = sync_channel(filing::QUEUE);
		let mut wire = Wire {
			to: links::Wire::new(
				2,
				UdpSocket::bind("127.0.0.1:0").unwrap(),
				Logger::without_stderr(config).unwrap(),
				None,
			),
			peers: Weak::new(),
			orders: sync_channel(1).0,
			jobs,
		};
		let mut prompt = Prompt::default();
		let ask = |prompt: &mut Prompt, line: String| {
			let (reply, answer) = channel();
			let request = console::Request::Line(line);
			prompt.asked.push_back((request, reply));
			answer
		};
		let said = |answer: &Receiver<console::Reply>| match answer.try_recv() {
			Ok(console::Reply::Text(said)) => Some(said),
			Ok(_) => panic!("not text"),
			Err(_) => None,
		};
		let hex = |byte: u8| mining::Hex(&[byte; 32]).to_string();
		let file = dir.join(crate::aux_own::FILE);
		// Nothing's changed by what only asks: it's answered at once.
		let first = ask(&mut prompt, "aux".into());
		assert!(prompt.answer(&mut keeper, &Weak::new()));
		assert!(said(&first).is_some() && prompt.said.is_none());
		assert!(!prompt.answer(&mut keeper, &Weak::new()));
		assert!(!prompt.tell(&keeper));
		for blocked in [false, true] {
			let before = std::fs::read(&file).ok();
			if blocked {
				std::fs::create_dir(filing::beside(&file)).unwrap();
			}
			let byte = 1 + u8::from(blocked);
			let keep = format!("aux keep 4 {byte} {}", hex(byte));
			let kept = ask(&mut prompt, keep);
			let after = ask(&mut prompt, "aux".into());
			assert!(prompt.answer(&mut keeper, &Weak::new()));
			// It's done, and isn't said to be: before it's given to the files thread, while
			// that has it, and once it's done but not told of.
			assert!(!prompt.tell(&keeper));
			keeper.poll((1, 1), &mut wire).unwrap();
			assert!(!prompt.tell(&keeper));
			let filed = given.try_recv().unwrap().carry_out();
			assert!(given.try_recv().is_err());
			keeper.poll((2, 1), &mut wire).unwrap();
			assert!(!prompt.tell(&keeper));
			assert!(!prompt.answer(&mut keeper, &Weak::new()));
			assert!(said(&kept).is_none() && said(&after).is_none());
			keeper.filed(filed, (3, 1), &mut wire);
			// There's more to answer then.
			assert!(prompt.tell(&keeper));
			let text = said(&kept).unwrap();
			assert!(text.starts_with("Our blocks have the leaf "), "{text}");
			assert_eq!(text.contains("couldn't be written"), blocked, "{text}");
			assert_eq!(std::fs::read(&file).ok() == before, blocked);
			assert!(prompt.answer(&mut keeper, &Weak::new()));
			assert!(said(&after).unwrap().contains(&hex(byte)));
			assert!(!prompt.tell(&keeper));
		}
		drop((keeper, wire));
		std::fs::remove_dir_all(&dir).unwrap();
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
			orders: sync_channel(1).0,
			jobs: sync_channel(1).0,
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
