//! The mempool thread: it takes in the transactions that peers tell of, checks
//! them, keeps them ([`crate::pool`]), and tells other peers ([`crate::relay`]).
//! It does so whatever the chain thread is busy with: a full block takes that
//! over a second to apply, and a payment that came meanwhile would wait for it.
//! See "Threads" in `docs/protocol.md`.
//!
//! - **It gets** `HAVE` and `TX_FRAGMENT` from the reader by a queue of its own,
//!   and `NO_BLOCK`, which may answer what it asked for; and the wallet's own
//!   transactions from the wallet thread, by the same queue ([`Handle::offer`]).
//! - **It holds them to the state** by a reader of its own of the chain's files
//!   ([`crate::state::Reader`]): the state after the last block applied, whatever
//!   is being written.
//! - **It follows the chain by itself.** It looks at which block the state is
//!   after, and goes there from the last it followed: down to where the two
//!   chains part, if they do, and up through the blocks, which are kept for a
//!   week. The network thread wakes it, but it needs nobody to tell it: a wake lost
//!   only means it looks a moment later ([`LINKS_EVERY`]).
//! - **A full block takes thousands** out of the pool, and that's done a few at a
//!   time ([`AT_ONCE`]), between packets. What comes meanwhile is held to the
//!   state after the block, and so isn't touched by what's left to do for it. And
//!   if the tip moves again, it goes on to there from where it is. Once it's done,
//!   whoever makes blocks is told: only then does the pool have what's for the
//!   next one.
//! - **Others read** what it holds ([`crate::pool::Texts`]), and none of them ever
//!   waits for it, but the wallet, for the answer to its own.
//!
//! A read of the chain that fails stops the chain, as one of the network thread's
//! does, and this too.

use crate::block_body::changes;
use crate::block_bytes;
use crate::blocks;
use crate::domain::Hash;
use crate::error::Error;
use crate::fetch::Micros;
use crate::follow::{At, Way, tip_of};
use crate::keeper::Signing;
use crate::links::{Change, Inbound, LINKS_EVERY, Links, Wire};
use crate::mining;
use crate::packet::{self, Type};
use crate::page_file::Disk;
use crate::panic_log::named_thread;
use crate::peers::{Gave, Link, Peers};
use crate::pool::{AtTip, Holding, Pool, Refusal, Unspent};
use crate::relay::{self, Came, Relay};
use crate::serve::{self, Host, host_of};
use crate::state::{self, MAX_CHANGES, MAX_NAMED};
use crate::touch;
use crate::transaction::Transaction;
use std::collections::VecDeque;
use std::fs::File;
use std::net::SocketAddr;
use std::sync::mpsc::{
	Receiver, RecvTimeoutError, Sender, SyncSender, TrySendError, channel, sync_channel,
};
use std::sync::{Arc, Mutex, Weak};
use std::thread;
use std::time::{Duration, Instant};

/// Packets that can wait for the mempool thread: about 1.4 MB.
pub const QUEUE: usize = 1024;
/// Packets taken between looks at what's due.
const BATCH: usize = 64;
/// How many transactions a block takes out of the pool at once, at the most,
/// before packets are looked at again: some 10 microseconds each. (A few in the
/// tests, as the next two are.)
const AT_ONCE: usize = if cfg!(test) { 2 } else { 128 };
/// How many of the outputs a block spent are looked for in the pool at once.
const LOOKED_FOR: usize = if cfg!(test) { 5 } else { 1 << 14 };
/// How many that wait are held to the state again at once, if they come to no more than
/// [`LOOKS`] with the last.
const AGAIN: usize = if cfg!(test) { 2 } else { 32 };
/// How much of what a peer's transaction needs of the state is looked up at once: 1 to 2 ms
/// of it, if the system has that in memory. One of 128 KiB may spend over 4,000 outputs. (A
/// few in the tests.)
const LOOKS: usize = if cfg!(test) { 4 } else { 32 };
/// How long each of those takes to look up, as they're counted: no more of them are in a
/// second than this lets, whoever sends what. (They take a third to a half of it.)
const LOOK_TIME: Micros = 100;

/// What it does to the world: sends, as serving does; and bans.
pub trait Out: serve::Out {
	/// The peer `peer` sent what isn't: it's let go for a while.
	fn ban(&mut self, peer: usize);
	/// The peer `peer` gave us `what`, which was new to us: it's worth its place.
	fn gave(&mut self, peer: usize, what: Gave);
}

/// A peer, as the mempool knows it.
#[derive(Clone, Copy)]
struct Peer {
	host: Host,
	/// Our challenge to it, which what it tells of has.
	ours: [u8; 16],
	/// What it sends is let go, until it connects again.
	banned: bool,
}

/// What the mempool thread does, without the thread: it's told of peers as they
/// come and go, and of what they send. Everything is made at the start: nothing
/// allocates after, but to build an error.
pub struct Mempool<D: Disk> {
	pool: Pool<Signing>,
	/// Telling peers of the pool's, and fetching what they tell of.
	relay: Relay,
	peers: Vec<Option<Peer>>,
	state: state::Reader<D>,
	blocks: blocks::Reader<D>,
	following: Following,
	/// Room for a block.
	block: Vec<u8>,
	/// The second the pool was last let expire.
	expired: u64,
	/// Those being held to the state some at a time, each in turn; and when the next is.
	looks: VecDeque<Look>,
	look_at: Micros,
}

/// A peer's transaction that's whole, and being held to the state.
#[derive(Clone, Copy)]
struct Look {
	/// Its room in the relay, and who gave it.
	room: usize,
	peer: usize,
	host: Host,
	/// How many it spends and needs besides: whatever is left.
	holding: Holding,
	/// Which state it's held to ([`Pool::now_at`]).
	state: u64,
}

/// How far the pool has followed the chain.
struct Following {
	step: Step,
	/// The last block it's gone through, and the one it's on its way to.
	at: At,
	to: At,
	/// Which state is the one after `to`, and the next position there.
	state: u64,
	next: u64,
	/// How to get there: whatever is behind on it was undone first.
	way: Way,
	/// Outputs made by those it's gone through.
	made: u64,
	/// Where the next position was when the most was undone, since all was last
	/// done: past all there are, if nothing was.
	low: u64,
	/// Of the block it's going through: the names it changed, what it spent, and
	/// how many of the two are done.
	named: Vec<u128>,
	spent: Vec<u64>,
	done: Option<usize>,
}

/// What's next, in the order it's done in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Step {
	/// Nothing, until the tip moves.
	Still,
	/// To go through the blocks ahead: what they took goes from the pool.
	Blocks,
	/// If blocks were undone, or some transactions came while the tip was
	/// elsewhere: what's held is looked through for what doesn't hold now, from
	/// this entry on.
	Look(usize),
	/// If blocks were undone: what they took may come back.
	Back,
	/// What came before its time may have come now.
	Ready,
}

impl<D: Disk> Mempool<D> {
	/// That of `pool`, which has none yet, for `peers` peers, with `state` and
	/// `blocks` to read the chain by. The ids of what it asks for are made with
	/// the secret `key`. Allocates: made once.
	pub(crate) fn new(
		pool: Pool<Signing>,
		peers: usize,
		(state, blocks): (state::Reader<D>, blocks::Reader<D>),
		key: &[u8; 32],
	) -> Result<Self, Error> {
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		touch::vec(&mut spent, 0);
		let mut named = Vec::with_capacity(MAX_NAMED);
		touch::vec(&mut named, 0);
		let start = (0, [0; 32]);
		let mut mempool = Self {
			pool,
			relay: Relay::new(peers, key),
			peers: vec![None; peers],
			state,
			blocks,
			following: Following {
				step: Step::Still,
				at: start,
				to: start,
				state: 0,
				next: 0,
				way: Way::new(),
				made: 0,
				low: u64::MAX,
				named,
				spent,
				done: None,
			},
			block: touch::zeros(block_bytes::MOST),
			expired: 0,
			looks: VecDeque::with_capacity(relay::ROOMS),
			look_at: 0,
		};
		// It begins at the tip, as it holds nothing.
		let (tip, _) = tip_of(&mut mempool.state)?;
		mempool.following.at = tip;
		let state = mempool.pool.now_at(&tip.1);
		mempool.pool.follows(&tip.1, state);
		Ok(mempool)
	}

	#[cfg(test)]
	pub(crate) fn pool(&self) -> &Pool<Signing> {
		&self.pool
	}

	/// Goes to where the chain is, at `secs`, with nothing else between.
	pub(crate) fn follow_all(&mut self, secs: u64) -> Result<(), Error> {
		while self.follow(secs)? {}
		Ok(())
	}

	/// The peer `peer`, of `host`, is connected by `link`: it's to be told of
	/// the whole pool.
	pub fn connect(&mut self, peer: usize, link: &Link, host: Host) {
		self.peers[peer] = Some(Peer {
			host,
			ours: link.ours,
			banned: false,
		});
		self.relay.connect(peer, link.theirs);
	}

	/// The peer `peer` is gone.
	pub fn disconnect(&mut self, peer: usize) {
		if self.peers[peer].take().is_some() {
			self.looks.retain(|look| look.peer != peer);
			self.relay.disconnect(peer);
		}
	}

	/// The packet `bytes` from `peer`, at `now` (and `secs`, seconds since 1970).
	pub fn packet(
		&mut self,
		peer: usize,
		bytes: &[u8],
		(now, secs): (Micros, u64),
		out: &mut impl Out,
	) -> Result<(), Error> {
		let (Some(from), Ok(header)) = (self.peers[peer], packet::Header::parse(bytes)) else {
			return Ok(());
		};
		if from.banned {
			return Ok(());
		}
		match header.kind {
			Type::Have => {
				if header.id == from.ours
					&& let Some(entries) = packet::read_have(bytes)
				{
					let pool = &self.pool;
					let max_tx = pool.rules().max_tx;
					(self.relay).have(peer, entries, |id| pool.knows(id), max_tx, now);
				}
			}
			Type::TxFragment => match self.relay.fragment(peer, &header, bytes, now) {
				Came::Nothing => {}
				Came::Whole(room) => self.whole(room, (peer, from.host), secs, out)?,
				Came::Ban => self.ban(peer, out),
			},
			Type::NoBlock => {
				self.relay.no_block(peer, &header.id);
			}
			_ => {}
		}
		Ok(())
	}

	/// The transaction in `room` came whole from `peer`: it's the pool's, if it
	/// holds.
	///
	/// Whether the state has what it spends is soon seen of a payment. But anyone can make
	/// one that spends thousands of outputs, of which the last isn't there; and give it
	/// again and again, as what's refused for the state isn't for good. So that's done some
	/// at a time, and with the packets of others between ([`Mempool::look`]); and so is
	/// all that comes from a peer that isn't trusted, as many small ones come to as much.
	fn whole(
		&mut self,
		room: usize,
		(peer, host): (usize, Host),
		secs: u64,
		out: &mut impl Out,
	) -> Result<(), Error> {
		let (id, bytes) = self.relay.whole(room);
		let asked = (id, host);
		let spends = Transaction::read(bytes).map_or(0, |tx| tx.positions().len());
		if self.relay.trusts(peer) && spends <= LOOKS {
			let offered = offer(&mut self.pool, &mut self.state, bytes, Some(asked), secs)?;
			self.came_of(offered, room, peer, out);
			return Ok(());
		}
		let state = self.pool.now_at(&tip_of(&mut self.state)?.0.1);
		match self.pool.begin(bytes, asked, secs)? {
			Some(offered) => self.came_of(offered, room, peer, out),
			None => self.looks.push_back(Look {
				room,
				peer,
				host,
				holding: Holding::default(),
				state,
			}),
		}
		Ok(())
	}

	/// Holds the next of those that are to be to some more of the state, if it's time at
	/// `now`: when there's more to do.
	fn look(&mut self, (now, secs): (Micros, u64), out: &mut impl Out) -> Result<Micros, Error> {
		if now >= self.look_at
			&& let Some(mut look) = self.looks.pop_front()
		{
			let (id, bytes) = self.relay.whole(look.room);
			let held = {
				let view = self.state.view()?;
				let at = view.reading();
				let state = self.pool.now_at(&at.tip());
				if look.state != state {
					(look.state, look.holding) = (state, Holding::default());
				}
				let before = look.holding.looked_up();
				let transaction = Transaction::read(bytes).expect("read as it came");
				let held = (look.holding).go_on(&transaction, &mut AtTip(at), LOOKS)?;
				let looked_up = look.holding.looked_up() - before;
				self.look_at = now + looked_up as Micros * LOOK_TIME;
				held
			};
			match held {
				None => self.looks.push_back(look),
				Some(held) => {
					let offered = self.pool.offer_held(bytes, (id, look.host), secs, held)?;
					self.came_of(offered, look.room, look.peer, out);
				}
			}
		}
		Ok(match self.looks.is_empty() {
			true => Micros::MAX,
			false => self.look_at,
		})
	}

	/// What came of the one in `room`, which `peer` gave: it's told, or `peer` is let go
	/// for it; and the room is free.
	fn came_of(
		&mut self,
		offered: Result<Hash, Refusal>,
		room: usize,
		peer: usize,
		out: &mut impl Out,
	) {
		let (_, bytes) = self.relay.whole(room);
		let len = bytes.len() as u32;
		let stamped = Transaction::read(bytes).is_ok_and(|tx| tx.stamp().is_some());
		let another = offered.is_err_and(|refused| refused.is_of_this_copy(stamped));
		match offered {
			Ok(id) => {
				self.relay.taken(&id, len);
				self.relay.gave(peer);
				out.gave(peer, Gave::Payment);
			}
			Err(refused) if refused.bans() => self.ban(peer, out),
			// (Honest ones have it happen too, as a block comes. They give another soon.)
			Err(refused) if refused.is_for_the_state() => self.relay.failed(peer),
			Err(_) => {}
		}
		match another {
			true => self.relay.ask_another(room),
			false => self.relay.offered(room),
		}
	}

	fn ban(&mut self, peer: usize, out: &mut impl Out) {
		out.ban(peer);
		if let Some(peer) = &mut self.peers[peer] {
			peer.banned = true;
		}
	}

	/// The transaction `bytes`, made here (or handed to us to send on), at
	/// `secs`: into the pool, if it holds to the rules and the state; or why not.
	/// Allocates nothing, but to build an error.
	pub fn offer(&mut self, bytes: &[u8], secs: u64) -> Result<Result<Hash, Refusal>, Error> {
		let mut offered = offer(&mut self.pool, &mut self.state, bytes, None, secs)?;
		if offered.is_err_and(|refused| self.pool.may_pass(refused)) {
			self.follow_all(secs)?;
			offered = offer(&mut self.pool, &mut self.state, bytes, None, secs)?;
		}
		if let Ok(id) = offered {
			self.relay.taken(&id, bytes.len() as u32);
		}
		Ok(offered)
	}

	/// Does some of what's due at `now` (and `secs`): when to be called again, at
	/// the latest.
	pub fn poll(
		&mut self,
		(now, secs): (Micros, u64),
		out: &mut impl Out,
	) -> Result<Micros, Error> {
		let more = self.follow(secs)?;
		if secs != self.expired {
			self.expired = secs;
			self.pool.expire(secs);
		}
		let looks = self.look((now, secs), out)?;
		let wake = self.relay.poll(now, &self.pool, out).min(looks);
		Ok(if more { now } else { wake })
	}

	/// Goes on to where the chain is, by a few milliseconds' work at the most.
	/// Whether there's more to do.
	///
	/// What's held to the state again is held to the one that it's on its way to.
	/// If the tip has moved from there, it goes on to where that is now, and what
	/// was left to do is done there.
	fn follow(&mut self, secs: u64) -> Result<bool, Error> {
		let following = &mut self.following;
		let next = match following.step {
			Step::Still => {
				let (tip, next) = tip_of(&mut self.state)?;
				let state = self.pool.now_at(&tip.1);
				if tip == following.at && self.pool.is_done() {
					return Ok(false);
				}
				(following.to, following.state) = (tip, state);
				(following.next, following.made) = (next, 0);
				if self.pool.is_untouched() {
					// (As it is while a chain's first synced.)
					following.at = tip;
					Step::Ready
				} else if (following.way).find(following.at, tip, &mut self.blocks)? {
					Step::Blocks
				} else {
					self.lost()
				}
			}
			Step::Blocks => match (following.done, following.way.ahead.last().copied()) {
				(None, None) => {
					following.at = following.to;
					if !following.way.behind.is_empty() {
						// Where the chains part: before what's been made since.
						let parted = following.next - following.made;
						following.low = following.low.min(parted);
					}
					match following.low < u64::MAX || self.pool.has_between() {
						true => Step::Look(0),
						false => Step::Ready,
					}
				}
				(None, Some(at)) => match self.read(at)? {
					true => Step::Blocks,
					false => self.lost(),
				},
				(Some(done), _) => {
					self.taken(done);
					Step::Blocks
				}
			},
			Step::Look(from) => {
				let low = following.low;
				let mut then = None;
				let look = |pool: &mut Pool<Signing>, at: Unspent<'_>| {
					then = pool.look_through(from, low, at)?;
					Ok(false)
				};
				match again(&mut self.pool, &mut self.state, following.state, look)? {
					None => Step::Still,
					Some(_) => match then {
						Some(from) => Step::Look(from),
						None if low < u64::MAX => Step::Back,
						None => Step::Ready,
					},
				}
			}
			Step::Back => {
				let back = |pool: &mut Pool<Signing>, at: Unspent<'_>| pool.back(secs, at);
				match again(&mut self.pool, &mut self.state, following.state, back)? {
					None => Step::Still,
					Some(true) => Step::Back,
					Some(false) => Step::Ready,
				}
			}
			Step::Ready => {
				let relay = &mut self.relay;
				let ready = |pool: &mut Pool<Signing>, at: Unspent<'_>| {
					pool.ready(secs, at, |id, len| relay.taken(id, len))
				};
				match again(&mut self.pool, &mut self.state, following.state, ready)? {
					None => Step::Still,
					Some(true) => Step::Ready,
					Some(false) => {
						self.pool.follows(&following.to.1, following.state);
						following.low = u64::MAX;
						Step::Still
					}
				}
			}
		};
		self.following.step = next;
		// (Once it's there, the tip may be somewhere else.)
		Ok(true)
	}

	/// There's no way there from the last block gone through, by the blocks
	/// there are: the state was taken from others, and not come to block by
	/// block. All that's held was held to another.
	fn lost(&mut self) -> Step {
		self.pool.clear();
		self.following.at = self.following.to;
		(self.following.done, self.following.low) = (None, u64::MAX);
		Step::Ready
	}

	/// Reads the block `at`, the next to go through: whether it's there.
	fn read(&mut self, (height, id): At) -> Result<bool, Error> {
		let following = &mut self.following;
		let mut view = self.blocks.view()?;
		let bytes = view.block(height, &id, &mut self.block)?;
		let block = bytes.and_then(|bytes| block_bytes::read(bytes, &mut following.spent));
		let Some(block) = block else {
			return Ok(false);
		};
		following.named.clear();
		let names = block.ops.iter().filter_map(|op| changes(&op));
		following.named.extend(names);
		following.made += block.outputs.len() as u64;
		following.done = Some(0);
		Ok(true)
	}

	/// Goes on through the block that was read, of which `done` is done: what it
	/// took goes from the pool.
	fn taken(&mut self, done: usize) {
		let (following, pool) = (&mut self.following, &mut self.pool);
		let (names, state) = (following.named.len(), following.state);
		let all = names + following.spent.len();
		let mut gone = 0;
		for at in done..all.min(done + LOOKED_FOR) {
			if gone == AT_ONCE {
				following.done = Some(at);
				return;
			}
			gone += usize::from(match at.checked_sub(names) {
				None => pool.named(following.named[at], state),
				Some(at) => pool.taken(following.spent[at], state),
			});
		}
		let done = all.min(done + LOOKED_FOR);
		following.done = (done < all).then_some(done);
		if following.done.is_none() {
			following.at = following.way.ahead.pop().expect("the one gone through");
		}
	}

	/// The tip of the chain that what's held was held to: see
	/// [`crate::pool::Texts::follows`].
	pub fn follows(&self) -> Hash {
		self.pool.texts().follows()
	}
}

/// Offers `bytes` to `pool`, held to the state `state` has now.
fn offer<D: Disk>(
	pool: &mut Pool<Signing>,
	state: &mut state::Reader<D>,
	bytes: &[u8],
	asked: Option<(&Hash, Host)>,
	secs: u64,
) -> Result<Result<Hash, Refusal>, Error> {
	let view = state.view()?;
	let state = view.reading();
	pool.now_at(&state.tip());
	pool.offer(bytes, asked, secs, &mut AtTip(state))
}

/// Has `next` hold more of `pool`'s to the state that `state` has now, [`AGAIN`]
/// times at the most: whether there may be more yet. None, and nothing's done, if
/// it isn't the one numbered `at`: the tip has moved.
fn again<D: Disk>(
	pool: &mut Pool<Signing>,
	state: &mut state::Reader<D>,
	at: u64,
	mut next: impl FnMut(&mut Pool<Signing>, Unspent<'_>) -> Result<bool, Error>,
) -> Result<Option<bool>, Error> {
	let view = state.view()?;
	if pool.now_at(&view.reading().tip()) != at {
		return Ok(None);
	}
	let before = pool.looked_up();
	for _ in 0..AGAIN {
		if !next(pool, &mut AtTip(view.reading()))? {
			return Ok(Some(false));
		}
		if pool.looked_up() - before >= LOOKS as u64 {
			break;
		}
	}
	Ok(Some(true))
}

/// What the mempool thread is handed.
#[allow(clippy::large_enum_variant)]
enum Message {
	/// A packet, from a peer that was connected as it came.
	Packet(Inbound),
	/// The wallet's own transaction: what came of it goes back by the sender.
	Offer(Vec<u8>, Sender<Result<Hash, Refusal>>),
	/// The chain's tip moved.
	Moved,
}

/// The reader's end of the queue to the mempool thread, which ends with the last
/// of these.
#[derive(Clone)]
pub struct Queue(Arc<SyncSender<Message>>);

/// The network thread's end. It doesn't keep the mempool thread going.
#[derive(Clone)]
pub struct Handle(Weak<SyncSender<Message>>);

/// The other end, for the mempool thread.
pub struct Inbox(Receiver<Message>);

/// The queue to the mempool thread, whose slots are made here, and its other
/// end.
pub fn queue() -> (Queue, Inbox) {
	let (send, messages) = sync_channel(QUEUE);
	(Queue(Arc::new(send)), Inbox(messages))
}

#[cfg(test)]
impl Inbox {
	/// How many wait, taken out.
	pub(crate) fn count(&self) -> usize {
		self.0.try_iter().count()
	}
}

impl Queue {
	/// Whether packets of the type `kind` go here, and nowhere else.
	pub fn takes(kind: Type) -> bool {
		matches!(kind, Type::Have | Type::TxFragment)
	}

	/// Hands over `packet`, if there's room: whether there was, or why not.
	pub fn packet(&self, packet: Inbound) -> Result<(), &'static str> {
		match self.0.try_send(Message::Packet(packet)) {
			Ok(()) => Ok(()),
			Err(TrySendError::Full(_)) => Err("the mempool's queue is full"),
			Err(TrySendError::Disconnected(_)) => Err("the mempool has stopped"),
		}
	}

	pub fn handle(&self) -> Handle {
		Handle(Arc::downgrade(&self.0))
	}
}

impl Handle {
	/// What comes of the transaction `bytes`, made here, waited for: none if the
	/// mempool has stopped. It's held to the state after the last block applied.
	/// Allocates.
	pub fn offer(&self, bytes: &[u8]) -> Option<Result<Hash, Refusal>> {
		let (reply, answer) = channel();
		let message = Message::Offer(bytes.to_vec(), reply);
		self.0.upgrade()?.send(message).ok()?;
		answer.recv().ok()
	}

	/// The chain's tip moved. If the queue is full, that's seen soon anyway.
	pub fn moved(&self) {
		if let Some(queue) = self.0.upgrade() {
			let _ = queue.try_send(Message::Moved);
		}
	}
}

/// Everything the mempool thread needs, until it starts.
pub struct Parts {
	pub inbox: Inbox,
	pub mempool: Mempool<File>,
	pub links: Links,
	pub wire: Wire,
	/// The peer table, where bans are kept.
	pub peers: Weak<Mutex<Peers>>,
}

/// Starts the mempool thread. It runs until every end of the queue is gone; or
/// until the chain can't be read, which is told to `failed`. `followed` is told
/// each time it's done all that the chain's tip asks.
pub fn spawn(
	parts: Parts,
	followed: impl Fn() + Send + 'static,
	failed: impl FnOnce(Error) + Send + 'static,
) -> thread::JoinHandle<()> {
	named_thread("mempool", move || {
		// (Its end of the queue is gone before that's told: the wallet thread may be
		// waiting for an answer.)
		if let Err(error) = run(parts, followed) {
			failed(error);
		}
	})
}

/// The mempool thread's loop: `Ok` once every end of the queue is gone.
fn run(parts: Parts, followed: impl Fn()) -> Result<(), Error> {
	let Parts {
		inbox: Inbox(messages),
		mut mempool,
		mut links,
		wire,
		peers,
	} = parts;
	let mempool = &mut mempool;
	let mut wire = Sends { to: wire, peers };
	let started = Instant::now();
	let clock = || started.elapsed().as_micros() as Micros;
	let mut wake = 0;
	let mut told = mempool.follows();
	loop {
		let until = wake.min(links.next());
		let wait = Duration::from_micros(until.saturating_sub(clock())).min(LINKS_EVERY);
		let mut next = match messages.recv_timeout(wait) {
			Ok(message) => Some(message),
			Err(RecvTimeoutError::Timeout) => None,
			Err(RecvTimeoutError::Disconnected) => return Ok(()),
		};
		let now = clock();
		let at = (now, mining::now());
		links.look(now, |change| apply(&change, mempool, &mut wire));
		let mut taken = 0;
		while let Some(message) = next.take() {
			match message {
				Message::Packet(packet) => {
					let change = |change: Change| apply(&change, mempool, &mut wire);
					if let Some(peer) = links.slot(&packet.from, now, change) {
						mempool.packet(peer, packet.bytes(), at, &mut wire)?;
					}
				}
				Message::Offer(bytes, reply) => {
					// (Whoever asked may have gone.)
					let _ = reply.send(mempool.offer(&bytes, at.1)?);
				}
				Message::Moved => {}
			}
			taken += 1;
			// So many at the most, before what's due.
			if taken < BATCH {
				next = messages.try_recv().ok();
			}
		}
		wake = mempool.poll(at, &mut wire)?;
		let follows = mempool.follows();
		if follows != told {
			told = follows;
			followed();
		}
	}
}

/// `change`, told to `mempool`, and where `wire` sends to each slot.
fn apply(change: &Change, mempool: &mut Mempool<File>, wire: &mut Sends) {
	wire.to.change(change);
	match change {
		Change::Gone(slot) => mempool.disconnect(*slot),
		Change::New(slot, link) => {
			mempool.connect(*slot, link, host_of(&SocketAddr::V4(link.addr)));
		}
	}
}

/// Where the mempool thread sends, and keeps bans.
struct Sends {
	to: Wire,
	peers: Weak<Mutex<Peers>>,
}

impl serve::Out for Sends {
	fn send(&mut self, peer: usize, packet: &[u8]) {
		self.to.send(peer, packet);
	}
}

impl Out for Sends {
	fn ban(&mut self, peer: usize) {
		self.to.ban(peer, &self.peers);
	}

	fn gave(&mut self, peer: usize, what: Gave) {
		self.to.gave(peer, what, &self.peers);
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::block_body::{Changes, SPEND};
	use crate::header::Header;
	use crate::network::MAIN;
	use crate::policy::{Policy, Way};
	use crate::pool::Rules;
	use crate::state::{StateChange, Verified};
	use crate::state_tree::Output;
	use crate::store::{self, Store};
	use crate::test_support::{FuzzRng, HUNG, allocations_during, fuzz, temp_dir};
	use crate::transaction::{Draft, Input, Using, output, value};
	use std::collections::{BTreeMap, BTreeSet};
	use std::path::PathBuf;

	const COIN: u64 = 10_000_000;
	const FEE: u64 = COIN / 10;
	/// What the first block makes, which is never undone.
	const FIRST: usize = 48;
	/// All that's paid here is anyone's to spend: so nothing's signed.
	const OPEN: Policy = Policy(&[Way::OPEN]);
	/// The host that sends.
	const HOST: Host = (std::net::IpAddr::V4(std::net::Ipv4Addr::LOCALHOST), 7);

	/// A chain in files, whose blocks have no proof and are of nothing that
	/// needs one, and a mempool that follows it.
	struct World {
		dir: PathBuf,
		store: Store<File>,
		mempool: Mempool<File>,
		/// The unspent outputs after each block, from the chain's start.
		coins: Vec<BTreeMap<u64, Output>>,
		/// And the next position.
		next: Vec<u64>,
	}

	impl Drop for World {
		fn drop(&mut self) {
			let _ = std::fs::remove_dir_all(&self.dir);
		}
	}

	/// The outputs that the block at `height` makes on the branch `branch`.
	fn made(height: usize, branch: u8, count: usize) -> Vec<Output> {
		let worth = |at| COIN + (height * 1000 + at) as u64 * 256 + u64::from(branch);
		let each = (0..count).map(|at| output(&OPEN.address(), worth(at), &[0; 16]));
		each.collect()
	}

	/// Spends `coins`, paying `fee`.
	fn paying(coins: &[(u64, Output)], fee: u64) -> Vec<u8> {
		let inputs: Vec<_> = coins
			.iter()
			.map(|(at, coin)| Input::of(*at, coin))
			.collect();
		let using = Using {
			policy: OPEN,
			way: 0,
			inputs: &inputs,
			updates: &[],
			signing: 0,
			secret: None,
			state: 0,
			covered: 0,
		};
		let worth: u64 = coins.iter().map(|(_, coin)| value(coin)).sum();
		let rest = [output(&OPEN.address(), worth - fee, &[0; 16])];
		let draft = Draft::with_policies(&[], &[using], &rest).unwrap();
		draft.as_bytes().to_vec()
	}

	fn id_of(bytes: &[u8]) -> Hash {
		Transaction::read(bytes).unwrap().commitment(&MAIN)
	}

	impl World {
		/// With room for `size` bytes in the pool, and a block of `FIRST`.
		fn new(name: &str, size: usize) -> Self {
			let dir = temp_dir(name);
			let begins = crate::mining::tests::begins();
			let store = store::open(&dir, &begins.first(), &begins.rules()).unwrap();
			let mut world = Self {
				mempool: following(&store, size),
				dir,
				store,
				coins: vec![BTreeMap::new()],
				next: vec![0],
			};
			world.block(0, &[], FIRST);
			world.mempool.follow_all(0).unwrap();
			world
		}

		fn coins(&self) -> &BTreeMap<u64, Output> {
			self.coins.last().unwrap()
		}

		fn coin(&self, at: u64) -> (u64, Output) {
			(at, self.coins()[&at])
		}

		/// The next block, of the branch `branch`: it spends what's at `spent`,
		/// and makes `count` outputs.
		fn block(&mut self, branch: u8, spent: &[u64], count: usize) {
			let spent: Vec<u64> = spent
				.iter()
				.copied()
				.collect::<BTreeSet<_>>()
				.into_iter()
				.collect();
			let outputs = made(self.coins.len(), branch, count);
			let changes = Changes {
				spent: &spent,
				outputs: &outputs,
				..Changes::default()
			};
			let tip = *self.store.tip();
			let header = Header {
				before: tip.id(),
				height: tip.height + 1,
				time: tip.time + 60,
				body: block_bytes::body_of(&changes),
				..Header::default()
			};
			let positions = spent
				.iter()
				.flat_map(|at| at.to_le_bytes()[..SPEND].to_vec());
			let bytes = [
				&header.to_bytes()[..],
				&(spent.len() as u32).to_le_bytes()[..3],
				&positions.collect::<Vec<u8>>(),
				&(count as u16).to_le_bytes(),
				outputs.as_flattened(),
				&[0; 4],
			];
			let change = StateChange {
				spent: &spent,
				outputs: &outputs,
				hash: header.state,
				tip: header.id(),
				ops: changes.ops,
				secrets: &[],
			};
			let change = Verified::without_a_hash(change);
			self.store.extend(&header, &bytes.concat(), change).unwrap();
			let mut coins = self.coins().clone();
			for at in &spent {
				coins.remove(at).expect("there to spend");
			}
			let next = *self.next.last().unwrap();
			coins.extend((next..).zip(outputs));
			self.coins.push(coins);
			self.next.push(next + count as u64);
		}

		fn undo(&mut self) {
			self.store.undo().unwrap();
			self.coins.pop();
			self.next.pop();
		}

		/// One step of following the chain: whether there's more to do.
		fn step(&mut self) -> bool {
			let mut more = false;
			let allocated = allocations_during(|| more = self.mempool.follow(0).unwrap());
			assert_eq!(allocated, 0);
			self.mempool.pool.holds_together();
			more
		}

		/// As a peer sends it that was asked for it.
		fn sent(&mut self, bytes: &[u8]) -> Result<Hash, Refusal> {
			let asked = Some((&id_of(bytes), HOST));
			let Mempool { pool, state, .. } = &mut self.mempool;
			offer(pool, state, bytes, asked, 0).unwrap()
		}

		fn made_here(&mut self, bytes: &[u8]) -> Result<Hash, Refusal> {
			self.mempool.offer(bytes, 0).unwrap()
		}

		fn held(&self) -> usize {
			self.mempool.pool.len()
		}

		fn has(&self, bytes: &[u8]) -> bool {
			self.mempool.pool.get(&id_of(bytes)).as_deref() == Some(bytes)
		}

		fn is_there(&self) -> bool {
			self.mempool.follows() == self.store.tip().id()
		}
	}

	/// A mempool that follows `store`, with room for `size` bytes.
	fn following(store: &Store<File>, size: usize) -> Mempool<File> {
		let pool = Pool::new(MAIN, Rules::DEFAULT, size);
		Mempool::new(pool, 2, store.followed_by().unwrap(), &[7; 32]).unwrap()
	}

	#[test]
	fn a_block_is_followed_a_few_at_a_time_and_payments_taken_meanwhile() {
		let mut world = World::new("mempool-slices", 1 << 20);
		assert!(world.is_there() && !world.step());
		// With nothing held, there's no block to go through.
		world.block(1, &[40], 1);
		assert!(world.step() && world.mempool.following.step == Step::Ready);
		while world.step() {}
		assert!(world.is_there());
		let pays: Vec<_> = (0..20).map(|at| paying(&[world.coin(at)], FEE)).collect();
		for bytes in &pays[..12] {
			world.made_here(bytes).unwrap();
		}
		// A block takes nine of them, and spends as many that nothing here does.
		let spent: Vec<u64> = (0..9).chain(30..39).collect();
		world.block(1, &spent, 3);
		let (mut steps, mut more) = (0, pays[12..].iter());
		while world.step() {
			steps += 1;
			// Whoever makes blocks waits; and what comes is taken all the while,
			// as it holds to the state the block left.
			if world.is_there() {
				continue;
			}
			let before = world.held();
			if let Some(bytes) = more.next() {
				world.made_here(bytes).unwrap();
				assert_eq!(world.held(), before + 1);
			}
			let gone = paying(&[(5, world.coins[1][&5])], FEE + 1);
			assert!(world.sent(&gone).is_err() && !world.has(&gone));
		}
		assert!(world.is_there() && more.next().is_none(), "{steps} steps");
		assert!(steps > 9 / AT_ONCE + 18 / LOOKED_FOR);
		for (at, bytes) in pays.iter().enumerate() {
			assert_eq!(world.has(bytes), at >= 9, "{at}");
		}
		// Nor is it any trouble to be told that nothing moved.
		assert!(!world.step());
	}

	#[test]
	fn a_chain_undone_gives_back_what_it_took() {
		let mut world = World::new("mempool-undone", 1 << 23);
		let pays: Vec<_> = (0..10).map(|at| paying(&[world.coin(at)], FEE)).collect();
		for bytes in &pays {
			world.made_here(bytes).unwrap();
		}
		world.block(1, &[0, 1, 2, 3, 4], 2);
		world.block(1, &[5, 6], 1);
		world.mempool.follow_all(0).unwrap();
		assert_eq!(world.held(), 3);
		// One spends what's there on either chain, and what this one's made;
		// another what the next block on the other will have.
		let mixed = paying(&[world.coin(20), world.coin(50)], FEE);
		world.made_here(&mixed).unwrap();
		let its = made(4, 2, 1)[0];
		let coming = paying(&[(53, its)], FEE);
		let never = paying(&[(52, its)], FEE);
		for bytes in [&coming, &never] {
			assert_eq!(world.sent(bytes), Err(Refusal::Missing));
			assert!(world.mempool.pool.waits_from(&id_of(bytes)).is_some());
		}
		// Another chain, which took some of the same.
		world.undo();
		world.undo();
		world.block(2, &[0, 7], 4);
		// (It's seen on its way there: that's no trouble.)
		world.step();
		world.step();
		world.block(2, &[1], 1);
		world.block(2, &[8], 1);
		world.mempool.follow_all(0).unwrap();
		assert!(world.is_there());
		for (at, bytes) in pays.iter().enumerate() {
			assert_eq!(world.has(bytes), ![0, 1, 7, 8].contains(&at), "{at}");
		}
		assert!(!world.has(&mixed) && world.has(&coming));
		assert!(!world.has(&never) && !world.mempool.pool.knows(&id_of(&never)));
		world.mempool.pool.holds_together();
	}

	/// The tip moves on before the mempool has done all that it asked: what was
	/// undone on the way is still looked for, however little is undone after.
	#[test]
	fn what_was_undone_on_the_way_is_looked_for_at_the_end() {
		let mut world = World::new("mempool-twice", 1 << 20);
		world.block(1, &[], 2);
		world.block(1, &[], 1);
		world.mempool.follow_all(0).unwrap();
		let gone = paying(&[world.coin(FIRST as u64)], FEE);
		let stays = paying(&[world.coin(0)], FEE);
		for bytes in [&gone, &stays] {
			world.made_here(bytes).unwrap();
		}
		// What it spends is undone, and another's in its place.
		world.undo();
		world.undo();
		world.block(2, &[], 2);
		world.block(2, &[], 1);
		while world.mempool.following.step != Step::Look(0) {
			assert!(world.step());
		}
		world.undo();
		world.block(3, &[], 1);
		world.mempool.follow_all(0).unwrap();
		assert!(world.is_there() && !world.has(&gone) && world.has(&stays));
		// And then that's over: for a block like any, nothing's looked through.
		world.block(3, &[1], 1);
		while world.step() {
			assert!(!matches!(world.mempool.following.step, Step::Look(_)));
		}
		assert!(world.is_there() && world.has(&stays));
	}

	/// The tip goes and comes back while the mempool isn't looking: what it took
	/// in between was held to another.
	#[test]
	fn what_came_while_the_tip_was_gone_is_held_to_it_again() {
		let mut world = World::new("mempool-gone-and-back", 1 << 20);
		world.block(1, &[0], 1);
		world.mempool.follow_all(0).unwrap();
		let tip = world.store.tip().id();
		world.undo();
		let pays = [0, 1].map(|at| paying(&[world.coin(at)], FEE));
		for bytes in &pays {
			world.sent(bytes).unwrap();
		}
		world.block(1, &[0], 1);
		assert_eq!(world.store.tip().id(), tip);
		assert_eq!(world.mempool.following.at.1, tip);
		world.mempool.follow_all(0).unwrap();
		assert!(world.is_there());
		assert_eq!(pays.map(|bytes| world.has(&bytes)), [false, true]);
	}

	/// What it sends, and whom it bans.
	#[derive(Default)]
	struct Told {
		sent: Vec<(usize, Vec<u8>)>,
		bans: Vec<usize>,
		gave: Vec<(usize, Gave)>,
	}

	impl serve::Out for Told {
		fn send(&mut self, peer: usize, packet: &[u8]) {
			self.sent.push((peer, packet.to_vec()));
		}
	}

	impl Out for Told {
		fn ban(&mut self, peer: usize) {
			self.bans.push(peer);
		}

		fn gave(&mut self, peer: usize, what: Gave) {
			self.gave.push((peer, what));
		}
	}

	impl Told {
		/// Who was asked for the transaction `id` since this was last called, and
		/// by which ask.
		fn asked(&mut self, id: &Hash) -> Vec<(usize, [u8; 16])> {
			let of_it = |(peer, bytes): (usize, Vec<u8>)| {
				let get = packet::read_get_block(&bytes)?;
				let ask = packet::Header::parse(&bytes).ok()?.id;
				(get.asked == packet::Asked::Tx && get.block == *id).then_some((peer, ask))
			};
			self.sent.drain(..).filter_map(of_it).collect()
		}
	}

	/// The connection of a peer.
	fn link(peer: u8) -> Link {
		Link {
			addr: std::net::SocketAddrV4::new(std::net::Ipv4Addr::LOCALHOST, 9),
			ours: [peer + 1; 16],
			theirs: [peer + 101; 16],
			outbound: false,
			rtt: None,
		}
	}

	/// `peer` tells of `payment` at `now`, and gives all of it, if it's asked for it then:
	/// whether it was.
	fn given(
		mempool: &mut Mempool<File>,
		peer: usize,
		payment: &[u8],
		now: Micros,
		told: &mut Told,
	) -> bool {
		let (id, len) = (id_of(payment), payment.len());
		let mut packet = [0; packet::MAX_PACKET_SIZE];
		let have = packet::have(link(peer as u8).ours, &[(id, len as u32)], &mut packet);
		mempool
			.packet(peer, &packet[..have], (now, 0), told)
			.unwrap();
		mempool.relay.poll(now, &mempool.pool, told);
		let asked = told.asked(&id);
		for (peer, ask) in &asked {
			for seq in 0..packet::parts_of(len) {
				let len = packet::tx_fragment(*ask, payment, seq, &mut packet);
				mempool
					.packet(*peer, &packet[..len], (now, 0), told)
					.unwrap();
			}
		}
		!asked.is_empty()
	}

	/// When the peers of [`trusting`] are.
	const TRUSTED: Micros = 10 * crate::fetch::SECOND;

	/// A world in which two peers have given a payment each, of the coins 46 and 47: so
	/// they're trusted from [`TRUSTED`] on.
	fn trusting(name: &str) -> (World, Told) {
		let (mut world, mut told) = (World::new(name, 1 << 20), Told::default());
		for peer in 0..2 {
			let payment = paying(&[world.coin(46 + peer as u64)], FEE);
			let mempool = &mut world.mempool;
			mempool.connect(peer, &link(peer as u8), HOST);
			assert!(!mempool.relay.trusts(peer));
			let now = peer as Micros * crate::fetch::SECOND;
			assert!(given(mempool, peer, &payment, now, &mut told));
			// Until it is, even one that small waits for its turn.
			assert_eq!((mempool.pool.len(), mempool.looks.len()), (peer, 1));
			mempool.poll((now, 0), &mut told).unwrap();
			assert_eq!((mempool.pool.len(), mempool.looks.len()), (peer + 1, 0));
			assert!(mempool.relay.trusts(peer));
		}
		(world, Told::default())
	}

	/// Anyone may have a transaction of thousands of outputs, all of them theirs but for
	/// the last, which isn't there: and give it again and again. It's looked at a few at a
	/// time, and payments go on meanwhile; then its giver is trusted no more.
	#[test]
	fn what_takes_long_to_refuse_holds_up_nobody() {
		let (mut world, mut told) = trusting("mempool-long");
		let mut coins: Vec<_> = (0..40).map(|at| world.coin(at)).collect();
		let (_, last) = coins.last_mut().unwrap();
		*last = output(&OPEN.address(), value(last) + 1, &[0; 16]);
		let (long, payment) = (paying(&coins, FEE), paying(&[world.coin(41)], FEE));
		let mempool = &mut world.mempool;
		assert!(given(mempool, 0, &long, TRUSTED, &mut told));
		let looked_up = |mempool: &Mempool<File>| {
			let looks = mempool.looks.iter();
			looks
				.map(|look| look.holding.looked_up())
				.collect::<Vec<_>>()
		};
		assert_eq!(looked_up(mempool), [0]);
		let held = mempool.pool.len();
		let mut at = TRUSTED;
		// (Its 40 outputs, and its policy.)
		for n in 1..=10 {
			let mut next = 0;
			let allocated = allocations_during(|| {
				next = mempool.poll((at, 0), &mut told).unwrap();
			});
			assert_eq!(allocated, 0);
			assert_eq!(looked_up(mempool), [n * LOOKS]);
			// (Not before its time, however often it's polled.)
			assert_eq!(next, at + LOOKS as Micros * LOOK_TIME);
			mempool.poll((next - 1, 0), &mut told).unwrap();
			assert_eq!(looked_up(mempool), [n * LOOKS]);
			if n == 5 {
				assert!(given(mempool, 1, &payment, at, &mut told));
				assert_eq!(mempool.pool.len(), held + 1);
			}
			at = next;
		}
		mempool.poll((at, 0), &mut told).unwrap();
		assert_eq!(looked_up(mempool), [0; 0]);
		assert_eq!(mempool.pool.len(), held + 1);
		assert!(!mempool.pool.knows(&id_of(&long)) && told.bans.is_empty());
		assert_eq!(mempool.relay.waiting(), 0);
		assert!(!mempool.relay.trusts(0) && mempool.relay.trusts(1));
		// It may give it again, but is asked for it only if nobody else has it.
		assert!(!given(mempool, 0, &long, at, &mut told));
		assert!(given(mempool, 0, &long, at + relay::GRACE, &mut told));
	}

	/// One that holds is taken once all of it is seen, and two are looked at in turn. If a
	/// block comes meanwhile, it's held to the state after it. And it goes with its giver.
	#[test]
	fn what_takes_long_is_taken_if_it_holds() {
		let (mut world, mut told) = trusting("mempool-long-holds");
		let coins = |world: &World, from: u64| -> Vec<_> {
			(from..from + 10).map(|at| world.coin(at)).collect()
		};
		let longs = [0, 10, 20, 30].map(|from| paying(&coins(&world, from), FEE));
		let all = |world: &mut World, told: &mut Told| {
			for n in 1..1000 {
				let at = TRUSTED + n * crate::fetch::SECOND;
				world.mempool.poll((at, 0), told).unwrap();
				if world.mempool.looks.is_empty() && world.is_there() {
					return;
				}
			}
			panic!("it goes on and on");
		};
		for (peer, long) in longs[..2].iter().enumerate() {
			assert!(given(&mut world.mempool, peer, long, TRUSTED, &mut told));
		}
		for n in 1..=4 {
			(world.mempool)
				.poll((TRUSTED + n * crate::fetch::SECOND, 0), &mut told)
				.unwrap();
		}
		let each = world.mempool.looks.iter();
		let each: Vec<_> = each.map(|look| look.holding.looked_up()).collect();
		assert_eq!(each, [2 * LOOKS; 2]);
		// The block spends one of the second's.
		world.block(0, &[15], 1);
		all(&mut world, &mut told);
		assert!(world.has(&longs[0]) && !world.has(&longs[1]));
		assert!(world.mempool.relay.trusts(0) && !world.mempool.relay.trusts(1));
		assert_eq!(told.gave, [(0, Gave::Payment)]);
		// Of two, one's giver goes.
		world.mempool.relay.gave(1);
		for (peer, long) in longs[2..].iter().enumerate() {
			assert!(given(&mut world.mempool, peer, long, TRUSTED, &mut told));
		}
		world.mempool.poll((TRUSTED, 0), &mut told).unwrap();
		world.mempool.disconnect(0);
		assert_eq!(world.mempool.looks.len(), 1);
		all(&mut world, &mut told);
		assert!(!world.has(&longs[2]) && world.has(&longs[3]));
		assert_eq!(world.mempool.relay.waiting(), 0);
	}

	#[test]
	fn a_peer_is_heard_till_its_banned_and_another_asked_if_it_hasnt_it() {
		const AT: (Micros, u64) = (0, 0);
		let mut world = World::new("mempool-peers", 1 << 20);
		let pays = [0, 1].map(|at| paying(&[world.coin(at)], FEE));
		let ids = pays.each_ref().map(|bytes| id_of(bytes));
		let have = |challenge: [u8; 16], nth: usize| {
			let mut packet = [0; packet::MAX_PACKET_SIZE];
			let len = pays[nth].len() as u32;
			let len = packet::have(challenge, &[(ids[nth], len)], &mut packet);
			packet[..len].to_vec()
		};
		let mut told = Told::default();
		let mempool = &mut world.mempool;
		for peer in 0..2 {
			mempool.connect(peer, &link(peer as u8), HOST);
		}
		// Only with our challenge: else anyone may have sent it.
		let false_one = have(link(0).theirs, 0);
		mempool.packet(0, &false_one, AT, &mut told).unwrap();
		mempool.poll(AT, &mut told).unwrap();
		assert_eq!(told.asked(&ids[0]), []);
		for peer in 0..2 {
			let packet = have(link(peer as u8).ours, 0);
			mempool.packet(peer, &packet, AT, &mut told).unwrap();
		}
		mempool.poll(AT, &mut told).unwrap();
		let asked = told.asked(&ids[0]);
		assert_eq!(asked.len(), 1);
		// It says it hasn't it: the next is asked at once.
		let (first, ask) = asked[0];
		let packet = packet::no_block(ask);
		mempool.packet(first, &packet, AT, &mut told).unwrap();
		mempool.poll(AT, &mut told).unwrap();
		let asked = told.asked(&ids[0]);
		assert!(asked.len() == 1 && asked[0].0 == 1 - first);
		// That one sends what isn't a part: it's banned, and not heard then.
		let (second, ask) = asked[0];
		let mut part = [0; packet::MAX_PACKET_SIZE];
		let len = packet::tx_fragment(ask, &pays[0], 0, &mut part);
		mempool
			.packet(second, &part[..len - 1], AT, &mut told)
			.unwrap();
		assert_eq!(told.bans, [second]);
		let another = have(link(second as u8).ours, 1);
		mempool.packet(second, &another, AT, &mut told).unwrap();
		mempool.poll(AT, &mut told).unwrap();
		assert_eq!(told.asked(&ids[1]), []);
		// Until it connects again.
		mempool.disconnect(second);
		mempool.connect(second, &link(second as u8), HOST);
		mempool.packet(second, &another, AT, &mut told).unwrap();
		mempool.poll(AT, &mut told).unwrap();
		assert_eq!(told.asked(&ids[1]).len(), 1);
	}

	/// Who gives us a payment new to us is worth his place; but not who gives one that's
	/// refused, nor one we had.
	#[test]
	fn who_gives_a_payment_is_told_of() {
		const AT: (Micros, u64) = (0, 0);
		let mut world = World::new("mempool-gave", 1 << 20);
		let coin = world.coin(0);
		let (good, cheap) = (paying(&[coin], FEE), paying(&[world.coin(1)], 1));
		let mut told = Told::default();
		let mempool = &mut world.mempool;
		for peer in 0..2 {
			mempool.connect(peer, &link(peer as u8), HOST);
		}
		for (peer, payment) in [(1, &cheap), (1, &good), (0, &good)] {
			let (id, len) = (id_of(payment), payment.len());
			let mut packet = [0; packet::MAX_PACKET_SIZE];
			let have = packet::have(link(peer as u8).ours, &[(id, len as u32)], &mut packet);
			mempool
				.packet(peer, &packet[..have], AT, &mut told)
				.unwrap();
			mempool.poll(AT, &mut told).unwrap();
			for (peer, ask) in told.asked(&id) {
				let len = packet::tx_fragment(ask, payment, 0, &mut packet);
				mempool.packet(peer, &packet[..len], AT, &mut told).unwrap();
			}
		}
		assert!(mempool.pool.knows(&id_of(&good)) && told.bans.is_empty());
		assert_eq!(told.gave, [(1, Gave::Payment)]);
		let counts = crate::links::counts(|to, peers| {
			Out::gave(&mut Sends { to, peers }, 0, Gave::Payment);
		});
		assert!(counts);
	}

	#[test]
	fn room_that_a_block_makes_is_waited_for() {
		// Room for three. A block takes them all; and before that's done, more
		// come that pay less.
		let mut world = World::new("mempool-room", 3 * crate::pool::PAYMENT);
		let filled = |world: &mut World, coins: std::ops::Range<u64>| {
			for at in coins.clone() {
				let bytes = paying(&[world.coin(at)], FEE);
				world.made_here(&bytes).unwrap();
			}
			world.block(1, &coins.collect::<Vec<_>>(), 1);
		};
		filled(&mut world, 0..3);
		let cheap = paying(&[world.coin(10)], FEE / 2);
		assert_eq!(world.sent(&cheap), Err(Refusal::Full));
		assert!(!world.has(&cheap));
		world.mempool.follow_all(0).unwrap();
		assert!(world.has(&cheap) && world.held() == 1);
		// One made here is told what came of it, so it's not to wait: it's
		// taken once the block is followed.
		filled(&mut world, 3..5);
		let ours = paying(&[world.coin(11)], FEE / 2 - 1);
		assert_eq!(world.made_here(&ours), Ok(id_of(&ours)));
		assert!(world.is_there() && world.held() == 2);
		// With no block, it's full.
		world.made_here(&paying(&[world.coin(12)], FEE)).unwrap();
		let more = paying(&[world.coin(13)], FEE / 2 - 2);
		assert_eq!(world.made_here(&more), Err(Refusal::Full));
		assert!(world.mempool.pool.knows(&id_of(&more)));
	}

	#[test]
	fn a_chain_there_is_no_way_to_begins_anew() {
		// As after a state is taken from others: what's held was held to another
		// chain, and goes; and what waits may be for this one.
		let mut world = World::new("mempool-anew", 1 << 20);
		let held = paying(&[world.coin(0)], FEE);
		world.made_here(&held).unwrap();
		let coming = paying(&[(FIRST as u64, made(2, 1, 1)[0])], FEE);
		assert_eq!(world.sent(&coming), Err(Refusal::Missing));
		world.mempool.following.at = (5, [9; 32]);
		world.block(1, &[1], 1);
		world.mempool.follow_all(0).unwrap();
		assert!(world.is_there());
		assert!(world.held() == 1 && world.has(&coming));
		// And on from there as ever.
		world.block(1, &[FIRST as u64], 1);
		world.mempool.follow_all(0).unwrap();
		assert!(world.is_there() && world.held() == 0);
	}

	/// The thread of a mempool that follows `world`'s chain, and all that's told
	/// of it: each time it has followed, and why it stopped, if it did.
	struct Running {
		queue: Queue,
		texts: crate::pool::Texts,
		thread: thread::JoinHandle<()>,
		followed: Receiver<()>,
		failed: Receiver<Error>,
	}

	fn running(world: &World) -> Running {
		let mempool = following(&world.store, 1 << 20);
		let texts = mempool.pool.texts();
		let (queue, inbox) = queue();
		let config = crate::logger::LogConfig {
			path: Some(world.dir.join("main.log")),
			..crate::logger::LogConfig::default()
		};
		let logger = crate::logger::Logger::without_stderr(config).unwrap();
		let socket = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
		let parts = Parts {
			inbox,
			mempool,
			links: Links::new(2, Weak::new()),
			wire: Wire::new(2, socket, logger, None),
			peers: Weak::new(),
		};
		let ((tell, followed), (fail, failed)) = (channel(), channel());
		let thread = spawn(
			parts,
			move || tell.send(()).unwrap(),
			move |error| fail.send(error).unwrap(),
		);
		Running {
			queue,
			texts,
			thread,
			followed,
			failed,
		}
	}

	#[test]
	fn the_thread_follows_the_chain_and_takes_what_s_made_here() {
		let mut world = World::new("mempool-thread", 1 << 20);
		let it = running(&world);
		let handle = it.queue.handle();
		let pays = [0, 1].map(|at| paying(&[world.coin(at)], FEE));
		for bytes in &pays {
			assert_eq!(handle.offer(bytes), Some(Ok(id_of(bytes))));
		}
		assert_eq!(handle.offer(&pays[0]), Some(Err(Refusal::Known)));
		// Woken as the tip moves; and if the wake's lost, it looks anyway.
		for (at, wakes) in [(0, true), (1, false)] {
			assert!(it.texts.has(&id_of(&pays[at])));
			world.block(1, &[at as u64], 1);
			if wakes {
				handle.moved();
			}
			it.followed.recv_timeout(HUNG).expect("that it followed");
			assert_eq!(it.texts.follows(), world.store.tip().id());
			assert!(!it.texts.has(&id_of(&pays[at])));
		}
		// It ends with the queue, which the network thread's end doesn't keep.
		drop(it.queue);
		it.thread.join().unwrap();
		assert!(it.failed.try_recv().is_err());
		assert_eq!(handle.offer(&pays[0]), None);
		handle.moved();
	}

	#[test]
	fn a_chain_that_cant_be_read_stops_the_thread() {
		let world = World::new("mempool-stops", 1 << 20);
		let it = running(&world);
		let handle = it.queue.handle();
		let state = std::fs::File::options()
			.write(true)
			.open(world.dir.join(store::STATE_FILE));
		state.unwrap().set_len(0).unwrap();
		// Whoever waits for an answer isn't left waiting.
		assert_eq!(handle.offer(&paying(&[world.coin(3)], FEE)), None);
		it.failed.recv_timeout(HUNG).expect("why");
		it.thread.join().unwrap();
		let from = std::net::SocketAddrV4::new(std::net::Ipv4Addr::LOCALHOST, 9);
		let packet = Inbound::new(&[1; 22], from);
		assert_eq!(it.queue.packet(packet), Err("the mempool has stopped"));
		handle.moved();
		assert_eq!(handle.offer(&[1]), None);
	}

	/// A payment that was sent: the coins it spends, its bytes, and whether it was
	/// ever held: as it came, or once a block took what stood in its way.
	type Given = (Vec<(u64, Output)>, Vec<u8>, bool);

	/// Payments sent and made here, blocks, and chains gone over to, the mempool
	/// following a few steps now and then, and never told: wherever it is as
	/// that ends, once it's gone the rest of the way it holds what it should.
	fn round(seed: u64) {
		let mut rng = FuzzRng::new(seed);
		let mut world = World::new(&format!("mempool-round-{seed}"), 1 << 23);
		let mut given: Vec<Given> = Vec::new();
		for _ in 0..70 {
			match rng.below(10) {
				0..5 => {
					// Of coins there are; or one that a block to come may make.
					let mut coins = BTreeMap::new();
					for _ in 0..1 + rng.below(2) {
						let height = world.coins.len() + rng.below(2);
						let coin = match rng.one_in(5) {
							true => {
								let at = world.next[world.next.len() - 1] + rng.below(3) as u64;
								(at, made(height, 1 + rng.below(3) as u8, 1)[0])
							}
							false => {
								let nth = rng.below(world.coins().len());
								world
									.coins()
									.iter()
									.nth(nth)
									.map(|(at, coin)| (*at, *coin))
									.unwrap()
							}
						};
						coins.insert(coin.0, coin.1);
					}
					let coins: Vec<_> = coins.into_iter().collect();
					let bytes = paying(&coins, FEE);
					let offered = match rng.one_in(3) {
						true => world.made_here(&bytes),
						false => world.sent(&bytes),
					};
					given.push((coins, bytes, offered.is_ok()));
				}
				5 | 6 => some_block(&mut world, &given, &mut rng),
				7 => {
					let undone = (1 + rng.below(3)).min(world.coins.len() - 2);
					for _ in 0..undone {
						world.undo();
					}
					for _ in 0..rng.below(4) {
						some_block(&mut world, &given, &mut rng);
					}
				}
				_ => {
					for _ in 0..rng.below(8) {
						world.step();
					}
				}
			}
			world.mempool.pool.holds_together();
			for (_, bytes, taken) in &mut given {
				*taken |= world.has(bytes);
			}
		}
		while world.step() {}
		assert!(world.is_there());
		let there = |coins: &[(u64, Output)]| {
			coins
				.iter()
				.all(|(at, coin)| world.coins().get(at) == Some(coin))
		};
		// What's held holds, and is all that was taken and does: but what spent
		// an output that was undone went for good; and so may one of two that spend
		// the same.
		for (coins, bytes, taken) in &given {
			let holds = there(coins);
			if world.has(bytes) {
				assert!(holds, "held, and doesn't hold: {coins:?}");
				continue;
			}
			let waits = world.mempool.pool.waits_from(&id_of(bytes)).is_some();
			assert!(!(waits && holds), "its time has come: {coins:?}");
			let old = coins.iter().all(|(at, _)| *at < FIRST as u64);
			let rival = given.iter().any(|(others, another, taken)| {
				let same = others
					.iter()
					.any(|(at, _)| coins.iter().any(|(its, _)| its == at));
				same && *taken && another != bytes
			});
			assert!(!(*taken && holds && old) || rival, "lost: {coins:?}");
		}
	}

	/// A block of some of what the mempool holds, and of a coin or two that others
	/// spend.
	fn some_block(world: &mut World, given: &[Given], rng: &mut FuzzRng) {
		let mut spent = BTreeSet::new();
		let there: Vec<u64> = world.coins().keys().copied().collect();
		for _ in 0..rng.below(3) {
			spent.insert(there[rng.below(there.len())]);
		}
		for (coins, bytes, _) in given {
			if rng.one_in(3) && world.has(bytes) {
				let its = coins
					.iter()
					.filter(|(at, _)| world.coins().contains_key(at));
				spent.extend(its.map(|(at, _)| *at));
			}
		}
		let spent: Vec<u64> = spent.into_iter().take(there.len() - 1).collect();
		world.block(1 + rng.below(3) as u8, &spent, 1 + rng.below(3));
	}

	#[test]
	fn it_holds_what_it_should_wherever_the_chain_goes() {
		// (In the last, one that waited takes the place of one whose coin a block
		// spent, and that block is undone.)
		for seed in (0..24).chain([128_000_000_271]) {
			round(seed);
		}
	}

	#[test]
	#[ignore = "fuzz: slow, has its own CI job"]
	#[cfg(not(coverage))]
	fn fuzz_mempool() {
		fuzz("mempool", round);
	}
}
