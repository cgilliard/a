//! The network thread's logic: it keeps the chain ([`Store`]) and what's
//! synced of a chain of more work ([`SyncFile`]); takes `TIP`s, blocks and
//! batches of headers from peers, through header sync ([`HeaderSync`]) and
//! fetching ([`Fetch`]); takes the blocks mined here as any block; and tells
//! peers of its tip. See `docs/protocol.md`, "Following a chain". What peers
//! ask for is served on other threads ([`crate::serving`]), which read it by
//! what [`Keeper::reads`] gives them; and the transactions that wait for a block
//! are another's ([`crate::mempool`], by [`Keeper::mempool`]).
//!
//! Only the logic: no sockets, no threads and no clock, as fetching has it.
//! It's told of peers as they come and go, of what they send, and when;
//! through [`Out`] it sends, bans and logs. Everything is made at the
//! start: nothing allocates after, but to build an error.
//!
//! - **The chain it goes by** is the store's, and above where `sync.dat`
//!   begins, `sync.dat`'s ([`Ours`]): header sync keeps there a chain of
//!   more work than the store's, or the headers after the store's tip.
//! - **Its blocks are fetched** in turn, from the first that isn't the
//!   store's, a few at once. Each, as it comes, is held to its header there,
//!   and its chain's proof is checked. Where the chain parts from the store's, the
//!   store's blocks are undone first, once the first of the other's has come. With
//!   the last, `sync.dat` goes.
//! - **Applying and undoing blocks** takes seconds for a full one, so it's done on
//!   another thread ([`crate::chain`]), a block at a time: the store is handed over
//!   with what to do ([`Out::order`]), and comes back when it's done
//!   ([`Keeper::done`]). Meanwhile all else goes on here, by what was known of the
//!   chain before ([`Known`]). Only the miner waits, for a block to go on from.
//! - **A state is taken** in place of old blocks if there are many: fetched here, and
//!   put in by that thread too (see `keeper/take.rs`).
//! - **A block is passed on before it's applied:** as soon as it's here and its
//!   header's work and its chain's proof have been checked, if it's the last of our
//!   chain and goes on from the store's tip ([`World::pass_on`]).
//! - **A block mined here** is taken as any is, if it's after the tip and
//!   nothing is being synced; and only then is the miner told to go on from the tip
//!   ([`Keeper::post`]), once the mempool has followed the chain there
//!   ([`Keeper::may_post`]). What its block has the miner chooses itself, by what
//!   [`Keeper::choosing`] gives it.
//! - **A `TIP`** of our tip goes to each peer as it connects, to all when
//!   the tip moves, and to all every [`TIPS_EVERY`].

use crate::aux_file::{self, FileGet, Names};
use crate::aux_follow::{MOST, PerRule, Rules as FollowRules};
use crate::aux_get::{Get, Next, Under};
use crate::aux_kept::{Kept, Why};
use crate::aux_node::{self, Aux, LeavesWanted};
use crate::aux_own::Mine;
use crate::aux_tree::{self, Leaf, Position};
use crate::block_bytes;
use crate::block_check::{self, Refused, Rules, Tip as After};
use crate::chain::{Came, Done, Order, Task};
use crate::choosing::Choosing;
use crate::domain::Hash;
use crate::error::Error;
use crate::fetch::{self, Batch, FIRST_RTT, Fetch, Micros, SECOND};
use crate::filing::{Filed, Going, Gone, Job, Small, Which};
use crate::header::{Header, MEDIAN};
use crate::header_sync::{self, Chain, HeaderSync, Told};
use crate::mempool::{self, Mempool};
use crate::mining::{Hex, Made, Post};
use crate::packet::{self, MAX_PACKET_SIZE, MAX_SECTIONS, SectionHash, Tip, Type};
use crate::peers::{Gave, Link};
use crate::pool::{self, Pool, Texts};
use crate::serving::Reads;
use crate::stamp::{BRANCH, Stamp};
use crate::state::MAX_CHANGES;
use crate::store::{self, Ahead, Known, Store};
use crate::sync_file::{Ours, SyncFile};
use crate::target::Work;
use crate::touch;
use crate::wallet::{Stage, StampsSent, Wallet};
use crate::wallet_thread::Teller;

/// What the pool's signatures are checked with, and the wallet's keys made
/// with: in the unit tests, a quick hash, so a payment is signed at once.
#[cfg(not(test))]
pub(crate) type Signing = crate::sphincs::Blake3;
#[cfg(test)]
pub(crate) type Signing = crate::sphincs::tests::Quick;
use std::fmt::{self, Write as _};
use std::fs::File;
use std::net::SocketAddrV4;
use std::sync::Arc;
use std::time::Duration;

mod take;

/// How often our tip is told to every peer, besides when it moves.
pub const TIPS_EVERY: Micros = 30 * SECOND;

/// How often, at most, a peer that tells us a tip of less work than ours is
/// told ours back. A node catching up tells its tip after each block it
/// takes, so a `TIP` of ours it lost (UDP drops them in bursts while blocks
/// come fast) comes again within this, not at the next block or
/// `TIPS_EVERY`.
pub const ANSWER_EVERY: Micros = SECOND;

/// Batches of headers fetched at once, in header sync.
const AHEAD: u32 = 4;
/// How long the blocks of a chain of more work may not come, each next one from the
/// one before, till we go on without them: we mine, and take blocks beside that chain.
/// It's wanted still, and gone over to once they come.
const STALL: Micros = 60 * SECOND;
/// Headers after the last block we have, beside the next of the chain we go by, whose
/// blocks are fetched too: the first to be here is taken. Each costs a block's work. One
/// more takes the place of the oldest.
const BESIDE: usize = 4;

/// What the keeper does to the world: sends and bans, as the mempool does;
/// gives that transactions of our own; and logs, to the main log.
pub trait Out: mempool::Out {
	/// The peer `from` told of `addr`, whom we'd be connected to.
	fn dial(&mut self, from: usize, addr: SocketAddrV4);
	/// Has the chain thread carry out `order`: then [`Keeper::done`] is told. There's
	/// no other till then.
	fn order(&mut self, order: Order);
	/// Has the files thread do `job`: then [`Keeper::filed`] is told. There are never
	/// more at once than it has room for ([`crate::filing::QUEUE`]).
	fn file(&mut self, job: Job);
	fn log(&mut self, line: fmt::Arguments);
}

/// How much there's room for: all made at the start.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sizes {
	/// Peer slots: a peer is a number below this, the caller's to choose.
	pub peers: usize,
	/// Blocks fetched at once (`--fetch-rooms`); as many again, and one more,
	/// are held till they're applied.
	pub rooms: usize,
	/// The most peers a block is asked of at once (`--fetch-peers`).
	pub crew: usize,
	/// The pool's room for transactions, in bytes (`--pool-size`), and the
	/// rules it holds them to.
	pub pool: usize,
	pub relay: pool::Rules,
}

/// What came of asking to fetch a file (`file get`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileFetching {
	/// The node keeps no aux leaves, nor files.
	NoAux,
	/// This file is being fetched.
	Busy(Hash),
	/// It's held already: held for this too.
	Held,
	/// The operator refused it.
	Refused,
	Begun,
}

/// What came of asking to fetch a block's aux leaves (`aux get`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fetching {
	/// The node keeps no aux leaves.
	NoAux,
	/// A fetch of the block at that height's is under way.
	Busy(u32),
	/// Our chain has no block at that height.
	NoBlock,
	/// Its block has none.
	NoLeaves,
	Begun,
}

/// What came of a block mined here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mined {
	/// Taken: passed on, and to be applied, at this height.
	Taken(u32),
	/// After a tip that isn't ours any more.
	Old,
	/// Not taken while a block is being applied, or a chain of more work comes.
	Syncing,
	/// It isn't one: a bug ([`Keeper::is_unmade`]).
	Refused(Refused),
}

/// A peer, as the keeper knows it.
#[derive(Clone, Copy, Debug)]
struct Peer {
	on: bool,
	/// What it sends is let go, until it connects again.
	banned: bool,
	/// Its address, as we reach it: for `FOLLOWERS`.
	addr: std::net::SocketAddrV4,
	ours: [u8; 16],
	theirs: [u8; 16],
	/// When it was last told our tip for telling one of less work.
	answered: Option<Micros>,
	/// It told one since, so it's told ours again once `ANSWER_EVERY` is up.
	owed: bool,
}

impl Peer {
	const OFF: Self = Self {
		on: false,
		banned: false,
		addr: std::net::SocketAddrV4::new(std::net::Ipv4Addr::UNSPECIFIED, 0),
		ours: [0; 16],
		theirs: [0; 16],
		answered: None,
		owed: false,
	};
}

/// A block of our chain that's yet to be applied: held to its header, and its
/// chain's proof checked.
struct Held {
	/// Whether there's one in this room.
	live: bool,
	height: u32,
	id: Hash,
	/// How many outputs it makes.
	outputs: u64,
	/// Its bytes, which the chain thread has too while it applies them, and whoever
	/// serves them for as long as copying them takes. The room is filled again only
	/// once nobody else has it.
	block: Arc<Vec<u8>>,
}

/// A header after the last block we have, beside the chain we go by: checked, and its
/// block wanted.
#[derive(Clone, Copy, Default)]
struct Beside {
	live: bool,
	header: Header,
	id: Hash,
	/// Whether it's been asked of fetching; and how many came before it.
	asked: bool,
	order: u64,
}

/// How the blocks of the chain we go by come.
#[derive(Clone, Copy, Default)]
struct Coming {
	/// Which chain ([`SyncFile::which`]), and since when it's the one.
	which: Option<u64>,
	since: Micros,
	/// How far its blocks have come, each after the one before; and when the last did,
	/// if one has.
	along: u32,
	at: Option<Micros>,
	/// The most work that blocks here have made of any chain gone by since our tip last
	/// moved; and when some last made more, if they have. So what came before counts for
	/// nothing, though we go from one chain to another and back.
	most: Work,
	more: Option<Micros>,
}

/// Our tip, as it's told: its header, its block's length (none at the
/// chain's first header, which isn't told), the next position, the
/// chain's work, and the block's sections' hashes. It may be a block that's
/// yet to be applied ([`World::pass_on`]).
struct OurTip {
	header: Header,
	len: usize,
	next: u64,
	work: Work,
	hashes: [SectionHash; MAX_SECTIONS],
	count: usize,
}

impl OurTip {
	/// It's the block `block`, whose header is `header`: after it the next position
	/// is `next`, and the chain's work `work`.
	fn is(&mut self, header: &Header, block: &[u8], (next, work): (u64, Work)) {
		(self.header, self.len) = (*header, block.len());
		self.count = packet::section_hashes(block, &mut self.hashes).len();
		(self.next, self.work) = (next, work);
	}
}

/// The network thread's logic; see the module's doc.
pub struct Keeper<P> {
	fetch: Fetch,
	world: World<P>,
}

/// Where the chain we go by ends: which it is of those synced, or begun after the store's
/// tip, and its height there. The store's tip goes on only along one of those.
type End = (u64, Option<u32>);

/// All but fetching: what fetching acts on.
struct World<P> {
	rules: Rules,
	/// The chain's files: none while the chain thread has them, with something to do
	/// to them ([`Out::order`]).
	store: Option<Box<Store<File>>>,
	/// The chain as it was when they were last here.
	known: Known<File>,
	/// Where blocks are shown before they're applied, to who serves them.
	ahead: Ahead,
	sync: SyncFile,
	headers: HeaderSync,
	/// Whether a chain's proof is one: of the chain from `begin` to the
	/// statement given ([`crate::chained::Checking::received`]).
	proof: P,
	peers: Vec<Peer>,
	held: Vec<Held>,
	/// The id of the block the chain thread is applying, if it's applying one; or is to
	/// apply once it's done with what it's `tidying`.
	doing: Option<Hash>,
	/// The chain thread is freeing what went of a state (`take`); and whether it was its
	/// turn since the last block.
	tidying: bool,
	tidied: bool,
	/// Blocks undone on the way to another chain, whose first is yet to be taken.
	undone: u32,
	/// The block mined here that's yet to be applied; and whether one wasn't a
	/// block at all.
	made: Option<(Hash, Made)>,
	unmade: bool,
	/// Blocks asked of fetching, to be forgotten when they aren't ours.
	asked: Vec<(Hash, u32)>,
	tip: OurTip,
	/// Headers beside the chain we go by, whose blocks are fetched too; and how many
	/// there have been.
	beside: [Beside; BESIDE],
	besides: u64,
	/// One told of just now, to be put with them.
	told_beside: Option<Header>,
	/// How that chain's blocks come; whether they've stopped; and whether our miner is
	/// to mine, as last looked at ([`World::look`]).
	coming: Coming,
	stalled: bool,
	mines: bool,
	/// How many times the tip has moved, or `mines` changed.
	moves: u64,
	/// When our tip was last told to all; `None` if it's to be told now.
	told_at: Option<Micros>,
	/// The end of our chain ([`World::end`]) as the fetcher was last told which of the
	/// peers' tips are of it.
	told_to: End,
	now: Micros,
	/// The time, in seconds since the start of 1970.
	secs: u64,
	failed: Option<Error>,
	/// The state being taken at a sync point, if one is.
	taking: take::Taking,
	spent: Vec<u64>,
	/// The transactions waiting for a block, which the mempool's thread keeps;
	/// and the rules it holds them to.
	texts: Texts,
	relay: pool::Rules,
	/// Files that are to be removed; and the list the files thread has them by, empty
	/// while it's here.
	gone: Going,
	removing: Option<Going>,
	/// The node's aux leaves, if it keeps them.
	aux: Option<Aux>,
	/// Room for a block.
	block: Vec<u8>,
	packet: [u8; MAX_PACKET_SIZE],
}

impl<P: FnMut(&[u8], &Hash, &Hash) -> bool> Keeper<P> {
	/// What another thread reads all that's served by. To be given the node's
	/// aux leaves first ([`Keeper::with_aux`]).
	pub fn reads(&self) -> Result<Reads<File>, Error> {
		let aux = self.world.aux.as_ref();
		Ok(Reads {
			store: self.world.store().file_reader()?,
			texts: self.world.texts.clone(),
			aux: aux.map(|aux| (aux.kept.reader(), aux.files.reader())),
		})
	}

	/// What the mempool's thread keeps the transactions by that wait for a block,
	/// with the ids of what it asks for made with the secret `key`. There's to be
	/// one of it. Allocates.
	pub fn mempool(&self, key: &[u8; 32]) -> Result<Mempool<File>, Error> {
		let world = &self.world;
		let pool = Pool::of(crate::network::MAIN, world.relay, world.texts.clone());
		Mempool::new(pool, world.peers.len(), world.store().followed_by()?, key)
	}

	/// What the wallet's thread keeps `wallet` by, if there's one, of which `give_out`
	/// addresses are given out; and answers what's asked of the state. Allocates.
	pub fn teller(&self, wallet: Option<Wallet>, give_out: u32) -> Result<Teller<File>, Error> {
		let world = &self.world;
		let readers = world.store().followed_by()?;
		let undoable = world.known.reorg() as usize;
		let pool = (world.texts.clone(), world.relay);
		Ok(Teller::new((wallet, give_out), readers, undoable, pool))
	}

	/// What the miner chooses by what its blocks have, each with a proof of at most
	/// `leaves` leaves. Allocates.
	pub fn choosing(&self, leaves: usize) -> Result<Choosing<File>, Error> {
		let readers = self.world.store().followed_by()?;
		Ok(Choosing::new(readers, self.world.texts.clone(), leaves))
	}
}

impl<P: FnMut(&[u8], &Hash, &Hash) -> bool> Keeper<P> {
	/// The keeper of `store`'s chain, with `sync` (checked against it, as
	/// it's opened), of `rules`, with `proof` to check chains' proofs; room
	/// for `sizes`, and request IDs made with the secret `key`. Allocates:
	/// made once.
	pub fn new(
		(store, mut sync): (Store<File>, SyncFile),
		(rules, proof): (Rules, P),
		sizes: Sizes,
		key: [u8; 32],
	) -> Result<Self, Error> {
		// (And pieces of a block's leaves and of a file, for the operator and
		// under the rules.)
		let pieces = 2 * (crate::aux_get::FLIGHT + aux_file::FLIGHT);
		let wants = 2 * sizes.rooms + AHEAD as usize + 8 + fetch::UNIT_ROOMS + pieces;
		let fetch = Fetch::new(
			fetch::Sizes {
				rooms: sizes.rooms,
				peers: sizes.peers,
				crew: sizes.crew,
				wants,
			},
			key,
		);
		let room = || {
			let mut bytes = Vec::with_capacity(block_bytes::MOST);
			touch::vec(&mut bytes, 0);
			bytes
		};
		// (One is of the block being applied.)
		let held = (0..=sizes.rooms)
			.map(|_| Held {
				live: false,
				height: 0,
				id: [0; 32],
				outputs: 0,
				block: Arc::new(room()),
			})
			.collect();
		let every = store.state().sync_every() as u32;
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		touch::vec(&mut spent, 0);
		let mut asked = Vec::with_capacity(wants);
		touch::vec(&mut asked, ([0; 32], 0));
		let known = store.known()?;
		sync.check(&known)?;
		let mut world = World {
			rules,
			ahead: store.ahead(),
			store: Some(Box::new(store)),
			known,
			sync,
			headers: HeaderSync::new(sizes.peers, rules, AHEAD),
			proof,
			peers: vec![Peer::OFF; sizes.peers],
			held,
			doing: None,
			tidying: false,
			tidied: false,
			undone: 0,
			made: None,
			unmade: false,
			asked,
			tip: OurTip {
				header: Header::default(),
				len: 0,
				next: 0,
				work: Work::default(),
				hashes: [[0; packet::SECTION_HASH]; MAX_SECTIONS],
				count: 0,
			},
			beside: [Beside::default(); BESIDE],
			besides: 0,
			told_beside: None,
			coming: Coming::default(),
			stalled: false,
			mines: false,
			moves: 0,
			told_at: None,
			told_to: End::default(),
			now: 0,
			secs: 0,
			failed: None,
			taking: take::Taking::new(fetch::UNIT_ROOMS, every),
			spent,
			texts: Texts::new(sizes.pool),
			relay: sizes.relay,
			gone: Going::new(),
			removing: Some(Going::new()),
			aux: None,
			block: touch::zeros(block_bytes::MOST),
			packet: [0; MAX_PACKET_SIZE],
		};
		world.read_tip()?;
		world.look();
		world.moves = 0;
		Ok(Self { fetch, world })
	}

	/// The store's tip.
	pub fn tip(&self) -> &Header {
		self.world.known.tip()
	}

	/// The header at `height` of our chain, as far as it's applied, if it's that high.
	pub fn header(&self, height: u32) -> Result<Option<Header>, Error> {
		self.world.known.header(height)
	}

	/// The store, for what's kept: only while it's here ([`Keeper::is_applying`]).
	pub fn store(&self) -> &Store<File> {
		self.world.store()
	}

	/// Whether the chain thread has the store, to do what it was ordered to. Then
	/// there's no job to be had.
	pub fn is_applying(&self) -> bool {
		self.world.store.is_none()
	}

	/// Gives it the node's aux leaves.
	pub fn with_aux(&mut self, aux: Aux) {
		self.world.aux = Some(aux);
	}

	pub fn aux(&self) -> Option<&Aux> {
		self.world.aux.as_ref()
	}

	pub fn aux_mut(&mut self) -> Option<&mut Aux> {
		self.world.aux.as_mut()
	}

	/// The wallet told which of its payments send stamps. What waits for a block to take
	/// its payment waits for a block of ours no more, if it did: a later one would take
	/// the place of the one it's about to have.
	pub fn stamps_sent(&mut self, sent: StampsSent) {
		if let Some(aux) = &mut self.world.aux {
			// (Not by `aux_mine`: the miner would begin its block again.)
			for sent in sent.all.iter().filter(|sent| sent.stage == Stage::Pending) {
				aux.mine.unstamp(&sent.hash);
			}
			(aux.sent, aux.sent_new) = (sent, true);
		}
	}

	/// `f`, on our miner's leaves: the miner is told anew what to mine on, as what
	/// its blocks commit to may have changed. None if there are none.
	pub fn aux_mine<R>(&mut self, f: impl FnOnce(&mut Mine) -> R) -> Option<R> {
		let aux = self.world.aux.as_mut()?;
		self.world.moves += 1;
		Some(f(&mut aux.mine))
	}

	/// `f`, on our follow rules: they're told to every peer, and the
	/// blocks back from the tip looked at again for fetching. None if
	/// there are none.
	pub fn aux_rules<R>(&mut self, f: impl FnOnce(&mut FollowRules) -> R) -> Option<R> {
		let aux = self.world.aux.as_mut()?;
		let r = f(&mut aux.rules);
		aux.rules_changed();
		Some(r)
	}

	/// Begins fetching the file `hash`, of at most `max` bytes, as the
	/// operator asked: what came of it. Allocates.
	pub fn file_get(&mut self, hash: &Hash, max: u64) -> FileFetching {
		match &mut self.world.aux {
			Some(aux) => begin_file(aux, hash, max),
			None => FileFetching::NoAux,
		}
	}

	/// How many times what's kept in the node's small files has changed: what's said at
	/// the prompt is said once it's on the disk, if this moved as it was made
	/// ([`Keeper::is_filed`]).
	pub fn changes(&self) -> u64 {
		let small = self.world.small();
		small.map(|(_, small)| small.page().changes()).sum()
	}

	/// Whether they have all there is, or can't ([`Keeper::unfiled`]).
	pub fn is_filed(&self) -> bool {
		let mut small = self.world.small();
		small.all(|(_, small)| small.page().is_settled())
	}

	/// Which of them can't be written, and why: to be said after what was. Allocates.
	pub fn unfiled(&self) -> String {
		let mut said = String::new();
		for (which, small) in self.world.small() {
			if let Some(error) = small.page().trouble() {
				let _ = write!(
					said,
					"\n{which} couldn't be written: {error}. It's tried again each minute: till then, what's changed goes if the node stops"
				);
			}
		}
		said
	}

	/// Begins fetching the subtree `target` of the leaves of our chain's
	/// block at `height`, as the operator asked, and then, if it's one leaf
	/// and `file` says, the file it names, of at most so many bytes: what
	/// came of it. Allocates.
	pub fn aux_get(
		&mut self,
		height: u32,
		target: Position,
		file: Option<u64>,
	) -> Result<Fetching, Error> {
		let world = &mut self.world;
		let Some(aux) = &mut world.aux else {
			return Ok(Fetching::NoAux);
		};
		if let Some(get) = &aux.get {
			return Ok(Fetching::Busy(get.height));
		}
		let Some(header) = world.known.header(height)? else {
			return Ok(Fetching::NoBlock);
		};
		// (The first block's is a message.)
		if header.aux == [0; 32] || height == 0 {
			return Ok(Fetching::NoLeaves);
		}
		let of = (header.id(), height);
		aux.get = Some(Get::new(of, header.aux, target));
		aux.get_file = file;
		Ok(Fetching::Begun)
	}

	/// The relay rules the pool holds transactions to.
	pub fn rules(&self) -> pool::Rules {
		self.world.relay
	}

	/// How many transactions the pool holds, and how many bytes.
	pub fn pool_size(&self) -> (usize, usize) {
		self.world.texts.held()
	}

	/// The height synced to, if a chain is being synced past the block
	/// after our tip: not when only that block is being fetched, as it is
	/// each time a block is mined.
	pub fn syncing_to(&self) -> Option<u32> {
		let world = &self.world;
		let next = world.known.tip().height + 1;
		// While its headers come, the height of the tip they come from.
		let headers = world
			.headers
			.syncing()
			.map(|_| world.headers.syncing_height());
		match (world.sync.tip(), headers) {
			(Some(tip), _) if tip > next => Some(tip),
			(tip, Some(height)) => Some(tip.max(height).unwrap_or(next).max(next)),
			_ => None,
		}
	}

	/// Whether a chain is being synced, or a block of it awaited.
	#[cfg(test)]
	pub fn syncing(&self) -> bool {
		self.world.sync.tip().is_some() || self.world.headers.syncing().is_some()
	}

	/// Whether there's a block to mine: after the last we have. Not while one is being
	/// applied, nor while a state is taken, nor while the blocks of a chain of more work
	/// come. But only those stop it, which cost their work: not a header told of, nor
	/// headers that are fetched. Else whoever told of what isn't there would stop it.
	pub fn mines(&self) -> bool {
		self.world.mines
	}

	/// How many times the tip has moved, or [`Keeper::mines`] or our own leaves
	/// changed: the miner is due to be told what to mine on when it changes. Whenever
	/// the state is after another block, it does: a miner that found it so, and made
	/// nothing, waits to be told.
	pub fn moves(&self) -> u64 {
		self.world.moves
	}

	/// Whether it's time to tell the miner what to mine on ([`Keeper::post`]): not
	/// until the mempool has done all that our tip asks, unless there's to be no block.
	pub fn may_post(&self) -> bool {
		!self.mines() || self.world.followed()
	}

	/// Whether the peer `peer` is connected.
	pub fn connected(&self, peer: usize) -> bool {
		self.world.peers[peer].on
	}

	/// The peer `peer` is connected by `link`: it's told of our tip.
	pub fn connect(&mut self, peer: usize, link: &Link, out: &mut impl Out) {
		self.disconnect(peer);
		let rtt = link.rtt.map_or(FIRST_RTT, |rtt| rtt.as_micros() as Micros);
		self.world.peers[peer] = Peer {
			on: true,
			banned: false,
			addr: link.addr,
			ours: link.ours,
			theirs: link.theirs,
			answered: None,
			owed: false,
		};
		self.fetch.connect(peer, link.theirs, link.outbound, rtt);
		self.world.tell(peer, out);
		self.world.tell_follows(peer, false, out);
	}

	/// The peer `peer` is gone.
	pub fn disconnect(&mut self, peer: usize) {
		if !self.world.peers[peer].on {
			return;
		}
		self.fetch.disconnect(peer);
		self.world.headers.disconnect(peer);
		if let Some(aux) = &mut self.world.aux {
			aux.disconnect(peer);
		}
		self.world.peers[peer] = Peer::OFF;
	}

	/// The packet `bytes` from `peer`, at `now` (and `secs`, seconds since
	/// 1970). Returns whether to [`poll`](Self::poll) soon.
	pub fn packet(
		&mut self,
		peer: usize,
		bytes: &[u8],
		(now, secs): (Micros, u64),
		out: &mut impl Out,
	) -> Result<bool, Error> {
		let world = &mut self.world;
		(world.now, world.secs) = (now, secs);
		let from = world.peers[peer];
		let Ok(header) = packet::Header::parse(bytes) else {
			return Ok(false);
		};
		if !from.on || from.banned {
			return Ok(false);
		}
		let soon = match header.kind {
			Type::Tip => {
				// (What it says may be to be written to `sync.dat`. It's told again.)
				if header.id == from.ours
					&& !world.taking.is_swapping()
					&& let Some(tip) = packet::read_tip(bytes)
				{
					world.told(peer, &tip, &mut self.fetch, out);
				}
				true
			}
			Type::Follows => {
				if header.id == from.ours
					&& let Some(follows) = packet::read_follows(bytes)
					&& let Some(aux) = &mut world.aux
				{
					aux.follows[peer] = follows;
				}
				false
			}
			Type::GetFollowers => {
				if header.id == from.ours
					&& let Some(at) = packet::read_get_followers(bytes)
				{
					world.answer_followers(peer, at, out);
				}
				false
			}
			Type::Followers => {
				if header.id == from.ours
					&& let Some((at, addrs)) = packet::read_followers(bytes)
				{
					world.followers_came(peer, at, addrs, out);
				}
				false
			}
			Type::HaveLeaves => {
				if header.id == from.ours
					&& let Some((block, at, files)) = packet::read_have_leaves(bytes)
				{
					let said = aux_node::Said { block, at, files };
					world.have_leaves_came(peer, said, &mut self.fetch);
				}
				true
			}
			Type::BlockFragment | Type::Headers | Type::State | Type::Leaves | Type::File => {
				let mut acting = Acting { world, out };
				self.fetch.fragment(peer, &header, bytes, now, &mut acting)
			}
			Type::NoBlock => self.fetch.no_block(peer, &header.id, now),
			_ => false,
		};
		self.world.after()?;
		Ok(soon)
	}

	/// Does what's due at `now` (and `secs`): the next chain to sync, the
	/// blocks to fetch, what to send. Returns when to be called again at
	/// the latest.
	pub fn poll(
		&mut self,
		(now, secs): (Micros, u64),
		out: &mut impl Out,
	) -> Result<Micros, Error> {
		let world = &mut self.world;
		(world.now, world.secs) = (now, secs);
		let fetch = &mut self.fetch;
		world.look();
		if !world.taking.is_swapping() {
			world.with_ours(|headers, ours| headers.poll((now, secs), fetch, ours));
		}
		world.bans(fetch, out);
		world.clean(fetch);
		let take_wake = world.take_state(fetch, out);
		// What went of a state is freed between blocks, as well as when there are none.
		if !world.tidied {
			world.tidy(out);
		}
		world.go_on(out);
		world.tidy(out);
		let end = world.end();
		if world.told_to != end {
			world.told_to = end;
			fetch.chain_moved(|tip, height| {
				let ours = world.ours(height);
				ours.is_some_and(|ours| ours.id() == *tip)
			});
		}
		world.want_blocks(fetch);
		let aux_wake = world.aux_poll(now, fetch, out);
		let mut wake = fetch.poll(now, &mut Acting { world, out });
		if let Some(at) = take_wake {
			wake = wake.min(at);
		}
		let world = &mut self.world;
		if world.told_at.is_none_or(|at| now >= at + TIPS_EVERY) {
			for peer in 0..world.peers.len() {
				world.tell(peer, out);
			}
			world.told_at = Some(now);
		}
		wake = wake.min(world.told_at.map_or(now, |at| at + TIPS_EVERY));
		if let Some(at) = world.answer_owed(out) {
			wake = wake.min(at);
		}
		if let Some(at) = aux_wake {
			wake = wake.min(at);
		}
		world.file(out);
		world.look();
		world.after()?;
		Ok(wake)
	}

	/// The block `bytes`, whose header commits to `leaves`, mined here as `made`
	/// says, at `secs`: what came of it. It's checked, all but what it does to the
	/// state, and then it goes the way of any block told of.
	pub fn mined(
		&mut self,
		(bytes, leaves): (&[u8], &[Leaf]),
		made: Made,
		secs: u64,
		out: &mut impl Out,
	) -> Result<Mined, Error> {
		let world = &mut self.world;
		world.secs = secs;
		world.look();
		if !world.mines {
			world.after()?;
			return Ok(Mined::Syncing);
		}
		let before = block_bytes::read(bytes, &mut world.spent).map(|block| block.header.before);
		if before.is_some_and(|before| before != world.known.tip().id()) {
			return Ok(Mined::Old);
		}
		let (header, outputs) = match world.check(bytes)? {
			Ok(checked) => checked,
			Err(refused) => {
				world.refused_ours(refused, out);
				return Ok(Mined::Refused(refused));
			}
		};
		if let Some(aux) = &mut world.aux {
			aux.mine.handed_in(&header.aux, leaves);
		}
		let took = world.take_after((&header, &header.id()), outputs, bytes, Some(made), out);
		world.look();
		world.after()?;
		Ok(match took {
			true => Mined::Taken(header.height),
			// (No room is given back later than a copy of it takes.)
			false => Mined::Syncing,
		})
	}

	/// Whether a block mined here wasn't one after all: then no more is to be.
	pub fn is_unmade(&self) -> bool {
		self.world.unmade
	}

	/// The chain thread has carried out what it was ordered to at `now` (and
	/// `secs`), and gives the store back: what comes of it. What's next is ordered as
	/// it's polled, which is to be soon: so whoever waits for the store has it first.
	pub fn done(
		&mut self,
		Done { store, came, took }: Done,
		(now, secs): (Micros, u64),
		out: &mut impl Out,
	) -> Result<(), Error> {
		let world = &mut self.world;
		(world.now, world.secs) = (now, secs);
		let came = came?;
		store.tell_known(&mut world.known);
		world.store = Some(store);
		let doing = world.doing.take();
		let held = doing.and_then(|id| world.held.iter().position(|h| h.live && h.id == id));
		match (came, held) {
			(Came::Undone, _) => world.undone(),
			(Came::Put(lot), _) => world.lot_came(lot, &mut self.fetch, out),
			(Came::Swapped(whole), _) => world.swapped(whole, &mut self.fetch, out),
			(Came::Tidied, held) => {
				(world.tidying, world.tidied) = (false, true);
				if let Some(h) = held {
					world.order_take(h, out);
				}
			}
			(Came::Taken, Some(h)) => world.taken(h, took, out)?,
			(Came::Refused(refused), Some(h)) => world.refused(refused, h, out)?,
			(_, None) => unreachable!("a block that's held while it's applied"),
		}
		world.pass_on();
		world.look();
		world.after()
	}

	/// The files thread has done what it was given, at `now` (and `secs`): what comes of
	/// it. It's to be polled soon.
	pub fn filed(&mut self, filed: Filed, (now, secs): (Micros, u64), out: &mut impl Out) {
		(self.world.now, self.world.secs) = (now, secs);
		self.world.filed(filed, out);
	}

	/// What the miner is to make a block after: our tip. None while there's nothing
	/// to mine ([`Keeper::mines`]). Allocates only as our own leaves change.
	pub fn post(&mut self) -> Result<Option<Post>, Error> {
		let world = &mut self.world;
		if !world.mines {
			return Ok(None);
		}
		let leaves = match &mut world.aux {
			Some(aux) => {
				let known = &world.known;
				let id_at = |height| known.header(height).ok().flatten().map(|h| h.id());
				aux.mine.undone(id_at);
				Some(aux.mine.laid())
			}
			None => None,
		};
		Post::of(&world.known, leaves).map(Some)
	}
}

impl<P: FnMut(&[u8], &Hash, &Hash) -> bool> World<P> {
	fn store(&self) -> &Store<File> {
		self.store.as_deref().expect("the store is here")
	}

	/// `f`, with header sync and the chain it goes by: if that's stalled, only as far
	/// as there are blocks.
	fn with_ours<T>(
		&mut self,
		f: impl FnOnce(&mut HeaderSync, &mut Ours<'_, File, &mut P>) -> T,
	) -> T {
		let here = self.stalled.then_some(self.known.tip().height);
		self.with_ours_to(here, f)
	}

	/// The same, but `here` says as far as which block ([`Ours::here`]). A read or
	/// write of that chain that failed is kept; and a header beside it, to be fetched.
	fn with_ours_to<T>(
		&mut self,
		here: Option<u32>,
		f: impl FnOnce(&mut HeaderSync, &mut Ours<'_, File, &mut P>) -> T,
	) -> T {
		let mut ours = Ours::new(&self.known, &mut self.sync, &mut self.proof).here(here);
		let result = f(&mut self.headers, &mut ours);
		let (failed, beside) = (ours.failed(), ours.beside());
		if let Some(error) = failed {
			self.failed.get_or_insert(error);
		}
		self.told_beside = beside;
		result
	}

	/// The block `header`, ours, is the chain's: the leaves it commits to,
	/// if they're known, are held, to serve. Allocates.
	fn mined_aux(&mut self, header: &Header, out: &mut impl Out) {
		let Some(aux) = &mut self.aux else {
			return;
		};
		if header.aux == [0; 32] {
			return;
		}
		let (id, height) = (header.id(), header.height);
		let held = match aux.mine.mined((height, &id), &header.aux) {
			Some(leaves) => {
				let held = aux.kept.put_tree((&id, height), &leaves);
				if held.is_ok() {
					aux.mined = Some(id);
					let all = (&id, [Position::ROOT].as_slice(), true);
					have_leaves(aux, &self.peers, &mut self.packet, all, out);
				}
				held
			}
			None => {
				out.log(format_args!(
					"The aux leaves of block {height} aren't known here"
				));
				Ok(())
			}
		};
		if let Err(e) = held {
			out.log(format_args!("Aux leaves: {e}"));
		}
	}

	/// The piece `asked` of `id` came: whether it holds. It goes to
	/// whichever fetch it's for, the operator's or a rule's, or both; one
	/// for neither, that's over since, is let be. Allocates.
	fn aux_came(
		&mut self,
		id: &Hash,
		asked: packet::Asked,
		bytes: &[u8],
		out: &mut impl Out,
	) -> bool {
		let Some(aux) = &mut self.aux else {
			return true;
		};
		match asked {
			packet::Asked::Leaves(at) => {
				let answer = &mut aux.answer;
				if !answer.take(bytes) {
					return false;
				}
				let gets = [aux.get.as_mut(), aux.follow.as_mut().map(|(get, _)| get)];
				let gets = gets.into_iter().flatten().filter(|get| get.id == *id);
				gets.fold(true, |holds, get| {
					holds & get.came(at, answer).unwrap_or(true)
				})
			}
			packet::Asked::File(part) => {
				let Aux {
					file_get,
					file_follow,
					..
				} = aux;
				let is = |get: &FileGet| get.hash == *id;
				let get = match file_get.as_mut().filter(|get| is(get)) {
					Some(get) => Some(get),
					None => (file_follow.as_mut().map(|(get, _)| get)).filter(|get| is(get)),
				};
				match get.map_or(Ok(None), |get| get.came(part, bytes)) {
					Ok(holds) => holds.unwrap_or(true),
					Err(e) => {
						let get = file_get.take_if(|get| is(get));
						let follow = file_follow.take_if(|(get, _)| is(get));
						file_failed(aux, &e, follow.as_ref().map(|(_, wanted)| *wanted), out);
						for get in get.into_iter().chain(follow.map(|(get, _)| get)) {
							aux.let_go(get);
						}
						true
					}
				}
			}
			_ => true,
		}
	}

	/// Our follow rules to `peer` (`FOLLOWS`): if there are any, or
	/// `always`, to say there are none now.
	fn tell_follows(&mut self, peer: usize, always: bool, out: &mut impl Out) {
		let to = self.peers[peer];
		let Some(aux) = &self.aux else {
			return;
		};
		let follows = aux.rules.follows();
		if !to.on || to.banned || (!always && follows[0].is_none()) {
			return;
		}
		let len = packet::follows(to.theirs, &follows, &mut self.packet);
		out.send(peer, &self.packet[..len]);
	}

	/// The `FOLLOWERS` from `peer` for `at`, if we asked it: a few of them
	/// that aren't peers yet are tried, others each time. Allocates nothing.
	fn followers_came(
		&mut self,
		peer: usize,
		at: Position,
		addrs: impl Iterator<Item = SocketAddrV4>,
		out: &mut impl Out,
	) {
		let Some(aux) = &mut self.aux else {
			return;
		};
		if aux
			.finding
			.asked
			.take_if(|asked| *asked == (peer, at))
			.is_none()
		{
			return;
		}
		let mut told =
			[SocketAddrV4::new(std::net::Ipv4Addr::UNSPECIFIED, 0); packet::MAX_FOLLOWERS];
		let mut count = 0;
		for addr in addrs.take(packet::MAX_FOLLOWERS) {
			if !self.peers.iter().any(|peer| peer.on && peer.addr == addr) {
				told[count] = addr;
				count += 1;
			}
		}
		for _ in 0..count.min(aux_node::TRIED) {
			out.dial(peer, told[aux.finding.tried % count]);
			aux.finding.tried = aux.finding.tried.wrapping_add(1);
		}
	}

	/// The `GET_FOLLOWERS` from `peer` for `at`: answered, once a second at
	/// most, with the addresses of our other peers that follow a subtree
	/// overlapping it; of our network only to one on it. Allocates
	/// nothing.
	fn answer_followers(&mut self, peer: usize, at: Position, out: &mut impl Out) {
		let Some(aux) = &mut self.aux else {
			return;
		};
		if !aux.may_answer_followers(peer, self.now) {
			return;
		}
		let to = self.peers[peer];
		let to_local = crate::ip::is_local(*to.addr.ip());
		let none = std::net::SocketAddrV4::new(std::net::Ipv4Addr::UNSPECIFIED, 0);
		let mut addrs = [none; packet::MAX_FOLLOWERS];
		let mut n = 0;
		for (other, of) in self.peers.iter().enumerate() {
			let shown = to_local || !crate::ip::is_local(*of.addr.ip());
			if other != peer && of.on && !of.banned && shown && aux.follows_over(other, at) {
				addrs[n] = of.addr;
				n += 1;
				if n == addrs.len() {
					break;
				}
			}
		}
		let len = packet::followers(to.theirs, at, &addrs[..n], &mut self.packet);
		out.send(peer, &self.packet[..len]);
	}

	/// `peer` says it holds the leaves of a block under a position, and maybe
	/// the files they name: it's asked next by a fetch of them; or, if none is,
	/// and the block is one of our last and under a rule of ours, they're queued
	/// to be fetched. And it's remembered, if a rule is for it: the block may not
	/// be here yet. Allocates nothing.
	fn have_leaves_came(&mut self, peer: usize, said: aux_node::Said, fetch: &mut Fetch) {
		let Some(aux) = &mut self.aux else {
			return;
		};
		let (id, at) = (&said.block, said.at);
		let new = aux.rules.over(at).is_none() || aux.said.note(peer, said);
		// (Told again once one more file came: so that's looked at in any case.)
		if said.files {
			let has = |rule: &Position| aux.files_of(peer, id, *rule) == Some(true);
			let rules = aux
				.rules
				.follows()
				.map(|rule| rule.map(|rule| rule.at).filter(has));
			let its = |file: &aux_node::FileWanted| {
				file.block.0 == *id && file.rule.overlaps(at) && rules.contains(&Some(file.rule))
			};
			if let Some((get, file)) = &mut aux.file_follow
				&& its(file)
			{
				get.hint(peer, fetch);
			}
			for file in aux.file_queue.iter_mut().filter(|file| its(file)) {
				file.tries.wake(peer);
			}
		}
		if !new {
			return;
		}
		let mut hinted = false;
		let gets = [aux.get.as_mut(), aux.follow.as_mut().map(|(get, _)| get)];
		for get in gets.into_iter().flatten() {
			if get.id == *id && get.left().iter().any(|under| under.at.overlaps(at)) {
				get.hint(peer, fetch);
				hinted = true;
			}
		}
		// On the side, it's taken up again, and the peer asked first.
		for wanted in aux.queue.iter_mut().filter(|wanted| wanted.block.0 == *id) {
			if (wanted.under.iter().flatten()).any(|under| under.overlaps(at)) {
				wanted.tries.wake(peer);
				hinted = true;
			}
		}
		if hinted || aux.rules.over(at).is_none() {
			return;
		}
		let tip = self.known.tip().height;
		let back = tip.saturating_sub(aux_node::BACK - 1).max(1);
		let Some(height) = (back..=tip).find(|&height| {
			let header = self.known.header(height).ok().flatten();
			header.is_some_and(|header| header.id() == *id && header.aux != [0; 32])
		}) else {
			return;
		};
		for follow in aux.rules.follows().into_iter().flatten() {
			if follow.at.overlaps(at) {
				aux.queue((id, height), follow.at);
			}
		}
	}

	/// What's held of our blocks below the horizon, or followed to below
	/// the tip, let go of; our rules told, if they changed; the blocks come
	/// since last time queued to be fetched under them; and the fetches,
	/// the operator's and the rules', taken on: when it's next to be looked
	/// at.
	fn aux_poll(&mut self, now: Micros, fetch: &mut Fetch, out: &mut impl Out) -> Option<Micros> {
		let (tip, tip_id) = (self.known.tip().height, self.known.tip().id());
		if self.aux.as_ref().is_some_and(|aux| aux.tell) {
			self.aux.as_mut().expect("aux").tell = false;
			for peer in 0..self.peers.len() {
				self.tell_follows(peer, true, out);
			}
		}
		let syncing = !self.mines;
		let World {
			aux,
			peers,
			packet: buffer,
			known,
			..
		} = self;
		let aux = aux.as_mut()?;
		if aux.stamped != Some(tip_id) {
			aux.stamped = Some(tip_id);
			write_stamps(aux, tip, out);
		}
		if aux.expired != tip {
			aux.expired = tip;
			let horizon = tip.saturating_sub(crate::state::MAX_REORG as u32);
			// Those followed, once caught up (below).
			if let Err(e) = aux.kept.expire(horizon, 0) {
				out.log(format_args!("Aux leaves: {e}"));
			}
		}
		if !syncing && aux.followed != Some(tip_id) {
			let again = aux.followed.replace(tip_id).is_none();
			let back = tip.saturating_sub(aux_node::BACK - 1).max(1);
			for height in back..=tip {
				let header = match known.header(height) {
					Ok(Some(header)) if header.aux != [0; 32] => header,
					Ok(_) => continue,
					Err(e) => {
						out.log(format_args!("Aux leaves: {e}"));
						break;
					}
				};
				for follow in aux.rules.follows().into_iter().flatten() {
					aux.queue((&header.id(), height), follow.at);
				}
			}
			if again {
				aux.queue.iter_mut().for_each(|wanted| wanted.told = true);
			}
			// The node was off, or its rules are others: those before, one by one.
			if again || tip > aux.reached + aux_node::BACK {
				aux.back = Some(back - 1);
			}
			aux.reached = tip;
			sent_stamps(aux, known, tip, out);
		}
		let mut wake: Option<Micros> = match syncing {
			true => None,
			false => find_followers(aux, peers, buffer, now, out),
		};
		if let Some(get) = &mut aux.get {
			let next = drive(get, (&mut aux.kept, &mut aux.answer), (now, fetch), out);
			if !matches!(next, Next::Wait(_))
				&& let Err(e) = {
					let of = (&get.id, get.height);
					aux.kept.put(of, (Why::Fetched, 0), &get.taken, false)
				} {
				out.log(format_args!("Aux leaves: {e}"));
			}
			let (height, id, left) = (get.height, get.id, get.left().first().copied());
			// (One subtree, done only as the fetch is.)
			let under = get.ended().first().copied().or(left).expect("one");
			let target = under.at;
			match next {
				Next::Wait(at) => wake = Some(wake.map_or(at, |wake| wake.min(at))),
				Next::Done => {
					out.log(format_args!(
						"Fetched the aux leaves of block {height} under ({}, {}): {} leaves",
						target.depth, target.index, under.leaves
					));
					aux.get = None;
					// (Of its files it says nothing: none is to come, for all we know.)
					have_leaves(aux, peers, buffer, (&id, &[target], true), out);
					if let Some(max) = aux.get_file.take() {
						get_named(aux, (&id, height), target, max, out);
					}
				}
				Next::GivenUp => {
					out.log(format_args!(
						"Gave up fetching the aux leaves of block {height} under ({}, {}): no peer has them",
						target.depth, target.index
					));
					aux.get = None;
				}
			}
		}
		let (mut ran, mut looked) = (false, 0);
		loop {
			if aux.follow.is_none() {
				let mut next = aux.next_leaves(now);
				if next.is_none() && !syncing {
					if looked == aux_node::BACK_AT_ONCE {
						let soon = now + fetch::MILLI;
						wake = Some(wake.map_or(soon, |wake| wake.min(soon)));
						break;
					}
					next = leaves_before(aux, known, tip);
					looked += 1;
				}
				let Some(mut wanted) = next else {
					break;
				};
				match begin_leaves(aux, known, &mut wanted, fetch) {
					Ok(Some(get)) => aux.follow = Some((get, wanted)),
					Ok(None) => continue,
					Err(e) => {
						out.log(format_args!("Aux leaves: {e}"));
						continue;
					}
				}
			}
			let (get, wanted) = aux.follow.as_mut().expect("one");
			let next = drive(get, (&mut aux.kept, &mut aux.answer), (now, fetch), out);
			let (id, height) = wanted.block;
			let ended = get.ended();
			let is_new = get.is_fetched || !wanted.told;
			if !ended.is_empty() {
				ran |= ended.iter().any(|under| under.at == BRANCH);
				hold_leaves(&mut aux.kept, &aux.rules, get, &ended, out);
				followed_leaves(height, &ended, out);
				let [mut whole, mut more] = [PerRule::new(Position::ROOT); 2];
				for under in ended.iter() {
					let to_come = queue_files(aux, (&id, height), under, now, out);
					let which = if to_come { &mut more } else { &mut whole };
					which.push(under.at);
				}
				// (Of one our miner found they were told as it was.)
				if aux.mined != Some(id) && is_new {
					for (mut ats, files) in [(whole, true), (more, false)] {
						let these = (&id, Position::joined(&mut ats), files);
						have_leaves(aux, peers, buffer, these, out);
					}
				}
			}
			match next {
				Next::Wait(at) => {
					wake = Some(wake.map_or(at, |wake| wake.min(at)));
					break;
				}
				Next::Done => {
					let (get, _) = aux.follow.take().expect("one");
					aux.leaves_over(get);
				}
				// What there is of the rest is kept: it's gone on from there.
				Next::GivenUp => {
					let (get, mut wanted) = aux.follow.take().expect("one");
					hold_leaves(&mut aux.kept, &aux.rules, &get, get.left(), out);
					wanted.under = [None; MOST];
					let left = get.left().iter().map(|under| Some(under.at));
					(wanted.under.iter_mut().zip(left)).for_each(|(under, left)| *under = left);
					let asked = fetch.is_anyone_there(now);
					if wanted.tries.again((now, asked), wanted.most) {
						aux.put_back(wanted);
						aux.leaves_over(get);
						continue;
					}
					out.log(format_args!(
						"Gave up fetching the aux leaves of block {height} under {}, followed: no peer has them",
						Places(get.left())
					));
					for under in get.left() {
						aux.given_up(&id, under.at);
					}
					aux.leaves_over(get);
				}
			}
		}
		if ran || aux.sent_new {
			sent_stamps(aux, known, tip, out);
		}
		let files = drive_files(aux, now, fetch, out);
		while let Some((id, at)) = aux.next_told() {
			have_leaves(aux, peers, buffer, (&id, &[at], true), out);
		}
		// Caught up: the tip's blocks queued, and fetched, but for what no peer has.
		let queued = !syncing && aux.followed == Some(tip_id);
		if queued && aux.files_expired != tip && aux.is_caught_up(now) && !aux.is_looking_back(tip)
		{
			aux.files_expired = tip;
			let horizon = tip.saturating_sub(crate::state::MAX_REORG as u32);
			if let Err(e) = aux.kept.expire(horizon, tip) {
				out.log(format_args!("Aux leaves: {e}"));
			}
			aux.files.expire(tip);
			// (Those given up too, that wait for a peer to say it has them.)
			aux.file_queue.retain(|file| file.until >= tip);
			// Our leaves' files, as long as their blocks' leaves.
			let (mine, more) = (&aux.mine, crate::state::MAX_REORG as u32);
			(aux.files).keep_ours(tip, more, |hash| mine.names(hash));
		}
		let later = aux.due_next(now);
		[wake, files].into_iter().chain(later).flatten().min()
	}

	/// `result`'s, or `or` if it failed: kept, to be seen by `after`.
	fn kept<T>(&mut self, result: Result<T, Error>, or: T) -> T {
		result.unwrap_or_else(|error| {
			self.failed.get_or_insert(error);
			or
		})
	}

	/// Whether the mempool is where our chain is: all that the tip asks of what
	/// it holds is done.
	fn followed(&self) -> bool {
		self.texts.follows() == self.known.state().tip
	}

	/// What's kept in each of the node's small files.
	fn small(&self) -> impl Iterator<Item = (Which, &dyn Small)> {
		self.aux.iter().flat_map(|aux| {
			let small: [(_, &dyn Small); 4] = [
				(Which::Refused, &aux.files.refused),
				(Which::Index, &aux.files),
				(Which::Leaves, &aux.mine),
				(Which::Rules, &aux.rules),
			];
			small
		})
	}

	/// Has the files thread write what's changed; name the files fetched; and remove those
	/// that are to go. One of each at a time: what there is meanwhile is for when that's
	/// done ([`World::filed`]).
	fn file(&mut self, out: &mut impl Out) {
		let secs = self.secs;
		if let Some(aux) = &mut self.aux {
			for which in Which::ALL {
				let small: &mut dyn Small = match which {
					Which::Refused => &mut aux.files.refused,
					Which::Index => &mut aux.files,
					Which::Leaves => &mut aux.mine,
					Which::Rules => &mut aux.rules,
				};
				if let Some(sheet) = small.sheet(secs) {
					out.file(Job::Write(which, sheet));
				}
			}
			if let Some(batch) = aux.stamps.batch() {
				out.file(Job::Stamps(batch));
			}
			for whole in aux.whole.drain(..) {
				out.file(Job::Name(whole));
			}
			aux.files.gone(&mut self.gone.files);
		}
		if let Some(path) = self.sync.gone() {
			self.gone.files.push(Gone::At(path));
		}
		if !self.gone.files.is_empty()
			&& let Some(empty) = self.removing.take()
		{
			let gone = std::mem::replace(&mut self.gone, empty);
			out.file(Job::Remove(gone));
		}
	}

	/// The files thread has done what it was given: what came of it.
	fn filed(&mut self, filed: Filed, out: &mut impl Out) {
		match filed {
			Filed::Wrote(which, sheet, wrote) => {
				if let Err(error) = &wrote {
					out.log(format_args!("{which} couldn't be written: {error}"));
				}
				if let Some(aux) = &mut self.aux {
					let small: &mut dyn Small = match which {
						Which::Refused => &mut aux.files.refused,
						Which::Index => &mut aux.files,
						Which::Leaves => &mut aux.mine,
						Which::Rules => &mut aux.rules,
					};
					small.page_mut().back(sheet, wrote, self.secs);
				}
			}
			Filed::Stamped(stamps) => {
				for (stamp, wrote) in &stamps {
					let (hash, height) = (Hex(&stamp.hash), stamp.block.1);
					match wrote {
						Ok(()) => out.log(format_args!("Stamped {hash} in block {height}")),
						Err(e) => out.log(format_args!("The stamp of {hash}: {e}")),
					}
				}
				if let Some(aux) = &mut self.aux {
					aux.stamps.wrote(&stamps);
				}
			}
			Filed::Named(hash, names, named) => {
				if let Some(aux) = &mut self.aux {
					file_named(aux, &hash, (names, named), out);
				}
			}
			Filed::Removed(empty) => self.removing = Some(empty),
		}
	}

	/// After anything is done: the first read or write that failed, if one
	/// did.
	fn after(&mut self) -> Result<(), Error> {
		self.failed.take().map_or(Ok(()), Err)
	}

	/// Looks at how the blocks of the chain we go by come, and at whether to mine: as
	/// it's polled, and after what changes that.
	fn look(&mut self) {
		let along = self.along();
		let which = self.sync.tip().map(|_| self.sync.which());
		if which != self.coming.which {
			(self.coming.which, self.coming.since) = (which, self.now);
			(self.coming.along, self.coming.at) = (along, None);
		}
		if along > self.coming.along {
			(self.coming.along, self.coming.at) = (along, Some(self.now));
			let work = self.work_along(along);
			if work > self.coming.most {
				(self.coming.most, self.coming.more) = (work, Some(self.now));
			}
		}
		let since = self.coming.at.unwrap_or(self.coming.since);
		let tip = self.known.tip().height;
		self.stalled = which.is_some()
			&& self.now >= since + STALL
			&& self.may_go_beside()
			&& self.here() == tip;
		// (As a block's applied, or undone, one or the other of the first two isn't so.)
		let mines =
			self.may_go_beside() && self.here() == tip && (self.is_in_reach() || !self.is_coming());
		if mines != self.mines {
			self.mines = mines;
			self.moves += 1;
		}
	}

	/// Whether blocks of a chain we go by have come within the last minute, that none had
	/// here before.
	fn is_coming(&self) -> bool {
		self.coming.more.is_some_and(|at| self.now < at + STALL)
	}

	/// Our tip has moved.
	fn moved(&mut self) {
		self.moves += 1;
		self.coming.most = Work::default();
	}

	/// How far the blocks of the chain we go by are here, each after the one before,
	/// from where it's the store's too: at which height the last is.
	fn along(&mut self) -> u32 {
		let mut at = self.base();
		while self.held_at(at + 1).is_some() {
			at += 1;
		}
		at
	}

	/// The height of the last block we have: the store's tip's, or that of the last that's
	/// held of those after it, if the chain we go by goes on from there.
	fn here(&mut self) -> u32 {
		let tip = self.known.tip().height;
		match self.base() == tip {
			true => self.along(),
			false => tip,
		}
	}

	/// The header of that block.
	fn header_here(&mut self) -> Option<Header> {
		let here = self.here();
		match here == self.known.tip().height {
			true => Some(*self.known.tip()),
			false => self.ours(here),
		}
	}

	/// The work of a chain that ends with a block after that one.
	fn work_after(&mut self) -> Work {
		let here = self.here();
		let work = self.with_ours_to(Some(here), |_, ours| ours.work_to(here));
		let adds = self.header_here().map(|header| self.known.adds(&header));
		work.with(&adds.unwrap_or_default())
	}

	/// Whether a block after the last we have would make as much work as the chain we go
	/// by has: so whichever is here first is as good. (With no such chain, it does.)
	fn is_in_reach(&mut self) -> bool {
		let Some(theirs) = self.sync.work() else {
			return true;
		};
		self.work_after() >= theirs
	}

	/// Whether a block can be put after the last we have, beside the chain we go by, as
	/// far as that chain's way goes: not as a state is taken, nor as our blocks are
	/// undone to go over to it, nor while another beside it is applied.
	fn may_go_beside(&mut self) -> bool {
		if self.taking.is_on() || self.stateless() || self.undone > 0 {
			return false;
		}
		match self.doing {
			Some(id) => {
				let next = self.base() + 1;
				self.ours(next).is_some_and(|next| next.id() == id)
			}
			None => self.store.is_some() || self.tidying,
		}
	}

	/// Whether a header after the last block we have, beside the chain we go by, is one to
	/// fetch the block of: if it makes as much work, or if that chain's blocks have
	/// stopped. Not while they come: a node far behind would be sent blocks after an old
	/// tip, cheap to make.
	fn wants_beside(&mut self) -> bool {
		self.may_go_beside() && !self.parts_too_deep() && (self.stalled || self.is_in_reach())
	}

	/// Whether `header` is after the last block we have.
	fn is_after_here(&mut self, header: &Header) -> bool {
		header.height == self.here() + 1
			&& (self.header_here()).is_some_and(|here| here.id() == header.before)
	}

	/// `header`, checked, is after the last block we have, beside the chain we go by: its
	/// block is wanted. If there's no place for it, the oldest gives way.
	fn add_beside(&mut self, header: Header, fetch: &mut Fetch) {
		let id = header.id();
		if self.beside.iter().any(|b| b.live && b.id == id) {
			return;
		}
		let free = |&b: &usize| (self.beside[b].live, self.beside[b].order);
		let b = (0..BESIDE).min_by_key(free).expect("a place");
		if self.beside[b].live {
			self.let_beside_go(b, fetch);
		}
		self.besides += 1;
		self.beside[b] = Beside {
			live: true,
			header,
			id,
			asked: false,
			order: self.besides,
		};
	}

	/// Those that are no longer after the last block we have, or not wanted now, go, as do
	/// those with no block to them.
	fn clean_beside(&mut self, fetch: &mut Fetch) {
		let wants = self.wants_beside();
		for b in 0..BESIDE {
			let Beside {
				live,
				header,
				id,
				asked,
				..
			} = self.beside[b];
			let stays = wants && self.is_after_here(&header) && (!asked || fetch.wanted(&id));
			if live && !stays {
				self.let_beside_go(b, fetch);
			}
		}
	}

	/// The header at `b` of those beside the chain we go by goes, and its block isn't
	/// wanted; unless it's one of that chain's by now, which is wanted as that.
	fn let_beside_go(&mut self, b: usize, fetch: &mut Fetch) {
		self.beside[b].live = false;
		let Beside { header, id, .. } = self.beside[b];
		if self.ours(header.height) == Some(header) && fetch.wanted(&id) {
			fetch.want(&id, header.height);
			self.asking(id, header.height);
		}
		if !self.is_asked(&id) {
			fetch.forget(&id);
		}
	}

	/// Where the chain we go by ends: another whenever it goes on, or goes another way.
	fn end(&self) -> End {
		(self.sync.which(), self.sync.tip())
	}

	/// The header of the chain we go by at `height`, if it's that high.
	fn ours(&mut self, height: u32) -> Option<Header> {
		let header = match self.sync.from() {
			Some(from) if height >= from => self.sync.header(height),
			_ => self.known.header(height),
		};
		self.kept(header, None)
	}

	/// Whether our state isn't our tip's, so no block can go onto it: as
	/// in a node of a dev network that has only the root of the first state
	/// (see `dev`), until it takes a state at a sync point.
	fn stateless(&self) -> bool {
		self.known.state().hash != self.known.tip().state
	}

	/// The height of the last block that's both the store's and of the
	/// chain we go by: the next to fetch is after it.
	///
	/// That chain's headers here may begin far below where it parts from the store's:
	/// if it was gone over to from another that was half taken, they're both's there.
	pub(super) fn base(&mut self) -> u32 {
		let tip = self.known.tip().height;
		let Some(from) = self.sync.from().filter(|from| *from <= tip) else {
			return tip;
		};
		// The last that's known to be both's, and the first that isn't.
		let (mut both, mut parted) = (from - 1, tip + 1);
		let mut at = tip;
		while at > both {
			let store = self.known.header(at);
			let store = self.kept(store, None);
			match store.is_some() && store == self.ours(at) {
				true => both = at,
				false => parted = at,
			}
			at = both + (parted - both) / 2;
		}
		both
	}

	/// The heights of the next blocks of our chain: as many as there's room for, so
	/// that each asked for has its own as it comes. (A room is taken meanwhile by a
	/// block being applied that's no longer of our chain.)
	fn next_blocks(&mut self) -> std::ops::RangeInclusive<u32> {
		let base = self.base();
		let doing = self.doing.is_some_and(|id| {
			let next = self.ours(base + 1);
			next.is_none_or(|next| next.id() != id)
		});
		base + 1..=base + self.held.len() as u32 - u32::from(doing)
	}

	/// Whether the block `id` of our chain has come, and is held.
	fn is_held(&self, id: &Hash) -> bool {
		self.held.iter().any(|held| held.live && held.id == *id)
	}

	/// Which chain a header told of is held to: the one we go by, or that as far as
	/// there are blocks, to the height this says. That's if it's after the last of
	/// those, or if no more of them come; but not if it's one of the chain's, or after
	/// its last.
	fn held_to(&mut self, header: &Header) -> Option<u32> {
		let best = self.sync.tip()?;
		if self.ours(header.height) == Some(*header) {
			return None;
		}
		let after = header.height == best + 1
			&& (self.ours(best)).is_some_and(|best| best.id() == header.before);
		let beside = match self.is_after_here(header) {
			true => self.wants_beside(),
			false => self.stalled,
		};
		(!after && beside).then(|| self.here())
	}

	/// Where the header `id` is among those beside the chain we go by, if it's one.
	fn beside_at(&self, id: &Hash) -> Option<usize> {
		self.beside.iter().position(|b| b.live && b.id == *id)
	}

	/// The peer `peer` sent the `TIP` `tip`: told to header sync; a block
	/// of our chain that's yet to be had, or one beside it, is fetched of it too.
	fn told(&mut self, peer: usize, tip: &Tip, fetch: &mut Fetch, out: &mut impl Out) {
		let secs = self.secs;
		let header = tip.header;
		let (id, height) = (header.id(), header.height);
		let told = match self.beside_at(&id) {
			Some(_) => Told::Known,
			None => {
				let here = self.held_to(&header);
				self.with_ours_to(here, |headers, ours| headers.tip(peer, tip, secs, ours))
			}
		};
		if let Some(header) = self.told_beside.take() {
			self.add_beside(header, fetch);
		}
		self.bans(fetch, out);
		let ours = self.ours(height) == Some(header);
		fetch.is_at(peer, (&id, height), ours);
		if !matches!(told, Told::Known | Told::Extended) {
			return;
		}
		match tip.work < self.tip.work.rounded() {
			true => self.answer(peer, out),
			false => self.peers[peer].owed = false,
		}
		if self.taking.is_on() || self.parts_too_deep() || self.stateless() {
			return;
		}
		if self.next_blocks().contains(&height)
			&& !self.is_held(&id)
			&& ours
			&& fetch.offer(peer, tip)
		{
			self.asking(id, height);
		}
		if let Some(b) = self.beside_at(&id) {
			self.beside[b].asked |= fetch.offer_beside(peer, tip);
		}
	}

	/// The block `id`, at `height`, is wanted of fetching.
	fn asking(&mut self, id: Hash, height: u32) {
		let room = self.asked.len() < self.asked.capacity();
		if room && !self.is_asked(&id) {
			self.asked.push((id, height));
		}
	}

	fn is_asked(&self, id: &Hash) -> bool {
		self.asked.iter().any(|(at, _)| at == id)
	}

	/// Those header sync found told of what isn't are banned.
	fn bans(&mut self, fetch: &mut Fetch, out: &mut impl Out) {
		while let Some(peer) = self.headers.next_ban() {
			fetch.disconnect(peer);
			self.ban(peer, out);
		}
		self.log_refused(out);
		if let Some(synced) = self.headers.synced() {
			let took = self.now - synced.since.unwrap_or(self.now);
			out.log(format_args!(
				"Synced the headers of the chain to {} {}: {} above ours, in {:.1} s",
				synced.tip.height,
				Hex(&synced.tip.id()),
				synced.headers,
				took as f64 / fetch::SECOND as f64
			));
		}
	}

	/// The chain header sync last refused for parting from ours below the
	/// horizon, if it's not yet logged.
	fn log_refused(&mut self, out: &mut impl Out) {
		if let Some(tip) = self.headers.refused() {
			out.log(format_args!(
				"Refused the chain to {} {}: it parts from ours more than {} blocks below our tip",
				tip.height,
				Hex(&tip.id()),
				self.known.reorg()
			));
		}
	}

	/// Bans `peer`, as fetching has (it's gone from there).
	fn ban(&mut self, peer: usize, out: &mut impl Out) {
		out.ban(peer);
		self.headers.disconnect(peer);
		self.peers[peer].banned = true;
	}

	/// Blocks no longer of our chain, or taken, are let go: asked for, and
	/// held.
	fn clean(&mut self, fetch: &mut Fetch) {
		let base = self.base();
		let mut at = 0;
		while at < self.asked.len() {
			let (id, height) = self.asked[at];
			let ours = height > base && self.ours(height).is_some_and(|h| h.id() == id);
			if ours && fetch.wanted(&id) {
				at += 1;
				continue;
			}
			if !ours {
				fetch.forget(&id);
			}
			self.asked.swap_remove(at);
		}
		self.clean_beside(fetch);
		self.clean_held();
	}

	/// Blocks held that aren't of the next of our chain are let go.
	fn clean_held(&mut self) {
		// (One that's of our chain but isn't of the next has a room that one of those
		// needs: so it is if a block that was being undone turns out to be ours.)
		let next = self.next_blocks();
		for h in 0..self.held.len() {
			let (height, id) = (self.held[h].height, self.held[h].id);
			if !self.held[h].live || self.doing == Some(id) {
				continue;
			}
			if !next.contains(&height) || self.ours(height).is_none_or(|h| h.id() != id) {
				self.held[h].live = false;
				self.ahead.forget(&id);
			}
		}
	}

	/// The blocks of our chain after the store's, as many as can be held:
	/// none while a state is taken, nor of a chain refused, nor onto a
	/// state that isn't our tip's. And those beside it that nobody's told of since
	/// they were found to be.
	fn want_blocks(&mut self, fetch: &mut Fetch) {
		for b in (self.beside.iter_mut()).filter(|b| b.live && !b.asked) {
			b.asked = fetch.want_beside(&b.id, b.header.height);
		}
		let Some(top) = self.sync.tip() else {
			return;
		};
		if self.taking.is_on() || self.parts_too_deep() || self.stateless() {
			return;
		}
		for height in self.next_blocks().take_while(|height| *height <= top) {
			let Some(header) = self.ours(height) else {
				return;
			};
			let id = header.id();
			if !self.is_held(&id) && !fetch.wanted(&id) {
				if !fetch.want(&id, height) {
					return;
				}
				self.asking(id, height);
			}
		}
	}

	/// Our tip, as it's told, is the store's, as it is: its block is read.
	fn read_tip(&mut self) -> Result<(), Error> {
		let store = self.store.as_deref_mut().expect("the store is here");
		let header = *store.tip();
		let (next, work) = (store.state().next_position(), store.work());
		let mut block = &[][..];
		if header.height > 0 {
			block = store.block(header.height, &mut self.block)?.unwrap_or(&[]);
		}
		self.tip.is(&header, block, (next, work));
		Ok(())
	}

	/// Tells `peer`, whose tip has less work than ours, of ours: or, if it
	/// was told within `ANSWER_EVERY`, owes it that till then.
	fn answer(&mut self, peer: usize, out: &mut impl Out) {
		let now = self.now;
		let to = &mut self.peers[peer];
		if to.answered.is_some_and(|at| now < at + ANSWER_EVERY) {
			to.owed = true;
			return;
		}
		(to.answered, to.owed) = (Some(now), false);
		self.tell(peer, out);
	}

	/// The peers owed our tip whose time has come are told it. Returns when
	/// the next is due, if one's owed.
	fn answer_owed(&mut self, out: &mut impl Out) -> Option<Micros> {
		let mut next = None::<Micros>;
		for peer in 0..self.peers.len() {
			let to = self.peers[peer];
			let Some(at) = to.answered.filter(|_| to.owed) else {
				continue;
			};
			match self.now >= at + ANSWER_EVERY {
				true => self.answer(peer, out),
				false => next = Some(next.map_or(at, |next| next.min(at))),
			}
		}
		next.map(|at| at + ANSWER_EVERY)
	}

	/// Tells `peer` of our tip, if it's connected and there's one to tell.
	fn tell(&mut self, peer: usize, out: &mut impl Out) {
		let to = self.peers[peer];
		let tip = &self.tip;
		if !to.on || to.banned || tip.len == 0 {
			return;
		}
		let told = Tip {
			header: tip.header,
			len: tip.len,
			next: tip.next,
			work: tip.work.rounded(),
			hashes: &tip.hashes[..tip.count],
		};
		let len = packet::tip(to.theirs, &told, &mut self.packet);
		out.send(peer, &self.packet[..len]);
	}

	/// The block `id` came whole, `bytes`: whether it holds. The tip of a
	/// chain synced is header sync's; one of our chain is taken, if it's
	/// next, or held; any other is let go.
	fn whole(&mut self, id: &Hash, bytes: &[u8], out: &mut impl Out) -> bool {
		if let Some(holds) = self.with_ours(|headers, ours| headers.block(id, bytes, ours)) {
			return holds;
		}
		let Some(block) = block_bytes::read(bytes, &mut self.spent) else {
			return false;
		};
		let header = block.header;
		if header.id() != *id || !(self.proof)(block.proof, &self.rules.begin, &header.statement) {
			return false;
		}
		let (height, outputs) = (header.height, block.outputs.len() as u64);
		if let Some(b) = self.beside_at(id)
			&& self.ours(height) != Some(header)
		{
			self.beside[b].live = false;
			return self.beside_came((&header, id), outputs, bytes, out);
		}
		if height <= self.base() || self.ours(height) != Some(header) || self.is_held(id) {
			return true;
		}
		if let Some(next) = self.next_before(height)
			&& !header_sync::states(&header, next + outputs)
		{
			// (Who has it could have known: nobody passes such a one on.)
			self.refuse_false((height, id), out);
			return false;
		}
		// (If it isn't, it's fetched again once it may be.)
		self.hold((&header, id), outputs, bytes);
		self.look();
		self.pass_on();
		self.go_on(out);
		true
	}

	/// The block `bytes`, of the header `header` beside the chain we go by, came: whether
	/// it holds. It's taken, if it's still after the last we have; if it isn't now,
	/// it's let go, and may be told of again.
	fn beside_came(
		&mut self,
		(header, id): (&Header, &Hash),
		outputs: u64,
		bytes: &[u8],
		out: &mut impl Out,
	) -> bool {
		if !self.wants_beside() || !self.is_after_here(header) {
			return true;
		}
		let next = match self.base() == self.known.tip().height {
			true => self.next_before(header.height),
			false => Some(self.known.state().next),
		};
		if next.is_none_or(|next| !header_sync::states(header, next + outputs)) {
			self.log_false(header.height, id, out);
			self.headers.refuse_false(id);
			return false;
		}
		self.take_after((header, id), outputs, bytes, None, out);
		true
	}

	/// The block `bytes`, checked, after the last we have: it's here before what else
	/// there is at its height, so it's taken. If it makes as much work as the chain we go
	/// by has, it's that chain's last from now on, in place of what's awaited. If that has
	/// more still, whose blocks have stopped, it's taken meanwhile. `made` says it's of
	/// our own miner. False if there's no room for it, or if it can't be done now.
	fn take_after(
		&mut self,
		(header, id): (&Header, &Hash),
		outputs: u64,
		bytes: &[u8],
		made: Option<Made>,
		out: &mut impl Out,
	) -> bool {
		let work = self.work_after();
		if self.sync.work().is_some_and(|theirs| theirs > work) {
			return self.take_beside((header, id), outputs, (bytes, work), made, out);
		}
		let here = self.here();
		if self.sync.tip().is_some_and(|best| best > here) {
			let to = self.with_ours_to(Some(here), |_, ours| ours.work_to(here));
			let cut = match here > self.known.tip().height {
				true => self.sync.cut(here, to),
				false => self.sync.forget(),
			};
			self.kept(cut, ());
			self.clean_held();
		}
		// (One of another's is fetched again, if there's no room.)
		if !self.hold((header, id), outputs, bytes) && made.is_some() {
			return false;
		}
		self.with_ours_to(None, |_, ours| ours.extend(header, work));
		if let Some(made) = made {
			self.made = Some((*id, made));
		}
		self.look();
		self.pass_on();
		self.go_on(out);
		true
	}

	/// The same, of one that makes less work than the chain we go by has, which stays: the
	/// chain work is `work` with it. It's passed on, and applied, though that chain parts
	/// from ours below it: it's undone again if that chain's blocks come.
	fn take_beside(
		&mut self,
		(header, id): (&Header, &Hash),
		outputs: u64,
		(bytes, work): (&[u8], Work),
		made: Option<Made>,
		out: &mut impl Out,
	) -> bool {
		// (If one's being applied, the last we have is past the tip.)
		let idle = self.store.is_some() || self.tidying;
		if !idle || self.here() != self.known.tip().height {
			return false;
		}
		let Some(h) = self.put((header, id), outputs, bytes) else {
			return false;
		};
		if let Some(made) = made {
			self.made = Some((*id, made));
		}
		if work > self.tip.work && self.ahead.push(header, &self.held[h].block) {
			let next = self.known.state().next + outputs;
			self.tip.is(header, &self.held[h].block, (next, work));
			self.told_at = None;
		}
		self.order_take(h, out);
		true
	}

	/// The block `bytes` of our chain, whose header is `header` and its id `id`, and
	/// which makes `outputs` outputs, is held till it's applied. False if it's not one
	/// of the next, whose rooms those are; or if there's none yet.
	fn hold(&mut self, (header, id): (&Header, &Hash), outputs: u64, bytes: &[u8]) -> bool {
		self.next_blocks().contains(&header.height)
			&& self.put((header, id), outputs, bytes).is_some()
	}

	/// The block `bytes` in a room for those that are held, if one is free: which.
	fn put(&mut self, (header, id): (&Header, &Hash), outputs: u64, bytes: &[u8]) -> Option<usize> {
		for (h, held) in self.held.iter_mut().enumerate() {
			// (Not one that somebody is copying still.)
			let Some(block) = Arc::get_mut(&mut held.block).filter(|_| !held.live) else {
				continue;
			};
			block.clear();
			block.extend_from_slice(bytes);
			(held.live, held.outputs) = (true, outputs);
			(held.height, held.id) = (header.height, *id);
			return Some(h);
		}
		None
	}

	/// The room the block of our chain at `height` is held in, if it is.
	fn held_at(&mut self, height: u32) -> Option<usize> {
		let id = self.ours(height)?.id();
		self.held.iter().position(|held| held.live && held.id == id)
	}

	/// The position the next output takes before the block of our chain at `height`:
	/// if our chain goes on from the store's tip, and all between is held.
	fn next_before(&mut self, height: u32) -> Option<u64> {
		let base = self.base();
		if base != self.known.tip().height {
			return None;
		}
		let mut next = self.known.state().next;
		for between in base + 1..height {
			let h = self.held_at(between)?;
			next += self.held[h].outputs;
		}
		Some(next)
	}

	/// The last block of our chain is our tip from now on, as it's told, if it goes on
	/// from the store's and all between is here: before it's applied. That takes
	/// seconds, which each node on a block's way would add. (Of a chain that's gone over
	/// to, that's once our blocks that aren't its are undone.)
	///
	/// By now its header's work has been checked, at the target our chain has there;
	/// it's that header's block; and the chain's proof in it is one. So nobody has us
	/// send on what didn't cost a whole block's work. Whether it does to the state what
	/// its header says isn't known yet. If it doesn't, each node finds that out by
	/// itself, and bans nobody for it.
	fn pass_on(&mut self) {
		let tip = *self.known.tip();
		let Some(top) = self.sync.tip().filter(|top| *top > tip.height) else {
			return;
		};
		if top - tip.height > store::AHEAD as u32
			|| self.next_before(top).is_none()
			|| self.held_at(top).is_none()
		{
			return;
		}
		let (mut next, mut work, mut last) = (self.known.state().next, self.known.work(), tip);
		let mut room = None;
		for height in tip.height + 1..=top {
			let (Some(header), Some(h)) = (self.ours(height), self.held_at(height)) else {
				break;
			};
			let after = next + self.held[h].outputs;
			// (Of one that came before the one it goes on from, that wasn't known yet.)
			let states = header_sync::states(&header, after);
			if !states || !self.ahead.push(&header, &self.held[h].block) {
				break;
			}
			work = work.with(&self.known.adds(&last));
			(next, last, room) = (after, header, Some(h));
		}
		if let Some(h) = room.filter(|_| work > self.tip.work) {
			self.tip.is(&last, &self.held[h].block, (next, work));
			self.told_at = None;
		}
	}

	/// Has the chain thread do what's next, if it has nothing to do: take the block of
	/// our chain after the last that's the store's too, if it's here. The store's
	/// blocks after that one are undone first, one at a time.
	fn go_on(&mut self, out: &mut impl Out) {
		if self.store.is_none() || self.taking.is_on() {
			return;
		}
		let (base, tip) = (self.base(), self.known.tip().height);
		if self.undone > 0 && base == tip {
			out.log(format_args!(
				"Undid {} blocks, to {tip}: to go over to a chain of more work",
				std::mem::take(&mut self.undone)
			));
		}
		let Some(h) = self.held_at(base + 1) else {
			return;
		};
		let undo = (tip - base) as usize;
		if undo > self.known.state().undoable {
			// Parts deeper than can be undone now (`parts_too_deep`): let
			// go, as the chain is.
			return;
		}
		if undo == 0 {
			return self.order_take(h, out);
		}
		if self.undone == 0 && !self.is_worth_undoing() {
			return;
		}
		self.tidied = false;
		self.order(Task::Undo, out);
	}

	/// Has the chain thread apply the block held in room `h`, which is after the tip: once
	/// it's done with what it's tidying, if it's at that.
	fn order_take(&mut self, h: usize, out: &mut impl Out) {
		self.doing = Some(self.held[h].id);
		if self.tidying {
			return;
		}
		self.tidied = false;
		let task = Task::Take {
			block: Arc::clone(&self.held[h].block),
			secs: self.secs,
		};
		self.order(task, out);
	}

	/// Whether so much of the chain we go by is here that our blocks beside it can be
	/// undone for it: more work than they are, or all there's room for. Else whoever told
	/// of a chain, and gave only its first block, would have us undo ours for less.
	fn is_worth_undoing(&mut self) -> bool {
		let along = self.along();
		if Some(along) == self.sync.tip() || along == *self.next_blocks().end() {
			return true;
		}
		self.work_along(along) > self.known.work()
	}

	/// The work of the chain we go by to its block at `along`, which is here, as are all
	/// those before it from where it's the store's too.
	fn work_along(&mut self, along: u32) -> Work {
		let base = self.base();
		let work = self.known.work_to(base).map(Option::unwrap_or_default);
		let mut work = self.kept(work, Work::default());
		for before in base..along {
			let adds = self.ours(before).map(|before| self.known.adds(&before));
			work = work.with(&adds.unwrap_or_default());
		}
		work
	}

	/// The tip's block has been undone.
	fn undone(&mut self) {
		self.undone += 1;
		self.moved();
	}

	/// The block held in room `h` has been applied, which took so long: it's the store's
	/// tip.
	fn taken(&mut self, h: usize, took: Duration, out: &mut impl Out) -> Result<(), Error> {
		let header = *self.known.tip();
		self.moved();
		self.held[h].live = false;
		let (id, outputs) = (self.held[h].id, self.held[h].outputs);
		let bytes = &self.held[h].block[..];
		let len = bytes.len();
		// (The chain may be another by now, whose first is yet to be taken.)
		if self.base() == header.height {
			self.sync.check(&self.known)?;
		} else if self.sync.work() <= Some(self.known.work()) {
			// One that was taken beside it: as good as it, and here.
			self.sync.forget()?;
		}
		match self.made.take_if(|(made, _)| *made == id) {
			Some((_, made)) => {
				self.mined_aux(&header, out);
				out.log(format_args!(
					"Mined block {} {}: {outputs} outputs, {len} bytes, proven in {:.1} s, worked in {} ms, applied in {:.3} s",
					header.height,
					Hex(&id),
					made.proven.as_secs_f64(),
					made.worked.as_millis(),
					took.as_secs_f64()
				));
			}
			None => out.log(format_args!(
				"Took block {} {} ({len} bytes), applied in {:.3} s",
				header.height,
				Hex(&id),
				took.as_secs_f64()
			)),
		}
		if self.is_to_tell() {
			let (next, work) = (self.known.state().next, self.known.work());
			self.tip.is(&header, &self.held[h].block, (next, work));
			self.told_at = None;
		}
		Ok(())
	}

	/// Whether the store's tip, which has moved, is to be told in place of what is: not
	/// if it has been; nor while it has less work than what's told, as that comes after
	/// it, or it's on the way to a chain of more work.
	fn is_to_tell(&mut self) -> bool {
		self.tip.header != *self.known.tip()
			&& (self.sync.tip().is_none() || self.known.work() > self.tip.work)
	}

	/// The block held in room `h` isn't one, which was found as it was to be applied:
	/// the chain through it is let go, if it's the one we go by.
	fn refused(&mut self, refused: Refused, h: usize, out: &mut impl Out) -> Result<(), Error> {
		self.held[h].live = false;
		self.ahead.clear();
		let (id, height) = (self.held[h].id, self.held[h].height);
		let ours = self.ours(height).is_some_and(|ours| ours.id() == id);
		if self.made.take_if(|(made, _)| *made == id).is_some() {
			self.refused_ours(refused, out);
		}
		match refused {
			// (Not its sender's doing: every copy of the block is the same.)
			Refused::Change | Refused::Statement if ours => {
				self.refuse_false((height, &id), out);
			}
			Refused::Change | Refused::Statement => {
				self.log_false(height, &id, out);
				self.headers.refuse_false(&id);
			}
			_ => out.log(format_args!("A block of the chain isn't one: {refused:?}")),
		}
		if ours {
			self.sync.forget()?;
		}
		if self.tip.header != *self.known.tip() {
			self.read_tip()?;
			self.told_at = None;
		}
		Ok(())
	}

	/// The block `id`, of our chain at `height`, doesn't do what its header says: so
	/// that's false, as is any chain through it. Ours is let go, and isn't fetched again.
	fn refuse_false(&mut self, (height, id): (u32, &Hash), out: &mut impl Out) {
		self.log_false(height, id, out);
		self.headers.refuse_false(id);
		if let Some(best) = self.sync.tip() {
			let tip = self.sync.header(best);
			if let Some(tip) = self.kept(tip, None) {
				self.headers.refuse_false(&tip.id());
			}
		}
		let forgot = self.sync.forget();
		self.kept(forgot, ());
	}

	fn log_false(&self, height: u32, id: &Hash, out: &mut impl Out) {
		out.log(format_args!(
			"Refused block {height} {}: it doesn't do what its header says, so neither it nor a chain through it is taken",
			Hex(id)
		));
	}

	/// A block mined here isn't one: no more is to be.
	fn refused_ours(&mut self, refused: Refused, out: &mut impl Out) {
		self.unmade = true;
		out.log(format_args!(
			"A block this node made isn't one: {refused:?}"
		));
	}

	/// Whether the block `bytes`, after the tip, holds in all but what it does to the
	/// state: its header, and how many outputs it makes; or why it doesn't.
	fn check(&mut self, bytes: &[u8]) -> Result<Result<(Header, u64), Refused>, Error> {
		let mut times = [0; MEDIAN];
		let known = self.known.times(&mut times)?;
		let tip = After {
			header: *self.known.tip(),
			times: &times[..known],
			next: self.known.state().next,
		};
		let (rules, spent, proof) = (&self.rules, &mut self.spent, &mut self.proof);
		let checked = block_check::check(rules, &tip, self.secs, bytes, spent, proof);
		Ok(checked.map(|checked| (checked.header, checked.outputs.len() as u64)))
	}
}

/// What fetching acts on, with what the keeper does to the world.
struct Acting<'a, P, O> {
	world: &'a mut World<P>,
	out: &'a mut O,
}

impl<P: FnMut(&[u8], &Hash, &Hash) -> bool, O: Out> fetch::Net for Acting<'_, P, O> {
	fn send(&mut self, peer: usize, packet: &[u8]) {
		self.out.send(peer, packet);
	}

	fn ban(&mut self, peer: usize) {
		self.world.ban(peer, self.out);
	}

	fn whole(&mut self, id: &Hash, block: &[u8]) -> bool {
		self.world.whole(id, block, self.out)
	}

	fn gave_block(&mut self, peer: usize) {
		self.out.gave(peer, Gave::Block);
	}

	fn batch(&mut self, tip: &Hash, first: u32, headers: &[u8]) -> Batch {
		if self.world.taking.is_swapping() {
			// (They may be the last of a chain, which goes in `sync.dat` then.)
			return Batch::Wait;
		}
		(self.world).with_ours(|sync, ours| sync.batch(tip, first, headers, ours))
	}

	fn has_room(&self, unit: crate::state_unit::Unit, head: &[u8]) -> bool {
		self.world.taking.has_room(unit, head)
	}

	fn unit(
		&mut self,
		point: &Hash,
		unit: crate::state_unit::Unit,
		bytes: &[u8],
		from: Option<fetch::Who>,
	) -> bool {
		self.world.unit_came(point, unit, bytes, from)
	}

	fn piece(&mut self, id: &Hash, asked: packet::Asked, bytes: &[u8]) -> bool {
		self.world.aux_came(id, asked, bytes, self.out)
	}
}

/// Takes `get` on at `now`, with `fetch`: from what's held first. What's next:
/// to wait, or that it's ended.
fn drive(
	get: &mut Get,
	(kept, answer): (&mut Kept, &mut aux_tree::Answer),
	(now, fetch): (Micros, &mut Fetch),
	out: &mut impl Out,
) -> Next {
	// What's held already isn't asked for: of this block, or of any with
	// the same subtree there.
	while let Some((at, hash)) = get.want() {
		match kept.take(&get.id, at, &hash, answer) {
			Ok(true) if answer.check(at, &hash) => get.had(at, hash, answer),
			Ok(_) => get.hasnt(at),
			Err(e) => {
				out.log(format_args!("Aux leaves: {e}"));
				get.hasnt(at);
			}
		}
	}
	get.next(now, fetch)
}

/// The fetch of the block `wanted`, under those of its positions that are our
/// rules' still, of those first that say they have them: none if it isn't our
/// chain's any more, or there's nothing to fetch.
fn begin_leaves(
	aux: &mut Aux,
	known: &Known<File>,
	wanted: &mut LeavesWanted,
	fetch: &mut Fetch,
) -> Result<Option<Get>, Error> {
	let (id, height) = wanted.block;
	let Some(header) = known.header(height)?.filter(|header| header.id() == id) else {
		return Ok(None);
	};
	let rules = (wanted.under.iter().flatten())
		.filter_map(|&at| aux.rules.all().find(|rule| rule.at == at))
		// A block's stamps are held together: once.
		.filter(|rule| rule.at != BRANCH || !aux.kept.has_stamps(&id, rule.until(height)));
	let (mut unders, mut ats) = (PerRule::new(Under::NONE), PerRule::new(Position::ROOT));
	for rule in rules {
		unders.push(Under::new(rule.at, rule.max));
		ats.push(rule.at);
	}
	if unders.is_empty() {
		return Ok(None);
	}
	let most = aux.point_out(&id, (&id, &ats), false, (&mut wanted.tries, fetch));
	let (room, block) = (aux.room_for_leaves(), (id, height));
	Ok(Some(Get::under(room, block, header.aux, &unders, most)))
}

/// What `get` took of `unders` is held, each answer as long as the rule keeps it
/// longest that has any of it; and that the block's stamps are all here, if they're
/// among those done.
fn hold_leaves(
	kept: &mut Kept,
	rules: &FollowRules,
	get: &Get,
	unders: &[Under],
	out: &mut impl Out,
) {
	let until = |under: &Under| {
		let rule = rules.all().find(|rule| rule.at == under.at);
		rule.map(|rule| rule.until(get.height))
	};
	let all_of = |under: &&Under| !get.left().iter().any(|left| left.at == under.at);
	let stamps = (unders.iter().filter(all_of)).find(|under| under.at == BRANCH);
	let stamps = stamps.and_then(until).unwrap_or(0);
	let to = |at: Position| {
		let over = unders.iter().filter(|under| under.at.overlaps(at));
		over.filter_map(until).max()
	};
	if let Err(e) = kept.put_to((&get.id, get.height), Why::Followed, to, &get.taken, stamps) {
		out.log(format_args!("Aux leaves: {e}"));
	}
}

/// Tells that the leaves of the block at `height` under `ended` were fetched: in one
/// line, but for those with more than their rule's max.
fn followed_leaves(height: u32, ended: &[Under], out: &mut impl Out) {
	for under in ended.iter().filter(|under| under.over) {
		out.log(format_args!(
			"Stopped fetching the aux leaves of block {height} under ({}, {}) at the rule's max: {} leaves, {} bytes",
			under.at.depth, under.at.index, under.leaves, under.spent
		));
	}
	let mut whole = PerRule::new(Under::NONE);
	for under in ended.iter().filter(|under| !under.over && under.leaves > 0) {
		whole.push(*under);
	}
	if !whole.is_empty() {
		out.log(format_args!(
			"Fetched the aux leaves of block {height} under {}, followed: {} leaves",
			Places(&whole),
			whole.iter().map(|under| under.leaves).sum::<usize>()
		));
	}
}

/// Where they are, for a line of the log: the first's position, and how many more.
struct Places<'a>(&'a [Under]);

impl std::fmt::Display for Places<'_> {
	fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
		let [first, others @ ..] = self.0 else {
			return Ok(());
		};
		write!(f, "({}, {})", first.at.depth, first.at.index)?;
		match others.len() {
			0 => Ok(()),
			more => write!(f, " and {more} more"),
		}
	}
}

/// The files that the leaves of the block `id` at `height` name which came under `under`, if
/// a rule follows that with files: those held, held for it too; the rest queued, in what's
/// left of its budget. Whether any is to come.
fn queue_files(
	aux: &mut Aux,
	(id, height): (&Hash, u32),
	under: &Under,
	now: Micros,
	out: &mut impl Out,
) -> bool {
	let at = under.at;
	let Some(&rule) = aux.rules.all().find(|rule| rule.at == at) else {
		return false;
	};
	if !rule.files || under.leaves == 0 {
		return false;
	}
	// (One of zeros names none: it's how a miner may leave a place empty.)
	let mut leaves = [Leaf::NONE; aux_node::FILES_A_BLOCK];
	let count = aux
		.kept
		.first_leaves(id, at, &mut leaves)
		.unwrap_or_else(|e| {
			out.log(format_args!("Aux leaves: {e}"));
			0
		});
	let (mut to_come, mut any) = (false, false);
	let next = aux.files_due(id, at, now);
	let until = rule.until(height);
	let mut max = rule.max.saturating_sub(under.spent);
	for (nth, leaf) in leaves[..count].iter().enumerate() {
		// (We don't wait for one the operator refused, so we say that none is to come.)
		if aux.files.refused.has(&leaf.value) {
			continue;
		}
		match aux.files.get(&leaf.value).map(|held| held.len) {
			Some(len) => {
				(aux.files).hold(&leaf.value, aux_file::Why::Followed, until);
				max = max.saturating_sub(len);
				aux.spent_on((id, at), len);
				any = true;
			}
			None => {
				aux.queue_file(aux_node::FileWanted {
					hash: leaf.value,
					block: (*id, height),
					rule: at,
					nth,
					until,
					max,
					tries: aux_node::Tries {
						next,
						..Default::default()
					},
				});
				to_come = true;
			}
		}
	}
	if to_come {
		aux.to_tell(id, at, any);
	}
	to_come
}

/// Has the stamp of each once leaf written that's in a block and has none, and
/// lets go of those no reorg undoes: at each tip, so one a crash kept from
/// being written, or that couldn't be, is made then. Allocates only if there are any.
fn write_stamps(aux: &mut Aux, tip: u32, out: &mut impl Out) {
	let went: Vec<(Hash, crate::aux_own::Went)> = (aux.mine.leaves().iter())
		.filter_map(|own| Some((own.value, own.went?)))
		.collect();
	if went.is_empty() {
		return;
	}
	for (hash, went) in &went {
		if aux.stamps.is_kept(hash, &went.id) {
			continue;
		}
		match aux.kept.proof(&went.id, went.at) {
			Ok(Some((value, beside))) if value == *hash => aux.stamps.keep(Stamp {
				hash: *hash,
				block: (went.id, went.height),
				paths: vec![(went.at, beside)],
			}),
			Ok(_) => {}
			Err(e) => out.log(format_args!("The stamp of {}: {e}", Hex(hash))),
		}
	}
	let horizon = tip.saturating_sub(crate::state::MAX_REORG as u32);
	let stamps = &aux.stamps;
	let gone = (aux.mine).settle(horizon, |hash| stamps.get(hash).is_some());
	gone.iter().for_each(|hash| aux.stamps.settled(hash));
}

/// The next block, down from the last few, to be looked at for the rules that go back so
/// far ([`crate::aux_follow::Rule::back`]): once there's nothing in [`Aux::queue`] to
/// fetch.
fn leaves_before(aux: &mut Aux, known: &Known<File>, tip: u32) -> Option<LeavesWanted> {
	if !aux.may_look_back() {
		return None;
	}
	while let Some(height) = aux.back {
		let mut wanted = LeavesWanted::from_before(([0; 32], height));
		let rules = (aux.rules.all()).filter(|rule| height + rule.back() > tip);
		for (under, rule) in wanted.under.iter_mut().zip(rules) {
			*under = Some(rule.at);
		}
		if height == 0 || wanted.under[0].is_none() {
			break;
		}
		aux.back = Some(height - 1);
		if let Ok(Some(header)) = known.header(height)
			&& header.aux != [0; 32]
		{
			wanted.block.0 = header.id();
			return Some(wanted);
		}
	}
	aux.back = None;
	None
}

/// Has the stamps written that were sent with the wallet's payments, that are in a block
/// that could be undone still, whose leaves are here; and has those looked
/// for that aren't. Undone, a payment waits for a block again, and its
/// stamp with it. Allocates only for those not written yet.
///
/// The wallet follows the chain by itself: where it told last which block has each, our
/// chain may be another by now, or not be there yet. Then it's looked at again once it
/// has told that anew, or our tip moves.
fn sent_stamps(aux: &mut Aux, known: &Known<File>, tip: u32, out: &mut impl Out) {
	aux.sent_new = false;
	let (height, id) = aux.sent.at;
	let its = known.header(height).ok().flatten();
	if its.is_none_or(|header| header.id() != id) {
		return;
	}
	let horizon = tip.saturating_sub(crate::state::MAX_REORG as u32);
	for at in 0..aux.sent.all.len() {
		let sent = aux.sent.all[at];
		let Stage::Confirmed(height) = sent.stage else {
			continue;
		};
		let height = height as u32;
		if height <= horizon && height != 0 {
			continue;
		}
		let Ok(Some(header)) = known.header(height) else {
			continue;
		};
		let (id, hash) = (header.id(), sent.hash);
		if aux.stamps.is_kept(&hash, &id) || aux.left_out.contains(&(id, hash)) {
			continue;
		}
		let proof = match aux.kept.leaf_of(&id, &hash) {
			Ok(Some(at)) => aux.kept.proof(&id, at).map(|proof| (at, proof)),
			Ok(None) if header.aux == [0; 32] || aux.kept.has_stamps(&id, 1) => {
				out.log(format_args!(
					"Block {height} took the payment for the stamp of {} without it",
					Hex(&hash)
				));
				aux.left_out.push((id, hash));
				continue;
			}
			Ok(None) => {
				// (By a rule for more than them, if there's one.)
				if let Some(at) = aux.rules.over(BRANCH).map(|rule| rule.at) {
					aux.queue((&id, height), at);
				}
				continue;
			}
			Err(e) => Err(e),
		};
		match proof {
			Ok((at, Some((_, beside)))) => aux.stamps.keep(Stamp {
				hash,
				block: (id, height),
				paths: vec![(at, beside)],
			}),
			Ok(_) => {}
			Err(e) => out.log(format_args!("The stamp of {}: {e}", Hex(&hash))),
		}
	}
}

/// Asks a peer who follows what we do, if fewer than enough of our peers
/// follow one of our rules' subtrees: one at a time, then all again later,
/// and later still while it comes to nothing. When to look again, if there
/// are rules. Allocates nothing.
fn find_followers(
	aux: &mut Aux,
	peers: &[Peer],
	buffer: &mut [u8; MAX_PACKET_SIZE],
	now: Micros,
	out: &mut impl Out,
) -> Option<Micros> {
	aux.rules.all().next()?;
	// Not at once: peers just connected are saying what they follow.
	let at = *aux.finding.at.get_or_insert(now + aux_node::FIND_NEXT);
	if now < at {
		return Some(at);
	}
	let on = |peer: usize| peers[peer].on && !peers[peer].banned;
	let few = |at: &Position| {
		let following = (0..peers.len()).filter(|&peer| on(peer) && aux.follows_over(peer, *at));
		following.count() < aux_node::ENOUGH
	};
	let next = match aux.rules.all().map(|rule| rule.at).find(few) {
		None => {
			aux.finding.again = aux_node::FIND_AGAIN;
			now + aux_node::FIND_AGAIN
		}
		Some(target) => match (aux.finding.next..peers.len()).find(|&peer| on(peer)) {
			Some(peer) => {
				let len = packet::get_followers(peers[peer].theirs, target, buffer);
				out.send(peer, &buffer[..len]);
				aux.finding.asked = Some((peer, target));
				aux.finding.next = peer + 1;
				now + aux_node::FIND_NEXT
			}
			None if aux.finding.next == 0 => now + aux_node::FIND_NEXT,
			None => {
				aux.finding.next = 0;
				let wait = aux.finding.again;
				aux.finding.again = (2 * wait).min(aux_node::FIND_MOST);
				now + wait
			}
		},
	};
	aux.finding.at = Some(next);
	Some(next)
}

/// Begins fetching the file `hash`, of at most `max` bytes, as the operator
/// asked: what came of it. Allocates.
fn begin_file(aux: &mut Aux, hash: &Hash, max: u64) -> FileFetching {
	if aux.files.refused.has(hash) {
		return FileFetching::Refused;
	}
	if let Some(get) = &aux.file_get {
		return FileFetching::Busy(get.hash);
	}
	if aux.files.hold(hash, aux_file::Why::Fetched, 0) {
		return FileFetching::Held;
	}
	let followed = aux.file_follow.as_ref().map(|(get, _)| get.hash);
	if followed == Some(*hash) {
		return FileFetching::Busy(*hash);
	}
	let get = FileGet::new(aux.files.dir(), hash, max, aux_node::FILE_ROUNDS);
	aux.file_get = Some(get);
	FileFetching::Begun
}

/// The leaves under `at` of the block `id` at `height` are held, fetched
/// with `files`: if there's one, begins fetching the file it names, of at
/// most `max` bytes. Allocates.
fn get_named(
	aux: &mut Aux,
	(id, height): (&Hash, u32),
	at: Position,
	max: u64,
	out: &mut impl Out,
) {
	let mut leaves = match aux.kept.leaves(id) {
		Ok(leaves) => leaves,
		Err(e) => {
			out.log(format_args!("Aux leaves: {e}"));
			return;
		}
	};
	leaves.retain(|leaf| at.contains(leaf.at));
	let place = format!("Block {height}'s leaf under ({}, {})", at.depth, at.index);
	let [leaf] = leaves[..] else {
		out.log(format_args!(
			"No file fetched: block {height} has {} leaves under ({}, {}), not one",
			leaves.len(),
			at.depth,
			at.index
		));
		return;
	};
	if leaf.value == [0; 32] {
		out.log(format_args!("{place} is zeros: it names no file"));
		return;
	}
	let hex = Hex(&leaf.value);
	match begin_file(aux, &leaf.value, max) {
		FileFetching::Begun => out.log(format_args!("{place} names file {hex}: fetching it")),
		FileFetching::Held => {
			out.log(format_args!("{place} names file {hex}: held already"));
		}
		FileFetching::Refused => {
			out.log(format_args!("{place} names file {hex}: it's refused"));
		}
		_ => out.log(format_args!(
			"{place} names file {hex}: a file's being fetched, so 'file get' it after"
		)),
	}
}

/// A file fetched couldn't be written: `wanted`, if it was under a rule. Then that waits,
/// and the others, for a while: a line is told, and not one for each.
fn file_failed(aux: &mut Aux, e: &Error, wanted: Option<aux_node::FileWanted>, out: &mut impl Out) {
	match wanted {
		None => out.log(format_args!("Aux files: {e}")),
		Some(wanted) => {
			aux.couldnt_write(wanted);
			out.log(format_args!(
				"Aux files: {e}: none is fetched for {} minutes, under the rules",
				aux_node::PAUSE / (60 * fetch::SECOND)
			));
		}
	}
}

/// The file `hash` that was fetched is named as one held, or can't be: it's held for who
/// asked for it.
fn file_named(
	aux: &mut Aux,
	hash: &Hash,
	(names, named): (Names, Result<(), Error>),
	out: &mut impl Out,
) {
	let is = |get: &FileGet| get.is_naming() && get.hash == *hash;
	// The operator refused it meanwhile: it's removed, and the next is begun.
	if aux.files.refused.has(hash) {
		let _ = aux.files.adopt(hash, aux_file::Why::Fetched, 0);
		drop(aux.file_get.take_if(|get| is(get)));
		if let Some((get, _)) = aux.file_follow.take_if(|(get, _)| is(get)) {
			aux.is_named(get, names);
		}
		return;
	}
	if let Some(get) = aux.file_get.take_if(|get| is(get)) {
		let len = get.len.unwrap_or(0);
		match named.and_then(|()| aux.files.adopt(hash, aux_file::Why::Fetched, 0)) {
			Ok(()) => out.log(format_args!("Fetched file {}: {len} bytes", Hex(hash))),
			Err(e) => out.log(format_args!("Aux files: {e}")),
		}
	} else if let Some((get, wanted)) = aux.file_follow.take_if(|(get, _)| is(get)) {
		let (len, height) = (get.len.unwrap_or(0), wanted.block.1);
		let (why, until) = (aux_file::Why::Followed, wanted.until);
		aux.spent_on((&wanted.block.0, wanted.rule), len);
		match named.and_then(|()| aux.files.adopt(hash, why, until)) {
			Ok(()) => out.log(format_args!(
				"Fetched file {}, named in block {height}'s aux leaves, followed: {len} bytes",
				Hex(hash)
			)),
			Err(e) => file_failed(aux, &e, Some(wanted), out),
		}
		let held = aux.files.get(hash).is_some();
		aux.to_tell(&wanted.block.0, wanted.rule, held);
		aux.is_named(get, names);
	}
}

/// The file fetches taken on, the operator's and the rules', and those
/// done given to be named as held: when they're next to be looked at.
fn drive_files(
	aux: &mut Aux,
	now: Micros,
	fetch: &mut Fetch,
	out: &mut impl Out,
) -> Option<Micros> {
	let mut wake = None;
	if let Some(get) = &mut aux.file_get {
		let (hash, max) = (get.hash, get.max);
		match get.next(now, fetch) {
			aux_file::Next::Wait(at) => wake = Some(at),
			aux_file::Next::Done => aux.whole.push(get.whole()),
			aux_file::Next::TooBig(len) => {
				out.log(format_args!(
					"Skipped file {}: {len} bytes, more than the most asked for, {max}",
					Hex(&hash)
				));
				let get = aux.file_get.take().expect("one");
				aux.let_go(get);
			}
			aux_file::Next::GivenUp => {
				out.log(format_args!(
					"Gave up fetching file {}: no peer has it",
					Hex(&hash)
				));
				let get = aux.file_get.take().expect("one");
				aux.let_go(get);
			}
		}
	}
	if std::mem::take(&mut aux.file_failed) {
		aux.files_at = now + aux_node::PAUSE;
	}
	loop {
		if aux.file_follow.is_none() {
			if now < aux.files_at {
				let at = aux.files_at;
				wake = Some(wake.map_or(at, |wake: Micros| wake.min(at)));
				break;
			}
			// (One the operator's fetching waits: it's held for the rule once it's here.)
			let Some(mut wanted) = aux.next_file(now) else {
				break;
			};
			if aux.files.get(&wanted.hash).is_some() {
				(aux.files).hold(&wanted.hash, aux_file::Why::Followed, wanted.until);
				aux.to_tell(&wanted.block.0, wanted.rule, true);
				continue;
			}
			// Nobody's there to ask: none of them is begun, however many there are.
			if !fetch.is_anyone_there(now) {
				aux.queue_file(wanted);
				let soon = now + fetch::SECOND;
				wake = Some(wake.map_or(soon, |wake: Micros| wake.min(soon)));
				break;
			}
			let (hash, block, rule) = (wanted.hash, wanted.block.0, [wanted.rule]);
			let who = (&mut wanted.tries, &mut *fetch);
			let most = aux.point_out(&hash, (&block, &rule), true, who);
			let (room, rounds) = (aux.room_for_a_file(), aux_node::RULE_FILE_ROUNDS);
			let get = FileGet::within(room, &hash, wanted.max, rounds);
			let get = get.brief(most);
			aux.file_follow = Some((get, wanted));
		}
		let (get, wanted) = aux.file_follow.as_mut().expect("one");
		let wanted = *wanted;
		let (hash, (_, height)) = (wanted.hash, wanted.block);
		match get.next(now, fetch) {
			aux_file::Next::Wait(at) => {
				wake = Some(wake.map_or(at, |wake: Micros| wake.min(at)));
				break;
			}
			// (The next is begun once it's held, as what's left for that depends on it.)
			aux_file::Next::Done => {
				aux.whole.push(get.whole());
				break;
			}
			aux_file::Next::TooBig(len) => {
				out.log(format_args!(
					"Skipped file {}, named in block {height}'s aux leaves: {len} bytes, more than the rule's {} left",
					Hex(&hash),
					wanted.max
				));
				let (get, _) = aux.file_follow.take().expect("one");
				aux.let_go(get);
			}
			// Many leaves name no file: given up on quietly, after some tries, unless a
			// peer says it has it. But not one that began to come: what came of it is
			// spent.
			aux_file::Next::GivenUp => {
				let (get, mut wanted) = aux.file_follow.take().expect("one");
				let asked = fetch.is_anyone_there(now);
				if get.len.is_some() {
					let (block, _) = wanted.block;
					aux.spent_on((&block, wanted.rule), get.got);
					aux.after_others(&block);
				} else {
					if !(wanted.tries).again((now, asked), aux_node::RULE_FILE_ROUNDS) {
						wanted.tries.sleep();
					}
					aux.queue_file(wanted);
				}
				aux.let_go(get);
			}
		}
	}
	wake
}

/// That we hold the leaves of the block `id` under each of `ats`, and whether
/// none of the files they name is to come any more (`files`), to the peers that
/// follow a subtree overlapping it (`HAVE_LEAVES`).
fn have_leaves(
	aux: &Aux,
	peers: &[Peer],
	buffer: &mut [u8; MAX_PACKET_SIZE],
	(id, ats, files): (&Hash, &[Position], bool),
	out: &mut impl Out,
) {
	for (peer, to) in peers.iter().enumerate() {
		for &at in ats {
			if to.on && !to.banned && aux.follows_over(peer, at) {
				let len = packet::have_leaves(to.theirs, (id, at, files), buffer);
				out.send(peer, &buffer[..len]);
			}
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use std::collections::VecDeque;

	/// A memo that's drawn at random, say: all its bytes differ.
	const ASKED: crate::transaction::Memo = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];

	/// The outputs' unit of `height` at `index`.
	fn out_unit(height: u32, index: u64) -> Option<Unit> {
		Unit::new(crate::state_unit::Tree::Outputs, height, u128::from(index))
	}
	use crate::aux_follow::{self, DEFAULTS, Rule};
	use crate::aux_kept::Answers;
	use crate::chain::Applier;
	use crate::genesis::Genesis;
	use crate::lot;
	use crate::mine::Miner;
	use crate::mining::tests::{Quick, begins, state_and_work};
	use crate::mining::{Job, Proves, mine_on, now};
	use crate::network::{DEV, MAIN};
	use crate::policy::{Policy, Way};
	use crate::pool::Refusal;
	use crate::rand::Rng;
	use crate::serving::tests::AtOnce;
	use crate::serving::{self, Serving};
	use crate::sphincs::SecretKey;
	use crate::state_unit::{self, Unit};
	use crate::store;
	use crate::sync_file;
	use crate::test_support::{FuzzRng, allocations_during, temp_dir};
	use crate::transaction::{Address, Draft, Input, Transaction, Using, output};
	use crate::wallet::{self, Amount, Keys, Kind, Stage};
	use crate::wallet_thread;
	use std::cell::Cell;
	use std::fs::{self, File};
	use std::net::{IpAddr, Ipv4Addr};
	use std::path::PathBuf;
	use std::rc::Rc;
	use std::time::Duration;

	type Proof = Box<dyn FnMut(&[u8], &Hash, &Hash) -> bool>;

	/// Every chain's proof is one: the blocks are of the quick provers.
	fn any() -> Proof {
		Box::new(|_, _, _| true)
	}

	const SIZES: Sizes = Sizes {
		peers: 4,
		rooms: 2,
		crew: 2,
		pool: 1 << 20,
		relay: pool::Rules::DEFAULT,
	};

	/// The most packets a node sends between steps.
	const SENDS: usize = 4096;

	/// What a node sent (to whom, how long, the bytes), banned and logged;
	/// the room for it made at the start. Lines are only counted while
	/// `quiet`.
	struct Sent {
		/// The node's mempool: none while it's at work itself.
		mempool: Option<Box<Mempool<File>>>,
		/// What the chain thread is to do, and hasn't yet; and the files thread; and
		/// whether that's to wait.
		order: Option<Order>,
		jobs: VecDeque<crate::filing::Job>,
		stuck: bool,
		/// What the wallet thread told the network thread, which that hasn't heard yet.
		told: Option<StampsSent>,
		packets: Vec<(usize, usize, [u8; MAX_PACKET_SIZE])>,
		bans: Vec<usize>,
		gave: Vec<(usize, Gave)>,
		dials: Vec<SocketAddrV4>,
		lines: Vec<String>,
		quiet: bool,
		logged: usize,
	}

	impl Sent {
		fn new() -> Self {
			let mut packets = Vec::with_capacity(SENDS);
			touch::vec(&mut packets, (0, 0, [0; MAX_PACKET_SIZE]));
			Self {
				mempool: None,
				order: None,
				jobs: VecDeque::with_capacity(crate::filing::QUEUE),
				stuck: false,
				told: None,
				packets,
				bans: Vec::with_capacity(16),
				gave: Vec::with_capacity(4_096),
				dials: Vec::with_capacity(64),
				lines: Vec::new(),
				quiet: false,
				logged: 0,
			}
		}

		/// The packets sent to `to`.
		fn to(&self, to: usize) -> impl Iterator<Item = &[u8]> {
			(self.packets.iter())
				.filter(move |(peer, _, _)| *peer == to)
				.map(|(_, len, bytes)| &bytes[..*len])
		}
	}

	impl crate::serve::Out for Sent {
		fn send(&mut self, peer: usize, packet: &[u8]) {
			assert!(
				self.packets.len() < SENDS,
				"more sent than there's room for"
			);
			let mut bytes = [0; MAX_PACKET_SIZE];
			bytes[..packet.len()].copy_from_slice(packet);
			self.packets.push((peer, packet.len(), bytes));
		}
	}

	impl mempool::Out for Sent {
		fn ban(&mut self, peer: usize) {
			self.bans.push(peer);
		}

		fn gave(&mut self, peer: usize, what: Gave) {
			self.gave.push((peer, what));
		}
	}

	impl Out for Sent {
		fn file(&mut self, job: crate::filing::Job) {
			assert!(self.jobs.len() < crate::filing::QUEUE, "no room for a job");
			self.jobs.push_back(job);
		}

		fn order(&mut self, order: Order) {
			assert!(self.order.replace(order).is_none(), "one at a time");
		}

		fn dial(&mut self, _: usize, addr: SocketAddrV4) {
			self.dials.push(addr);
		}

		fn log(&mut self, line: fmt::Arguments) {
			self.logged += 1;
			if !self.quiet {
				self.lines.push(line.to_string());
			}
		}
	}

	impl wallet_thread::Out for Sent {
		fn offer(&mut self, bytes: &[u8]) -> Option<Result<Hash, Refusal>> {
			Some(self.mempool.as_mut()?.offer(bytes, now()).unwrap())
		}

		fn stamps_sent(&mut self, sent: StampsSent) {
			self.told = Some(sent);
		}

		fn log(&mut self, line: fmt::Arguments) {
			Out::log(self, line);
		}
	}

	/// A node: its keeper, of a store in `dir`, and what it sent. What it
	/// serves is by what its serving thread does, read from the same files; its pool
	/// is what its mempool thread's is, which follows its chain; and so does its wallet,
	/// if it has one.
	// (Its large parts are boxed: a test has several nodes on its stack, which would be
	// 100 KB each, and is given 2 MiB in all.)
	struct Node {
		keeper: Box<Keeper<Proof>>,
		/// What its wallet thread does: as soon as the chain moves, unless it's `behind`.
		teller: Box<Teller<File>>,
		behind: bool,
		/// What its chain thread does; how long that takes it, if it isn't done at
		/// once; and when what it's doing will be done.
		applier: Box<Applier>,
		slow: Option<Micros>,
		applied: Option<Micros>,
		/// What it did, if that's to be known: a letter each.
		did: Option<String>,
		/// The time there, in a [`Net`].
		clock: Micros,
		serving: Serving,
		reads: Box<AtOnce>,
		/// What its miner chooses by.
		choosing: Box<Choosing<File>>,
		sent: Sent,
		dir: PathBuf,
		wake: Micros,
		rules: Rules,
	}
	const _: () = assert!(size_of::<Node>() <= 2048);

	impl Node {
		fn new(name: &str) -> Self {
			Self::open(temp_dir(name))
		}

		/// The node of the store in `dir`, as after a restart.
		fn open(dir: PathBuf) -> Self {
			Self::checking(dir, any())
		}

		/// The node of the store in `dir`, which checks chains' proofs with
		/// `proof`.
		fn checking(dir: PathBuf, proof: Proof) -> Self {
			Self::of(dir, proof, None)
		}

		/// A node whose sync points are `every` blocks apart.
		fn spaced(name: &str, every: u64) -> Self {
			Self::of(temp_dir(name), any(), Some(every))
		}

		fn of(dir: PathBuf, proof: Proof, every: Option<u64>) -> Self {
			Self::begun(dir, proof, every, (begins(), None))
		}

		/// A node of a chain that begins with `outputs` outputs, as a dev
		/// network may, its sync points 4 blocks apart: with them written,
		/// or only their root.
		fn first(name: &str, outputs: u64, written: bool) -> Self {
			Self::first_in(temp_dir(name), outputs, written)
		}

		/// The same, in `dir`.
		fn first_in(dir: PathBuf, outputs: u64, written: bool) -> Self {
			let begins = Genesis {
				next: crate::dev::First::from(outputs).next(),
				state: crate::state::of_outputs(&crate::dev::root(outputs)),
				..begins()
			};
			let fill = written.then_some(outputs);
			Self::begun(dir, any(), Some(4), (begins, fill))
		}

		/// Two nodes of a chain that begins with `MANY` outputs, both with
		/// them written, the first with 22 blocks after them: so the second,
		/// connected, takes the state at 16 in many units, lists and pieces.
		fn behind(name: &str) -> Net {
			let mut a = Self::first(&format!("{name}-a"), MANY, true);
			a.mine(22);
			let b = Self::first(&format!("{name}-b"), MANY, true);
			let mut net = Net::new(vec![a, b]);
			net.connect(0, 1);
			net
		}

		/// A node of the chain that begins as `begins` does, with the first
		/// outputs of a dev network written if `fill` says how many.
		fn begun(
			dir: PathBuf,
			proof: Proof,
			every: Option<u64>,
			(begins, fill): (Genesis, Option<u64>),
		) -> Self {
			let rules = begins.rules();
			let mut store = store::open(&dir, &begins.first(), &rules).unwrap();
			if let Some(every) = every {
				store = store.with_sync_points(every);
			}
			if let Some(outputs) = fill {
				crate::dev::fill(store.state_mut(), outputs).unwrap();
			}
			let sync = sync_file::open(&dir).unwrap();
			let keeper = Keeper::new((store, sync), (rules, proof), SIZES, [7; 32]).unwrap();
			Self::with(keeper, dir, rules)
		}

		fn with(keeper: Keeper<Proof>, dir: PathBuf, rules: Rules) -> Self {
			let sizes = serving::Sizes {
				at_once: 2,
				rate: None,
				disk_readers: 0,
			};
			let mut sent = Sent::new();
			sent.mempool = Some(Box::new(keeper.mempool(&[7; 32]).unwrap()));
			Self {
				reads: Box::new(AtOnce::new(keeper.reads().unwrap())),
				serving: Serving::new(SIZES.peers, &sizes),
				choosing: Box::new(keeper.choosing(4).unwrap()),
				teller: Box::new(keeper.teller(None, 3).unwrap()),
				behind: false,
				applier: Box::new(Applier::new(rules)),
				slow: None,
				applied: None,
				did: None,
				clock: 0,
				keeper: Box::new(keeper),
				sent,
				dir,
				wake: 0,
				rules,
			}
		}

		fn connect(&mut self, peer: usize, link: &Link) {
			self.serving.connect(peer, link, host(peer));
			self.mempool(|mempool, _| mempool.connect(peer, link, host(peer)));
			self.keeper.connect(peer, link, &mut self.sent);
		}

		/// `f`, on its mempool, and where that sends.
		fn mempool<T>(&mut self, f: impl FnOnce(&mut Mempool<File>, &mut Sent) -> T) -> T {
			let mut mempool = self.sent.mempool.take().unwrap();
			let result = f(&mut mempool, &mut self.sent);
			self.sent.mempool = Some(mempool);
			result
		}

		/// The transactions waiting for a block, as far as the mempool has
		/// followed the chain.
		fn pool(&self) -> &Pool<Signing> {
			self.sent.mempool.as_ref().unwrap().pool()
		}

		/// The same, once the mempool is where the chain is.
		fn pool_at_tip(&mut self) -> &Pool<Signing> {
			self.mempool(|mempool, _| mempool.follow_all(now()).unwrap());
			self.pool()
		}

		/// What its miner makes a block of, into `job`: whether it's to make one.
		fn job(&mut self, job: &mut Job) -> bool {
			self.pool_at_tip();
			assert!(self.keeper.may_post());
			let Some(post) = self.keeper.post().unwrap() else {
				return false;
			};
			assert!(self.choosing.job(&post, job, || false).unwrap());
			true
		}

		/// The node's wallet, as far as it has followed the chain.
		fn wallet(&self) -> &Wallet {
			self.teller.wallet().unwrap()
		}

		/// Its wallet goes to where the chain is, at `secs`, and reads the state if it's
		/// to; and the keeper hears what it tells. Whether it told anything.
		fn follow(&mut self, secs: u64) -> bool {
			while self.teller.poll(secs, &mut self.sent).unwrap() {}
			self.told()
		}

		fn told(&mut self) -> bool {
			let told = self.sent.told.take();
			told.map(|told| self.keeper.stamps_sent(told)).is_some()
		}

		/// What its prompt is answered in the end: to `request`.
		fn asked(&mut self, request: crate::console::Request) -> crate::console::Reply {
			match self.asked_once(request) {
				crate::console::Reply::Ask(request) => self.asked(request),
				answer => answer,
			}
		}

		/// What the thread that `request` is for answers to it.
		fn asked_once(&mut self, request: crate::console::Request) -> crate::console::Reply {
			if request.is_for_wallet() {
				let answer = self.teller.answer(request, now(), &mut self.sent).unwrap();
				self.told();
				return answer;
			}
			let changes = self.keeper.changes();
			let answer = crate::console::answer(&mut self.keeper, request, None);
			if self.keeper.changes() == changes {
				return answer;
			}
			// Said once it's on the disk, as the network thread does.
			while !self.keeper.is_filed() {
				self.keeper.world.file(&mut self.sent);
				self.file((self.keeper.world.now, now()));
			}
			answer.and(&self.keeper.unfiled())
		}

		/// The files thread does what it's been given.
		fn file(&mut self, at: (Micros, u64)) {
			while !self.sent.stuck
				&& let Some(job) = self.sent.jobs.pop_front()
			{
				self.keeper.filed(job.carry_out(), at, &mut self.sent);
				self.wake = 0;
			}
		}

		/// The transaction `bytes`, made here, to the mempool.
		fn offer(&mut self, bytes: &[u8], secs: u64) -> Result<Hash, Refusal> {
			self.mempool(|mempool, _| mempool.offer(bytes, secs).unwrap())
		}

		fn disconnect(&mut self, peer: usize) {
			self.serving.disconnect(peer);
			self.mempool(|mempool, _| mempool.disconnect(peer));
			self.keeper.disconnect(peer);
		}

		/// The packet `bytes` from `peer`, given to who it's for: whether to poll
		/// soon.
		fn packet(&mut self, peer: usize, bytes: &[u8], at: (Micros, u64)) -> bool {
			let kind = packet::Header::parse(bytes).map(|header| header.kind);
			if kind.is_ok_and(serving::Queue::takes) {
				let (reads, sent) = (&mut *self.reads, &mut self.sent);
				(self.serving.packet(peer, bytes, at.0, reads, sent)).unwrap();
				return true;
			}
			let its = kind.is_ok_and(mempool::Queue::takes);
			if its || kind.is_ok_and(|kind| kind == Type::NoBlock) {
				self.mempool(|mempool, sent| mempool.packet(peer, bytes, at, sent).unwrap());
			}
			if its {
				return true;
			}
			let moves = self.keeper.moves();
			let soon = (self.keeper.packet(peer, bytes, at, &mut self.sent)).unwrap();
			self.apply(at);
			// (The mempool is woken as the tip moves.)
			soon || self.keeper.moves() != moves
		}

		/// What the chain thread is to do is done, if it's time: when it will be, if
		/// it isn't; or now, for the keeper to be polled.
		fn apply(&mut self, at: (Micros, u64)) -> Micros {
			let mut next = Micros::MAX;
			while self.sent.order.is_some() {
				if let Some(slow) = self.slow {
					let due = *self.applied.get_or_insert(at.0 + slow);
					if at.0 < due {
						return due;
					}
				}
				self.applied = None;
				let order = self.sent.order.take().unwrap();
				if let Some(did) = &mut self.did {
					did.push(match order.task {
						Task::Take { .. } => 'b',
						Task::Undo => 'u',
						Task::Put(_) => 'p',
						Task::Swap(_) => 's',
						Task::Tidy => 't',
					});
				}
				let was = (self.keeper.world.known.state().tip, self.keeper.moves());
				let done = self.applier.carry_out(order);
				self.keeper.done(done, at, &mut self.sent).unwrap();
				// The miner is told of whatever moves the state.
				let is = (self.keeper.world.known.state().tip, self.keeper.moves());
				assert!(was.0 == is.0 || was.1 != is.1);
				(self.wake, next) = (0, at.0);
				if !self.behind {
					self.follow(at.1);
				}
			}
			next
		}

		/// What's due at `at` in taking a state, the chain thread's part too: when it's to be
		/// looked at again, if nothing comes.
		fn take(&mut self, at: Micros) -> Option<Micros> {
			let Keeper { world, fetch } = &mut *self.keeper;
			world.now = at;
			let wake = world.take_state(fetch, &mut self.sent);
			self.apply((at, now()));
			wake
		}

		/// What's due: when more is.
		fn poll(&mut self, at: (Micros, u64)) -> Micros {
			self.file(at);
			let applied = self.apply(at);
			let end = |keeper: &Keeper<Proof>| (keeper.world.sync.which(), keeper.world.sync.tip());
			let before = end(&self.keeper);
			let wake = self.keeper.poll(at, &mut self.sent).unwrap().min(applied);
			// It's known of which peers the tips are of our chain: those are asked first.
			// (If it went on meanwhile, they're looked at the next time.)
			let after = end(&self.keeper);
			let (world, fetch) = (&mut self.keeper.world, &self.keeper.fetch);
			if before == after {
				for (tip, height, ours) in fetch.tips() {
					let header = world.ours(height).map(|header| header.id());
					assert_eq!(header == Some(tip), ours, "at {height}");
				}
			}
			let filing = !self.sent.stuck && !self.sent.jobs.is_empty();
			self.file(at);
			let wake = if filing { at.0 } else { wake };
			let wake = wake.min(self.apply(at));
			// (It looks at the tip each time it's woken.)
			let wake = wake.min(self.mempool(|mempool, sent| mempool.poll(at, sent).unwrap()));
			let (reads, sent) = (&mut *self.reads, &mut self.sent);
			let serves = self.serving.poll(at.0, reads, sent).unwrap();
			if let Some(e) = reads.trouble.take() {
				Out::log(sent, format_args!("{}", serving::Trouble(e)));
			}
			if !self.behind && self.follow(at.1) {
				return at.0;
			}
			wake.min(serves.unwrap_or(Micros::MAX))
		}

		/// The node of the store in `dir`, reopened as one whose reorgs are at
		/// most `reorg` deep.
		fn reorging(dir: PathBuf, reorg: usize) -> Self {
			let rules = begins().rules();
			let store = store::open_reorging(&dir, &begins().first(), &rules, reorg).unwrap();
			let sync = sync_file::open(&dir).unwrap();
			let keeper = Keeper::new((store, sync), (rules, any()), SIZES, [7; 32]).unwrap();
			Self::with(keeper, dir, rules)
		}

		/// Mines `blocks` blocks after its tip, as the miner does, each
		/// handed in: their ids.
		fn mine(&mut self, blocks: u32) -> Vec<Hash> {
			self.mine_to(blocks, [7; 32])
		}

		/// The same, each paying `to`.
		fn mine_to(&mut self, blocks: u32, to: crate::transaction::Address) -> Vec<Hash> {
			self.mine_as(blocks, to, |_| {})
		}

		/// The same, with `meanwhile` done as each is made: once what it has is chosen.
		fn mine_as(
			&mut self,
			blocks: u32,
			to: crate::transaction::Address,
			mut meanwhile: impl FnMut(&mut Self),
		) -> Vec<Hash> {
			let rules = self.rules;
			let mut quick = Quick::new(false);
			let mut chained = quick.chained();
			let mut miner = Miner::new(DEV, 1024);
			let mut job = Job::new();
			let mut bytes = Vec::with_capacity(block_bytes::MOST);
			let mut rng = Rng::new().unwrap();
			let mut ids = Vec::new();
			for _ in 0..blocks {
				assert!(self.job(&mut job));
				meanwhile(self);
				let to = (to, &mut rng);
				let made = mine_on(
					&job,
					(&rules, &mut miner),
					&mut quick,
					&mut chained,
					to,
					&mut bytes,
					|| false,
				);
				let made = made.unwrap().unwrap();
				let mined = self
					.keeper
					.mined((&bytes, &job.leaves), made, now(), &mut self.sent)
					.unwrap();
				assert_eq!(mined, Mined::Taken(job.header.height + 1));
				self.apply((self.clock, now()));
				// The next waits till the mempool has followed. (There's none, and
				// that's known, while a block's yet to be applied.)
				assert_eq!(self.keeper.may_post(), self.keeper.is_applying());
				let header = bytes[..crate::header::BYTES].try_into().unwrap();
				ids.push(Header::from_bytes(header).id());
			}
			self.pool_at_tip();
			// (What's mined wakes it.)
			self.wake = 0;
			ids
		}

		/// Its chain's headers, from the first.
		fn chain(&self) -> Vec<Header> {
			let store = self.keeper.store();
			(0..=store.tip().height)
				.map(|height| store.header(height).unwrap().unwrap())
				.collect()
		}

		fn logged(&self, line: &str) -> bool {
			self.sent.lines.iter().any(|l| l.starts_with(line))
		}
	}

	impl Drop for Node {
		fn drop(&mut self) {
			let _ = fs::remove_dir_all(&self.dir);
		}
	}

	/// Our challenge to `to`, of the node `of`.
	fn challenge(of: usize, to: usize) -> [u8; 16] {
		[(of * 16 + to) as u8 + 1; 16]
	}

	/// Outputs a chain begins with, so its state is in many units: more than
	/// a piece below every height but the lowest.
	const MANY: u64 = 5_000;
	/// So many that they take several lots.
	const MORE: u64 = 40_000;

	/// Each a host of its own, as nodes on one machine are.
	fn host(of: usize) -> crate::serve::Host {
		(IpAddr::V4(Ipv4Addr::LOCALHOST), 1000 + of as u16)
	}

	/// Nodes, each peer slot of each the node of that number; how many times
	/// stepping them allocated; and how many asks for blocks they sent.
	struct Net {
		nodes: Vec<Node>,
		now: Micros,
		allocations: usize,
		asks: usize,
		/// Blocks that those who have them give to nobody. And nodes that give nothing.
		withheld: Vec<Hash>,
		mute: Vec<usize>,
	}

	impl Net {
		fn new(nodes: Vec<Node>) -> Self {
			Self {
				nodes,
				now: 0,
				allocations: 0,
				asks: 0,
				withheld: Vec::new(),
				mute: Vec::new(),
			}
		}

		/// Whether `packet`, from the node `from` to `to`, never gets there: one that
		/// hasn't a block says so, but one that has it and gives it to nobody is silent.
		fn is_withheld(&self, (from, to): (usize, usize), packet: &[u8]) -> bool {
			let kind = packet::Header::parse(packet).map(|header| header.kind);
			let gives = matches!(
				kind,
				Ok(Type::BlockFragment | Type::Headers | Type::NoBlock | Type::Leaves | Type::File)
			);
			let ask = packet::read_get_block(packet).filter(|ask| {
				ask.asked == packet::Asked::Block && self.withheld.contains(&ask.block)
			});
			let has = |ask: packet::GetBlock| {
				let known = &self.nodes[to].keeper.world.known;
				let header = known.header(ask.height).unwrap();
				header.is_some_and(|header| header.id() == ask.block)
			};
			(gives && self.mute.contains(&from)) || ask.is_some_and(has)
		}

		/// The nodes `a` and `b` are connected.
		fn connect(&mut self, a: usize, b: usize) {
			for (of, to) in [(a, b), (b, a)] {
				let link = Link {
					addr: std::net::SocketAddrV4::new(Ipv4Addr::LOCALHOST, 1000 + to as u16),
					ours: challenge(of, to),
					theirs: challenge(to, of),
					outbound: of < to,
					rtt: None,
				};
				self.nodes[of].connect(to, &link);
			}
		}

		/// Each step: what was sent is delivered, and each node polled as
		/// it's due; then the clock goes on a millisecond. Until `done`;
		/// how long that took.
		fn run(&mut self, mut done: impl FnMut(&Net) -> bool) -> Micros {
			let begun = self.now;
			while !done(self) {
				assert!(self.now - begun < 600 * SECOND, "never done");
				self.step();
			}
			self.now - begun
		}

		fn step(&mut self) {
			let at = (self.now, now());
			for from in 0..self.nodes.len() {
				let sent = self.nodes[from].sent.packets.len();
				for k in 0..sent {
					let (to, len, bytes) = self.nodes[from].sent.packets[k];
					let ask = packet::read_get_block(&bytes[..len]);
					self.asks +=
						usize::from(ask.is_some_and(|ask| ask.asked == packet::Asked::Block));
					if self.is_withheld((from, to), &bytes[..len]) {
						continue;
					}
					let node = &mut self.nodes[to];
					let mut soon = false;
					self.allocations += allocations_during(|| {
						soon = node.packet(from, &bytes[..len], at);
					});
					if soon {
						node.wake = self.now;
					}
				}
				self.nodes[from].sent.packets.drain(..sent);
			}
			for node in &mut self.nodes {
				node.clock = self.now;
				if self.now >= node.wake {
					self.allocations += allocations_during(|| {
						node.wake = node.poll(at);
					});
				}
			}
			self.now += fetch::MILLI;
		}

		fn synced(&self, node: usize, to: usize) -> bool {
			let (it, other) = (&self.nodes[node].keeper, &self.nodes[to].keeper);
			it.tip() == other.tip() && !it.syncing()
		}
	}

	#[test]
	fn a_node_syncs_the_chain_of_one_that_mines_and_follows_it() {
		let mut a = Node::new("keeper-a");
		a.mine(6);
		let b = Node::new("keeper-b");
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let (a, b) = (&net.nodes[0], &net.nodes[1]);
		assert_eq!(b.chain(), a.chain());
		assert!(b.logged("Took block 6 "), "{:?}", b.sent.lines);
		let timed = |line: &String| line.contains(" bytes), applied in ");
		assert!(b.sent.lines.iter().any(timed), "{:?}", b.sent.lines);
		assert!(!b.dir.join("sync.dat").exists());
		assert!(a.sent.bans.is_empty() && b.sent.bans.is_empty());
		// Then each block mined is told of at once, and taken: the header
		// after the tip, and its block.
		for _ in 0..3 {
			net.nodes[0].mine(1);
			let took = net.run(|net| net.synced(1, 0));
			assert!(took < SECOND, "{took}");
		}
		let (a, b) = (&net.nodes[0], &net.nodes[1]);
		assert_eq!(b.keeper.tip().height, 9);
		assert_eq!(b.chain(), a.chain());
		// Nor does the one that mines take anything back.
		assert!(!a.logged("Took block"), "{:?}", a.sent.lines);
		// It's told of who gave them, each time (one may come twice, if there was no room).
		assert!(b.sent.gave.len() >= 9, "{:?}", b.sent.gave);
		let of_a = |gave: &(usize, Gave)| *gave == (0, Gave::Block);
		assert!(b.sent.gave.iter().all(of_a), "{:?}", b.sent.gave);
		assert_eq!(a.sent.gave, []);
	}

	/// A new node far behind takes the state at a sync point, not every
	/// block: the one a spacing below the best header; then the blocks
	/// after it. It mines on from there, and serves the state at its own
	/// points.
	#[test]
	fn a_new_node_takes_the_state_at_a_sync_point() {
		let mut a = Node::spaced("keeper-state-a", 4);
		a.mine(22);
		let b = Node::spaced("keeper-state-b", 4);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		// A block mined meanwhile, the point still 16, isn't fetched till
		// the state's taken.
		net.run(|net| net.nodes[1].keeper.world.taking.is_on());
		net.nodes[0].mine(1);
		net.run(|net| {
			let world = &net.nodes[1].keeper.world;
			assert!(!world.taking.is_on() || world.asked.is_empty());
			net.synced(1, 0)
		});
		let (a, b) = (&net.nodes[0], &net.nodes[1]);
		let synced = format!(
			"Synced the headers of the chain to 22 {}: 22 above ours, in ",
			Hex(&a.chain()[22].id())
		);
		assert!(b.logged(&synced), "{:?}", b.sent.lines);
		assert!(b.logged("Taking the state at 16 "), "{:?}", b.sent.lines);
		assert!(b.logged("Took the state at 16 "), "{:?}", b.sent.lines);
		for height in 1..=16 {
			assert!(!b.logged(&format!("Took block {height} ")), "{height}");
		}
		assert!(b.logged("Took block 17 ") && b.logged("Took block 23 "));
		let store = b.keeper.store();
		assert_eq!(store.state().hash(), a.keeper.store().state().hash());
		assert_eq!(b.chain(), a.chain());
		assert!(!b.dir.join("sync.dat").exists());
		assert!(a.sent.bans.is_empty() && b.sent.bans.is_empty());
		// It mines on what it took, and the other follows.
		net.nodes[1].mine(3);
		net.run(|net| net.synced(0, 1));
		assert_eq!(net.nodes[0].keeper.tip().height, 26);
		// Restarted, it's as it was.
		let b = net.nodes.pop().unwrap();
		let (dir, tip) = (b.dir.clone(), *b.keeper.tip());
		std::mem::forget(b);
		let b = Node::of(dir, any(), Some(4));
		assert_eq!(*b.keeper.tip(), tip);
		assert!(!b.keeper.syncing());
	}

	/// Of a chain that begins with outputs, as a dev network may, a node
	/// with only their root takes no block till it's taken the state at a
	/// point; and then the blocks after it.
	#[test]
	fn a_node_with_only_the_first_root_takes_the_state() {
		let mut a = Node::first("keeper-first-a", 3_000, true);
		assert!(!a.keeper.world.stateless());
		a.mine(5);
		let b = Node::first("keeper-first-b", 3_000, false);
		assert!(b.keeper.world.stateless());
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		// Too short a chain for a point it can take: it waits, asking for
		// no block.
		net.run(|net| net.nodes[1].keeper.world.sync.tip() == Some(5));
		// Nor of one it's told of.
		for mine in [0, 1] {
			net.nodes[0].mine(mine);
			for _ in 0..1000 {
				net.step();
				let world = &net.nodes[1].keeper.world;
				assert!(world.asked.is_empty() && !world.taking.is_on());
			}
		}
		assert_eq!(net.nodes[1].keeper.tip().height, 0);
		net.nodes[0].mine(3);
		net.run(|net| {
			let world = &net.nodes[1].keeper.world;
			assert!(!world.stateless() || world.asked.is_empty());
			net.synced(1, 0)
		});
		let (a, b) = (&net.nodes[0], &net.nodes[1]);
		assert!(b.logged("Took the state at 4 "), "{:?}", b.sent.lines);
		for height in 1..=4 {
			assert!(!b.logged(&format!("Took block {height} ")), "{height}");
		}
		assert!(b.logged("Took block 5 ") && b.logged("Took block 9 "));
		assert!(!b.keeper.world.stateless());
		assert_eq!(
			b.keeper.store().state().hash(),
			a.keeper.store().state().hash()
		);
		assert!(a.sent.bans.is_empty() && b.sent.bans.is_empty());
	}

	/// The headers a state is taken along are on the disk by then, though they came one
	/// by one and were few enough to be in memory: if the power goes as it's swapped in,
	/// the rest is made from them.
	#[test]
	fn a_state_is_taken_along_headers_that_are_on_the_disk() {
		let a = Node::first("keeper-few-a", 3_000, true);
		let b = Node::first("keeper-few-b", 3_000, false);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		let headers = |net: &Net| net.nodes[1].dir.join("sync.dat").exists();
		let taking = |net: &Net| net.nodes[1].keeper.world.taking.is_on();
		while !taking(&net) {
			assert!(!headers(&net) && net.nodes[0].keeper.tip().height < 12);
			net.nodes[0].mine(1);
			let height = net.nodes[0].keeper.tip().height;
			net.run(|net| net.nodes[1].keeper.world.sync.tip() == Some(height));
			(0..100).for_each(|_| net.step());
		}
		assert!(headers(&net));
		net.run(|net| net.synced(1, 0));
		assert!(net.nodes[1].logged("Took the state at 4 "));
		assert!(!headers(&net));
	}

	/// A node behind on the same chain takes the state from what it has:
	/// only what differs is fetched.
	#[test]
	fn a_node_behind_takes_the_state_from_its_own() {
		let key = SecretKey::<Signing>::generate(&mut Rng::new().unwrap());
		let mut a = Node::spaced("keeper-behind-a", 4);
		a.mine_to(5, key.public_key().to_bytes());
		let b = Node::spaced("keeper-behind-b", 4);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		assert!(!net.nodes[1].logged("Taking the state"));
		// What it holds for a block is of its state: one taken, it's let go.
		let paying = payment(&net.nodes[1], &key, 0, [9; 32], 1_000_000);
		net.nodes[1].offer(&paying, now()).unwrap();
		// Far behind: it has 5, and the chain goes on to 22 without it. A
		// block it was fetching is let go as it takes the state.
		net.nodes[0].disconnect(1);
		net.nodes[1].disconnect(0);
		net.nodes[0].mine(17);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let (a, b) = (&net.nodes[0], &net.nodes[1]);
		assert!(b.logged("Took the state at 16 "), "{:?}", b.sent.lines);
		assert!(!b.logged("Took block 6 ") && b.logged("Took block 17 "));
		assert_eq!(b.chain(), a.chain());
		let state = (b.keeper.store().state(), a.keeper.store().state());
		assert_eq!(state.0.hash(), state.1.hash());
		assert!(a.sent.bans.is_empty() && b.sent.bans.is_empty());
		assert!(b.pool().is_empty());
	}

	/// `key`'s coin at `at` spent, less a fee, back to it, for `ops`.
	fn naming(node: &Node, key: &SecretKey<Signing>, at: u64, ops: &[crate::name::Op]) -> Vec<u8> {
		use crate::name::Op;
		let coin = node.keeper.store().state().get(at).unwrap().unwrap();
		let from = key.public_key().to_bytes();
		let value = u64::from_le_bytes(coin[32..40].try_into().unwrap());
		let paid = output(&from, value - 1_000_000, &ASKED);
		let inputs = [(from, Input::of(at, &coin))];
		let updates = ops.iter().filter_map(|op| match op {
			Op::Update { record } => Some((from, *record)),
			_ => None,
		});
		let updates: Vec<_> = updates.collect();
		let others = ops.iter().filter(|op| !matches!(op, Op::Update { .. }));
		let others: Vec<_> = others.copied().collect();
		let mut draft = Draft::with_names(&inputs, &[paid], &others, &updates).unwrap();
		assert!(draft.sign(&MAIN, key));
		draft.as_bytes().to_vec()
	}

	/// The names and the blocks' slots are taken with the outputs: a
	/// name revealed before the point, and a commitment kept at it, are the
	/// taker's.
	#[test]
	fn a_node_takes_the_names_and_slots_at_a_point() {
		use crate::block_proof::tests::record;
		use crate::name::Op;
		let key = SecretKey::<Signing>::generate(&mut Rng::new().unwrap());
		let me = key.public_key().to_bytes();
		let mut a = Node::spaced("keeper-names-a", 4);
		a.mine_to(3, me);
		let (alice, bob, salt) = (record("alice", me), record("bob", me), [8; 32]);
		let offer = |a: &mut Node, at, op| {
			let bytes = naming(a, &key, at, &[op]);
			a.offer(&bytes, now()).unwrap();
			a.mine(1);
		};
		let commitment = alice.commit(&salt);
		offer(&mut a, 0, Op::Commit { commitment });
		assert_eq!(a.keeper.tip().height, 4);
		a.mine(6);
		let height = 4;
		offer(
			&mut a,
			1,
			Op::Reveal {
				record: alice,
				salt,
				height,
			},
		);
		let commitment = bob.commit(&salt);
		offer(&mut a, 2, Op::Commit { commitment });
		a.mine(10);
		let place = alice.name.place();
		assert!(a.keeper.store().state().name(place).unwrap().is_some());
		let b = Node::spaced("keeper-names-b", 4);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let (a, b) = (&net.nodes[0], &net.nodes[1]);
		assert!(b.logged("Took the state at 16 "), "{:?}", b.sent.lines);
		assert!(!b.logged("Took block 12 "));
		let state = (b.keeper.store().state(), a.keeper.store().state());
		assert_eq!(state.0.hash(), state.1.hash());
		assert_eq!(state.0.name(place).unwrap(), Some(alice.to_bytes()));
		assert!(a.sent.bans.is_empty() && b.sent.bans.is_empty());
	}

	/// After more blocks than a piece has slots, they come as a list and its
	/// pieces.
	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_a_node_takes_many_slots_at_a_point() {
		use crate::state_unit::PIECE_SLOTS;
		let mut a = Node::spaced("keeper-slots-a", 4);
		let point = PIECE_SLOTS as u32 + 4;
		a.mine(point + 5);
		let b = Node::spaced("keeper-slots-b", 4);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let (a, b) = (&net.nodes[0], &net.nodes[1]);
		let took = format!("Took the state at {point} ");
		assert!(b.logged(&took), "{:?}", b.sent.lines);
		let (ours, theirs) = (b.keeper.store().state(), a.keeper.store().state());
		assert_eq!(ours.hash(), theirs.hash());
		for height in [1, 1023, 1024, 1025, point, point + 1] {
			let slot = ours.slot_of(height).unwrap();
			assert!(slot.is_some(), "{height}");
			assert_eq!(slot, theirs.slot_of(height).unwrap());
		}
		assert!(a.sent.bans.is_empty() && b.sent.bans.is_empty());
	}

	/// A node fetching the blocks after its tip, less than two spacings
	/// behind, that falls further behind takes the state: the blocks it was
	/// fetching are let go.
	#[test]
	fn a_node_falling_behind_lets_its_blocks_go() {
		let mut a = Node::spaced("keeper-fall-a", 4);
		a.mine(5);
		let b = Node::spaced("keeper-fall-b", 4);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		net.nodes[0].disconnect(1);
		net.nodes[1].disconnect(0);
		let ids = net.nodes[0].mine(7);
		net.connect(0, 1);
		net.run(|net| !net.nodes[1].keeper.world.asked.is_empty());
		assert!(!net.nodes[1].keeper.world.taking.is_on());
		// (So far on that it's the same, however many it has taken meanwhile.)
		net.nodes[0].mine(7);
		net.run(|net| {
			let keeper = &net.nodes[1].keeper;
			let taking = keeper.world.taking.is_on();
			assert!(!taking || ids.iter().all(|id| !keeper.fetch.wanted(id)));
			assert!(!taking || !keeper.mines());
			net.synced(1, 0)
		});
		let (a, b) = (&net.nodes[0], &net.nodes[1]);
		assert!(b.logged("Took the state at 12 "), "{:?}", b.sent.lines);
		assert_eq!(b.chain(), a.chain());
	}

	/// A point that goes on while its state is taken: what's taken goes on
	/// toward the new one.
	#[test]
	fn the_point_goes_on_as_the_chain_does() {
		let mut net = Node::behind("keeper-on");
		net.run(|net| net.nodes[1].keeper.store().state().taking().is_some());
		net.nodes[0].mine(4);
		// No block is fetched meanwhile: not those told of.
		net.run(|net| {
			let world = &net.nodes[1].keeper.world;
			assert!(!world.taking.is_on() || world.asked.is_empty());
			net.synced(1, 0)
		});
		let (a, b) = (&net.nodes[0], &net.nodes[1]);
		assert!(b.logged("Taking the state at 20 "), "{:?}", b.sent.lines);
		assert!(b.logged("Took the state at 20 "), "{:?}", b.sent.lines);
		assert!(!b.logged("Took the state at 16 "), "{:?}", b.sent.lines);
		assert_eq!(b.chain(), a.chain());
		assert!(a.sent.bans.is_empty() && b.sent.bans.is_empty());
	}

	/// A unit that isn't the one isn't taken. And a state no longer wanted
	/// (here, `sync.dat` gone in a power cut) is given up, and freed.
	#[test]
	fn a_false_unit_is_refused_and_a_state_not_wanted_given_up() {
		let mut net = Node::behind("keeper-give");
		let point = net.nodes[0].keeper.store().header(16).unwrap().unwrap();
		net.run(|net| !net.nodes[1].keeper.world.taking.asked().is_empty());
		let world = &mut net.nodes[1].keeper.world;
		let (unit, _) = world.taking.asked()[0];
		assert_eq!(unit, Unit::TOP);
		for bytes in [&[0; 8][..], &[0; 9], &[1; 72]] {
			assert!(world.taking.has_room(unit, bytes));
			assert!(!world.unit_came(&point.id(), unit, bytes, None));
		}
		// Not asked for: let go.
		assert!(world.unit_came(&[9; 32], unit, &[0; 9], None));
		assert_eq!(world.taking.asked().len(), 1);
		net.run(|net| net.nodes[1].keeper.store().state().taking().is_some());
		let b = net.nodes.pop().unwrap();
		let dir = b.dir.clone();
		std::mem::forget(b);
		fs::remove_file(dir.join("sync.dat")).unwrap();
		let mut b = Node::first_in(dir, MANY, true);
		let at = (0, now());
		b.poll(at);
		assert!(b.logged("Gave up the state at 16"), "{:?}", b.sent.lines);
		// Freed in batches from the same poll: here, one.
		assert!(b.keeper.store().state().taking().is_none());
		for _ in 0..100 {
			if b.keeper.store().state().can_take() {
				break;
			}
			b.poll(at);
		}
		assert!(b.keeper.store().state().can_take());
		assert_eq!(b.keeper.tip().height, 0);
	}

	/// Pieces wait in a lot, to be put in a lot a commit: till it's full, nothing more
	/// is asked, or the first has waited `LOT_WAIT`.
	#[test]
	fn pieces_are_put_in_a_lot_a_commit() {
		let mut net = Node::behind("keeper-lot");
		// The top in, and something still asked.
		net.run(|net| {
			let world = &net.nodes[1].keeper.world;
			world.store().state().taking().is_some() && !world.taking.asked().is_empty()
		});
		let since = net.now;
		let node = &mut net.nodes[1];
		let root = |node: &Node| node.keeper.store().state().taking().unwrap().1;
		let waiting = |node: &Node| node.keeper.world.taking.waiting();
		let before = root(node);
		let piece = |k: u64| out_unit(11, k << 20).unwrap();
		let at = |k: u64| piece(k).base() as u64;
		let put = |node: &mut Node, k: u64| {
			let taking = &mut node.keeper.world.taking;
			taking.piece_came(piece(k), &[(at(k), [k as u8; 56])], since);
		};
		let (_, begun) = waiting(node);
		put(node, 1);
		// Waiting, it's looked at again then.
		let due = since + take::LOT_WAIT;
		assert_eq!(node.take(due - 1), Some(due));
		assert_eq!(waiting(node), (1, begun));
		assert_eq!(root(node), before);
		assert_eq!(node.take(due), None);
		assert_eq!(waiting(node), (0, begun + 1));
		assert_ne!(root(node), before);
		// A full lot: a piece that comes is told to wait, till the chain thread has that,
		// as it's polled.
		let most = lot::PIECES as u64;
		(2..2 + most).for_each(|k| put(node, k));
		assert_eq!(waiting(node), (lot::PIECES, begun + 1));
		let next = piece(0);
		let records = [(next.base() as u64, [7; 56])];
		let taking = &mut node.keeper.world.taking;
		let hash = (taking.tree()).records_hash(next.base() as u64, 11, &records);
		taking.ask(next, hash);
		let mut bytes = vec![0, 1, 0, 0, 0];
		bytes.extend_from_slice(&[7; 56]);
		let point = taking.point().unwrap().id();
		let has_room = |node: &Node| node.keeper.world.taking.has_room(next, &bytes);
		assert!(!has_room(node));
		// (But for a list.)
		let taking = &node.keeper.world.taking;
		assert!(taking.has_room(out_unit(17, 0).unwrap(), &[1; 9]));
		assert_eq!(node.take(since), None);
		assert_eq!(waiting(node), (0, begun + 1 + most));
		assert!(has_room(node));
		let world = &mut node.keeper.world;
		assert!(world.unit_came(&point, next, &bytes, None));
		assert_eq!(waiting(node).0, 1);
		// Nothing more asked: put in at once.
		node.keeper.world.taking.forget_asked();
		node.take(since);
		assert_eq!(waiting(node), (0, begun + 2 + most));
		// What waits goes with what's taken, if that stops.
		put(node, 9);
		let Keeper { world, fetch } = &mut *node.keeper;
		world.taking.stop(fetch);
		assert_eq!(waiting(node), (0, 0));
	}

	/// A list doesn't wait, nor what came with it: its parts are to be fetched. And it's
	/// no piece, so it's not held back by a full lot of them.
	#[test]
	fn a_list_is_looked_at_at_once() {
		let mut net = Node::behind("keeper-list");
		net.run(|net| net.nodes[1].keeper.store().state().taking().is_some());
		let since = net.now;
		let node = &mut net.nodes[1];
		let Keeper { world, fetch } = &mut *node.keeper;
		let point = world.taking.point().unwrap().id();
		fetch.forget_units(&point);
		world.taking.forget_asked();
		world.taking.todo().clear();
		// One of 17, of a part where nothing's taken, that has 3 parts of its own; and
		// something else that's asked still.
		let list = out_unit(17, 9).unwrap();
		let parts = list.parts(u64::MAX);
		let has = [0, 5, 63];
		let empty = world.taking.tree().empty(11);
		let hashes: Vec<Hash> = (0..parts.clone().count())
			.map(|k| {
				if has.contains(&k) {
					[k as u8 + 1; 32]
				} else {
					empty
				}
			})
			.collect();
		let mut bytes = Vec::new();
		state_unit::put_list(&hashes, &mut bytes);
		for k in 0..lot::PIECES as u64 {
			let piece = out_unit(11, (k + 1) << 20).unwrap();
			let records = [(piece.base() as u64, [k as u8; 56])];
			world.taking.piece_came(piece, &records, since);
		}
		let hash = world.taking.tree().list_hash(11, 17, &hashes);
		world.taking.ask(list, hash);
		world.taking.ask(out_unit(11, 77).unwrap(), [1; 32]);
		// (Its hashes are held to its own as it comes. And it's of a point far on.)
		world.taking.is_at(u64::MAX);
		let mut wrong = bytes.clone();
		wrong[40] ^= 1;
		assert!(world.taking.has_room(list, &bytes));
		assert!(!world.unit_came(&point, list, &wrong, None));
		assert!(world.unit_came(&point, list, &bytes, None));
		let put = world.taking.waiting().1;
		node.take(since);
		let taking = &mut node.keeper.world.taking;
		assert_eq!(taking.waiting(), (0, put + lot::PIECES as u64));
		let to_fetch: Vec<_> = has
			.iter()
			.map(|&k| (list.part(parts.start + k as u128), hashes[k]))
			.collect();
		assert_eq!(*taking.todo(), to_fetch);
	}

	/// A piece read whole but not of its hash is found false as its lot is put in:
	/// it's not put, it's fetched again, and its sender is banned. One from no one in
	/// particular bans no one.
	#[test]
	fn a_false_piece_is_fetched_again_and_its_sender_banned() {
		let mut net = Node::behind("keeper-false-piece");
		net.run(|net| {
			let world = &net.nodes[1].keeper.world;
			world.store().state().taking().is_some() && !world.taking.asked().is_empty()
		});
		let now = net.now;
		let node = &mut net.nodes[1];
		let Keeper { world, fetch } = &mut *node.keeper;
		let point = world.taking.point().unwrap().id();
		// (With nothing else to fetch.)
		fetch.forget_units(&point);
		world.taking.forget_asked();
		world.taking.todo().clear();
		let root = world.store().state().taking().unwrap().1;
		let piece = out_unit(11, 0).unwrap();
		let mut bytes = vec![0, 1, 0, 0, 0];
		bytes.extend_from_slice(&[7; 56]);
		let put = world.taking.waiting().1;
		let peer = node.keeper.fetch.who_of(0);
		for (from, banned) in [(None, vec![]), (Some(peer), vec![0])] {
			let world = &mut node.keeper.world;
			world.taking.ask(piece, [3; 32]);
			assert!(world.unit_came(&point, piece, &bytes, from));
			assert_eq!(world.taking.waiting().0, 1);
			node.take(now);
			let world = &mut node.keeper.world;
			assert_eq!(world.taking.waiting(), (0, put));
			assert_eq!(world.store().state().taking().unwrap().1, root);
			assert_eq!(*world.taking.todo(), [(piece, [3; 32])]);
			assert_eq!(node.sent.bans, banned);
			node.take(now);
			let Keeper { world, fetch } = &mut *node.keeper;
			assert!(world.taking.todo().is_empty());
			assert_eq!(world.taking.asked(), [(piece, [3; 32])]);
			assert!(fetch.wanted_unit(&point, piece));
			world.taking.forget_asked();
			fetch.forget_units(&point);
		}
	}

	/// What's taken where the point has nothing (as after a fork, or a
	/// state of a chain that went on further) is emptied, a few parts at a
	/// time. Here put in after the top's parts were known: so the swap finds
	/// what's taken isn't the point's, and it's done again from the top.
	#[test]
	fn what_is_taken_where_the_point_has_nothing_is_emptied() {
		let mut net = Node::behind("keeper-empty");
		net.run(|net| net.nodes[1].keeper.store().state().taking().is_some());
		let store = net.nodes[1].keeper.world.store.as_mut().unwrap();
		let state = store.state_mut();
		for k in 1..=6u64 {
			let piece = out_unit(11, k << 24).unwrap();
			state.put_piece(piece, &[(k << 35, [k as u8; 56])]).unwrap();
		}
		net.run(|net| net.synced(1, 0));
		let (a, b) = (&net.nodes[0], &net.nodes[1]);
		let count = |line: &str| b.sent.lines.iter().filter(|l| l.starts_with(line)).count();
		assert_eq!(
			count("The state taken at 16 isn't"),
			1,
			"{:?}",
			b.sent.lines
		);
		assert_eq!(count("Took the state at 16 "), 1, "{:?}", b.sent.lines);
		let state = (b.keeper.store().state(), a.keeper.store().state());
		assert_eq!(state.0.hash(), state.1.hash());
		assert_eq!(b.chain(), a.chain());
	}

	/// Parts are emptied a few at a time, a part a batch at a time: so the chain thread
	/// gives the store back before long, whatever there is.
	#[test]
	fn parts_are_emptied_a_few_at_a_time() {
		let mut net = Node::behind("keeper-few");
		net.run(|net| net.nodes[1].keeper.store().state().taking().is_some());
		let now = net.now;
		let node = &mut net.nodes[1];
		let world = &mut node.keeper.world;
		let state = world.store.as_mut().unwrap().state_mut();
		let empty = crate::state_tree::StateTree::new().empty(35);
		// 6 parts of an output each, and one of 17: more than two batches (7).
		for k in 1..=7u64 {
			let piece = out_unit(11, k << 24).unwrap();
			let outputs = if k == 7 { 17 } else { 1 };
			let records: Vec<_> = (0..outputs)
				.map(|i| ((k << 35) + i, [k as u8; 56]))
				.collect();
			state.put_piece(piece, &records).unwrap();
		}
		// (With nothing else to do.)
		let Keeper { world, fetch } = &mut *node.keeper;
		fetch.forget_units(&world.taking.point().unwrap().id());
		world.taking.forget_asked();
		world.taking.todo().clear();
		for k in 1..=7 {
			(world.taking.todo()).push((Unit::TOP.part(k), empty));
		}
		let left = |node: &Node| {
			let state = node.keeper.store().state();
			(1..=7)
				.filter(|&k| state.taken_in(Unit::TOP.part(k)) > 0)
				.count()
		};
		assert_eq!(left(node), 7);
		// (The last is the first given: so the one of 17, in three, is the last done.)
		assert_eq!(node.take(now), None);
		assert_eq!(node.keeper.world.taking.todo().len(), 0);
		assert_eq!(left(node), 7 - lot::CLEARS);
		assert_eq!(node.take(now), None);
		assert_eq!(left(node), 1);
		// And then what's taken is swapped in: if it's the point's, which it isn't.
		assert_eq!(node.take(now), None);
		assert_eq!(left(node), 0);
		assert!(!node.logged("The state taken at 16 isn't"));
		assert_eq!(node.take(now), None);
		assert!(node.logged("The state taken at 16 isn't"));
		net.run(|net| net.synced(1, 0));
		let (a, b) = (&net.nodes[0], &net.nodes[1]);
		let state = (b.keeper.store().state(), a.keeper.store().state());
		assert_eq!(state.0.hash(), state.1.hash());
	}

	/// Where what's taken has more outputs than a piece can, they're emptied before the
	/// piece is put there, a batch a commit: so what's put never reads more than a piece
	/// holds. It takes the chain thread more than one go, and the piece is kept.
	#[test]
	fn a_piece_where_more_is_taken_is_put_once_thats_emptied() {
		use crate::state_unit::PIECE_OUTPUTS;
		let mut net = Node::behind("keeper-crowded");
		net.run(|net| net.nodes[1].keeper.store().state().taking().is_some());
		let now = net.now;
		let node = &mut net.nodes[1];
		let Keeper { world, fetch } = &mut *node.keeper;
		let point = world.taking.point().unwrap().id();
		fetch.forget_units(&point);
		world.taking.forget_asked();
		world.taking.todo().clear();
		// What's taken has all the outputs the chain began with in the
		// lowest part of 17 (the point's a list), and a piece of it comes,
		// as a peer may send.
		let unit = out_unit(17, 0).unwrap();
		assert!(world.store().state().crowded(unit).unwrap());
		let records = [(5, [2; 56])];
		let hash = world
			.taking
			.tree()
			.records_hash(unit.base() as u64, 17, &records);
		let mut bytes = state_unit::unit_room();
		state_unit::put_piece::<crate::state_tree::Outputs>(unit, &records, &mut bytes);
		world.taking.ask(unit, hash);
		assert!(world.unit_came(&point, unit, &bytes, None));
		let put = world.taking.waiting().1;
		let mut goes = 0;
		while node.keeper.world.taking.waiting().1 == put {
			assert_eq!(node.take(now), None);
			goes += 1;
		}
		// 7 outputs a commit, 4 commits a go.
		assert!(goes >= MANY as usize / (7 * lot::CLEARS), "{goes}");
		const { assert!(MANY as usize > PIECE_OUTPUTS) };
		let world = &mut node.keeper.world;
		let tree = crate::state_tree::StateTree::new();
		let root = tree.records_hash(0, crate::state_tree::HEIGHT, &records);
		assert_eq!(
			world.store().state().taking().unwrap().1,
			crate::state::of_outputs(&root)
		);
		// It isn't asked again. And as it isn't the point's, it's done again from the top.
		assert!(world.taking.asked().is_empty() && world.taking.todo().is_empty());
		net.run(|net| net.synced(1, 0));
		let (a, b) = (&net.nodes[0], &net.nodes[1]);
		assert!(
			b.logged("The state taken at 16 isn't"),
			"{:?}",
			b.sent.lines
		);
		let state = (b.keeper.store().state(), a.keeper.store().state());
		assert_eq!(state.0.hash(), state.1.hash());
		assert!(a.sent.bans.is_empty() && b.sent.bans.is_empty());
	}

	/// Units that may be lists are asked several at once, but only with
	/// room in what's yet to fetch for their parts: so it stays within the
	/// room made for it. One alone always may be.
	#[test]
	fn lists_are_asked_with_room_for_their_parts() {
		let mut net = Node::behind("keeper-lists");
		net.run(|net| net.nodes[1].keeper.store().state().taking().is_some());
		let point = net.nodes[0]
			.keeper
			.store()
			.header(16)
			.unwrap()
			.unwrap()
			.id();
		let keeper = &mut net.nodes[1].keeper;
		let lists = |keeper: &Keeper<Proof>| {
			let asked = keeper.world.taking.asked();
			asked
				.iter()
				.filter(|(unit, _)| unit.below().is_some())
				.count()
		};
		// Nothing asked, then 40 that may be lists to fetch: asked while
		// what's left and all their parts fit in `LISTED` (16 lists').
		keeper.fetch.forget_units(&point);
		keeper.world.taking.forget_asked();
		keeper.world.taking.todo().clear();
		let mut sent = Sent::new();
		let list = |k: u64| out_unit(17, k).unwrap();
		for k in 1..=40 {
			keeper.world.taking.todo().push((list(k), [k as u8; 32]));
		}
		let _ = keeper.world.take_state(&mut keeper.fetch, &mut sent);
		// The 15th leaves 25, and 25 + 16 lists' parts is more.
		assert_eq!(lists(keeper), 15);
		assert_eq!(keeper.world.taking.todo().len(), 25);
		assert_eq!(keeper.world.taking.todo().last().unwrap().0, list(25));
		// Pieces aren't held back by them.
		keeper
			.world
			.taking
			.todo()
			.push((out_unit(11, 7).unwrap(), [7; 32]));
		let _ = keeper.world.take_state(&mut keeper.fetch, &mut sent);
		assert_eq!(lists(keeper), 15);
		assert_eq!(keeper.world.taking.asked().len(), 16);
		// Those the chain thread has count too.
		keeper.fetch.forget_units(&point);
		keeper.world.taking.forget_asked();
		keeper.world.taking.todo().clear();
		for k in 1..=40 {
			keeper.world.taking.todo().push((list(k), [k as u8; 32]));
		}
		keeper.world.taking.has_away(3);
		let _ = keeper.world.take_state(&mut keeper.fetch, &mut sent);
		assert_eq!(lists(keeper), 12);
		keeper.world.taking.has_away(0);
		// With what's left more than fits, one alone.
		keeper.fetch.forget_units(&point);
		keeper.world.taking.forget_asked();
		for k in 41..=1000 {
			keeper.world.taking.todo().push((list(k), [k as u8; 32]));
		}
		let _ = keeper.world.take_state(&mut keeper.fetch, &mut sent);
		assert_eq!(lists(keeper), 1);
		// Pieces, as many as there are rooms for units: not the blocks'.
		keeper.fetch.forget_units(&point);
		keeper.world.taking.forget_asked();
		keeper.world.taking.todo().clear();
		let pieces = fetch::UNIT_ROOMS as u64 + 1;
		const { assert!(fetch::UNIT_ROOMS > SIZES.rooms) };
		for k in 1..=pieces {
			let piece = out_unit(11, k).unwrap();
			let mut hash = [0; 32];
			hash[..8].copy_from_slice(&k.to_le_bytes());
			keeper.world.taking.todo().push((piece, hash));
		}
		let _ = keeper.world.take_state(&mut keeper.fetch, &mut sent);
		assert_eq!(keeper.world.taking.asked().len(), fetch::UNIT_ROOMS);
		assert_eq!(keeper.world.taking.todo().len(), 1);
	}

	/// A node restarted while taking a state goes on with what it took.
	#[test]
	fn a_node_restarted_while_taking_a_state_goes_on() {
		let mut net = Node::behind("keeper-restart");
		net.run(|net| net.nodes[1].keeper.store().state().taking().is_some());
		let b = net.nodes.pop().unwrap();
		let dir = b.dir.clone();
		std::mem::forget(b);
		let b = Node::first_in(dir, MANY, true);
		assert!(b.keeper.store().state().taking().is_some());
		net.nodes.push(b);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let (a, b) = (&net.nodes[0], &net.nodes[1]);
		assert!(b.logged("Took the state at 16 "), "{:?}", b.sent.lines);
		assert_eq!(b.chain(), a.chain());
		assert!(a.sent.bans.is_empty() && b.sent.bans.is_empty());
	}

	/// The network thread goes on as the chain thread puts parts in: it asks for more, and
	/// fills the other lot with what comes. Once that's full, the rest waits, and nothing's
	/// lost.
	#[test]
	fn a_state_is_fetched_while_its_parts_are_put_in() {
		const { assert!(MORE as usize > 6 * lot::PIECES * state_unit::PIECE_OUTPUTS) };
		let mut a = Node::first("keeper-both-a", MORE, true);
		a.mine(22);
		let mut net = Net::new(vec![a, Node::first("keeper-both-b", MORE, false)]);
		net.connect(0, 1);
		net.nodes[1].slow = Some(SECOND);
		net.nodes[1].did = Some(String::new());
		// The first lot is the top alone.
		net.run(|net| net.nodes[1].keeper.world.taking.point().is_some());
		net.run(|net| net.nodes[1].keeper.is_applying());
		let taking = |net: &Net| net.nodes[1].keeper.world.taking.waiting();
		assert_eq!(taking(&net), (0, 0));
		// Then pieces come while others are put in, till there's no more room.
		let mut full = false;
		net.run(|net| {
			let keeper = &net.nodes[1].keeper;
			let world = &keeper.world;
			let waits = taking(net).0 == lot::PIECES && !world.taking.asked().is_empty();
			full |= keeper.is_applying() && waits;
			keeper.tip().height == 16
		});
		assert!(full);
		net.run(|net| net.synced(1, 0));
		let (a, b) = (&net.nodes[0], &net.nodes[1]);
		let count = |line: &str| b.sent.lines.iter().filter(|l| l.starts_with(line)).count();
		assert_eq!(count("Taking the state at "), 1, "{:?}", b.sent.lines);
		assert_eq!(count("The state taken at 16 isn't"), 0);
		assert_eq!(count("Took the state at 16 "), 1);
		// In lots, and then the swap, and the blocks after it. (There was nothing before, so
		// there's nothing to free.)
		let did = b.did.as_deref().unwrap();
		let (put, after) = did.split_once('s').unwrap();
		assert!(put.len() >= 6 && put.chars().all(|c| c == 'p'), "{did}");
		assert_eq!(after, "bbbbbb");
		let state = (b.keeper.store().state(), a.keeper.store().state());
		assert_eq!(state.0.hash(), state.1.hash());
		assert_eq!(b.chain(), a.chain());
		assert!(a.sent.bans.is_empty() && b.sent.bans.is_empty());
	}

	/// While the chain thread swaps a state in, nothing's written to `sync.dat`, which it
	/// makes the rest of the store from: headers wait till that's done.
	#[test]
	fn headers_wait_as_a_state_is_swapped_in() {
		let mut net = Node::behind("keeper-swap");
		net.nodes[1].slow = Some(SECOND);
		net.run(|net| net.nodes[1].keeper.world.taking.is_swapping());
		let file = net.nodes[1].dir.join(sync_file::SYNC_FILE);
		let was = fs::read(&file).unwrap();
		// A block mined, which is told of at once.
		let id = net.nodes[0].mine(1)[0];
		let mut told = false;
		net.run(|net| {
			told |= net.nodes[0].keeper.world.tip.header.id() == id;
			let node = &net.nodes[1];
			if !node.keeper.world.taking.is_swapping() {
				return true;
			}
			assert_eq!(node.keeper.world.sync.tip(), Some(22));
			assert_eq!(fs::read(&file).unwrap(), was);
			false
		});
		assert!(told);
		// (It's told of again: as we tell of less, or within half a minute.)
		let took = net.run(|net| net.synced(1, 0));
		assert!(took <= TIPS_EVERY + 10 * SECOND, "{took}");
		assert_eq!(net.nodes[1].chain(), net.nodes[0].chain());
	}

	/// The same, of what header sync was at, which goes on after: the next chain isn't
	/// begun, and what comes of one waits in its room.
	#[test]
	fn header_sync_waits_as_a_state_is_swapped_in() {
		let mut net = Node::behind("keeper-swap-sync");
		net.nodes[1].slow = Some(SECOND);
		net.run(|net| net.nodes[1].keeper.world.taking.is_swapping());
		let now = net.now;
		let batch = |node: &mut Node| {
			let (world, out) = (&mut node.keeper.world, &mut node.sent);
			fetch::Net::batch(&mut Acting { world, out }, &[9; 32], 0, &[])
		};
		// Told of before.
		let node = &mut net.nodes[1];
		let far = Header {
			height: 40,
			time: crate::mining::now(),
			..Header::default()
		};
		let mut far = (far, 7);
		let before = Header {
			height: 39,
			time: far.0.time - 1,
			..Header::default()
		};
		far.0.before = before.id();
		state_and_work(&mut far.0, far.1, (&node.rules, &before));
		let tip = Tip {
			header: far.0,
			len: 1_000,
			next: far.1,
			work: u64::MAX >> 8,
			hashes: &[[0; packet::SECTION_HASH]],
		};
		let secs = crate::mining::now();
		let world = &mut node.keeper.world;
		world.with_ours(|headers, ours| headers.tip(0, &tip, secs, ours));
		node.poll((now, secs));
		assert!(node.keeper.world.taking.is_swapping());
		assert_eq!(node.keeper.world.headers.syncing(), None);
		assert_eq!(batch(node), Batch::Wait);
		// It's done.
		node.slow = None;
		node.poll((now, secs));
		assert!(!node.keeper.world.taking.is_swapping());
		assert_eq!(node.keeper.world.headers.syncing(), Some(far.0.id()));
		assert_eq!(batch(node), Batch::Held);
	}

	/// The point goes on, or its state isn't wanted any more, while the chain thread has a
	/// lot of it: that's let go once it's back.
	#[test]
	fn a_lot_of_a_state_not_wanted_is_let_go() {
		// Another point: of what's taken, all the same.
		let mut net = Node::behind("keeper-lot-on");
		net.nodes[1].slow = Some(SECOND);
		net.run(|net| net.nodes[1].keeper.is_applying());
		net.nodes[0].mine(4);
		net.run(|net| net.nodes[1].keeper.world.sync.tip() == Some(26));
		assert!(net.nodes[1].keeper.is_applying());
		let point = |net: &Net| net.nodes[1].keeper.world.taking.point().unwrap().height;
		// (It's gone on with as it was, till then.)
		assert_eq!(point(&net), 16);
		net.run(|net| !net.nodes[1].keeper.is_applying() || point(net) == 20);
		net.run(|net| net.synced(1, 0));
		let b = &net.nodes[1];
		assert!(b.logged("Took the state at 20 "), "{:?}", b.sent.lines);
		assert!(!b.logged("The state taken at"), "{:?}", b.sent.lines);
		assert_eq!(b.chain(), net.nodes[0].chain());

		// None: it's given up, once the lot is back, and what was taken is freed. (The
		// chain is gone.) And it's taken again, if it's wanted again.
		let mut net = Node::behind("keeper-lot-none");
		net.nodes[1].slow = Some(SECOND);
		net.run(|net| net.nodes[1].keeper.world.taking.waiting().1 > 0);
		net.run(|net| net.nodes[1].keeper.is_applying());
		net.nodes[1].disconnect(0);
		net.nodes[0].disconnect(1);
		let world = &mut net.nodes[1].keeper.world;
		world.sync.forget().unwrap();
		net.nodes[1].wake = 0;
		net.nodes[1].did = Some(String::new());
		net.step();
		let node = &net.nodes[1];
		assert!(!node.keeper.world.taking.is_on() && node.keeper.is_applying());
		assert!(!node.logged("Gave up"));
		assert!(node.keeper.world.taking.asked().is_empty());
		net.run(|net| net.nodes[1].logged("Gave up the state at 16"));
		net.run(|net| {
			let keeper = &net.nodes[1].keeper;
			!keeper.is_applying() && keeper.store().state().can_take()
		});
		let node = &net.nodes[1];
		assert!(node.keeper.store().state().taking().is_none());
		let did = node.did.as_deref().unwrap();
		assert!(did.starts_with("ptt") && did[1..].chars().all(|c| c == 't'));
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		assert_eq!(net.nodes[1].chain(), net.nodes[0].chain());
	}

	/// `node` has what went of a state to free: a few goes of the chain thread's.
	fn some_went(node: &mut Node) {
		let store = node.keeper.world.store.as_mut().unwrap();
		let state = store.state_mut();
		let point = crate::state::Point {
			height: 4,
			tip: [4; 32],
			next: 1 << 40,
		};
		state.take(point).unwrap();
		for k in 1..=8u64 {
			let piece = out_unit(11, k << 18).unwrap();
			let records: Vec<_> = (0..1_500)
				.map(|at| ((k << 29) + at, [k as u8; 56]))
				.collect();
			state.put_piece(piece, &records).unwrap();
		}
		state.give_up().unwrap();
		assert!(!state.can_take());
		node.wake = 0;
	}

	/// What went of a state is freed a little at a time, a block between each if there
	/// are any: so neither waits for all of the other.
	#[test]
	fn what_went_is_freed_between_blocks() {
		let mut a = Node::new("keeper-between-a");
		a.mine(5);
		let mut b = Node::new("keeper-between-b");
		some_went(&mut b);
		(b.slow, b.did) = (Some(SECOND / 10), Some(String::new()));
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		net.run(|net| {
			let keeper = &net.nodes[1].keeper;
			!keeper.is_applying() && keeper.store().state().can_take()
		});
		let did = net.nodes[1].did.as_deref().unwrap();
		let blocks = did.trim_matches('t');
		assert_eq!(blocks, "btbtbtbtb", "{did}");
		// All the rest once there are no more, one after another.
		assert!(
			did.len() > did.find('b').unwrap() + blocks.len() + 3,
			"{did}"
		);
		let state = net.nodes[1].keeper.world.store.as_mut().unwrap();
		state.state_mut().check(true).unwrap();
	}

	/// Nor does our miner wait for it, or begin again: and what it makes meanwhile is
	/// taken, and applied next.
	#[test]
	fn mining_goes_on_as_what_went_is_freed() {
		let mut node = Node::new("keeper-mine-between");
		node.mine(2);
		some_went(&mut node);
		(node.slow, node.did) = (Some(SECOND), Some(String::new()));
		let mut net = Net::new(vec![node]);
		let moves = net.nodes[0].keeper.moves();
		for _ in 0..3 {
			let was = net.nodes[0].did.as_ref().unwrap().len();
			net.run(|net| net.nodes[0].did.as_ref().unwrap().len() > was);
			let keeper = &mut net.nodes[0].keeper;
			assert!(keeper.is_applying() && keeper.mines() && keeper.may_post());
			assert_eq!(keeper.moves(), moves);
			assert!(keeper.post().unwrap().is_some());
		}
		let node = &mut net.nodes[0];
		node.did = Some(String::new());
		node.mine(1);
		assert!(node.keeper.is_applying() && !node.keeper.mines());
		assert_eq!(node.keeper.tip().height, 2);
		net.run(|net| net.nodes[0].keeper.tip().height == 3);
		assert_eq!(net.nodes[0].did.as_deref(), Some("tb"));
		assert!(net.nodes[0].logged("Mined block 3 "));
	}

	#[test]
	fn a_node_goes_over_to_a_chain_of_more_work() {
		let mut a = Node::new("keeper-more");
		a.mine(6);
		let mut b = Node::new("keeper-less");
		let ours = b.mine(3);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let (a, b) = (&net.nodes[0], &net.nodes[1]);
		assert_eq!(b.chain(), a.chain());
		assert!(!b.chain().iter().any(|header| ours.contains(&header.id())));
		assert!(
			b.logged("Undid 3 blocks, to 0: to go over to a chain of more work"),
			"{:?}",
			b.sent.lines
		);
		// The one of more work kept its own.
		assert_eq!(a.keeper.tip().height, 6);
		assert!(!a.logged("Undid"), "{:?}", a.sent.lines);
	}

	/// Gives `node` the wallet of `entropy`, of 3 addresses, in its
	/// directory: the one there, if there's one. Its keys.
	fn with_wallet(node: &mut Node, entropy: u8) -> Keys<Signing> {
		let keys = Keys::<Signing>::new(&[entropy; 16], &MAIN, 3);
		let path = node.dir.join(wallet::FILE);
		let wallet = Wallet::read(&path, &MAIN).unwrap().unwrap_or_else(|| {
			let record = wallet::seal(&[entropy; 16], "", &mut Rng::new().unwrap());
			let names_key = wallet::names_key(&crate::phrase::seed(&[entropy; 16], &MAIN));
			Wallet::new(&path, &MAIN, record, keys.addresses(), names_key)
		});
		given(node, wallet);
		keys
	}

	/// `node` has `wallet` from now on, as if it had been started with it.
	fn given(node: &mut Node, wallet: Wallet) {
		*node.teller = node.keeper.teller(Some(wallet), 3).unwrap();
		if let Some(aux) = node.keeper.aux_mut() {
			aux.pays = true;
		}
		node.follow(now());
	}

	/// `node`'s wallet pays `amount` to `to`, 30 units a byte: signed, given
	/// to the pool, and kept. Its row.
	fn pay(node: &mut Node, keys: &Keys<Signing>, to: &Address, amount: u64) -> u32 {
		let rules = node.keeper.rules();
		let wallet = node.wallet();
		let plan = wallet.plan(to, &ASKED, Amount::Units(amount), 30, &rules);
		let plan = plan.unwrap();
		let bytes = keys.sign(&plan, &MAIN);
		node.offer(&bytes, now()).unwrap();
		node.teller.wallet_mut().unwrap().sent(&plan, bytes, now())
	}

	#[test]
	fn a_wallet_follows_its_rewards_and_a_fork_takes_them_back() {
		let mut a = Node::new("keeper-wallet-fork-a");
		let keys = with_wallet(&mut a, 1);
		let ours = keys.addresses()[0];
		a.mine_to(3, ours);
		let wallet = a.wallet();
		let reward = wallet.outputs()[0].value();
		assert_eq!(wallet.balance(), (3 * reward, 3 * reward));
		let stages: Vec<Stage> = wallet.rows().iter().map(|row| row.stage).collect();
		assert_eq!(stages, [1, 2, 3].map(Stage::Confirmed));
		assert!(wallet.rows().iter().all(|row| row.kind == Kind::Received));
		assert_eq!(wallet.followed(), Some((3, a.keeper.tip().id())));
		// A chain of more work: what it paid is gone.
		let mut b = Node::new("keeper-wallet-fork-b");
		b.mine(5);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(0, 1));
		let a = &net.nodes[0];
		assert!(a.logged("Undid 3 blocks"), "{:?}", a.sent.lines);
		let wallet = a.wallet();
		assert_eq!((wallet.balance(), wallet.rows().len()), ((0, 0), 0));
		assert_eq!(wallet.followed(), Some((5, a.keeper.tip().id())));
	}

	/// What `node`'s prompt answers `line`.
	fn said(node: &mut Node, line: &str) -> crate::console::Reply {
		let request = crate::console::Request::Line(line.into());
		node.asked(request)
	}

	/// The text `node`'s prompt answers `line`.
	fn said_text(node: &mut Node, line: &str) -> String {
		match said(node, line) {
			crate::console::Reply::Text(text) => text,
			_ => panic!("not text: {line}"),
		}
	}

	/// What `node`'s prompt answers `line`, signed by `keys` and sent: what
	/// it says then.
	fn said_signed(node: &mut Node, keys: &Keys<Signing>, line: &str) -> String {
		use crate::console::{Reply, Request};
		let (plan, ask) = match said(node, line) {
			Reply::Sign { plan, ask, .. } => (plan, ask),
			Reply::Text(text) => panic!("{line}: {text}"),
			_ => panic!("{line}: not a plan"),
		};
		let bytes = keys.sign(&plan, &MAIN);
		match node.asked(Request::Signed(plan, bytes)) {
			Reply::Text(text) => format!("{ask}\n{text}"),
			_ => panic!("not text"),
		}
	}

	/// A commitment can be revealed for 288 blocks after its own, and the
	/// prompt says so to the last of them; then the name can be committed to
	/// again, though the state keeps the commitment for long after.
	#[test]
	fn a_commitment_out_of_its_time_is_none() {
		let mut a = Node::new("keeper-names-late");
		let keys = with_wallet(&mut a, 1);
		a.mine_to(3, keys.addresses()[0]);
		said_signed(&mut a, &keys, "commit alice");
		a.mine(1);
		let until = 4 + crate::name::REVEAL_UNTIL;
		a.mine(until - 1 - 4);
		assert_eq!(
			said_text(&mut a, "names"),
			format!("alice  committed to in block 4: it can be revealed now, until block {until}")
		);
		a.mine(1);
		let slot = a.keeper.store().state().slot_of(4).unwrap().unwrap();
		assert_ne!(slot.commitment, crate::slots::NOTHING);
		assert_eq!(
			said_text(&mut a, "names"),
			"alice  committed to: not in a block"
		);
		assert!(said_text(&mut a, "reveal alice").starts_with("The state has no commitment"));
		let sent = said_signed(&mut a, &keys, "commit alice");
		assert!(sent.contains("\nSent, as row "), "{sent}");
	}

	/// A wallet commits to a name, reveals it in its time, makes it stand for
	/// another of its addresses, and hands it on to another's wallet, which
	/// follows it; it's paid by name. One whose file is lost reveals what it
	/// committed to all the same.
	#[test]
	fn a_wallet_registers_a_name_and_hands_it_on() {
		let mut a = Node::new("keeper-names-wallet-a");
		let keys = with_wallet(&mut a, 1);
		let ours = keys.addresses();
		a.mine_to(3, ours[0]);
		let sent = said_signed(&mut a, &keys, "commit alice");
		let to = crate::address::encode(&ours[0]);
		assert!(
			sent.starts_with(&format!(
				"Commit to registering alice, to stand for {to}, fee: "
			)),
			"{sent}"
		);
		assert!(sent.contains("\nSent, as row "), "{sent}");
		a.mine(1);
		assert_eq!(
			said_text(&mut a, "names"),
			"alice  committed to in block 4: it can be revealed from block 10"
		);
		assert_eq!(
			said_text(&mut a, "reveal alice"),
			"alice was committed to in block 4: it can be revealed from block 10"
		);
		assert_eq!(
			said_text(&mut a, "commit alice"),
			"The wallet committed to alice in block 4: reveal it, from block 10"
		);
		a.mine(5);
		// Its file lost: made again from its phrase, it finds what it
		// committed to in the state.
		std::fs::remove_file(a.dir.join(wallet::FILE)).unwrap();
		let keys = with_wallet(&mut a, 1);
		assert!(a.wallet().committed().is_empty());
		assert_eq!(
			said_text(&mut a, "names"),
			"The wallet has no names, nor commitments to any"
		);
		let other = crate::address::encode(&ours[1]);
		assert!(
			said_text(&mut a, &format!("reveal alice {other}"))
				.starts_with("The state has no commitment of the wallet's to alice standing for ")
		);
		let sent = said_signed(&mut a, &keys, "reveal alice");
		assert!(
			sent.starts_with(&format!("Register alice, to stand for {to}, fee: ")),
			"{sent}"
		);
		a.mine(1);
		assert_eq!(
			said_text(&mut a, "names"),
			format!("alice  stands for {to}, owned by address 0")
		);
		assert_eq!(
			said_text(&mut a, "commit alice"),
			"alice is registered already"
		);
		// Made again from its phrase, it reads its names from the state.
		std::fs::remove_file(a.dir.join(wallet::FILE)).unwrap();
		let keys = with_wallet(&mut a, 1);
		assert_eq!(
			said_text(&mut a, "names"),
			format!("alice  stands for {to}, owned by address 0")
		);
		let record = said_text(&mut a, "name alice");
		assert!(
			record.starts_with(&format!("alice\nowner  {to}\nvalue  {to}\n")),
			"{record}"
		);
		assert_eq!(said_text(&mut a, "name bob"), "bob isn't registered");
		assert!(said_text(&mut a, "name Bob").starts_with("'Bob' isn't a name"));
		// It stands for another of its addresses, and is paid there by name.
		said_signed(&mut a, &keys, &format!("update alice {other}"));
		a.mine(1);
		assert_eq!(
			said_text(&mut a, "names"),
			format!("alice  stands for {other}, owned by address 0")
		);
		match said(&mut a, "send 1 @alice") {
			crate::console::Reply::Sign { plan, .. } => assert_eq!(plan.to, ours[1]),
			_ => panic!("not a plan"),
		}
		assert_eq!(said_text(&mut a, "send 1 @bob"), "bob isn't registered");
		// Handed on to another's wallet, which follows it.
		let mut b = Node::new("keeper-names-wallet-b");
		let theirs = with_wallet(&mut b, 2).addresses();
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let given = crate::address::encode(&theirs[2]);
		let sent = said_signed(&mut net.nodes[0], &keys, &format!("give alice {given}"));
		assert!(
			sent.starts_with(&format!("Give alice to {given}, fee: ")),
			"{sent}"
		);
		net.nodes[0].mine(1);
		net.run(|net| net.synced(1, 0));
		assert_eq!(
			said_text(&mut net.nodes[0], "names"),
			"The wallet has no names, nor commitments to any"
		);
		assert_eq!(
			said_text(&mut net.nodes[1], "names"),
			format!("alice  stands for {given}, owned by address 2")
		);
		assert!(
			said_text(&mut net.nodes[0], &format!("update alice {to}"))
				.starts_with("alice isn't the wallet's: its owner is ")
		);
		// Its history says what it did.
		let rows = said_text(&mut net.nodes[0], "txs");
		// (Of the wallet made again: what it did after.)
		for what in ["update    alice", "give      alice"] {
			assert!(rows.contains(what), "{rows}");
		}
		let a = &net.nodes[0];
		assert!(a.sent.bans.is_empty() && net.nodes[1].sent.bans.is_empty());
	}

	#[test]
	fn a_node_syncs_through_one_that_was_syncing_as_it_connected() {
		// c is told of block 1 by b, still syncing, and fetches part of it;
		// then b tells of block 2, backing block 1's list no more. Block 1
		// is still asked for, of b, and taken.
		let mut a = Node::new("keeper-through-a");
		a.mine(2);
		let b = Node::new("keeper-through-b");
		let c = Node::new("keeper-through-c");
		let mut net = Net::new(vec![a, b, c]);
		net.connect(0, 1);
		net.connect(1, 2);
		net.run(|net| net.synced(1, 0) && net.synced(2, 0));
		assert_eq!(net.nodes[2].chain(), net.nodes[0].chain());
		assert!(net.nodes.iter().all(|node| node.sent.bans.is_empty()));
	}

	/// Gives `node` aux leaves, kept in its dir.
	fn with_aux(node: &mut Node) {
		with_rules(node, (&[], true));
	}

	/// The same, of a node that follows nothing by default but stamps.
	fn with_stamps(node: &mut Node) {
		with_rules(node, (&DEFAULTS[15..], false));
	}

	fn with_rules(node: &mut Node, given: (&[Rule], bool)) {
		let mut aux = crate::aux_node::Aux::open(&node.dir, 8, given).unwrap();
		aux.pays = node.teller.wallet().is_some();
		node.keeper.with_aux(aux);
		*node.reads = AtOnce::new(node.keeper.reads().unwrap());
	}

	#[test]
	fn aux_leaves_are_mined_fetched_and_served_on_by_who_fetched_them() {
		use crate::aux_tree::verify;
		let hex = |byte: u8| Hex(&[byte; 32]).to_string();
		let mut a = Node::new("keeper-aux-a");
		with_stamps(&mut a);
		// A standing leaf, and a once leaf under a subtree.
		let said = said_text(&mut a, &format!("aux keep 4 0 {}", hex(1)));
		assert!(
			said.starts_with(&format!("Our blocks have the leaf {}", hex(1))),
			"{said}"
		);
		said_text(&mut a, &format!("aux once {} under 4 15", hex(2)));
		// And 40 under (8, 200): more than an answer lists, so fetching
		// them goes down through answers of hashes.
		for k in 10..50 {
			said_text(&mut a, &format!("aux once {} under 8 200", hex(k)));
		}
		assert_eq!(
			said_text(&mut a, &format!("aux keep 8 1 {}", hex(3))),
			"That's on the path of our leaf at (4, 0), or it's on its"
		);
		a.mine(2);
		// The once leaf went into block 1 alone.
		let ours = said_text(&mut a, "aux");
		assert!(ours.contains("in block 1 at (4, 15)"), "{ours}");
		let first = a.keeper.store().header(1).unwrap().unwrap();
		let second = a.keeper.store().header(2).unwrap().unwrap();
		assert_ne!(first.aux, second.aux);
		assert!(said_text(&mut a, "aux 1").contains("42 of its leaves are held"));
		assert_eq!(
			said_text(&mut a, "aux get 1"),
			"Fetching block 1's aux leaves under (0, 0): the log says when they're here"
		);
		// b fetches from a; c, which only b is connected to, from b. Before b
		// holds them, b says so: c asks again later.
		let mut b = Node::new("keeper-aux-b");
		with_stamps(&mut b);
		let mut c = Node::new("keeper-aux-c");
		with_stamps(&mut c);
		for node in [&mut a, &mut b, &mut c] {
			said_text(node, "unfollow 4 15");
		}
		let mut net = Net::new(vec![a, b, c]);
		net.connect(0, 1);
		net.connect(1, 2);
		net.run(|net| net.synced(1, 0) && net.synced(2, 0));
		net.run(|net| {
			net.nodes[0].logged("Fetched the aux leaves of block 1 under (0, 0): 42 leaves")
		});
		let said = said_text(&mut net.nodes[2], "aux get 1 4 15");
		assert!(
			said.starts_with("Fetching block 1's aux leaves under (4, 15)"),
			"{said}"
		);
		let begun = net.now;
		net.run(|net| net.now > begun + SECOND);
		assert!(said_text(&mut net.nodes[2], "aux 1").contains("none of its leaves are held"));
		said_text(&mut net.nodes[1], "aux get 1");
		net.run(|net| {
			net.nodes[1].logged("Fetched the aux leaves of block 1 under (0, 0): 42 leaves")
		});
		net.run(|net| {
			net.nodes[2].logged("Fetched the aux leaves of block 1 under (4, 15): 1 leaves")
		});
		// c holds the subtree it asked for (and the rest, as the root's answer
		// lists so few), and its proof checks.
		let held = said_text(&mut net.nodes[2], "aux 1");
		assert!(
			held.contains("42 of its leaves are held") && held.contains(&hex(2)),
			"{held}"
		);
		let id = first.id();
		let kept = &mut net.nodes[2].keeper.aux_mut().unwrap().kept;
		let at = Position::new(4, 15).unwrap();
		let (value, beside) = kept.proof(&id, at).unwrap().unwrap();
		assert!(value == [2; 32] && verify(&value, at, &beside, &first.aux));
		assert!(said_text(&mut net.nodes[2], "aux proof 1 4 15").contains(&hex(2)));
		let list = said_text(&mut net.nodes[2], "aux list");
		assert!(list.contains("fetched (aux drop)"), "{list}");
		assert!(said_text(&mut net.nodes[2], "aux drop 1").starts_with("Let go of block 1's"));
		assert!(net.nodes.iter().all(|node| node.sent.bans.is_empty()));
		// Kept as it restarts: a's leaves, and what it holds of its blocks.
		let dir = net.nodes[0].dir.clone();
		let a = net.nodes.remove(0);
		std::mem::forget(a);
		let mut a = Node::open(dir);
		with_stamps(&mut a);
		assert!(said_text(&mut a, "aux").contains("in block 1 at (4, 15)"));
		assert!(said_text(&mut a, "aux 1").contains("42 of its leaves are held"));
		assert!(said_text(&mut a, "aux off 4 0").contains("no leaves"));
		assert_eq!(
			said_text(&mut a, "aux remove 4 0"),
			"Our blocks commit to no leaves from the next one made"
		);
		a.mine(1);
		assert_eq!(a.keeper.tip().aux, [0; 32]);
	}

	#[test]
	fn aux_leaves_followed_are_fetched_as_blocks_come_and_kept_to_their_keep() {
		use crate::aux_follow::Follow;
		let hex = |byte: u8| Hex(&[byte; 32]).to_string();
		// a commits to a leaf at (4, 15); b follows it, keeping 2 blocks;
		// c, behind b, follows it for good.
		let mut a = Node::new("keeper-follow-a");
		with_stamps(&mut a);
		said_text(&mut a, "unfollow 4 15");
		said_text(&mut a, &format!("aux keep 4 15 {}", hex(1)));
		let mut b = Node::new("keeper-follow-b");
		with_stamps(&mut b);
		let said = said_text(&mut b, "aux follow 4 15 keep=2");
		assert!(
			said.starts_with("Following (4, 15), at most 1048576 bytes a block, kept 2 blocks"),
			"{said}"
		);
		assert!(
			said_text(&mut b, "aux follow 8 241")
				.starts_with("That overlaps the rule following (4, 15)")
		);
		assert!(
			said_text(&mut b, "aux follow 4 0 files")
				.starts_with("That isn't a rule: following files needs a keep")
		);
		let mut c = Node::new("keeper-follow-c");
		with_stamps(&mut c);
		said_text(&mut c, "aux follow 4 15");
		assert!(
			said_text(&mut c, "aux")
				.contains("\nFollowing:\n(4, 15), at most 1048576 bytes a block, kept for good\n")
		);
		let mut net = Net::new(vec![a, b, c]);
		net.connect(0, 1);
		net.run(|net| net.now >= SECOND);
		// c connects later, its rules long told to all (none): it tells b
		// as it connects, and b it.
		net.connect(1, 2);
		net.run(|net| net.now >= 2 * SECOND);
		// Each was told what its peers follow; a follows nothing, so says
		// nothing.
		let follow = Some(Follow {
			at: Position::new(4, 15).unwrap(),
			files: false,
		});
		let follows =
			|net: &Net, of: usize, peer: usize| net.nodes[of].keeper.aux().unwrap().follows[peer];
		assert_eq!(follows(&net, 0, 1)[0], follow);
		assert_eq!(follows(&net, 1, 2)[0], follow);
		assert_eq!(follows(&net, 1, 0)[0], None);
		// Each block a mines is fetched by both, c through b: told by b as
		// it has it, c needn't wait for its next round. Blocks 2 and 3 have a
		// once leaf too, so they're not as block 1 is; block 4 is, and
		// nothing of it is asked for by c, which holds block 1's for good:
		// they're its. (b keeps 2 blocks: block 1's are gone, so it asks.)
		let asks = |net: &Net, of: usize| {
			(net.nodes[of].sent.packets.iter())
				.filter(|(_, len, bytes)| {
					packet::Header::parse(&bytes[..*len]).unwrap().kind == Type::GetLeaves
				})
				.count()
		};
		for height in 1..=4 {
			if height == 2 || height == 3 {
				said_text(
					&mut net.nodes[0],
					&format!("aux once {} 4 {height}", hex(9 + height as u8)),
				);
			}
			net.nodes[0].mine(1);
			if height == 4 {
				let mut asked = 0;
				let line = "Fetched the aux leaves of block 4 under (4, 15), followed: 1 leaves";
				while !(net.nodes[1].logged(line) && net.nodes[2].logged(line)) {
					asked += asks(&net, 2);
					net.step();
				}
				assert_eq!(asked, 0);
				continue;
			}
			let line = format!(
				"Fetched the aux leaves of block {height} under (4, 15), followed: 1 leaves"
			);
			let (mut told, mut miner_told) = (0, 0);
			let took = net.run(|net| {
				miner_told += (net.nodes[0].sent.packets.iter())
					.filter(|(to, len, bytes)| {
						*to == 1
							&& packet::Header::parse(&bytes[..*len]).unwrap().kind
								== Type::HaveLeaves
					})
					.count();
				told += (net.nodes[1].sent.packets.iter())
					.filter(|(to, len, bytes)| {
						*to == 2
							&& packet::Header::parse(&bytes[..*len]).unwrap().kind
								== Type::HaveLeaves
					})
					.count();
				net.nodes[1].logged(&line) && net.nodes[2].logged(&line)
			});
			assert!(took < aux_node::LATER, "{took}");
			// b told c it has them, as c follows them too.
			assert!(told > 0);
			assert!(miner_told > 0);
		}
		let list = said_text(&mut net.nodes[1], "aux list");
		assert!(list.contains("followed to 6"), "{list}");
		// Kept 2 blocks after their own: block 1's and 2's are gone at b, as
		// the tip is 4; c keeps all.
		assert!(said_text(&mut net.nodes[1], "aux 1").contains("none of its leaves are held"));
		assert!(said_text(&mut net.nodes[1], "aux 2").contains("2 of its leaves are held"));
		assert!(said_text(&mut net.nodes[2], "aux 1").contains("1 of its leaves are held"));
		assert!(said_text(&mut net.nodes[2], "aux list").contains("followed "));
		// a asks b who follows the root's subtree: c, once a second.
		let mut ask = [0; MAX_PACKET_SIZE];
		let len = packet::get_followers(challenge(1, 0), Position::ROOT, &mut ask);
		let b = &mut net.nodes[1];
		b.sent.packets.clear();
		let at = (net.now, now());
		for _ in 0..2 {
			b.packet(0, &ask[..len], at);
		}
		let answers: Vec<_> = (b.sent.packets.iter())
			.filter(|(to, len, bytes)| {
				*to == 0 && packet::Header::parse(&bytes[..*len]).unwrap().kind == Type::Followers
			})
			.collect();
		assert_eq!(answers.len(), 1);
		let (_, len, bytes) = answers[0];
		let (back, addrs) = packet::read_followers(&bytes[..*len]).unwrap();
		assert_eq!(back, Position::ROOT);
		assert_eq!(
			addrs.collect::<Vec<_>>(),
			[std::net::SocketAddrV4::new(Ipv4Addr::LOCALHOST, 1002)]
		);
		b.sent.packets.clear();
		// b unfollows: its peers are told, and it fetches no more.
		assert!(
			said_text(&mut net.nodes[1], "aux unfollow 4 15")
				.starts_with("No longer following (4, 15)")
		);
		assert!(said_text(&mut net.nodes[1], "aux unfollow 4 15").starts_with("No rule follows"));
		net.run(|net| follows(net, 0, 1)[0].is_none() && follows(net, 2, 1)[0].is_none());
		// So c, whose only peer b is, finds nobody with block 5's (a once
		// leaf makes it unlike any before), and gives up.
		said_text(&mut net.nodes[0], &format!("aux once {} 4 5", hex(20)));
		net.nodes[0].mine(1);
		let gave_up =
			"Gave up fetching the aux leaves of block 5 under (4, 15), followed: no peer has them";
		net.run(|net| net.nodes[2].logged(gave_up));
		assert!(!net.nodes[1].logged("Fetched the aux leaves of block 5"));
		assert!(net.nodes.iter().all(|node| node.sent.bans.is_empty()));
	}

	/// `node` holds the file at `path`, as `file add` does: copied and
	/// hashed as the prompt's thread does, then told of. Its hash.
	fn file_add(node: &mut Node, path: &std::path::Path) -> Hash {
		let crate::console::Reply::Import {
			dir, path: told, ..
		} = said(node, &format!("file add {}", path.display()))
		else {
			panic!("not an import");
		};
		assert_eq!(told, path.display().to_string());
		let (hash, _) = crate::aux_file::import(&dir, path).unwrap();
		let said = said_text(node, &format!("file added {}", Hex(&hash)));
		assert!(said.starts_with("Holding file "), "{said}");
		hash
	}

	#[test]
	fn aux_files_named_by_leaves_are_fetched_by_followers_and_by_hash() {
		// A file of 40 chunks, so it's fetched down through values.
		let bytes: Vec<u8> = (0..40 * 1024 + 9).map(|k| (k % 253) as u8).collect();
		let mut a = Node::new("keeper-files-a");
		with_stamps(&mut a);
		let source = a.dir.join("the-file");
		fs::write(&source, &bytes).unwrap();
		let hash = file_add(&mut a, &source);
		assert_eq!(hash, crate::blake3::hash(&bytes));
		let hex = Hex(&hash).to_string();
		said_text(&mut a, &format!("aux keep 4 0 {hex}"));
		// And a leaf that names no file.
		said_text(&mut a, &format!("aux keep 4 1 {}", Hex(&[5; 32])));
		let mut b = Node::new("keeper-files-b");
		with_stamps(&mut b);
		let said = said_text(&mut b, "aux follow 4 0 files keep=1");
		assert!(said.ends_with(", and the files they name"), "{said}");
		let mut c = Node::new("keeper-files-c");
		with_stamps(&mut c);
		let mut net = Net::new(vec![a, b, c]);
		net.connect(0, 1);
		net.connect(1, 2);
		net.run(|net| net.now >= SECOND);
		net.nodes[0].mine(1);
		let len = bytes.len();
		let followed =
			format!("Fetched file {hex}, named in block 1's aux leaves, followed: {len} bytes");
		net.run(|net| net.nodes[1].logged(&followed));
		// c asks by hash, of b: too big for what it asks for, skipped; then
		// fetched.
		let said = said_text(&mut net.nodes[2], &format!("file get {hex} max=4K"));
		assert!(said.starts_with("Fetching file "), "{said}");
		let skipped =
			format!("Skipped file {hex}: {len} bytes, more than the most asked for, 4096");
		net.run(|net| net.nodes[2].logged(&skipped));
		said_text(&mut net.nodes[2], &format!("file get {hex}"));
		let fetched = format!("Fetched file {hex}: {len} bytes");
		net.run(|net| net.nodes[2].logged(&fetched));
		let held = net.nodes[2].dir.join("files").join(&hex);
		assert_eq!(fs::read(held).unwrap(), bytes);
		assert!(
			said_text(&mut net.nodes[2], &format!("file get {hex}")).ends_with("is held already")
		);
		let list = said_text(&mut net.nodes[2], "file");
		assert!(list.contains(&hex) && list.contains("fetched"), "{list}");
		// Named again in every block: b holds it on, to the latest's keep.
		net.nodes[0].mine(3);
		net.run(|net| net.synced(1, 0) && net.nodes[1].keeper.aux().unwrap().follow.is_none());
		let then = net.now + SECOND;
		net.run(|net| net.now >= then);
		let list = said_text(&mut net.nodes[1], "file");
		assert!(list.contains("followed to 5"), "{list}");
		// Not let go of and fetched again on the way.
		let named = "Fetched file ";
		let fetched = net.nodes[1]
			.sent
			.lines
			.iter()
			.filter(|line| line.starts_with(named));
		assert_eq!(fetched.count(), 1);
		// Let go of at c.
		assert!(
			said_text(&mut net.nodes[2], &format!("file remove {hex}"))
				.starts_with("Let go of file")
		);
		assert!(!net.nodes[2].dir.join("files").join(&hex).exists());
		assert!(
			said_text(&mut net.nodes[2], &format!("file remove {hex}"))
				.ends_with("isn't held by file add or file get")
		);
		assert!(net.nodes.iter().all(|node| node.sent.bans.is_empty()));
		// A FILE that doesn't hold bans its sender: b's answer to c's next
		// ask is lost, and a false one comes.
		said_text(&mut net.nodes[2], &format!("file get {hex}"));
		let (id, _) = lost_ask(&mut net, 2, 1, Type::GetFile);
		answered_with(&mut net, 2, 1, (Type::File, id), &[7; 64]);
		assert_eq!(net.nodes[2].sent.bans, [1]);
	}

	/// The next ask of `kind` from `node` to `peer`, lost on its way: its ID,
	/// and what it asked.
	fn lost_ask(
		net: &mut Net,
		node: usize,
		peer: usize,
		kind: Type,
	) -> ([u8; 16], packet::GetBlock) {
		let is = |(to, len, bytes): &(usize, usize, [u8; MAX_PACKET_SIZE])| {
			let header = packet::Header::parse(&bytes[..*len]).unwrap();
			*to == peer && header.kind == kind
		};
		net.run(|net| net.nodes[node].sent.packets.iter().any(is));
		let packets = &mut net.nodes[node].sent.packets;
		let at = packets.iter().position(is).unwrap();
		let (_, len, bytes) = packets.remove(at);
		let header = packet::Header::parse(&bytes[..len]).unwrap();
		(header.id, packet::read_get_block(&bytes[..len]).unwrap())
	}

	/// `node` gets `piece` (of a packet's bytes at the most) from its
	/// connection `from`, in answer to the ask `id`.
	fn answered_with(net: &mut Net, node: usize, from: usize, of: (Type, [u8; 16]), piece: &[u8]) {
		let mut packet = [0; MAX_PACKET_SIZE];
		let len = packet::piece_fragment(of, piece, 0, &mut packet);
		let at = (net.now, now());
		let node = &mut net.nodes[node];
		node.packet(from, &packet[..len], at);
	}

	#[test]
	fn aux_files_a_rule_names_are_at_most_32_a_block_and_held_ones_held_on() {
		let mut a = Node::new("keeper-files-rule");
		with_aux(&mut a);
		said_text(&mut a, "aux follow 4 0 files keep=1");
		let source = a.dir.join("held");
		fs::write(&source, [3; 100]).unwrap();
		let held = file_add(&mut a, &source);
		let aux = a.keeper.aux_mut().unwrap();
		// Block 7 has 40 leaves under the rule, the first naming a file held.
		let (id, at) = ([9; 32], Position::new(4, 0).unwrap());
		let mut taken = Answers::default();
		for index in 0..40 {
			let leaf = crate::aux_tree::Leaf {
				at: Position::new(12, index).unwrap(),
				value: if index == 0 { held } else { [index as u8; 32] },
			};
			let answer = crate::aux_tree::Answer::of(&[leaf], leaf.at);
			let hash = answer.hash_at(leaf.at, leaf.at).unwrap();
			taken.push(leaf.at, hash, &answer);
		}
		let hold = (Why::Followed, 8);
		aux.kept.put((&id, 7), hold, &taken, false).unwrap();
		let mut under = Under::new(at, 0);
		under.leaves = 40;
		queue_files(aux, (&id, 7), &under, 0, &mut a.sent);
		// The held one's held for the rule too; the rest, up to 32, queued.
		let file = aux.files.get(&held).unwrap();
		assert!(file.is(crate::aux_file::Why::Followed) && file.until == 8);
		assert_eq!(aux.file_queue.len(), aux_node::FILES_A_BLOCK - 1);
		// One held as it's come to be fetched is held for its rule.
		aux.file_queue.clear();
		aux.queue_file(aux_node::FileWanted {
			hash: held,
			block: (id, 9),
			rule: at,
			nth: 0,
			until: 10,
			max: 1000,
			tries: aux_node::Tries::default(),
		});
		let Keeper { fetch, world } = &mut *a.keeper;
		let aux = world.aux.as_mut().unwrap();
		drive_files(aux, 0, fetch, &mut a.sent);
		assert!(aux.file_queue.is_empty());
		assert_eq!(aux.files.get(&held).unwrap().until, 10);
		// Others wait while nobody's there to ask, and that's no try.
		queue_files(aux, (&id, 7), &under, 0, &mut a.sent);
		let waiting = aux.file_queue.len();
		for now in [0, 5 * SECOND, 60 * SECOND] {
			assert_eq!(
				drive_files(aux, now, fetch, &mut a.sent),
				Some(now + SECOND)
			);
		}
		assert!(aux.file_follow.is_none() && aux.file_queue.len() == waiting);
		assert!(aux.file_queue.iter().all(|file| file.tries.made == 0));
	}

	/// A terminal with lines typed at it, and what's said.
	struct Lines(std::collections::VecDeque<String>, Vec<String>);

	impl crate::console::Terminal for Lines {
		fn line(&mut self, _: &str) -> Option<String> {
			self.0.pop_front()
		}

		fn secret(&mut self, _: &str) -> Option<String> {
			None
		}

		fn say(&mut self, text: &str) {
			self.1.push(text.into());
		}
	}

	/// What `node`'s prompt says to `line`, typed.
	fn prompted(node: &mut Node, line: String) -> Vec<String> {
		all_prompted(node, &[&line])
	}

	/// And to `typed`, line by line.
	fn all_prompted(node: &mut Node, typed: &[&str]) -> Vec<String> {
		let typed = typed.iter().map(|line| line.to_string()).collect();
		let mut lines = Lines(typed, Vec::new());
		crate::console::prompt::<Signing>(&mut lines, &MAIN, &mut |request| {
			Some(node.asked_once(request))
		});
		lines.1
	}

	/// `node` polled, as its loop would.
	fn polled(node: &mut Node) {
		node.poll((SECOND, now()));
	}

	#[test]
	fn a_file_published_is_held_named_replaced_and_let_go_of() {
		let mut a = Node::new("keeper-publish");
		with_stamps(&mut a);
		let hex = |bytes: &[u8]| Hex(&crate::blake3::hash(bytes)).to_string();
		let holds = |a: &Node, bytes: &[u8]| {
			let files = &a.keeper.aux().unwrap().files;
			let held = files.get(&crate::blake3::hash(bytes)).copied();
			let there = files.dir().join(hex(bytes)).exists();
			assert_eq!(held.is_some(), there);
			held.map(|held| held.ours_until)
		};
		let path = a.dir.join("a  file.txt");
		let publish = |a: &mut Node, at: &str| {
			let said = prompted(a, format!("publish {at} {}", path.display()));
			assert_eq!(said.len(), 1, "{said:?}");
			said[0].clone()
		};
		fs::write(&path, b"one").unwrap();
		let said = publish(&mut a, "4 0");
		assert!(
			said.starts_with(&format!("Publishing {} (3 bytes) at (4, 0)", hex(b"one"))),
			"{said}"
		);
		assert!(!said.contains("in place"), "{said}");
		let list = prompted(&mut a, "publish".into())[0].clone();
		assert!(
			list.contains("in no block of ours yet; 3 bytes, "),
			"{list}"
		);
		a.mine(2);
		polled(&mut a);
		let list = prompted(&mut a, "publish".into())[0].clone();
		assert!(
			list.contains("in 2 of the last 100 blocks, the latest 2; 3 bytes, "),
			"{list}"
		);
		assert_eq!(holds(&a, b"one"), Some(0));
		// Changed, and published in its place: the old one's held a while.
		fs::write(&path, b"two!").unwrap();
		assert!(publish(&mut a, "4 0").ends_with(", in place of the one before"));
		a.mine(1);
		polled(&mut a);
		assert_eq!(
			(holds(&a, b"one"), holds(&a, b"two!")),
			(Some(3 + 1008), Some(0))
		);
		// The first again: held as it was.
		fs::write(&path, b"one").unwrap();
		publish(&mut a, "4 0");
		a.mine(1);
		polled(&mut a);
		assert_eq!(
			(holds(&a, b"one"), holds(&a, b"two!")),
			(Some(0), Some(4 + 1008))
		);
		// While it's published it can't be let go of; then it can.
		let remove = format!("file remove {}", hex(b"one"));
		assert!(said_text(&mut a, &remove).contains("'unpublish' takes that out"));
		assert!(prompted(&mut a, "unpublish 4 0".into())[0].starts_with("No longer publishing"));
		assert_eq!(
			prompted(&mut a, "unpublish 4 0".into()),
			["Nothing's published at (4, 0)"]
		);
		assert!(said_text(&mut a, &remove).starts_with("Let go of file"));
		assert_eq!(holds(&a, b"one"), None);
		// To its height, and no further; unless it's added as well.
		assert_eq!(file_add(&mut a, &path), crate::blake3::hash(b"one"));
		let files = &mut a.keeper.aux_mut().unwrap().files;
		files.keep_ours(4 + 1008, 1008, |_| false);
		assert!(holds(&a, b"two!").is_some());
		let files = &mut a.keeper.aux_mut().unwrap().files;
		files.keep_ours(5 + 1008, 1008, |_| false);
		assert!(holds(&a, b"two!").is_none() && holds(&a, b"one").is_some());
		// Not where stamps go, on another's path, nor what isn't a place or
		// a file: and nothing's held for it.
		fs::write(&path, b"three").unwrap();
		publish(&mut a, "5 2");
		for (at, why) in [
			("4 15", "is where stamps go"),
			("5 31", "is where stamps go"),
			("3 7", "is where stamps go"),
			("4 1", "on the path of our leaf"),
			("4 16", "isn't a position"),
		] {
			fs::write(&path, at).unwrap();
			let said = publish(&mut a, at);
			assert!(said.contains(why), "{at}: {said}");
			assert_eq!(holds(&a, at.as_bytes()), None);
		}
		let said = prompted(&mut a, "publish 4 3 not-there".into());
		assert!(
			said.len() == 1 && said[0].contains("couldn't be held"),
			"{said:?}"
		);
		// A node that doesn't mine says so.
		a.keeper.aux_mut().unwrap().mines = false;
		assert!(publish(&mut a, "4 3").contains("This node doesn't mine"));
	}

	/// What `node`'s prompt answers each line: what it should, or begins with
	/// it if that ends in `..`.
	fn answers(node: &mut Node, lines: &[(&str, &str)]) {
		for (line, says) in lines {
			let said = said_text(node, line);
			match says.strip_suffix("..") {
				Some(says) => assert!(said.starts_with(says), "{line}: {said}"),
				None => assert_eq!(said, *says, "{line}"),
			}
		}
	}

	#[test]
	fn a_node_without_a_wallet_or_aux_leaves_says_so() {
		use crate::console::{Reply, Request, answer};
		let mut a = Node::new("keeper-bare");
		let no_wallet = "There's no wallet: the node was started with --no-wallet.";
		let no_aux = "This node keeps no aux leaves";
		answers(
			&mut a,
			&[
				("balance", no_wallet),
				("SEND 1 x", no_wallet),
				("password", no_wallet),
				("aux", no_aux),
				("aux get 1", no_aux),
				("publish", no_aux),
				("stamp x", no_aux),
				("file", "This node keeps no aux leaves, nor files"),
				("peers", "There's no peer table."),
				("peers x", "peers [all]"),
				("", ""),
				(
					"nonsense",
					"There's no command 'nonsense': 'help' says what there are",
				),
			],
		);
		// Nor is what another's wallet signed sent, or a password kept.
		let mut b = Node::new("keeper-bare-b");
		let keys = with_wallet(&mut b, 1);
		b.mine_to(1, keys.addresses()[0]);
		let to = crate::address::encode(&[9; 32]);
		let Reply::Sign { plan, .. } = said(&mut b, &format!("send 1 {to}")) else {
			panic!("not a plan");
		};
		let bytes = keys.sign(&plan, &MAIN);
		for request in [Request::Signed(plan, bytes), Request::Record(vec![1])] {
			match a.asked(request) {
				Reply::Text(said) => assert_eq!(said, no_wallet),
				_ => panic!("not text"),
			}
		}
		assert!(a.pool_at_tip().is_empty());
		// With a peer table, what's in it.
		let table = std::sync::Mutex::new(crate::peers::Peers::new(
			crate::config::NodeConfig::default().peer_limits(),
			[].into_iter(),
			std::time::Instant::now(),
			&std::sync::Arc::default(),
		));
		let request = Request::Line("peers".into());
		match answer(&mut a.keeper, request, Some(&table)) {
			Reply::Text(said) => assert!(said.starts_with("0 connected"), "{said}"),
			_ => panic!("not text"),
		}
	}

	#[test]
	fn what_is_typed_wrong_of_names_and_payments_is_told() {
		let mut a = Node::new("keeper-names-wrong");
		let keys = with_wallet(&mut a, 1);
		answers(&mut a, &[("outputs", "The wallet has no outputs")]);
		let ours = keys.addresses();
		let ours = [0, 1].map(|n| crate::address::encode(&ours[n]));
		a.mine_to(3, keys.addresses()[0]);
		let [to, other] = [&ours[0], &ours[1]];
		let not_a_fee = "'x' isn't a fee: a number of units a byte";
		let lines = [
			("name".into(), "name NAME"),
			("commit".into(), "commit NAME [ADDRESS] [FEE]"),
			("reveal".into(), "reveal NAME [ADDRESS] [FEE]"),
			("update alice".into(), "update NAME ADDRESS [FEE]"),
			("give".into(), "give NAME ADDRESS [FEE]"),
			("commit Al".into(), "'Al' isn't a name.."),
			("commit alice x".into(), "'x' isn't an address"),
			("update alice x".into(), "'x' isn't an address"),
			("commit alice @bob".into(), "bob isn't registered"),
			(format!("commit alice {to} x"), not_a_fee),
			(format!("give alice {to} x"), not_a_fee),
			(format!("update alice {to}"), "alice isn't registered"),
			(
				format!("send 0.00000001 {to}"),
				"That's less than the least an output can be worth",
			),
		];
		let lines = lines.each_ref().map(|(line, says)| (line.as_str(), *says));
		answers(&mut a, &lines);
		// What a row did to a name is told, and when more's paid for it.
		let row = |a: &Node| a.wallet().rows().last().unwrap().number;
		let told = |a: &mut Node, line: &str, did: &str, ask: &str| {
			said_signed(a, &keys, line);
			let n = row(a);
			let said = said_text(a, &format!("txs {n}"));
			assert!(said.starts_with(&format!("Row {n}: {did}, fee ")), "{said}");
			let said = said_signed(a, &keys, &format!("bump {n}"));
			assert!(
				said.starts_with(&format!("Replace row {n}: {ask}, fee: ")),
				"{said}"
			);
			a.mine(1);
		};
		let stands = format!("alice, to stand for {to}");
		told(
			&mut a,
			"commit alice",
			"commit alice",
			&format!("Commit to registering {stands}"),
		);
		a.mine(5);
		told(
			&mut a,
			"reveal alice",
			"reveal alice",
			&format!("Register {stands}"),
		);
		answers(
			&mut a,
			&[
				("reveal alice", "alice is registered already"),
				(&format!("update alice {to}"), "alice is that already"),
			],
		);
		told(
			&mut a,
			&format!("update alice {other}"),
			"update alice",
			&format!("Make alice stand for {other}"),
		);
		let rows = said_text(&mut a, "txs all");
		for what in ["commit    alice", "reveal    alice", "update    alice"] {
			assert!(rows.contains(what), "{rows}");
		}
		assert_eq!(
			said_text(&mut a, "names"),
			format!("alice  stands for {other}, owned by address 0")
		);
	}

	#[test]
	fn what_is_typed_wrong_of_leaves_files_and_stamps_is_told() {
		let mut a = Node::new("keeper-aux-wrong");
		with_stamps(&mut a);
		let [one, two] = [1, 2].map(|byte| Hex(&[byte; 32]).to_string());
		let not_hex = "'x' isn't 64 hex digits";
		// With nothing held, nor any block.
		answers(
			&mut a,
			&[
				("aux list", "No blocks' leaves are held"),
				("file", "No files are held"),
				("aux 0", "Block 0 has no aux leaves"),
				("aux get 0", "Block 0 has no aux leaves"),
				("file at 0 4 0", "Block 0 has no aux leaves"),
				("aux 7", "There's no block 7"),
				("aux get 7", "There's no block 7"),
				("aux get x", "'x' isn't a block's height"),
				("aux get 0 4 99", "(4, 99) isn't a position.."),
				("aux get 0 4 0 files 5", "'5' isn't max=SIZE.."),
				("aux what", crate::aux_console::USAGE),
				("aux keep 4 0 x", not_hex),
				("aux keep 4 99 x", "(4, 99) isn't a position.."),
				("aux once x under 4 0", not_hex),
				("aux once x 4 0", not_hex),
				("aux off x", not_hex),
				("aux off 4 0", "There's no such leaf of ours"),
				("aux remove 4 0", "There's no such leaf of ours"),
				("aux follow", "That isn't a rule: a position is.."),
				("aux unfollow 9 9", "No rule follows (9, 9)"),
				("aux proof x 4 0", "'x' isn't a block's height"),
				("aux drop x", "'x' isn't a block's height"),
				("file what", crate::aux_console::FILE_USAGE),
				("file get x", not_hex),
				("file added x", not_hex),
				("publish 4", "publish DEPTH INDEX PATH"),
				("published 4 0 x", "not a hash"),
				("unpublish 4", "unpublish DEPTH INDEX"),
				("unfollow 4", "unfollow DEPTH INDEX"),
				("show 4", "show DEPTH INDEX"),
				(
					"follow 4 x",
					"follow DEPTH INDEX [keep=BLOCKS] [max=SIZE]: ..",
				),
				(
					"follow 4 15 max=x",
					"follow DEPTH INDEX [keep=BLOCKS] [max=SIZE]: ..",
				),
				("stamp", "Nothing's being stamped: stamp FILE\n.."),
				("stamp \"a\" b", "stamp FILE|HASH [FEE|mine]"),
				("stamp a mine 30", "stamp FILE|HASH [FEE|mine]"),
				("stamped", "There's no command 'stamped' like that"),
				("stamped x y", "not a hash"),
				("stamp-paid - x y", "not a hash"),
				("stamp-of x y", "not a hash"),
				("verify", "verify FILE|HASH [> PROOF]"),
				("verify > x", "verify FILE|HASH [> PROOF]"),
				("verify-proof", "verify-proof PROOF [FILE|HASH]"),
			],
		);
		// Our leaves: one on another's path, or that's ours, or that there's
		// no room for.
		let keep = format!("aux keep 4 0 {one}");
		let deep = |value: &str| format!("aux once {value} under 32 5");
		answers(
			&mut a,
			&[
				(&keep, "Our blocks have the leaf .."),
				(&keep, "That leaf is ours already"),
				(
					&format!("aux once {two} 5 1"),
					"That's on the path of our leaf at (4, 0), or it's on its",
				),
				(&deep(&two), "That's on the path of our leaf at (4, 0).."),
				("aux remove 4 0", "Our blocks commit to no leaves.."),
				(&deep(&one), "Our blocks have the leaf .."),
				(&deep(&two), "There's no room for another under (32, 5)"),
				// By its value too.
				(
					&format!("aux off {one}"),
					"Our blocks commit to no leaves from the next one made",
				),
				(&format!("aux on {one}"), "Our blocks commit to the root .."),
			],
		);
		assert!(said_text(&mut a, "aux").contains("\nonce      waiting"));
		said_text(&mut a, &format!("aux off {one}"));
		assert!(said_text(&mut a, "aux").contains("\nonce      off"));
		let none = format!("{two} waiting");
		assert!(!said_text(&mut a, "stamp").contains(&none));
		said_text(&mut a, &format!("aux remove {one}"));
		// A block of ours: held, and nothing else is of it.
		said_text(&mut a, &format!("aux keep 4 0 {one}"));
		said_text(&mut a, &format!("aux once {two} 4 1"));
		assert!(said_text(&mut a, "stamp").contains(&format!("{two} waiting for a block")));
		a.mine(1);
		assert!(said_text(&mut a, "stamp").contains(&format!("{two} in block 1")));
		answers(
			&mut a,
			&[
				(
					"aux proof 1 4 3",
					"No leaf at (4, 3) of block 1 is held here",
				),
				("aux drop 1", "No fetched leaves of block 1 are held"),
			],
		);
		assert!(said_text(&mut a, "aux list").contains("\n1        mined here"));
		// Where each file is, of leaves that name none here.
		let said = said_text(&mut a, "file at 1 0 0");
		assert!(said.ends_with("\n'file get HASH' fetches one"), "{said}");
		// As many rules as there may be, and stamps' besides.
		for index in 0..crate::aux_follow::RULES {
			let said = said_text(&mut a, &format!("aux follow 6 {index}"));
			assert!(said.starts_with("Following (6, "), "{said}");
		}
		answers(
			&mut a,
			&[
				(
					"aux follow 6 9",
					"There are 4 rules already, the most besides those at (4, 0) to (4, 15)",
				),
				("follow 6 9", "There are 4 rules already, .."),
				(
					"follow 4 9",
					"Following (4, 9), files, at most 1048576 bytes a block, kept 100 blocks: ..",
				),
				(
					"aux follow 5 0",
					"That overlaps the rule following (6, 0): unfollow it first",
				),
			],
		);
		// One fetch at a time.
		answers(
			&mut a,
			&[
				("aux get 1", "Fetching block 1's aux leaves.."),
				(
					"aux get 1",
					"Block 1's aux leaves are being fetched: one at a time",
				),
				(&format!("file get {one}"), "Fetching file .."),
				(
					&format!("file get {two}"),
					&format!("File {one} is being fetched: one at a time"),
				),
			],
		);
	}

	#[test]
	fn a_file_held_for_a_rule_or_for_a_while_is_told_as_it_is() {
		let mut a = Node::new("keeper-files-whys");
		with_aux(&mut a);
		let path = a.dir.join("the file");
		fs::write(&path, b"held").unwrap();
		let hash = file_add(&mut a, &path);
		let hex = Hex(&hash).to_string();
		prompted(&mut a, format!("publish 4 0 {}", path.display()));
		let hold = |a: &mut Node, until| {
			let files = &mut a.keeper.aux_mut().unwrap().files;
			let held = files.hold(&hash, aux_file::Why::Followed, until);
			assert!(held);
		};
		hold(&mut a, 9);
		let whys = |a: &mut Node| {
			let said = said_text(a, "file");
			let line = said.lines().nth(1).unwrap().to_string();
			assert!(
				said.ends_with("\n1 files, 4 bytes with their trees"),
				"{said}"
			);
			line.strip_prefix(&format!("{hex} 4            "))
				.unwrap()
				.to_string()
		};
		assert_eq!(whys(&mut a), "added, ours, followed to 9");
		hold(&mut a, crate::aux_kept::FOREVER);
		// No longer published: ours for a while yet.
		said_text(&mut a, "unpublish 4 0");
		polled(&mut a);
		let mut net = Net::new(vec![a]);
		net.nodes[0].mine(1);
		net.run(|net| net.now >= SECOND);
		let a = &mut net.nodes[0];
		assert_eq!(whys(a), format!("added, ours to {}, followed", 1 + 1008));
		// It's a rule's still, once it's let go of.
		let remove = format!("file remove {hex}");
		answers(
			a,
			&[(
				&remove,
				&format!("File {hex} is held still, as a rule follows it"),
			)],
		);
		assert_eq!(whys(a), "followed");
	}

	/// A file that can't be written: a directory is where it's written first.
	fn unwritable(node: &Node, file: &str) -> PathBuf {
		let path = node.dir.join(format!("{file}.tmp"));
		fs::create_dir(&path).unwrap();
		path
	}

	#[test]
	fn what_cant_be_written_is_told_and_the_node_goes_on() {
		use crate::{aux_file, aux_follow, aux_own};
		let mut a = Node::new("keeper-unwritable");
		let keys = with_wallet(&mut a, 1);
		with_aux(&mut a);
		let path = a.dir.join("the file");
		fs::write(&path, b"held").unwrap();
		let held = Hex(&file_add(&mut a, &path)).to_string();
		let [one, two] = [1, 2].map(|byte| Hex(&[byte; 32]).to_string());
		said_text(&mut a, &format!("aux keep 5 0 {one}"));
		said_text(&mut a, &format!("aux once {two} 5 1"));
		said_text(&mut a, "aux follow 5 0");
		let kept = [
			aux_own::FILE,
			aux_follow::FILE,
			aux_file::INDEX,
			wallet::FILE,
		];
		let bytes = kept.map(|file| fs::read(a.dir.join(file)).unwrap());
		let made = kept.map(|file| unwritable(&a, file));
		// Each is done, and stands: what's said says so, and that it isn't on the disk.
		let couldnt = |which: &str| format!("\n{which} couldn't be written: ");
		let leaves = couldnt("The file of our leaves");
		let rules = couldnt("The file of our rules");
		let index = couldnt("The index of held files");
		let secs = now();
		for (line, says, which) in [
			(
				format!("aux keep 5 2 {one}"),
				"Our blocks have the leaf ",
				&leaves,
			),
			("aux off 5 0".into(), "Our blocks commit to ", &leaves),
			(format!("stamp {one} mine"), "Stamping ", &leaves),
			("aux follow 5 2".into(), "Following ", &rules),
			("aux unfollow 5 0".into(), "No longer following ", &rules),
			(format!("file get {held}"), "File ", &index),
			(format!("file remove {held}"), "Let go of file ", &index),
		] {
			let said = said_text(&mut a, &line);
			assert!(
				said.starts_with(says) && said.contains(which),
				"{line}: {said}"
			);
			assert!(said.contains("It's tried again each minute"), "{said}");
		}
		// (What only asks has nothing to say of it, and isn't kept waiting.)
		assert!(!said_text(&mut a, "aux").contains("couldn't"));
		// The file's here, and its leaf, and neither file can say so.
		let other = a.dir.join("another");
		fs::write(&other, b"other").unwrap();
		let publish = format!("publish 4 3 {}", other.display());
		let said = prompted(&mut a, publish).join("\n");
		assert!(said.starts_with("Publishing "), "{said}");
		assert!(said.contains(&leaves) && said.contains(&index), "{said}");
		// Blocks are mined all the same: the log says what wasn't kept.
		a.mine_to(3, keys.addresses()[0]);
		polled(&mut a);
		assert!(a.logged("The wallet's file couldn't be written: "));
		let to = crate::address::encode(&[9; 32]);
		let said = said_signed(&mut a, &keys, &format!("send 1 {to}"));
		let wallet_s = couldnt("The wallet's file");
		assert!(
			said.contains("\nSent, as row ") && said.contains(&wallet_s),
			"{said}"
		);
		let record = wallet::seal(&[1; 16], "new", &mut Rng::new().unwrap());
		let request = crate::console::Request::Record(record.clone());
		match a.asked(request) {
			crate::console::Reply::Text(said) => {
				assert!(said.starts_with("The wallet's password is set."), "{said}");
				assert!(said.contains(&wallet_s), "{said}");
			}
			_ => panic!("not text"),
		}
		// What was in each file before is whole.
		for (file, bytes) in kept.iter().zip(&bytes) {
			assert_eq!(fs::read(a.dir.join(file)).unwrap(), *bytes, "{file}");
		}
		// It's tried again once a minute is up, and not till then.
		let tries = |a: &Node| {
			let lines = a.sent.lines.iter();
			lines
				.filter(|line| line.contains("couldn't be written"))
				.count()
		};
		let before = tries(&a);
		a.poll((SECOND, secs + 30));
		assert_eq!(tries(&a), before);
		for path in made {
			fs::remove_dir(path).unwrap();
		}
		a.poll((SECOND, now() + 61));
		assert_eq!(tries(&a), before);
		assert!(a.keeper.is_filed() && a.keeper.unfiled().is_empty());
		let aux = Aux::open(&a.dir, 8, (&[], true)).unwrap();
		let node = a.keeper.aux().unwrap();
		assert_eq!(aux.mine.leaves(), node.mine.leaves());
		assert!(aux.mine.leaves().len() >= 4, "{:?}", aux.mine.leaves());
		assert!(aux.rules.all().eq(node.rules.all()));
		assert_eq!(aux.files.held(), node.files.held());
		assert_eq!(aux.files.held().len(), 1);
		let kept = Wallet::read(&a.dir.join(wallet::FILE), &MAIN).unwrap();
		let kept = kept.unwrap();
		assert_eq!(kept.record(), record);
		assert_eq!(kept.rows(), a.wallet().rows());
		// One that's changed meanwhile is tried at once.
		let made = unwritable(&a, aux_own::FILE);
		assert!(said_text(&mut a, "unpublish 4 3").contains(&leaves));
		fs::remove_dir(made).unwrap();
		let said = said_text(&mut a, "aux on 5 0");
		assert!(said.starts_with("Our blocks commit to") && !said.contains("couldn't"));
	}

	/// While the disk is slow, what's to be written waits, and nothing else does: the
	/// chain is followed, files are fetched, and whatever changes goes with the next
	/// write.
	#[test]
	fn a_slow_disk_holds_up_nothing_but_what_is_written() {
		let mut a = Node::new("keeper-slow-disk-a");
		with_stamps(&mut a);
		let mut hashes = Vec::new();
		for byte in [1, 2] {
			let source = a.dir.join(format!("source-{byte}"));
			fs::write(&source, [byte; 100]).unwrap();
			hashes.push(file_add(&mut a, &source));
		}
		let hexes: Vec<_> = hashes.iter().map(|hash| Hex(hash).to_string()).collect();
		for (k, hex) in hexes.iter().enumerate() {
			said_text(&mut a, &format!("aux keep 4 {k} {hex}"));
		}
		let mut b = Node::new("keeper-slow-disk-b");
		let keys = with_wallet(&mut b, 1);
		with_stamps(&mut b);
		for k in 0..2 {
			let said = said_text(&mut b, &format!("aux follow 4 {k} files keep=0"));
			assert!(said.starts_with("Following "), "{said}");
		}
		let dir = b.dir.clone();
		let written = |of: &dyn Fn(&Aux) -> usize| {
			// (A copy, as opening it lets go of what isn't held.)
			let copy = temp_dir("keeper-slow-disk-copy");
			for file in [crate::aux_own::FILE, crate::aux_follow::FILE] {
				let _ = fs::copy(dir.join(file), copy.join(file));
			}
			let count = of(&Aux::open(&copy, 8, (&DEFAULTS[15..], false)).unwrap());
			fs::remove_dir_all(&copy).unwrap();
			count
		};
		let rules = |aux: &Aux| aux.rules.all().count();
		assert_eq!(written(&rules), 3);
		b.poll((0, now()));
		b.sent.stuck = true;
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.now >= SECOND);
		// It follows the chain, and fetches the first of the files the leaves name: that's
		// here, and isn't held till it's on the disk. The next isn't begun till then.
		net.nodes[0].mine_to(3, keys.addresses()[0]);
		net.run(|net| {
			let aux = net.nodes[1].keeper.aux().unwrap();
			let naming = aux
				.file_follow
				.as_ref()
				.is_some_and(|(get, _)| get.is_naming());
			net.synced(1, 0) && naming
		});
		let then = net.now + 2 * SECOND;
		net.run(|net| net.now >= then);
		let b = &mut net.nodes[1];
		let reward = b.wallet().balance().0;
		assert!(reward > 0);
		let aux = b.keeper.aux().unwrap();
		assert!(aux.files.held().is_empty() && !b.logged("Fetched file"));
		let first = aux.file_follow.as_ref().unwrap().0.hash;
		assert!(hashes.contains(&first));
		// Asked for by hash as well, it's being fetched: and another is taken on beside it.
		let hex = Hex(&first).to_string();
		let ask = |b: &mut Node, line: String| {
			let request = crate::console::Request::Line(line);
			match crate::console::answer(&mut b.keeper, request, None) {
				crate::console::Reply::Text(said) => said,
				_ => panic!("not text"),
			}
		};
		let said = ask(b, format!("file get {hex}"));
		assert!(said.contains("is being fetched"), "{said}");
		// What changes over and over is one write, once the one before is done.
		for line in ["follow 4 5", "follow 4 6", "unfollow 4 5", "follow 4 7"] {
			let said = ask(b, format!("aux {line}"));
			assert!(!said.contains("Already"), "{said}");
			b.poll((then, now()));
		}
		assert!(!b.keeper.is_filed());
		assert!(b.keeper.unfiled().is_empty());
		assert_eq!(written(&rules), 3);
		let writes = |b: &Node| {
			let is = |job: &&crate::filing::Job| {
				matches!(job, crate::filing::Job::Write(Which::Rules, _))
			};
			b.sent.jobs.iter().filter(is).count()
		};
		assert_eq!(writes(b), 1);
		// (The first has only what there was then.)
		for job in std::mem::take(&mut b.sent.jobs) {
			b.keeper.filed(job.carry_out(), (then, now()), &mut b.sent);
		}
		assert_eq!(written(&rules), 4);
		b.poll((then, now()));
		assert_eq!(writes(b), 1);
		b.sent.stuck = false;
		b.poll((then, now()));
		assert_eq!(written(&rules), 5);
		// Now that's held, and the other's fetched after it.
		let fetched = |net: &Net| {
			let files = &net.nodes[1].keeper.aux().unwrap().files;
			hashes.iter().all(|hash| files.get(hash).is_some())
		};
		net.run(fetched);
		let b = &mut net.nodes[1];
		b.poll((then, now()));
		assert!(b.keeper.is_filed());
		let named = b
			.sent
			.lines
			.iter()
			.filter(|line| line.starts_with("Fetched file"));
		assert_eq!(named.count(), 2);
		let held = aux_file::Files::open(&b.dir).unwrap();
		assert!(hashes.iter().all(|hash| held.get(hash).is_some()));
	}

	/// A file fetched that can't be named as held is told of, and isn't held: what there
	/// was of it is gone, and it can be asked for again.
	#[test]
	fn a_file_that_cant_be_named_as_held_is_told_of() {
		let mut a = Node::new("keeper-unnamed-a");
		with_aux(&mut a);
		let source = a.dir.join("the file");
		fs::write(&source, [7; 5000]).unwrap();
		let hash = file_add(&mut a, &source);
		let hex = Hex(&hash).to_string();
		let mut b = Node::new("keeper-unnamed-b");
		with_aux(&mut b);
		// Something's where it's to be.
		let inside = b.dir.join(aux_file::DIR).join(&hex).join("inside");
		fs::create_dir_all(&inside).unwrap();
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.now >= SECOND);
		let get = format!("file get {hex}");
		assert!(said_text(&mut net.nodes[1], &get).starts_with("Fetching file "));
		net.run(|net| net.nodes[1].logged("Aux files: "));
		let b = &mut net.nodes[1];
		let aux = b.keeper.aux().unwrap();
		assert!(aux.file_get.is_none() && aux.files.held().is_empty());
		fs::remove_dir_all(b.dir.join(aux_file::DIR).join(&hex)).unwrap();
		let there = fs::read_dir(b.dir.join(aux_file::DIR)).unwrap();
		assert_eq!(there.count(), 0);
		// Let go of as often as it's fetched, it leaves nothing.
		for _ in 0..3 {
			net.nodes[1].sent.lines.clear();
			assert!(said_text(&mut net.nodes[1], &get).starts_with("Fetching file "));
			net.run(|net| net.nodes[1].logged("Fetched file "));
			let b = &mut net.nodes[1];
			assert_eq!(b.keeper.aux().unwrap().files.held().len(), 1);
			let there = |b: &Node| fs::read_dir(b.dir.join(aux_file::DIR)).unwrap().count();
			assert_eq!(there(b), 2);
			said_text(b, &format!("file remove {hex}"));
			b.poll((SECOND, now()));
			assert_eq!(there(b), 0);
		}
	}

	/// A fetch that's given up on, with some of the file here, leaves none of it.
	#[test]
	fn a_file_given_up_on_leaves_nothing() {
		let mut a = Node::new("keeper-given-up-a");
		with_aux(&mut a);
		let source = a.dir.join("the file");
		let bytes: Vec<u8> = (0..3_000_000).map(|k| (k % 251) as u8).collect();
		fs::write(&source, bytes).unwrap();
		let hash = file_add(&mut a, &source);
		let mut b = Node::new("keeper-given-up-b");
		with_aux(&mut b);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.now >= SECOND);
		let there = |net: &Net| {
			let dir = net.nodes[1].dir.join(aux_file::DIR);
			fs::read_dir(dir).unwrap().count()
		};
		said_text(&mut net.nodes[1], &format!("file get {}", Hex(&hash)));
		let got = |net: &Net| {
			let aux = net.nodes[1].keeper.aux().unwrap();
			aux.file_get.as_ref().map(|get| get.got)
		};
		net.run(|net| got(net).unwrap() > 100_000);
		assert_eq!(there(&net), 2);
		net.nodes[1].disconnect(0);
		net.run(|net| net.nodes[1].logged("Gave up fetching file "));
		assert_eq!(got(&net), None);
		let b = &mut net.nodes[1];
		let at = (net.now, now());
		b.poll(at);
		assert_eq!(there(&net), 0);
	}

	#[test]
	fn leaves_that_cant_be_read_are_told_and_the_node_goes_on() {
		let mut a = Node::new("keeper-unreadable");
		with_aux(&mut a);
		let path = a.dir.join("the file");
		fs::write(&path, b"held").unwrap();
		prompted(&mut a, format!("publish 4 0 {}", path.display()));
		a.mine(1);
		polled(&mut a);
		let id = Hex(&a.keeper.tip().id()).to_string();
		let leaves = a.dir.join("leaves").join(format!("{id}.leaves"));
		assert!(leaves.exists());
		// In its place, one that can't be read as a file.
		fs::remove_file(&leaves).unwrap();
		fs::create_dir(&leaves).unwrap();
		answers(
			&mut a,
			&[
				("aux 1", "Its leaves couldn't be read: .."),
				("aux proof 1 4 0", "Its leaves couldn't be read: .."),
				("file at 1 4 0", "The held leaves couldn't be read: .."),
				("show 4 0", "The held leaves couldn't be read: .."),
				("publish", "The held leaves couldn't be read: .."),
				("aux get 1 4 0 files", "Fetching block 1's aux leaves.."),
			],
		);
		// Followed: fetched again, and the log says why.
		said_text(&mut a, "follow 4 0");
		polled(&mut a);
		assert!(a.logged("Aux leaves: "), "{:?}", a.sent.lines);
		a.mine(1);
		assert_eq!(a.keeper.tip().height, 2);
	}

	/// An operator's fetches are given up when no peer has what they're for,
	/// and it's told; one a rule began isn't begun twice.
	#[test]
	fn fetches_of_what_nobody_has_are_given_up_and_told() {
		let mut a = Node::new("keeper-given-up-a");
		with_stamps(&mut a);
		let [none, held] = [vec![7; 3000], vec![8; 9000]];
		let names = |bytes: &[u8]| Hex(&crate::blake3::hash(bytes)).to_string();
		said_text(&mut a, &format!("aux keep 4 0 {}", names(&held)));
		said_text(&mut a, &format!("aux keep 4 1 {}", names(&none)));
		let path = a.dir.join("the file");
		fs::write(&path, &held).unwrap();
		file_add(&mut a, &path);
		a.mine(1);
		let mut b = Node::new("keeper-given-up-b");
		with_stamps(&mut b);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		// Its leaves, while the peer keeps none.
		let aux = net.nodes[0].keeper.world.aux.take();
		let served = net.nodes[0].reads.reads.aux.take();
		said_text(&mut net.nodes[1], "aux get 1 4 0");
		let line = "Gave up fetching the aux leaves of block 1 under (4, 0): no peer has them";
		net.run(|net| net.nodes[1].logged(line));
		net.nodes[0].keeper.world.aux = aux;
		net.nodes[0].reads.reads.aux = served;
		// A file.
		said_text(&mut net.nodes[1], &format!("file get {}", names(&none)));
		let line = format!("Gave up fetching file {}: no peer has it", names(&none));
		net.run(|net| net.nodes[1].logged(&line));
		assert!(net.nodes[1].keeper.aux().unwrap().file_get.is_none());
		// One asked for while another is: told to be asked for after.
		said_text(&mut net.nodes[1], &format!("file get {}", names(&none)));
		said_text(&mut net.nodes[1], "aux get 1 4 0 files");
		let line = "Block 1's leaf under (4, 0) names file ";
		net.run(|net| net.nodes[1].logged(line));
		let said = net.nodes[1].sent.lines.iter().find(|l| l.starts_with(line));
		assert!(
			said.unwrap()
				.ends_with(": a file's being fetched, so 'file get' it after"),
			"{said:?}"
		);
		let given_up = |net: &Net| net.nodes[1].keeper.aux().unwrap().file_get.is_none();
		net.run(given_up);
		// A rule's: too big for what it may fetch a block, it's skipped.
		said_text(&mut net.nodes[1], "follow 4 0 max=4K");
		let line = format!(
			"Skipped file {}, named in block 1's aux leaves: 9000 bytes, more than the rule's ",
			names(&held)
		);
		net.run(|net| net.nodes[1].logged(&line));
		// Given up on quietly where nobody has it.
		said_text(&mut net.nodes[1], "follow 4 1");
		let wanted = crate::blake3::hash(&none);
		let fetching = |net: &Net| {
			let aux = net.nodes[1].keeper.aux().unwrap();
			(aux.file_follow.as_ref()).is_some_and(|(get, _)| get.hash == wanted)
		};
		net.run(fetching);
		let get = format!("file get {}", names(&none));
		answers(
			&mut net.nodes[1],
			&[(
				&get,
				&format!("File {} is being fetched: one at a time", names(&none)),
			)],
		);
		net.run(|net| !fetching(net));
		// The operator's fetching what a rule names: held for both, once.
		let b = &mut net.nodes[1];
		answers(
			b,
			&[(&format!("file get {}", names(&held)), "Fetching file ..")],
		);
		said_text(b, "follow 4 0 max=1M");
		let line = format!("Fetched file {}: 9000 bytes", names(&held));
		net.run(|net| net.nodes[1].logged(&line));
		let held = crate::blake3::hash(&held);
		net.run(|net| {
			let files = &net.nodes[1].keeper.aux().unwrap().files;
			files.get(&held).unwrap().until == 101
		});
		let list = said_text(&mut net.nodes[1], "file");
		assert!(list.contains("fetched, followed to 101"), "{list}");
		assert!(net.nodes.iter().all(|node| node.sent.bans.is_empty()));
	}

	#[test]
	fn a_rules_fetch_stops_at_its_max_and_whats_come_is_kept() {
		// More leaves than come in one answer, and than a rule of 4K may
		// fetch.
		const MANY: usize = crate::aux_tree::LIST + 1;
		let mut a = Node::new("keeper-rules-max-a");
		let leaf = |index| {
			let at = Position::new(16, index as u32).unwrap();
			crate::aux_own::Own::standing(at, [3; 32])
		};
		let leaves: Vec<_> = (0..MANY).map(leaf).collect();
		crate::aux_own::keep(&a.dir, &leaves);
		with_aux(&mut a);
		a.mine(1);
		let mut b = Node::new("keeper-rules-max-b");
		with_aux(&mut b);
		said_text(&mut b, "aux follow 4 0 max=4K");
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		let line = "Stopped fetching the aux leaves of block 1 under (4, 0) at the rule's max: ";
		net.run(|net| net.nodes[1].logged(line));
		let b = &mut net.nodes[1];
		let id = b.keeper.tip().id();
		let held = b.keeper.aux_mut().unwrap().kept.leaves(&id).unwrap().len();
		assert!((1..MANY).contains(&held), "{held}");
	}

	/// `node`'s blocks have `leaves` from the next one on, and no others.
	fn commits_to(node: &mut Node, leaves: &[(Position, Hash)]) {
		let own = |&(at, value): &(Position, Hash)| crate::aux_own::Own::standing(at, value);
		let leaves: Vec<_> = leaves.iter().map(own).collect();
		crate::aux_own::keep(&node.dir, &leaves);
		// (Its peers told it already what they follow.)
		let follows = node.keeper.aux().map(|aux| aux.follows.clone());
		match node.keeper.aux().map(|aux| &aux.rules) {
			Some(rules) => {
				let (own, defaults) = (rules.own().to_vec(), !rules.has_no_defaults());
				with_rules(node, (&own, defaults));
			}
			None => with_stamps(node),
		}
		if let (Some(follows), Some(aux)) = (follows, node.keeper.aux_mut()) {
			aux.follows = follows;
		}
	}

	/// What `node` asks `peer` for next, of the kind `kind`: each ask's block or file.
	fn asked_for(net: &Net, (node, peer): (usize, usize), kind: Type) -> Vec<Hash> {
		let packets = net.nodes[node].sent.packets.iter();
		let asks = packets.filter(|(to, ..)| *to == peer);
		asks.map(|(_, len, bytes)| &bytes[..*len])
			.filter(|bytes| packet::Header::parse(bytes).unwrap().kind == kind)
			.map(|bytes| packet::read_get_block(bytes).unwrap().block)
			.collect()
	}

	/// A miner `a` that has done `first`; `b`, that has its chain, and follows (4, 0) to
	/// (4, 3) with the files from now on; and `c`, a peer of `b` that answers no ask.
	fn followed_by_four(name: &str, first: impl FnOnce(&mut Node)) -> Net {
		let [mut a, mut b, c] = ["a", "b", "c"].map(|node| Node::new(&format!("{name}-{node}")));
		with_stamps(&mut a);
		with_stamps(&mut b);
		first(&mut a);
		let mut net = Net::new(vec![a, b, c]);
		net.mute.push(2);
		net.connect(0, 1);
		net.connect(1, 2);
		net.run(|net| net.now >= SECOND && net.synced(1, 0));
		for slot in 0..4 {
			said_text(&mut net.nodes[1], &format!("follow 4 {slot}"));
		}
		net
	}

	/// A file `node` holds, of `bytes`.
	fn holds(node: &mut Node, bytes: &[u8]) -> Hash {
		let source = node.dir.join("source");
		fs::write(&source, bytes).unwrap();
		file_add(node, &source)
	}

	/// The hash of a file of `bytes`, which a node named `name` alone has.
	fn hash_of(name: &str, bytes: &[u8]) -> Hash {
		let mut node = Node::new(name);
		with_stamps(&mut node);
		holds(&mut node, bytes)
	}

	/// The node `from` says to `to` that it has all of its tip's leaves, and their files.
	fn says_it_has_all(net: &mut Net, from: usize, to: usize) {
		let keeper = &net.nodes[from].keeper;
		let (id, theirs) = (keeper.tip().id(), keeper.world.peers[to].theirs);
		let mut have = [0; MAX_PACKET_SIZE];
		let len = packet::have_leaves(theirs, (&id, Position::ROOT, true), &mut have);
		net.nodes[from].sent.packets.push((to, len, have));
	}

	/// A miner keeps its block's leaves to itself. They're asked for once for all the
	/// rules, not once for each, and the next block's are here at once: the first's are
	/// asked for again beside them, and had once there's somebody who has them.
	#[test]
	fn leaves_kept_from_all_hold_up_no_other_block_s() {
		let mut net = followed_by_four("keeper-withheld", |_| ());
		let slots = [0, 1, 2, 3].map(|slot| Position::new(4, slot).unwrap());
		let leaves = |byte: u8| slots.map(|at| (at, [byte; 32]));
		commits_to(&mut net.nodes[0], &leaves(1));
		net.nodes[0].mine(1);
		let first = net.nodes[0].keeper.tip().id();
		let kept = &mut net.nodes[0].keeper.aux_mut().unwrap().kept;
		kept.drop_block(&first, Why::Mined).unwrap();
		let mut asks = 0;
		let begun = net.now;
		while net.now < begun + aux_node::LATER / 2 {
			let asked = asked_for(&net, (1, 0), Type::GetLeaves);
			asks += asked.iter().filter(|&&block| block == first).count();
			net.step();
		}
		assert_eq!(asks, 1);
		let aux = net.nodes[1].keeper.aux().unwrap();
		assert!(aux.follow.is_none() && aux.queue.len() == 1);
		commits_to(&mut net.nodes[0], &leaves(2));
		net.nodes[0].mine(1);
		let line = |block| {
			format!(
				"Fetched the aux leaves of block {block} under (4, 0) and 3 more, followed: 4 leaves"
			)
		};
		// (The silent peer may be asked first. The first block's aren't again by then.)
		let took = net.run(|net| net.nodes[1].logged(&line(2)));
		assert!(took < aux_node::LATER / 2, "{took}");
		// Somebody has them now: asked for again, they're had.
		let all: Vec<Leaf> = leaves(1).map(|(at, value)| Leaf { at, value }).to_vec();
		let kept = &mut net.nodes[0].keeper.aux_mut().unwrap().kept;
		kept.put_tree((&first, 1), &all).unwrap();
		let took = net.run(|net| net.nodes[1].logged(&line(1)));
		assert!(took < 2 * aux_node::LATER, "{took}");
		assert!(!net.nodes[1].logged("Gave up"));
		assert!(net.nodes.iter().all(|node| node.sent.bans.is_empty()));
		// Each answer is for all of the rules, and is kept as long as the one that keeps
		// it longest says: the stamps', though the others were done at the same time.
		let kept = &mut net.nodes[1].keeper.aux_mut().unwrap().kept;
		kept.expire(0, 1_009).unwrap();
		assert!(kept.answer(&first, Position::ROOT).unwrap().is_some());
		kept.expire(0, 1_010).unwrap();
		assert!(kept.answer(&first, Position::ROOT).unwrap().is_none());
	}

	/// Some of what's under one rule of a large block is kept from all, and the rest isn't:
	/// that's here at once, and only what's missing is asked for again. A peer that says it
	/// has it is asked first.
	#[test]
	fn a_rules_leaves_kept_from_all_hold_up_none_of_the_others() {
		let at = |depth, index| Position::new(depth, index).unwrap();
		// Stamps, more than an answer lists, and a leaf under (4, 1).
		let many = crate::aux_tree::LIST as u32 + 1;
		let mut leaves: Vec<_> = (0..many).map(|k| (at(16, 0xf000 | k), [3; 32])).collect();
		leaves.push((at(4, 1), [0; 32]));
		let withheld = at(8, 0xf3);
		let mut all = Vec::new();
		let mut net = followed_by_four("keeper-one-withheld", |a| {
			said_text(a, "unfollow 4 15");
			commits_to(a, &leaves);
			a.mine(1);
			all = (leaves.iter().map(|&(at, value)| Leaf { at, value })).collect::<Vec<Leaf>>();
			aux_tree::sort(&mut all);
			let id = a.keeper.tip().id();
			let kept = &mut a.keeper.aux_mut().unwrap().kept;
			kept.drop_block(&id, Why::Mined).unwrap();
			let mut next = vec![(Position::ROOT, aux_tree::root(&all))];
			let mut taken = Answers::default();
			while let Some((at, hash)) = next.pop() {
				let answer = aux_tree::Answer::of(&all, at);
				next.extend(answer.below(at));
				if at != withheld {
					taken.push(at, hash, &answer);
				}
			}
			assert!(taken.len() > 8);
			kept.put((&id, 1), (Why::Mined, 0), &taken, false).unwrap();
		});
		let id = net.nodes[0].keeper.tip().id();
		// What a is asked for, each as often as it is.
		let mut asked = std::collections::BTreeMap::<Position, usize>::new();
		let mut count = |net: &Net| {
			for (to, len, bytes) in &net.nodes[1].sent.packets {
				if let Some(ask) = packet::read_get_block(&bytes[..*len])
					&& let packet::Asked::Leaves(at) = ask.asked
					&& *to == 0
				{
					*asked.entry(at).or_insert(0) += 1;
				}
			}
		};
		let others = "Fetched the aux leaves of block 1 under (4, 1), followed: 1 leaves";
		net.run(|net| {
			count(net);
			net.nodes[1].logged(others)
		});
		let begun = net.now;
		net.run(|net| {
			count(net);
			net.now > begun + 3 * aux_node::LATER
		});
		let aux = net.nodes[1].keeper.aux().unwrap();
		let wanted = aux.queue[0];
		assert_eq!(wanted.under.iter().flatten().collect::<Vec<_>>(), [&BRANCH]);
		assert!(wanted.tries.made >= 2 && aux.follow.is_none());
		// What came of it is held, but not as all of the block's stamps.
		assert_eq!(aux.kept.leaves(&id).unwrap().len(), all.len() - 256);
		assert!(!aux.kept.has_stamps(&id, 1));
		// a has them all now, and says so.
		let a = &mut net.nodes[0];
		(a.keeper.aux_mut().unwrap().kept.put_tree((&id, 1), &all)).unwrap();
		let mut have = [0; MAX_PACKET_SIZE];
		let len = packet::have_leaves(challenge(1, 0), (&id, Position::ROOT, true), &mut have);
		a.sent.packets.push((1, len, have));
		let line =
			format!("Fetched the aux leaves of block 1 under (4, 15), followed: {many} leaves");
		let mut first = None;
		let took = net.run(|net| {
			count(net);
			let of = |peer| !asked_for(net, (1, peer), Type::GetLeaves).is_empty();
			first = first.or([0, 2].into_iter().find(|&peer| of(peer)));
			net.nodes[1].logged(&line)
		});
		assert!(first == Some(0) && took < SECOND, "{took}");
		// Only what was missing was asked for more than once. (Much of the rest was here
		// before the rule for the other leaf was.)
		assert!(asked.remove(&withheld).unwrap() > 2);
		assert!(
			asked.contains_key(&at(4, 1)) && asked.values().all(|&times| times == 1),
			"{asked:?}"
		);
		let lines = net.nodes[1].sent.lines.iter();
		assert_eq!(lines.filter(|line| *line == others).count(), 1);
		assert!(net.nodes.iter().all(|node| node.sent.bans.is_empty()));
		// What the two rules share is kept as long as the stamps are, and what's the other's
		// alone as long as that says.
		let kept = &mut net.nodes[1].keeper.aux_mut().unwrap().kept;
		assert!(kept.has_stamps(&id, 1009));
		kept.expire(0, 500).unwrap();
		let held = |at| kept.answer(&id, at).unwrap().is_some();
		assert!(held(Position::ROOT) && held(BRANCH) && !held(at(4, 1)));
	}

	/// A miner names as many files as a rule takes of a block, and none of them exist.
	/// The next block's file is fetched at once all the same; and that of the block
	/// before once each of those was asked for, not once they're given up.
	#[test]
	fn files_that_dont_exist_hold_up_no_other_block_s() {
		let at = |slot: u32, k: u32| Position::new(9, slot << 5 | k).unwrap();
		let none = |slot, k| {
			let mut hash = [7; 32];
			(hash[0], hash[1]) = (slot as u8, k as u8);
			(at(slot, k), hash)
		};
		let none: Vec<_> = (0..4)
			.flat_map(|slot| (0..32).map(move |k| none(slot, k)))
			.collect();
		let mut before = [0; 32];
		let mut net = followed_by_four("keeper-no-files", |a| {
			before = holds(a, &[1; 3000]);
			commits_to(a, &[(at(0, 0), before)]);
			a.mine(1);
			commits_to(a, &none);
			a.mine(1);
		});
		let after = holds(&mut net.nodes[0], &[2; 40_000]);
		let held = |net: &Net, hash: &Hash| {
			let files = &net.nodes[1].keeper.aux().unwrap().files;
			files.get(hash).is_some()
		};
		let idle = |net: &Net| {
			let aux = net.nodes[1].keeper.aux().unwrap();
			let asleep = |file: &aux_node::FileWanted| file.tries.next == Micros::MAX;
			aux.file_queue.iter().all(asleep) && aux.file_follow.is_none()
		};
		let mut asks = std::collections::HashMap::<Hash, usize>::new();
		let (mut mined, mut after_at, mut before_at) = (None, None, None);
		while before_at.is_none() || !idle(&net) {
			for file in asked_for(&net, (1, 0), Type::GetFile) {
				*asks.entry(file).or_insert(0) += 1;
			}
			// Some of them were asked for, and not all, as the next block comes.
			if mined.is_none() && asks.len() == 10 {
				assert!(!held(&net, &before));
				commits_to(&mut net.nodes[0], &[(at(3, 9), after)]);
				net.nodes[0].mine(1);
				mined = Some(net.now);
			}
			if after_at.is_none() && held(&net, &after) {
				after_at = Some((net.now, asks.len()));
			}
			if before_at.is_none() && held(&net, &before) {
				before_at = Some((net.now, asks.len()));
			}
			assert!(net.now < 600 * SECOND);
			net.step();
		}
		let (mined, (after_at, asked)) = (mined.unwrap(), after_at.unwrap());
		assert!(after_at - mined < aux_node::LATER / 2);
		assert!(asked < none.len() / 2, "{asked}");
		let (before_at, asked) = before_at.unwrap();
		assert_eq!(asked, none.len() + 2);
		assert!(before_at - mined < aux_node::LATER);
		// Each of the others was asked for as often as it's to be, and no more.
		for (_, hash) in none {
			assert_eq!(asks[&hash], aux_node::RULE_FILE_ROUNDS as usize);
		}
		assert!(net.nodes.iter().all(|node| node.sent.bans.is_empty()));
	}

	/// What `node` says it has to `peer` next (`HAVE_LEAVES`).
	fn says(net: &Net, (node, peer): (usize, usize)) -> Vec<(Hash, Position, bool)> {
		let packets = net.nodes[node].sent.packets.iter();
		let to = packets.filter(|(to, ..)| *to == peer);
		let of = |bytes: &[u8]| packet::Header::parse(bytes).unwrap().kind == Type::HaveLeaves;
		(to.map(|(_, len, bytes)| &bytes[..*len]))
			.filter(|bytes| of(bytes))
			.map(|bytes| packet::read_have_leaves(bytes).unwrap())
			.collect()
	}

	/// A miner and three more in a line, each connected only to the next: a file goes down
	/// it with no wait for a timer, each told of it by the one before once that has it, and
	/// asking for it then. One that no one has holds the others up no longer than that
	/// takes to be known. Had by the first after all, once the others gave it up, it goes
	/// down as fast.
	#[test]
	fn a_file_goes_from_node_to_node_as_each_says_it_has_it() {
		let at = |depth, index| Position::new(depth, index).unwrap();
		let mut nodes = Vec::new();
		for name in ["a", "b", "c", "d"] {
			let mut node = Node::new(&format!("keeper-line-{name}"));
			with_stamps(&mut node);
			if name != "a" {
				said_text(&mut node, "follow 4 0");
			}
			nodes.push(node);
		}
		let late = hash_of("keeper-line-late", &[3; 50_000]);
		let mut net = Net::new(nodes);
		(1..4).for_each(|node| net.connect(node - 1, node));
		net.run(|net| net.now >= SECOND);
		let held = |net: &Net, node: usize, hash: &Hash| {
			let files = &net.nodes[node].keeper.aux().unwrap().files;
			files.get(hash).is_some()
		};
		let has_all = |net: &Net, hash: &Hash| (1..4).all(|node| held(net, node, hash));
		for (byte, more) in [(1, None), (2, Some(late))] {
			let file = holds(&mut net.nodes[0], &[byte; 300_000]);
			let mut leaves = vec![(at(9, 0), file)];
			leaves.extend(more.map(|hash| (at(9, 1), hash)));
			commits_to(&mut net.nodes[0], &leaves);
			net.nodes[0].mine(1);
			let id = net.nodes[0].keeper.tip().id();
			let mut said = [Vec::new(), Vec::new(), Vec::new()];
			let took = net.run(|net| {
				for (node, said) in said.iter_mut().enumerate() {
					said.extend(says(net, (node, node + 1)));
					// None asks for it before the one it asks has it.
					let asked = asked_for(net, (node + 1, node), Type::GetFile);
					assert!(held(net, node, &file) || !asked.contains(&file));
				}
				has_all(net, &file)
			});
			assert!(took < 2 * SECOND, "{took}");
			// The miner has all there is; the others the leaves first, then the files.
			assert_eq!(said[0], [(id, Position::ROOT, true)]);
			for said in &said[1..] {
				let (stamps, leaves) = ((id, BRANCH, true), (id, at(4, 0), false));
				assert_eq!(said[..], [stamps, leaves, (id, at(4, 0), true)]);
			}
		}
		// The one nobody has is given up by all, and asked for no more.
		let asleep = |net: &Net, node: usize| {
			let aux = net.nodes[node].keeper.aux().unwrap();
			let gave_up = |file: &aux_node::FileWanted| file.tries.next == Micros::MAX;
			aux.file_follow.is_none() && aux.file_queue.iter().all(gave_up)
		};
		net.run(|net| (1..4).all(|node| asleep(net, node)));
		let wanted = |net: &Net, node: usize| {
			let aux = net.nodes[node].keeper.aux().unwrap();
			aux.file_queue.iter().any(|file| file.hash == late)
		};
		assert!((1..4).all(|node| wanted(&net, node)));
		// Then the miner has it, and says so again.
		assert_eq!(holds(&mut net.nodes[0], &[3; 50_000]), late);
		says_it_has_all(&mut net, 0, 1);
		let took = net.run(|net| {
			// Only the one that says so is asked.
			let others = (1..3).map(|node| asked_for(net, (node, node + 1), Type::GetFile));
			assert!(others.flatten().next().is_none());
			has_all(net, &late)
		});
		assert!(took < 2 * SECOND, "{took}");
		assert!(net.nodes.iter().all(|node| node.sent.bans.is_empty()));
	}

	/// A peer that hadn't a file says it has it while another, that's silent, is asked: it's
	/// asked again at once.
	#[test]
	fn a_file_had_while_its_looked_for_is_fetched_at_once() {
		let at = Position::new(4, 0).unwrap();
		let file = hash_of("keeper-while-file", &[4; 50_000]);
		let mut net = followed_by_four("keeper-while", |a| {
			commits_to(a, &[(at, file)]);
			// (So it's asked first.)
			said_text(a, "follow 4 0");
			a.mine(1);
		});
		let mut asked = [false; 2];
		let fetches = |net: &Net| net.nodes[1].keeper.aux().unwrap().file_follow.is_some();
		net.run(|net| {
			for (asked, peer) in asked.iter_mut().zip([0, 2]) {
				*asked |= asked_for(net, (1, peer), Type::GetFile).contains(&file);
			}
			asked == [true; 2]
		});
		let begun = net.now;
		net.run(|net| net.now >= begun + 5 * fetch::MILLI);
		assert!(fetches(&net));
		assert_eq!(holds(&mut net.nodes[0], &[4; 50_000]), file);
		says_it_has_all(&mut net, 0, 1);
		let took = net.run(|net| {
			net.nodes[1]
				.keeper
				.aux()
				.unwrap()
				.files
				.get(&file)
				.is_some()
		});
		assert!(took < SECOND, "{took}");
	}

	/// How many of `net`'s packets on their way from `node` to `peer` are of the kind `kind`.
	fn sent_now(net: &Net, (node, peer): (usize, usize), kind: Type) -> usize {
		let to = net.nodes[node].sent.to(peer);
		to.filter(|bytes| packet::Header::parse(bytes).unwrap().kind == kind)
			.count()
	}

	fn has_file(net: &Net, node: usize, hash: &Hash) -> bool {
		let aux = net.nodes[node].keeper.aux().unwrap();
		aux.files.get(hash).is_some()
	}

	/// With nothing said at any prompt, a file in any of the 15 places goes from node to
	/// node, and nothing's asked for that isn't there or is held: one ask for a block's
	/// leaves, none if they're as another's, and the file once. A node that follows nothing
	/// has the chain as the others do, and isn't told of any of it.
	#[test]
	fn whats_followed_by_default_spreads_and_what_isnt_there_costs_nothing() {
		let at = |index| Position::new(4, index).unwrap();
		// (Not as an array: four of them are more than a thread's stack has room for.)
		let mut nodes = Vec::new();
		for name in ["a", "b", "c", "d"] {
			let mut node = Node::new(&format!("keeper-default-{name}"));
			with_rules(&mut node, (&[], name != "d"));
			nodes.push(node);
		}
		let mut net = Net::new(nodes);
		for (one, other) in [(0, 1), (1, 2), (1, 3)] {
			net.connect(one, other);
		}
		// What b asks a for, and is told of to d.
		const KINDS: [Type; 2] = [Type::GetLeaves, Type::GetFile];
		let (mut first, mut asked) = (true, [0; 2]);
		let mut until = |net: &mut Net, done: &dyn Fn(&Net) -> bool| {
			asked = [0; 2];
			let took = net.run(|net| {
				for (asked, kind) in asked.iter_mut().zip(KINDS) {
					*asked += sent_now(net, (1, 0), kind);
				}
				let told = [Type::Follows, Type::GetFollowers];
				for kind in KINDS.into_iter().chain(told) {
					assert_eq!(sent_now(net, (3, 1), kind), 0, "{kind:?}");
				}
				assert_eq!(sent_now(net, (1, 3), Type::HaveLeaves), 0);
				done(net)
			});
			assert!(first || took < 2 * SECOND, "{took}");
			first = false;
			asked
		};
		until(&mut net, &|net| net.now >= SECOND);
		let file = holds(&mut net.nodes[0], &[1; 300_000]);
		// One place with a file, one with a leaf of zeros, and the rest with nothing.
		commits_to(&mut net.nodes[0], &[(at(3), file), (at(5), [0; 32])]);
		net.nodes[0].mine(1);
		let asks = until(&mut net, &|net| has_file(net, 2, &file));
		// (Its tree's hashes, and then its five sections, some of them more than once.)
		assert!(asks[0] == 1 && (5..=12).contains(&asks[1]), "{asks:?}");
		let quiet = |net: &mut Net| net.now + aux_node::LATER + SECOND;
		let begun = quiet(&mut net);
		net.run(|net| {
			for kind in KINDS {
				assert_eq!(sent_now(net, (1, 0), kind) + sent_now(net, (2, 1), kind), 0);
			}
			net.now >= begun
		});
		// Named again, it's kept longer, and nothing's asked for.
		net.nodes[0].mine(1);
		let held_to = |net: &Net, node: usize| {
			let aux = net.nodes[node].keeper.aux().unwrap();
			aux.files.get(&file).unwrap().until
		};
		let longer = |net: &Net| [1, 2].iter().all(|&node| held_to(net, node) == 102);
		assert_eq!(until(&mut net, &longer), [0, 0]);
		// Nor for a block with nothing in it, but for that it's told of by nobody.
		commits_to(&mut net.nodes[0], &[]);
		net.nodes[0].mine(1);
		let all = |net: &Net| (1..4).all(|node| net.synced(node, 0));
		assert_eq!(until(&mut net, &all), [0, 0]);
		let d = &net.nodes[3];
		assert!(d.keeper.aux().unwrap().kept.held().is_empty());
		assert!(net.nodes.iter().all(|node| node.sent.bans.is_empty()));
	}

	/// One place isn't followed any more, and then is again: what the last blocks named
	/// there meanwhile is fetched then. A node told at startup to follow nothing but what
	/// it's given has that alone.
	#[test]
	fn a_place_thats_stopped_isnt_fetched_till_its_followed_again() {
		let at = |index| Position::new(4, index).unwrap();
		let [mut a, mut b, mut c] =
			["a", "b", "c"].map(|name| Node::new(&format!("keeper-stopped-{name}")));
		for node in [&mut a, &mut b] {
			with_aux(node);
		}
		with_rules(&mut c, (&DEFAULTS[4..5], false));
		let files = [3, 4].map(|byte| holds(&mut a, &[byte; 1_000]));
		let missing = [9; 32];
		commits_to(&mut a, &[(at(3), files[0]), (at(4), files[1])]);
		assert_eq!(
			said_text(&mut b, "unfollow 4 3"),
			"No longer following (4, 3): what was fetched goes as its keep says"
		);
		answers(
			&mut b,
			&[
				("unfollow 4 3", "No rule follows (4, 3)"),
				(
					"follow",
					"Following:\nBy default:\n\
					(4, 0) to (4, 2), files, at most 1048576 bytes a block, kept 100 blocks\n\
					(4, 4) to (4, 14), files, at most 1048576 bytes a block, kept 100 blocks\n\
					(4, 15), at most 1048576 bytes a block, kept 1008 blocks\n\
					Stopped, of the defaults: (4, 3) ('follow DEPTH INDEX' takes one up again)",
				),
			],
		);
		assert_eq!(
			said_text(&mut c, "follow"),
			"Following:\n(4, 4), files, at most 1048576 bytes a block, kept 100 blocks\n\
			The defaults aren't followed in this run: --no-default-follow"
		);
		let mut net = Net::new(vec![a, b, c]);
		net.connect(0, 1);
		net.connect(0, 2);
		net.nodes[0].mine(1);
		net.run(|net| (1..3).all(|node| has_file(net, node, &files[1])));
		// (More blocks than are looked at each time there's a new one.)
		commits_to(&mut net.nodes[0], &[(at(5), missing)]);
		net.nodes[0].mine(aux_node::BACK + 2);
		net.run(|net| net.now >= 2 * SECOND && (1..3).all(|node| net.synced(node, 0)));
		assert!((1..3).all(|node| !has_file(&net, node, &files[0])));
		let b = &mut net.nodes[1];
		assert!(said_text(b, "follow 4 3").ends_with("'show 4 3' says what's there"));
		let took = net.run(|net| has_file(net, 1, &files[0]));
		assert!(took < 2 * SECOND, "{took}");
		// What it waits for of a place goes with that, and so does what's being fetched.
		let waiting = |net: &Net| {
			let aux = net.nodes[1].keeper.aux().unwrap();
			let mut queue = aux.file_queue.iter();
			let follow = aux.file_follow.as_ref().map(|(_, file)| file.hash);
			queue.any(|file| file.hash == missing) || follow == Some(missing)
		};
		assert!(waiting(&net));
		said_text(&mut net.nodes[1], "unfollow 4 5");
		assert!(!waiting(&net));
		said_text(&mut net.nodes[1], "follow 4 5");
		net.nodes[0].keeper.disconnect(1);
		net.run(|net| net.nodes[1].keeper.aux().unwrap().file_follow.is_some());
		said_text(&mut net.nodes[1], "unfollow 4 5");
		assert!(!waiting(&net));
		assert!(!has_file(&net, 2, &files[0]));
	}

	/// An operator's rule takes the place of the defaults it overlaps, which is said; and
	/// they're followed again once it goes.
	#[test]
	fn a_rule_takes_the_place_of_the_defaults_it_overlaps() {
		let mut a = Node::new("keeper-instead");
		with_aux(&mut a);
		let files = "files, at most 1048576 bytes a block, kept 100 blocks";
		let last = |said: String| said.lines().nth(1).unwrap().to_string();
		assert_eq!(
			last(said_text(&mut a, "follow 3 3")),
			"It takes the place of what's followed by default: (4, 6) to (4, 7)"
		);
		assert_eq!(
			last(said_text(&mut a, "follow 6 1")),
			"It takes the place of what's followed by default: (4, 0), the rest of which isn't any more"
		);
		// (In its own place there's nothing to say.)
		let said = said_text(&mut a, "aux follow 4 9 keep=0");
		assert_eq!(said.lines().count(), 1, "{said}");
		let (_, all) = said_text(&mut a, "aux")
			.split_once("Following:\n")
			.map(|(mine, all)| (mine.to_string(), all.to_string()))
			.unwrap();
		assert_eq!(
			all,
			format!(
				"(3, 3), {files}\n(6, 1), {files}\n\
				(4, 9), at most 1048576 bytes a block, kept for good\n\
				By default:\n(4, 1) to (4, 5), {files}\n(4, 8), {files}\n(4, 10) to (4, 14), {files}\n\
				(4, 15), at most 1048576 bytes a block, kept 1008 blocks"
			)
		);
		assert_eq!(
			last(said_text(&mut a, "unfollow 3 3")),
			"What's followed by default there is again: (4, 6) to (4, 7)"
		);
		// (Its own place is stopped with it.)
		assert_eq!(said_text(&mut a, "unfollow 4 9").lines().count(), 1);
		let said = said_text(&mut a, "follow");
		assert!(
			said.contains("Stopped, of the defaults: (4, 9) ("),
			"{said}"
		);
	}

	/// A node that was off has the files the last 100 blocks named, the newest first, and
	/// those alone. Started again, with all of them held, it asks for nothing, tells
	/// nobody, and does no more than a little of its looking at a time.
	#[test]
	fn a_node_that_was_off_has_the_files_of_the_last_100_blocks() {
		let at = |index| Position::new(4, index).unwrap();
		let [mut a, mut b] = ["a", "b"].map(|name| Node::new(&format!("keeper-off-{name}")));
		with_aux(&mut a);
		with_aux(&mut b);
		// Each ten blocks name another; and so does (4, 9), blocks 1 to 5 and 60.
		let files: Vec<Hash> = (0..14).map(|n| holds(&mut a, &[n; 1_000])).collect();
		let again = holds(&mut a, &[99; 1_000]);
		let mine = |a: &mut Node, heights: std::ops::RangeInclusive<u32>| {
			for height in heights {
				let mut leaves = vec![(at(height % 9), files[height as usize / 10])];
				leaves.extend(
					[1, 2, 3, 4, 5, 60]
						.contains(&height)
						.then_some((at(9), again)),
				);
				commits_to(a, &leaves);
				a.mine(1);
			}
		};
		mine(&mut a, 1..=5);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| has_file(net, 1, &files[0]) && has_file(net, 1, &again));
		// It's off for long enough that what it has would go, if it weren't named since.
		net.nodes[1].disconnect(0);
		net.nodes[0].disconnect(1);
		mine(&mut net.nodes[0], 6..=139);
		net.connect(0, 1);
		let mut order = Vec::new();
		let of_now = |net: &Net, order: &mut Vec<usize>| {
			let held = |n: &usize| has_file(net, 1, &files[*n]);
			let new: Vec<usize> = (1..14)
				.filter(held)
				.filter(|n| !order.contains(n))
				.collect();
			order.extend(new);
		};
		// What it fetched of an old block it tells of: once for all the places, as the file
		// is here by then, named by block 49 too.
		let old = net.nodes[0].keeper.store().header(45).unwrap().unwrap();
		let (mut asks, mut told) = (0, Vec::new());
		let mut tells = |net: &Net| {
			let of_it = says(net, (1, 0))
				.into_iter()
				.filter(|(id, ..)| *id == old.id());
			told.extend(of_it.map(|(_, at, files)| (at, files)));
		};
		let took = net.run(|net| {
			of_now(net, &mut order);
			tells(net);
			asks += asked_for(net, (1, 0), Type::GetFile)
				.iter()
				.filter(|hash| **hash == again)
				.count();
			order.len() == 10
		});
		assert!(took < 10 * SECOND, "{took}");
		let idle = |net: &Net| {
			let aux = net.nodes[1].keeper.aux().unwrap();
			aux.files_expired == 139 && aux.back.is_none() && aux.is_caught_up(net.now)
		};
		net.run(|net| {
			of_now(net, &mut order);
			tells(net);
			idle(net)
		});
		assert_eq!(told, [(Position::new(0, 0).unwrap(), true)]);
		// (Block 40's is named by the 99th block back; 39's, the 100th, isn't looked at.)
		assert_eq!(order, (4..14).rev().collect::<Vec<_>>());
		// What it had still, and was named since, wasn't asked for again.
		assert_eq!(asks, 0);
		let aux = net.nodes[1].keeper.aux().unwrap();
		assert_eq!(aux.files.get(&again).unwrap().until, 160);
		assert!(aux.files.get(&files[0]).is_none());
		// Started again.
		net.step();
		commits_to(&mut net.nodes[1], &[]);
		let now = net.now;
		let wake = net.nodes[1].poll((now, self::now()));
		net.nodes[1].wake = wake;
		let back = net.nodes[1].keeper.aux().unwrap().back;
		assert_eq!(back, Some(139 - aux_node::BACK - aux_node::BACK_AT_ONCE));
		// Where it has a block's stamps, or that there are none, it isn't looked at again.
		let keeper = &mut net.nodes[1].keeper;
		let (world, fetch) = (&mut keeper.world, &mut keeper.fetch);
		let (aux, known) = (world.aux.as_mut().unwrap(), &world.known);
		let mut begins = |at| {
			let mut wanted = LeavesWanted::from_before((old.id(), 45));
			wanted.under[0] = Some(at);
			begin_leaves(aux, known, &mut wanted, fetch)
				.unwrap()
				.is_some()
		};
		assert!(!begins(BRANCH) && begins(at(0)));
		// (A few at a time, one after the other: it waits for nothing else.)
		let took = net.run(|net| {
			for kind in [Type::GetLeaves, Type::GetFile, Type::HaveLeaves] {
				assert_eq!(sent_now(net, (1, 0), kind), 0, "{kind:?}");
			}
			idle(net)
		});
		assert!(took < SECOND, "{took}");
	}

	/// A file the operator refuses is let go of at once, whatever it's held for, and isn't
	/// had again, by a rule, by its hash or as a file of ours; the others named beside it
	/// are. Its peers aren't kept waiting for it. Allowed again, it's fetched, as the last
	/// blocks name it.
	#[test]
	fn a_file_refused_is_let_go_of_and_isnt_had_again() {
		let at = |index| Position::new(4, index).unwrap();
		let mut nodes = Vec::new();
		for name in ["a", "b", "c"] {
			let mut node = Node::new(&format!("keeper-refused-{name}"));
			with_aux(&mut node);
			nodes.push(node);
		}
		let [bad, good, new] = [1, 2, 3].map(|byte| holds(&mut nodes[0], &[byte; 1_000]));
		let hex = Hex(&bad).to_string();
		commits_to(&mut nodes[0], &[(at(0), bad), (at(1), good)]);
		nodes[0].mine(1);
		let refuse = format!("file refuse {hex}");
		answers(
			&mut nodes[0],
			&[(&refuse, &format!("A leaf of ours names file {hex}: ..")[..])],
		);
		let mut net = Net::new(nodes);
		net.connect(0, 1);
		net.connect(1, 2);
		net.run(|net| [bad, good].iter().all(|hash| has_file(net, 2, hash)));
		let b = &mut net.nodes[1];
		let reader = b.keeper.aux().unwrap().files.reader();
		let serves = |hash| reader.serves(hash, aux_file::Part::root(1_000));
		let path = b.dir.join(aux_file::DIR).join(&hex);
		assert!(serves(&bad) && path.exists());
		let allow = format!("file allow {hex}");
		let (get, wont) = (
			format!("file get {hex}"),
			"won't be held, fetched or served, ..",
		);
		answers(
			b,
			&[
				("file refused", "No files are refused"),
				(&allow, &format!("File {hex} isn't refused")),
				(
					&refuse,
					&format!("Let go of file {hex}, 1000 bytes: it {wont}"),
				),
				(&refuse, &format!("File {hex} is refused already")),
				("file refused", &format!("Files refused: 1\n{hex}")),
				(&get, &format!("File {hex} is refused: ..")),
				("file at 1 4 0", &format!("(4, 0) {hex}: refused")),
			],
		);
		assert!(!serves(&bad) && serves(&good) && !path.exists());
		// It's here again, but isn't taken.
		let source = b.dir.join("source");
		fs::write(&source, [1; 1_000]).unwrap();
		for line in ["file add", "publish 4 5"] {
			let said = prompted(b, format!("{line} {}", source.display()));
			assert!(
				said.iter().any(|said| said.contains("it's refused")),
				"{said:?}"
			);
			assert!(!path.exists());
		}
		assert!(!b.keeper.aux().unwrap().mine.names(&bad));
		said_text(b, "aux get 1 4 0 files");
		let named = format!("Block 1's leaf under (4, 0) names file {hex}: it's refused");
		net.run(|net| net.nodes[1].logged(&named));
		// Nor as the node starts again, and another block names it.
		commits_to(&mut net.nodes[1], &[]);
		commits_to(
			&mut net.nodes[0],
			&[(at(0), bad), (at(1), good), (at(2), new)],
		);
		net.nodes[0].mine(1);
		let second = net.nodes[0].keeper.tip().id();
		let mut told = Vec::new();
		let took = net.run(|net| {
			assert!(!asked_for(net, (1, 0), Type::GetFile).contains(&bad));
			assert!(!asked_for(net, (1, 2), Type::GetFile).contains(&bad));
			let of_it = |(id, at, files)| (id == second).then_some((at, files));
			told.extend(says(net, (1, 2)).into_iter().filter_map(of_it));
			has_file(net, 2, &new)
		});
		assert!(took < 2 * SECOND, "{took}");
		assert!(
			told.iter()
				.any(|(under, files)| under.contains(at(0)) && *files)
		);
		assert!(!has_file(&net, 1, &bad) && has_file(&net, 1, &good) && has_file(&net, 2, &bad));
		let listed = format!("Files refused: 1\n{hex}");
		let again = format!("File {hex} is refused no longer: ..");
		answers(
			&mut net.nodes[1],
			&[
				("file refused", &listed),
				(&allow, &again),
				("file refused", "No files are refused"),
			],
		);
		let took = net.run(|net| has_file(net, 1, &bad));
		assert!(took < 2 * SECOND && path.exists(), "{took}");
	}

	/// A file that's refused while it's waited for, as it comes, or as it's put in its
	/// place: nothing's left of it, and the other's fetched. One whose place is followed no
	/// more as it's put there is held, as those fetched before are.
	#[test]
	fn what_ends_a_files_fetch_leaves_nothing_behind() {
		let at = |index| Position::new(4, index).unwrap();
		for (case, when) in ["waits", "comes", "named", "unfollowed"]
			.into_iter()
			.enumerate()
		{
			let [mut a, mut b] =
				["a", "b"].map(|node| Node::new(&format!("keeper-ends-{when}-{node}")));
			with_aux(&mut a);
			with_aux(&mut b);
			let files = [1, 2].map(|byte| holds(&mut a, &[byte; 300_000]));
			commits_to(&mut a, &[(at(0), files[0]), (at(1), files[1])]);
			a.mine(1);
			b.sent.stuck = case >= 2;
			let mut net = Net::new(vec![a, b]);
			net.connect(0, 1);
			let found = |net: &Net| {
				let aux = net.nodes[1].keeper.aux().unwrap();
				let (get, wanted) = aux.file_follow.as_ref()?;
				match case {
					0 => aux.file_queue.first().copied(),
					1 => (get.got > 0 && !get.is_naming()).then_some(*wanted),
					_ => get.is_naming().then_some(*wanted),
				}
			};
			net.run(|net| found(net).is_some());
			let wanted = found(&net).unwrap();
			let hex = Hex(&wanted.hash).to_string();
			let line = match when {
				"unfollowed" => format!("unfollow 4 {}", wanted.rule.index),
				_ => format!("file refuse {hex}"),
			};
			let now = net.now;
			let b = &mut net.nodes[1];
			let request = crate::console::Request::Line(line);
			let crate::console::Reply::Text(said) =
				crate::console::answer(&mut b.keeper, request, None)
			else {
				panic!("not text");
			};
			assert!(
				said.starts_with(["File ", "No longer"][usize::from(case == 3)]),
				"{said}"
			);
			// (While it's put in its place, no other's begun.)
			let aux = b.keeper.aux().unwrap();
			assert_eq!(aux.file_follow.is_some(), case != 1, "{when}");
			b.sent.stuck = false;
			b.wake = b.poll((now, self::now()));
			let other = files.into_iter().find(|hash| *hash != wanted.hash).unwrap();
			let took = net.run(|net| has_file(net, 1, &other));
			assert!(took < 2 * SECOND, "{when}: {took}");
			let then = net.now + SECOND;
			net.run(|net| net.now >= then);
			assert_eq!(has_file(&net, 1, &wanted.hash), case == 3, "{when}");
			let b = &net.nodes[1];
			assert!(
				!b.sent
					.lines
					.iter()
					.any(|line| line.contains("none is fetched"))
			);
			// On the disk there's what's held, and no more.
			let held = b.keeper.aux().unwrap().files.held();
			let there = fs::read_dir(b.dir.join(aux_file::DIR)).unwrap().count();
			assert_eq!(there, 2 * held.len(), "{when}");
		}
	}

	/// A block's stamps, that may be many, aren't read to see which files they name: none is
	/// fetched for them, as no rule says so.
	#[test]
	fn stamps_arent_read_for_the_files_they_name() {
		let mut node = Node::new("keeper-naming");
		with_aux(&mut node);
		let (file, other, stamp) = (holds(&mut node, &[1; 1_000]), [3; 32], [2; 32]);
		let [place, beside] = [3, 5].map(|index| Position::new(4, index).unwrap());
		commits_to(
			&mut node,
			&[(place, file), (beside, other), (BRANCH, stamp)],
		);
		node.mine(1);
		let id = node.keeper.tip().id();
		let Node { keeper, sent, .. } = &mut node;
		let aux = keeper.aux_mut().unwrap();
		let mut to_come = |at, leaves| {
			let mut under = Under::new(at, 1 << 20);
			under.leaves = leaves;
			let to_come = queue_files(aux, (&id, 1), &under, 0, sent);
			(to_come, aux.file_queue.len())
		};
		// (All three leaves are in one list: each place's are its own.)
		assert_eq!(to_come(BRANCH, 1), (false, 0));
		assert_eq!(to_come(beside, 0), (false, 0));
		assert_eq!(to_come(place, 1), (false, 0));
		assert_eq!(to_come(beside, 1), (true, 1));
		let aux = keeper.aux().unwrap();
		assert!(aux.files.get(&file).unwrap().is(aux_file::Why::Followed));
		assert_eq!(aux.file_queue[0].hash, other);
	}

	/// A node that was off has a file from before, held to no later than now, that a block
	/// named since. Most blocks after that one name what's held, so there's nothing to
	/// fetch for a while: the file isn't let go of till that block's been looked at.
	#[test]
	fn whats_held_from_before_stays_till_all_that_may_name_it_is_looked_at() {
		let at = |index| Position::new(4, index).unwrap();
		let [mut a, mut b] = ["a", "b"].map(|name| Node::new(&format!("keeper-stays-{name}")));
		with_aux(&mut a);
		with_aux(&mut b);
		let [old, other] = [1, 2].map(|byte| holds(&mut a, &[byte; 1_000]));
		commits_to(&mut a, &[(at(0), old), (at(1), other)]);
		a.mine(1);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| has_file(net, 1, &old) && has_file(net, 1, &other));
		net.nodes[1].disconnect(0);
		net.nodes[0].disconnect(1);
		for (leaves, blocks) in [
			(&[][..], 78),
			(&[(at(0), old)][..], 1),
			(&[(at(1), other)][..], 59),
		] {
			commits_to(&mut net.nodes[0], leaves);
			net.nodes[0].mine(blocks);
		}
		net.connect(0, 1);
		net.run(|net| {
			assert_eq!(sent_now(net, (1, 0), Type::GetFile), 0);
			let aux = net.nodes[1].keeper.aux().unwrap();
			aux.files_expired == 139 && aux.back.is_none()
		});
		let aux = net.nodes[1].keeper.aux().unwrap();
		let until = [old, other].map(|hash| aux.files.get(&hash).map(|held| held.until));
		assert_eq!(until, [Some(180), Some(239)]);
	}

	/// While a file can't be written, none is fetched that would come to the same: for a
	/// while, and a line is told once. What's old is let go of all the same.
	#[test]
	fn files_wait_while_the_disk_cant_take_them() {
		let at = |index| Position::new(4, index).unwrap();
		let [mut a, mut b] = ["a", "b"].map(|name| Node::new(&format!("keeper-full-{name}")));
		with_aux(&mut a);
		with_aux(&mut b);
		let files = [1, 2].map(|byte| holds(&mut a, &[byte; 1_000]));
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.now >= SECOND);
		// Something's where the first is to be.
		let there = net.nodes[1].dir.join(aux_file::DIR);
		let there = there.join(Hex(&files[0]).to_string());
		fs::create_dir_all(there.join("inside")).unwrap();
		commits_to(&mut net.nodes[0], &[(at(0), files[0]), (at(1), files[1])]);
		net.nodes[0].mine(1);
		let failed = |net: &Net| {
			let lines = net.nodes[1].sent.lines.iter();
			lines
				.filter(|line| line.contains("none is fetched for 10 minutes"))
				.count()
		};
		net.run(|net| failed(net) == 1);
		let begun = net.now;
		net.run(|net| {
			assert!(sent_now(net, (1, 0), Type::GetFile) == 0 || net.now < begun + SECOND);
			net.now >= begun + aux_node::PAUSE - SECOND
		});
		assert!(files.iter().all(|hash| !has_file(&net, 1, hash)));
		assert_eq!(net.nodes[1].keeper.aux().unwrap().files_expired, 1);
		fs::remove_dir_all(&there).unwrap();
		net.run(|net| files.iter().all(|hash| has_file(net, 1, hash)));
		assert!(net.now < begun + aux_node::PAUSE + 2 * SECOND);
		assert_eq!(failed(&net), 1);
	}

	/// What's published that nodes won't fetch by default is said as it is: more in a place
	/// than they take, all that's under it counted, or where they don't look.
	#[test]
	fn whats_published_that_few_will_fetch_is_told() {
		let mut a = Node::new("keeper-few");
		with_aux(&mut a);
		let most = aux_follow::MAX as usize - aux_tree::LEAF_BYTES;
		let publish = |a: &mut Node, bytes: usize, at: &str| {
			let source = a.dir.join("source");
			fs::write(&source, vec![7; bytes]).unwrap();
			let said = prompted(a, format!("publish {at} {}", source.display()));
			let said = said.last().unwrap();
			assert!(said.starts_with("Publishing "), "{said}");
			said.lines().nth(1).unwrap_or("").to_string()
		};
		assert_eq!(publish(&mut a, most, "4 3"), "");
		let more = publish(&mut a, most + 1, "4 3");
		assert!(
			more.starts_with(
				"1048577 bytes a block is more than nodes fetch by default, 1048576 for all there is at (4, 3)"
			),
			"{more}"
		);
		assert!(more.contains("'follow 4 3 max=SIZE'"), "{more}");
		// Two under one place: neither's too much by itself.
		assert_eq!(publish(&mut a, 600_000, "6 20"), "");
		let more = publish(&mut a, 600_000, "5 11");
		assert!(
			more.starts_with("With what else we publish there, 1200074 bytes"),
			"{more}"
		);
		said_text(&mut a, "aux off 6 20");
		assert_eq!(publish(&mut a, 600_000, "5 11"), "");
		// Above the places.
		let above = publish(&mut a, 10, "3 3");
		assert!(
			above.starts_with(
				"Nodes don't follow (3, 3) by default, but what's at or under (4, 0) to (4, 14)"
			),
			"{above}"
		);
	}

	/// A miner `a` and who fetches after it, `b`: both follow (4, 0) as `rule` says, and `a`
	/// has mined a block with `leaves`.
	fn two_following(name: &str, rule: &str, leaves: &[(Position, Hash)]) -> Net {
		let [mut a, mut b] = ["a", "b"].map(|node| Node::new(&format!("{name}-{node}")));
		[&mut a, &mut b].into_iter().for_each(with_stamps);
		commits_to(&mut a, leaves);
		said_text(&mut a, rule);
		said_text(&mut b, rule);
		a.mine(1);
		let mut net = Net::new(vec![a, b]);
		net.connect(1, 0);
		net.run(|net| net.synced(1, 0));
		net
	}

	/// What's done at the same time is told of in one message, if it's all there is under
	/// one position; and a place with files that are held but for one nobody has is told of
	/// as having them, once that's known.
	#[test]
	fn places_done_together_are_told_of_together_and_files_once_the_rest_are_missing() {
		let at = |depth, index| Position::new(depth, index).unwrap();
		let mut net = two_following("keeper-together", "follow 4 14", &[]);
		net.run(|net| net.now >= SECOND);
		let said = |net: &mut Net, leaves: &[(Position, Hash)], many: usize| {
			commits_to(&mut net.nodes[0], leaves);
			net.nodes[0].mine(1);
			let (id, mut said) = (net.nodes[0].keeper.tip().id(), Vec::new());
			let took = net.run(|net| {
				said.extend(says(net, (1, 0)));
				said.len() >= many
			});
			net.step();
			assert!(took < SECOND, "{took}");
			assert!(said.iter().all(|(of, ..)| *of == id));
			said.into_iter()
				.map(|(_, at, files)| (at, files))
				.collect::<Vec<_>>()
		};
		// Nothing's at either: that's (4, 14) and (4, 15).
		let both = said(&mut net, &[(at(4, 3), [1; 32])], 1);
		assert_eq!(both, [(at(3, 7), true)]);
		let file = holds(&mut net.nodes[0], &[5; 1_000]);
		let first = said(&mut net, &[(at(9, 14 << 5), file)], 3);
		let of_one = [(at(4, 15), true), (at(4, 14), false), (at(4, 14), true)];
		assert_eq!(first, of_one);
		let missing = (at(9, 14 << 5 | 1), [9; 32]);
		let second = said(&mut net, &[(at(9, 14 << 5), file), missing], 3);
		assert_eq!(second, of_one);
		// With none of them, there's nothing more to tell.
		let none = said(&mut net, &[missing], 2);
		assert_eq!(none, of_one[..2]);
		let begun = net.now;
		net.run(|net| {
			assert!(says(net, (1, 0)).is_empty());
			net.now >= begun + 2 * aux_node::LATER
		});
	}

	/// A file that's more than a rule takes is passed over, and then there's none to come:
	/// the peers are told of the other.
	#[test]
	fn a_file_too_large_for_a_rule_keeps_nobody_waiting_for_the_others() {
		let at = |index| Position::new(9, index).unwrap();
		let mut net = two_following("keeper-too-large", "follow 4 0 max=64K", &[]);
		net.run(|net| net.now >= SECOND);
		let a = &mut net.nodes[0];
		let (fits, large) = (holds(a, &[1; 60_000]), holds(a, &[2; 60_000]));
		commits_to(a, &[(at(0), fits), (at(1), large)]);
		a.mine(1);
		let mut said = Vec::new();
		let took = net.run(|net| {
			said.extend(
				says(net, (1, 0))
					.into_iter()
					.map(|(_, at, files)| (at, files)),
			);
			said.contains(&(Position::new(4, 0).unwrap(), true))
		});
		assert!(took < SECOND, "{took}");
		assert!(has_file(&net, 1, &fits) && !has_file(&net, 1, &large));
		let line = format!("Skipped file {}", Hex(&large));
		assert!(net.nodes[1].logged(&line));
	}

	/// A file a rule waits for is had some other way, the operator's: the peers are told,
	/// as if it had been fetched, and fetch it. One that isn't had is waited for as long
	/// as it would be kept.
	#[test]
	fn a_file_waited_for_is_told_of_if_its_had_some_other_way() {
		let at = Position::new(4, 0).unwrap();
		let file = hash_of("keeper-other-file", &[6; 1_000]);
		let rule = "aux follow 4 0 files keep=2";
		let mut net = two_following("keeper-other", rule, &[(at, file)]);
		let wanted = |net: &Net, node: usize| {
			let queue = &net.nodes[node].keeper.aux().unwrap().file_queue;
			queue.iter().find(|wanted| wanted.hash == file).copied()
		};
		net.run(|net| {
			(0..2).all(|node| wanted(net, node).is_some_and(|wanted| wanted.tries.made == 1))
		});
		let id = net.nodes[0].keeper.tip().id();
		assert_eq!(holds(&mut net.nodes[1], &[6; 1_000]), file);
		let mut said = Vec::new();
		let took = net.run(|net| {
			said.extend(says(net, (1, 0)));
			!said.is_empty()
		});
		assert!(took < 2 * aux_node::LATER, "{took}");
		assert_eq!(said, [(id, at, true)]);
		// Another, that's never had.
		let missing = [9; 32];
		commits_to(&mut net.nodes[0], &[(at, missing)]);
		net.nodes[0].mine(1);
		let asleep = |net: &Net| {
			let queue = &net.nodes[1].keeper.aux().unwrap().file_queue;
			let mut its = queue.iter().filter(|wanted| wanted.hash == missing);
			its.any(|wanted| wanted.tries.next == Micros::MAX)
		};
		net.run(asleep);
		commits_to(&mut net.nodes[0], &[]);
		for more in 1..=3 {
			net.nodes[0].mine(1);
			net.run(|net| net.synced(1, 0));
			let begun = net.now;
			net.run(|net| net.now >= begun + SECOND);
			assert_eq!(asleep(&net), more <= 2, "{more}");
		}
	}

	/// A file of a block from before, that no peer says anything of, is asked first of one
	/// that follows its place with the files: not of one that follows it without.
	#[test]
	fn a_file_nobody_tells_of_is_asked_first_of_who_follows_its_place() {
		let at = Position::new(4, 0).unwrap();
		let [mut a, mut b, mut c] =
			["a", "b", "c"].map(|node| Node::new(&format!("keeper-follower-{node}")));
		[&mut a, &mut b, &mut c].into_iter().for_each(with_aux);
		said_text(&mut a, "aux follow 4 0");
		let file = holds(&mut c, &[1; 100_000]);
		commits_to(&mut c, &[(at, file)]);
		said_text(&mut c, "follow 4 0");
		c.mine(1);
		// (All else alike, b would sooner ask a, the last, as it's one it connected to.)
		let mut net = Net::new(vec![c, b, a]);
		net.connect(0, 1);
		net.connect(1, 2);
		net.run(|net| net.now >= SECOND && net.synced(1, 0) && net.synced(2, 0));
		let follows = |net: &Net, peer: usize| {
			let follows = net.nodes[1].keeper.aux().unwrap().follows[peer];
			follows.into_iter().flatten().find(|follow| follow.at == at)
		};
		assert_eq!(follows(&net, 2).map(|follow| follow.files), Some(false));
		assert_eq!(follows(&net, 0).map(|follow| follow.files), Some(true));
		said_text(&mut net.nodes[1], "follow 4 0");
		let took = net.run(|net| {
			assert!(asked_for(net, (1, 2), Type::GetFile).is_empty());
			net.nodes[1]
				.keeper
				.aux()
				.unwrap()
				.files
				.get(&file)
				.is_some()
		});
		assert!(took < SECOND, "{took}");
	}

	/// A miner says it has a block's leaves and files as it finds it, so that comes before
	/// the block. It's remembered: a peer that's silent isn't asked first, and waited for.
	#[test]
	fn who_said_it_has_the_leaves_before_the_block_came_is_asked_first() {
		let at = |index| Position::new(4, index).unwrap();
		let mut net = followed_by_four("keeper-before", |_| {});
		// (More leaves than an answer lists: they're asked for in some pieces.)
		let file = holds(&mut net.nodes[0], &[1; 200_000]);
		let deep = |k: u32| Position::new(12, 1 << 8 | k).unwrap();
		let mut leaves: Vec<_> = (0..40).map(|k| (deep(k), [k as u8 + 1; 32])).collect();
		leaves.push((at(2), file));
		commits_to(&mut net.nodes[0], &leaves);
		net.nodes[0].mine(1);
		let tip = net.nodes[0].keeper.tip().id();
		let (mut early, mut silent) = (false, 0);
		let took = net.run(|net| {
			let b = &net.nodes[1].keeper;
			let aux = b.aux().unwrap();
			let said = aux.said.of(0, &tip, at(2));
			early |= said == Some(true) && b.tip().height == 0;
			for kind in [Type::GetLeaves, Type::GetFile] {
				silent += asked_for(net, (1, 2), kind).len();
			}
			aux.files.get(&file).is_some()
		});
		assert!(early && took < SECOND, "{early} {took}");
		assert_eq!(silent, 0);
	}

	/// A file that began to come, and then doesn't: what came is off its rule's budget
	/// for the block, and no other's, and nothing's left of it. What else the block
	/// names is fetched after what wasn't asked for yet.
	#[test]
	fn a_file_that_stops_coming_costs_its_own_rule_alone() {
		let at = |depth, index| Position::new(depth, index).unwrap();
		let mut hashes = Vec::new();
		let mut net = followed_by_four("keeper-stops", |a| {
			let bytes: Vec<u8> = (0..900_000).map(|k| (k % 251) as u8).collect();
			hashes = vec![holds(a, &bytes), [5; 32], [6; 32]];
			let places = [at(9, 0), at(9, 1), at(4, 1)];
			let leaves: Vec<_> = places.into_iter().zip(hashes.iter().copied()).collect();
			commits_to(a, &leaves);
			a.mine(1);
		});
		let got = |net: &Net| {
			let aux = net.nodes[1].keeper.aux().unwrap();
			(aux.file_follow.as_ref()).map_or(0, |(get, _)| get.got)
		};
		net.run(|net| got(net) > 200_000);
		let before = net.nodes[1].keeper.aux().unwrap().file_queue.clone();
		let (mut last, mut left) = (got(&net), Vec::new());
		net.nodes[1].disconnect(0);
		// (The silent one's asked for it, till that's known to be.)
		net.run(|net| {
			let aux = net.nodes[1].keeper.aux().unwrap();
			last = last.max(got(net));
			left = aux.file_queue.clone();
			aux.file_follow
				.as_ref()
				.is_none_or(|(get, _)| get.hash != hashes[0])
		});
		let aux = net.nodes[1].keeper.aux().unwrap();
		let going = aux.file_follow.as_ref().map(|(_, wanted)| *wanted);
		left.extend(going);
		let of = |files: &[aux_node::FileWanted], k: usize| {
			(files.iter()).find(|file| file.hash == hashes[k]).copied()
		};
		assert_eq!(of(&left, 0), None);
		for (k, spent) in [(1, last), (2, 0)] {
			let (was, is) = (of(&before, k).unwrap(), of(&left, k).unwrap());
			assert_eq!(is.max, was.max - spent);
			assert!(is.tries.made >= 1);
		}
		let b = &mut net.nodes[1];
		b.poll((net.now, now()));
		let there = fs::read_dir(b.dir.join(aux_file::DIR)).unwrap().count();
		assert_eq!(there, 2 * usize::from(got(&net) > 0));
	}

	/// A block names one file: its other places are empty, or a miner filled them with
	/// zeros. Only that file's asked for.
	#[test]
	fn a_place_thats_empty_or_zeros_has_nothing_asked_for() {
		let mut net = followed_by_four("keeper-zeros", |_| ());
		let at = |slot| Position::new(4, slot).unwrap();
		let file = holds(&mut net.nodes[0], &[9; 100]);
		for (height, zeros) in [(1, &[][..]), (2, &[0, 2][..])] {
			let mut leaves = vec![(at(1), file)];
			leaves.extend(zeros.iter().map(|&slot| (at(slot), [0; 32])));
			commits_to(&mut net.nodes[0], &leaves);
			net.nodes[0].mine(1);
			let (mut leaves, mut files) = (0, Vec::new());
			let begun = net.now;
			while net.now < begun + 2 * aux_node::LATER {
				leaves += asked_for(&net, (1, 0), Type::GetLeaves).len();
				files.extend(asked_for(&net, (1, 0), Type::GetFile));
				net.step();
			}
			let held = net.nodes[1].keeper.aux().unwrap().files.get(&file).unwrap();
			assert_eq!(held.until, height + 100);
			// (It's held already as it's named again.)
			assert_eq!(leaves, 1);
			assert!(files.iter().all(|asked| *asked == file));
			assert_eq!(files.len(), usize::from(height == 1));
		}
		// Asked for by position, one of zeros is said to name none.
		said_text(&mut net.nodes[1], "aux get 2 4 0 files");
		net.run(|net| {
			net.nodes[1].logged("Block 2's leaf under (4, 0) is zeros: it names no file")
		});
	}

	#[test]
	fn a_peer_gone_follows_nothing_here() {
		let mut a = Node::new("keeper-gone-a");
		with_aux(&mut a);
		let mut b = Node::new("keeper-gone-b");
		with_aux(&mut b);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		let follows = |net: &Net| {
			let aux = net.nodes[0].keeper.aux().unwrap();
			aux.follows_over(1, BRANCH)
		};
		net.run(follows);
		net.nodes[0].disconnect(1);
		assert!(!follows(&net));
		// Gone already: nothing more to do.
		net.nodes[0].disconnect(1);
	}

	/// A rule changed looks at the last few blocks again: at a file too big
	/// for what it was.
	#[test]
	fn a_rule_given_a_larger_max_fetches_what_was_too_big_for_it() {
		let mut a = Node::new("keeper-larger-max-a");
		with_aux(&mut a);
		let path = a.dir.join("the file");
		fs::write(&path, [7; 9000]).unwrap();
		prompted(&mut a, format!("publish 4 0 {}", path.display()));
		a.mine(1);
		let mut b = Node::new("keeper-larger-max-b");
		with_aux(&mut b);
		said_text(&mut b, "follow 4 0 max=4K");
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.nodes[1].logged("Skipped file "));
		said_text(&mut net.nodes[1], "follow 4 0 max=1M");
		net.run(|net| net.nodes[1].logged("Fetched file "));
	}

	/// What a block of ours commits to is known, however often ours changed as it was
	/// made: the miner hands its leaves in with it.
	#[test]
	fn a_block_s_leaves_are_known_though_ours_have_changed() {
		let mut a = Node::new("keeper-leaves-since");
		with_aux(&mut a);
		let keep = |a: &mut Node, at: u8| {
			let value = Hex(&[at + 1; 32]).to_string();
			said_text(a, &format!("aux keep 4 {at} {value}"));
		};
		keep(&mut a, 0);
		a.mine_as(1, [7; 32], |a| {
			keep(a, 1);
			keep(a, 2);
		});
		assert!(!a.logged("The aux leaves of block 1 aren't known here"));
		let held = |a: &Node| a.keeper.aux().unwrap().kept.held().len();
		assert_eq!(held(&a), 1);
		let of = |a: &Node, height| {
			let id = a.keeper.store().header(height).unwrap().unwrap().id();
			let kept = &a.keeper.aux().unwrap().kept;
			kept.leaves(&id).unwrap().len()
		};
		assert_eq!(of(&a, 1), 1);
		// The next has all three.
		a.mine(1);
		assert_eq!((held(&a), of(&a, 2)), (2, 3));
	}

	/// A block of ours whose leaves aren't known here is taken all the same.
	#[test]
	fn a_block_of_leaves_not_known_is_taken_without_them() {
		let mut a = Node::new("keeper-changed-leaves");
		with_aux(&mut a);
		let one = Hex(&[1; 32]).to_string();
		said_text(&mut a, &format!("aux keep 4 0 {one}"));
		let mut b = Node::new("keeper-changed-leaves-b");
		with_aux(&mut b);
		said_text(&mut b, &format!("aux keep 4 3 {one}"));
		b.mine(1);
		let header = *b.keeper.tip();
		a.keeper.world.mined_aux(&header, &mut a.sent);
		assert!(a.logged("The aux leaves of block 1 aren't known here"));
		assert!(a.keeper.aux().unwrap().kept.held().is_empty());
	}

	#[test]
	fn status_says_what_its_syncing_to() {
		let mut a = Node::new("keeper-status-a");
		a.mine(3);
		let mut net = Net::new(vec![a, Node::new("keeper-status-b")]);
		net.connect(0, 1);
		net.run(|net| net.nodes[1].keeper.syncing_to().is_some());
		let said = said_text(&mut net.nodes[1], "status");
		assert!(said.contains(", syncing to 3\n"), "{said}");
		net.run(|net| net.synced(1, 0));
		assert!(!said_text(&mut net.nodes[1], "status").contains("syncing"));
	}

	#[test]
	fn a_document_stamped_is_proven_by_its_stamp_and_stays_private() {
		let mut a = Node::new("keeper-stamp-a");
		with_aux(&mut a);
		let mut b = Node::new("keeper-stamp-b");
		with_aux(&mut b);
		let path = a.dir.join("the contract.pdf");
		let name = path.display().to_string();
		fs::write(&path, b"signed").unwrap();
		let say = |node: &mut Node, line: String| {
			let said = prompted(node, line);
			assert_eq!(said.len(), 1, "{said:?}");
			said[0].clone()
		};
		let verify = |node: &mut Node| say(node, format!("verify {name}"));
		assert!(verify(&mut a).contains("has no stamp made here"));
		let said = say(&mut a, format!("stamp {name} mine"));
		assert!(
			said.ends_with(&format!("'verify {name}' gives its proof")),
			"{said}"
		);
		assert!(verify(&mut a).starts_with("Not yet: "));
		assert!(say(&mut a, "stamp".into()).contains("waiting for a block of ours"));
		// Others in the same block; one by its hash alone.
		let other = Hex(&[6; 32]).to_string();
		assert!(say(&mut a, format!("stamp {other} mine")).starts_with("Stamping "));
		// Nothing's saved while there's no proof.
		let proof_path = a.dir.join("my own.proof");
		let proof_name = proof_path.display().to_string();
		say(&mut a, format!("verify {name} > {proof_name}"));
		assert!(!proof_path.exists());
		a.mine(1);
		polled(&mut a);
		assert!(a.logged("Stamped "), "{:?}", a.sent.lines);
		let said = verify(&mut a);
		assert!(
			said.starts_with(&format!("Proven: '{name}' existed by ")),
			"{said}"
		);
		assert!(
			said.contains("(block 1). Final in 1008 more blocks"),
			"{said}"
		);
		let stamp = crate::stamp::Stamp::read(&said).unwrap();
		assert_eq!(
			(stamp.hash, stamp.block.1),
			(crate::blake3::hash(b"signed"), 1)
		);
		assert!(crate::stamp::BRANCH.contains(stamp.paths[0].0));
		// Saved, it's the same; and there's nothing else beside it.
		let said = say(&mut a, format!("verify {name} > {proof_name}"));
		assert!(
			said.ends_with(&format!("Its proof is saved in '{proof_name}'")),
			"{said}"
		);
		assert_eq!(fs::read_to_string(&proof_path).unwrap(), stamp.text());
		assert!(!a.dir.join("the contract.pdf.stamp").exists());
		let said = say(&mut a, format!("verify {name} > {name}"));
		assert!(said.contains("isn't a proof: nothing's saved"), "{said}");
		assert_eq!(fs::read(&path).unwrap(), b"signed");
		// The document isn't held, nor served; its leaf's in one block.
		assert!(a.keeper.aux().unwrap().files.held().is_empty());
		a.mine(1);
		polled(&mut a);
		assert_eq!(a.keeper.tip().aux, [0; 32]);
		assert!(say(&mut a, format!("stamp {name} mine")).contains("stamped already, in block 1"));
		// Anyone with the chain can check it, having no leaves at all; and
		// not before they have it.
		let of_both = format!("verify-proof \"{proof_name}\" \"{name}\"");
		let prove = |node: &mut Node| say(node, of_both.clone());
		assert!(prove(&mut b).contains("our chain is only at 0"));
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let b = &mut net.nodes[1];
		assert!(verify(b).contains("has no stamp made here"));
		let said = prove(b);
		assert!(
			said.starts_with(&format!("Proven: '{name}' existed by ")),
			"{said}"
		);
		assert!(said.contains("Final in 1007 more blocks"), "{said}");
		assert!(b.keeper.aux().unwrap().kept.held().is_empty());
		// Of the hash alone, it says so.
		let said = say(b, format!("verify-proof {proof_name}"));
		let hash = Hex(&stamp.hash).to_string();
		assert!(said.starts_with(&format!("Valid: the hash {hash}")));
		assert!(said.contains("No document was checked"), "{said}");
		// Not a document that's changed, nor by a stamp of another block.
		fs::write(&path, b"Signed").unwrap();
		assert!(prove(b).contains("isn't what this proof is of"));
		fs::write(&path, b"signed").unwrap();
		let lie = |stamp: &crate::stamp::Stamp| fs::write(&proof_path, stamp.text()).unwrap();
		let mut false_one = stamp.clone();
		false_one.block = (b.keeper.tip().id(), 2);
		lie(&false_one);
		assert!(prove(b).contains("doesn't have what it says"));
		let mut false_one = stamp.clone();
		false_one.block.0 = [1; 32];
		lie(&false_one);
		assert!(prove(b).contains("isn't in our chain"));
		// Nor one that isn't there, whatever's asked of it.
		lie(&stamp);
		let missing = path.with_extension("gone").display().to_string();
		for line in [
			format!("verify-proof \"{proof_name}\" \"{missing}\""),
			format!("verify {missing}"),
			format!("stamp {missing} mine"),
		] {
			let told = say(b, line);
			let begins = format!("'{missing}' couldn't be read: ");
			assert!(told.starts_with(&begins), "{told}");
		}
		fs::write(&proof_path, &stamp.text()[..200]).unwrap();
		assert!(prove(b).contains("is damaged, or not all there"));
		fs::write(&proof_path, b"else").unwrap();
		assert!(prove(b).contains("has no stamp proof in it"));
		fs::remove_file(&proof_path).unwrap();
		assert!(prove(b).contains("couldn't be read"));
		assert!(say(b, "verify-proof a b c".into()).contains("goes in quotes"));
		// One a crash kept from being written is, at the next tip.
		let kept = net.nodes[0]
			.dir
			.join("stamps")
			.join(format!("{other}.stamp"));
		fs::remove_file(&kept).unwrap();
		let again = crate::stamp::Stamps::open(&net.nodes[0].dir).unwrap();
		let aux = net.nodes[0].keeper.aux_mut().unwrap();
		(aux.stamps, aux.stamped) = (again, None);
		polled(&mut net.nodes[0]);
		assert!(kept.exists());
		// Its leaf is let go of once no reorg undoes the block, and not
		// before; nor without its stamp. The proof's still had.
		let node = &mut net.nodes[0];
		let aux = node.keeper.aux_mut().unwrap();
		assert_eq!(aux.mine.leaves().len(), 2);
		write_stamps(aux, 1 + 1008, &mut node.sent);
		assert_eq!(aux.mine.leaves().len(), 2);
		write_stamps(aux, 2 + 1008, &mut node.sent);
		assert!(aux.mine.leaves().is_empty());
		assert!(verify(node).starts_with("Proven: "));
		// With no wallet to pay with, one can't be sent; nor, by a node that
		// doesn't mine, put in a block of its own.
		let sent = say(node, format!("stamp {name}"));
		assert!(sent.contains("There's no wallet"), "{sent}");
		assert!(
			sent.contains("This node mines: 'stamp FILE mine'"),
			"{sent}"
		);
		node.keeper.aux_mut().unwrap().mines = false;
		let sent = say(node, format!("stamp {name}"));
		assert!(sent.ends_with("A stamp is sent with a payment"), "{sent}");
		let mined = say(node, format!("stamp {name} mine"));
		assert!(mined.starts_with("This node doesn't mine: "), "{mined}");
	}

	#[test]
	fn a_stamp_whose_block_is_undone_is_made_again_in_another() {
		let a = Node::new("keeper-restamp-a");
		let mut b = Node::new("keeper-restamp-b");
		with_aux(&mut b);
		b.mine(1);
		let path = b.dir.join("deed");
		fs::write(&path, b"mine").unwrap();
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(0, 1));
		let verify = |net: &mut Net| {
			prompted(&mut net.nodes[1], format!("verify {}", path.display())).remove(0)
		};
		let b = &mut net.nodes[1];
		prompted(b, format!("stamp {} mine", path.display()));
		b.mine(1);
		polled(b);
		assert!(verify(&mut net).contains("(block 2)"));
		// Meanwhile a mines two, of more work than b's one.
		net.nodes[0].mine(2);
		net.run(|net| net.synced(1, 0));
		let said = verify(&mut net);
		assert!(
			said.starts_with("Not now: ") && said.contains("isn't in our chain"),
			"{said}"
		);
		assert!(said.contains("to go in another block of ours"), "{said}");
		let b = &mut net.nodes[1];
		b.mine(1);
		polled(b);
		let said = verify(&mut net);
		assert!(
			said.starts_with("Proven: ") && said.contains("(block 4)"),
			"{said}"
		);
	}

	/// The wallet follows the chain by itself, so what it tells may be of a chain that's
	/// ours no more: a block as high as one that took its payment isn't that block.
	#[test]
	fn a_stamp_isnt_looked_for_in_another_chain_s_block() {
		let mut a = Node::new("keeper-stamp-chain");
		with_aux(&mut a);
		a.mine(3);
		let without = "Block 2 took the payment for the stamp of ";
		let (theirs, ours) = ([9; 32], a.keeper.tip().id());
		for (id, looked) in [(theirs, false), (ours, true)] {
			let sent = wallet::StampSent {
				row: 0,
				hash: [5; 32],
				stage: Stage::Confirmed(2),
				secs: 7,
			};
			a.keeper.stamps_sent(StampsSent {
				at: (3, id),
				all: vec![sent],
			});
			a.poll((SECOND, now()));
			// (None of the blocks here has any leaves.)
			assert_eq!(a.logged(without), looked);
		}
	}

	#[test]
	fn a_document_is_stamped_with_a_payment_by_a_node_that_doesnt_mine() {
		// a pays; b, its peer, mines; c is a's peer alone. d mines and knows
		// of no stamps.
		let mut a = Node::new("keeper-paid-stamp-a");
		let keys = with_wallet(&mut a, 1);
		a.mine_to(6, keys.addresses()[0]);
		with_aux(&mut a);
		a.keeper.aux_mut().unwrap().mines = false;
		let [mut b, mut c, d] =
			["b", "c", "d"].map(|name| Node::new(&format!("keeper-paid-stamp-{name}")));
		for node in [&mut b, &mut c] {
			with_aux(node);
			node.keeper.aux_mut().unwrap().mines = false;
		}
		b.keeper.aux_mut().unwrap().mines = true;
		let path = a.dir.join("my deed.txt");
		fs::write(&path, b"mine").unwrap();
		let hash = Hex(&crate::blake3::hash(b"mine")).to_string();
		let name = path.display().to_string();
		let mut net = Net::new(vec![a, b, c, d]);
		for to in [1, 2, 3] {
			net.connect(0, to);
		}
		net.run(|net| (1..4).all(|k| net.synced(k, 0)));

		// It's agreed to first, at the pool's least fee or the one told.
		let ask = |net: &mut Net, line: String| all_prompted(&mut net.nodes[0], &[&line, "n"]);
		let said = ask(&mut net, format!("stamp {name}"));
		assert_eq!(said.last().unwrap(), "Not sent.");
		assert!(net.nodes[0].pool_at_tip().is_empty());
		let fee_of = |net: &Net, line: &str| {
			let (rate, rules) = (line.parse().unwrap(), net.nodes[0].keeper.rules());
			let plan = net.nodes[0].wallet().plan_stamp(&[1; 32], rate, &rules);
			plan.unwrap().fee
		};
		assert_eq!(fee_of(&net, "50"), 2 * fee_of(&net, "25"));
		let sent = all_prompted(&mut net.nodes[0], &[&format!("stamp {name} 50"), "y"]);
		assert!(
			sent.last().unwrap().contains("Sent, as row")
				&& sent
					.last()
					.unwrap()
					.contains("The stamp is made once a block has it"),
			"{sent:?}"
		);
		let row = *net.nodes[0].wallet().rows().last().unwrap();
		assert_eq!(row.fee, fee_of(&net, "50"));
		let state = |net: &mut Net| said_text(&mut net.nodes[0], "stamp");
		let said = state(&mut net);
		assert!(
			said.contains(&format!("{hash} waiting for a block to take its payment")),
			"{said}"
		);
		let verify = |net: &mut Net, k: usize| {
			prompted(&mut net.nodes[k], format!("verify {name}")).remove(0)
		};
		assert!(verify(&mut net, 0).starts_with("Not yet: "));
		// Not twice.
		let again = ask(&mut net, format!("stamp {name}")).remove(0);
		assert!(again.starts_with("That's being stamped already"), "{again}");

		// b mines it: a finds its proof among the leaves, and c, that has
		// them from a, checks it.
		net.run(|net| net.nodes[1].pool().len() == 1);
		// (Its wallet comes to that block only once all of its leaves have.)
		net.nodes[0].behind = true;
		net.nodes[1].mine(1);
		let first = *net.nodes[1].keeper.tip();
		let later = net.now + 10 * SECOND;
		net.run(|net| net.synced(0, 1) && net.now > later);
		let done = format!("Stamped {hash} in block 7");
		assert!(!net.nodes[0].logged(&done));
		net.nodes[0].behind = false;
		net.run(|net| net.nodes[0].logged(&done));
		let said = verify(&mut net, 0);
		assert!(
			said.starts_with("Proven: ") && said.contains("(block 7)"),
			"{said}"
		);
		assert!(state(&mut net).contains(&format!("{hash} in block 7")));
		let again = ask(&mut net, format!("stamp {name}")).remove(0);
		assert!(again.starts_with("That's stamped already"), "{again}");
		let proof = net.nodes[0].dir.join("deed.proof");
		let line = format!("verify {name} > {}", proof.display());
		prompted(&mut net.nodes[0], line);
		net.run(|net| net.synced(2, 0));
		let line = format!("verify-proof {} \"{name}\"", proof.display());
		let said = prompted(&mut net.nodes[2], line).remove(0);
		assert!(said.starts_with("Proven: "), "{said}");
		net.run(|net| {
			net.nodes[2]
				.keeper
				.aux()
				.unwrap()
				.kept
				.has_stamps(&first.id(), 1)
		});
		// Its hash does for the document, at either.
		let of_hash = prompted(&mut net.nodes[0], format!("verify {hash}")).remove(0);
		assert!(of_hash.starts_with(&format!("Proven: the hash {hash} existed by")));
		assert!(of_hash.contains("---Begin stamp proof---"));
		let mut check = |hash: &str| {
			let line = format!("verify-proof {} {hash}", proof.display());
			prompted(&mut net.nodes[2], line).remove(0)
		};
		assert!(check(&hash).starts_with(&format!("Proven: the hash {hash} existed by")));
		// And with neither, it says what it's of, and how it's there.
		let alone = check("");
		assert!(
			alone.starts_with(&format!("Valid: the hash {hash} existed by")),
			"{alone}"
		);
		for line in [
			format!("value          (4, 15)  {hash}"),
			format!("root           (0, 0)   {}", Hex(&first.aux)),
			format!("the header of block {}", Hex(&first.id())),
		] {
			assert!(alone.contains(&line), "{alone}");
		}
		assert_eq!(alone.matches("\n  beside, left  ").count(), 4);
		assert_eq!(alone.matches("  empty").count(), 4);
		let wrong = Hex(&[1; 32]).to_string();
		assert_eq!(
			check(&wrong),
			format!("Not proven: this proof is of another hash, {hash}")
		);
		let none = prompted(&mut net.nodes[0], format!("verify {wrong}")).remove(0);
		assert!(none.contains("has no stamp made here"), "{none}");

		// d takes the payment for another without its stamp: a says so, and
		// it may be sent again.
		let other = Hex(&[5; 32]).to_string();
		all_prompted(&mut net.nodes[0], &[&format!("stamp {other}"), "y"]);
		net.run(|net| net.nodes[3].pool().len() == 1 && net.synced(3, 0));
		net.nodes[3].mine(1);
		net.run(|net| net.synced(0, 3) && net.synced(1, 3) && net.synced(2, 3));
		assert!(
			net.nodes
				.iter_mut()
				.all(|node| node.pool_at_tip().is_empty())
		);
		let said = state(&mut net);
		assert!(
			said.contains(&format!(
				"{other} block 8 took its payment, but not the stamp"
			)),
			"{said}"
		);
		let sent = all_prompted(&mut net.nodes[0], &[&format!("stamp {other}"), "y"]);
		assert!(sent.last().unwrap().contains("Sent, as row"), "{sent:?}");
		net.run(|net| net.nodes[1].pool().len() == 1);
		net.nodes[1].mine(1);
		net.run(|net| net.nodes[0].logged(&format!("Stamped {other} in block 9")));

		// d, once it keeps leaves, has them of blocks further back than the
		// last few, from a, that has only fetched them.
		net.nodes[1].mine(aux_node::BACK + 2);
		net.run(|net| net.synced(3, 1));
		with_aux(&mut net.nodes[3]);
		net.run(|net| {
			net.nodes[3]
				.keeper
				.aux()
				.unwrap()
				.kept
				.has_stamps(&first.id(), 1)
		});
		let leaves = net.nodes[3]
			.keeper
			.aux_mut()
			.unwrap()
			.kept
			.leaves(&first.id());
		assert_eq!(leaves.unwrap().len(), 1);
		assert!(net.nodes.iter().all(|n| n.sent.bans.is_empty()));
	}

	#[test]
	fn a_stamps_proof_is_had_late_if_nobody_had_its_leaves_before() {
		let mut a = Node::new("keeper-late-proof-a");
		let keys = with_wallet(&mut a, 1);
		a.mine_to(3, keys.addresses()[0]);
		with_aux(&mut a);
		a.keeper.aux_mut().unwrap().mines = false;
		let mut b = Node::new("keeper-late-proof-b");
		with_aux(&mut b);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let hash = Hex(&[5; 32]).to_string();
		all_prompted(&mut net.nodes[0], &[&format!("stamp {hash}"), "y"]);
		net.run(|net| net.nodes[1].pool().len() == 1);
		// b's block has it, but b doesn't serve its leaves: a gives up.
		net.nodes[1].mine(1);
		let aux = net.nodes[1].keeper.world.aux.take();
		let served = net.nodes[1].reads.reads.aux.take();
		net.run(|net| net.nodes[0].logged("Gave up fetching the aux leaves of block 4"));
		let waits = format!("{hash} in block 4, waiting for a peer to send");
		assert!(said_text(&mut net.nodes[0], "stamp").contains(&waits));
		// Long after, it does: at the next block a asks again.
		// (Come one by one, or a would look back over them all.)
		for _ in 0..aux_node::BACK + 2 {
			net.nodes[1].mine(1);
			net.run(|net| net.synced(0, 1));
		}
		assert!(said_text(&mut net.nodes[0], "stamp").contains(&waits));
		net.run(|net| {
			let aux = net.nodes[0].keeper.aux().unwrap();
			aux.follow.is_none() && aux.queue.is_empty()
		});
		net.nodes[1].keeper.world.aux = aux;
		net.nodes[1].reads.reads.aux = served;
		net.nodes[1].mine(1);
		net.run(|net| net.nodes[0].logged(&format!("Stamped {hash} in block 4")));
	}

	#[test]
	fn stamps_are_looked_back_for_as_far_as_theyre_kept() {
		let mut a = Node::new("keeper-look-back");
		with_stamps(&mut a);
		a.mine(1);
		said_text(&mut a, &format!("aux keep 4 15 {}", Hex(&[5; 32])));
		a.mine(11);
		let looked = |a: &mut Node| {
			let World { aux, known, .. } = &mut a.keeper.world;
			let aux = aux.as_mut().unwrap();
			aux.back = Some(11);
			let next = || leaves_before(aux, known, 12).map(|wanted| wanted.block.1);
			std::iter::from_fn(next).collect::<Vec<u32>>()
		};
		// (Block 1 has none.)
		assert_eq!(looked(&mut a), (2..=11).rev().collect::<Vec<_>>());
		// Not while many no peer has are on the side: they'd be let go of.
		for at in 0..aux_node::QUEUE as u32 / 2 {
			let wanted = LeavesWanted::new(([at as u8; 32], at), 2);
			a.keeper.aux_mut().unwrap().put_back(wanted);
		}
		assert_eq!(looked(&mut a), []);
		a.keeper.aux_mut().unwrap().queue.pop();
		assert_eq!(looked(&mut a).len(), 10);
		// The rules changed, what waited for the old ones is let go of.
		said_text(&mut a, "follow 4 15 keep=4");
		assert!(a.keeper.aux().unwrap().queue.is_empty());
		assert_eq!(looked(&mut a), [11, 10, 9]);
		said_text(&mut a, "follow 4 15 keep=0");
		assert_eq!(looked(&mut a).len(), 10);
		said_text(&mut a, "unfollow 4 15");
		assert_eq!(looked(&mut a), []);
	}

	#[test]
	fn a_stamp_paid_for_waits_again_if_its_block_is_undone() {
		let mut a = Node::new("keeper-paid-again-a");
		let keys = with_wallet(&mut a, 1);
		a.mine_to(3, keys.addresses()[0]);
		with_aux(&mut a);
		let b = Node::new("keeper-paid-again-b");
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		// Sent by a miner too: its own block may have it.
		let hash = Hex(&[5; 32]).to_string();
		let a = &mut net.nodes[0];
		let sent = all_prompted(a, &[&format!("stamp {hash}"), "y"]);
		assert!(sent.last().unwrap().contains("Sent, as row"), "{sent:?}");
		assert!(a.keeper.aux().unwrap().mine.leaves().is_empty());
		a.mine(1);
		polled(a);
		assert!(a.logged(&format!("Stamped {hash} in block 4")));
		// b mines two without it, of more work.
		net.nodes[1].mine(2);
		net.run(|net| net.synced(0, 1));
		let said = said_text(&mut net.nodes[0], "stamp");
		assert!(
			said.contains(&format!("{hash} waiting for a block")),
			"{said}"
		);
		let a = &mut net.nodes[0];
		a.mine(1);
		polled(a);
		assert!(a.logged(&format!("Stamped {hash} in block 6")));
		// Cancelled, one isn't made; nor asked for without the leaves.
		let other = Hex(&[6; 32]).to_string();
		all_prompted(a, &[&format!("stamp {other}"), "y"]);
		let row = a.wallet().rows().last().unwrap().number;
		all_prompted(a, &[&format!("cancel {row}"), "y"]);
		assert!(!said_text(a, "stamp").contains(&other));
		said_text(a, "unfollow 4 15");
		let said = said_text(a, &format!("stamp {other}"));
		assert!(said.contains("'follow 4 15' first"), "{said}");
	}

	/// A stamp goes one way at a time, the last asked for: so the block that
	/// has it first is the one it's proven by.
	#[test]
	fn a_miner_sends_a_stamp_unless_told_to_mine_it() {
		let mut a = Node::new("keeper-stamp-ways-a");
		let keys = with_wallet(&mut a, 1);
		with_aux(&mut a);
		let hash = Hex(&[5; 32]).to_string();
		let (send, mine) = (format!("stamp {hash}"), format!("stamp {hash} mine"));
		// Nothing to pay with yet: it's told what's free.
		let said = said_text(&mut a, &send);
		assert!(said.starts_with("There's not enough to be spent"), "{said}");
		assert!(
			said.contains("This node mines: 'stamp FILE mine'"),
			"{said}"
		);
		a.mine_to(3, keys.addresses()[0]);
		assert!(said_text(&mut a, &mine).starts_with("Stamping "));
		let waits = |a: &Node| a.keeper.aux().unwrap().mine.leaves().len();
		assert_eq!(waits(&a), 1);
		// Asked, and not agreed to: it waits for a block of ours still.
		all_prompted(&mut a, &[&send, "n"]);
		assert_eq!((waits(&a), a.pool_at_tip().len()), (1, 0));
		// (The block being made is gone on with.)
		let moves = a.keeper.moves();
		let sent = all_prompted(&mut a, &[&send, "y"]);
		assert!(sent.last().unwrap().contains("Sent, as row"), "{sent:?}");
		assert_eq!((waits(&a), a.pool_at_tip().len()), (0, 1));
		assert_eq!(a.keeper.moves(), moves);
		let said = said_text(&mut a, &mine);
		assert!(said.starts_with("That's being stamped already: "), "{said}");
		assert_eq!(waits(&a), 0);
		// Another's block has it; and ours, after that one, doesn't.
		let mut b = Node::new("keeper-stamp-ways-b");
		with_aux(&mut b);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0) && net.nodes[1].pool().len() == 1);
		net.nodes[1].mine(1);
		net.run(|net| net.nodes[0].logged(&format!("Stamped {hash} in block 4")));
		let a = &mut net.nodes[0];
		a.mine(1);
		polled(a);
		assert_eq!((a.keeper.tip().height, a.keeper.tip().aux), (5, [0; 32]));
		assert!(said_text(a, "stamp").contains(&format!("{hash} in block 4")));
		assert!(said_text(a, &mine).contains("stamped already, in block 4"));
	}

	#[test]
	fn a_file_followed_is_shown_with_how_many_blocks_name_it() {
		let mut a = Node::new("keeper-show-a");
		with_stamps(&mut a);
		let path = a.dir.join("consensus.txt");
		let hex = |bytes: &[u8]| Hex(&crate::blake3::hash(bytes)).to_string();
		assert_eq!(said_text(&mut a, "show 4 0"), "There are no blocks yet");
		a.mine(1);
		for (bytes, blocks) in [(b"old", 2), (b"new", 3)] {
			fs::write(&path, bytes).unwrap();
			prompted(&mut a, format!("publish 4 0 {}", path.display()));
			a.mine(blocks);
		}
		let mut b = Node::new("keeper-show-b");
		with_stamps(&mut b);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let b = &mut net.nodes[1];
		let said = said_text(b, "show 4 0");
		assert!(
			said.starts_with("1 of the last 6 blocks have nothing at (4, 0)\n"),
			"{said}"
		);
		assert!(
			said.contains("What 5 have there isn't known here: 'follow 4 0' fetches them"),
			"{said}"
		);
		// Stamps, unless told not to.
		assert!(
			said_text(b, "follow").starts_with(
				"Following:\n(4, 15), at most 1048576 bytes a block, kept 1008 blocks\n"
			)
		);
		assert!(said_text(b, "follow 4 15 files").contains("is where stamps go"));
		assert!(said_text(b, "follow 8 241").contains("is where stamps go"));
		assert!(said_text(b, "unfollow 4 15").starts_with("No longer following"));
		assert!(said_text(b, "follow").starts_with("Following nothing"));
		assert!(said_text(b, "follow 4 15 max=2M").contains("2097152 bytes a block, kept 1008"));
		assert!(said_text(b, "follow 4 0 what").contains("follow DEPTH INDEX"));
		let said = said_text(b, "follow 4 0");
		assert!(
			said.contains("files") && said.contains("kept 100 blocks"),
			"{said}"
		);
		assert!(said_text(b, "follow").contains("(4, 0), files"));
		net.run(|net| {
			let aux = net.nodes[1].keeper.aux().unwrap();
			aux.files.held().len() == 2 && aux.queue.is_empty()
		});
		let b = &mut net.nodes[1];
		let at = |b: &Node, bytes: &[u8]| {
			std::path::absolute(b.dir.join("files").join(hex(bytes))).unwrap()
		};
		let (old, new) = (at(b, b"old"), at(b, b"new"));
		assert_eq!(fs::read(&new).unwrap(), b"new");
		assert_eq!(
			said_text(b, "show 4 0"),
			format!(
				"(4, 0) {}: in 3 of the last 6 blocks, the latest 6; 3 bytes, {}\n\
				 (4, 0) {}: in 2 of the last 6 blocks, the latest 3; 3 bytes, {}\n\
				 1 of the last 6 blocks have nothing at (4, 0)",
				hex(b"new"),
				new.display(),
				hex(b"old"),
				old.display()
			)
		);
		// What's known to be nothing isn't called unknown.
		assert_eq!(
			said_text(b, "show 4 3"),
			"6 of the last 6 blocks have nothing at (4, 3)"
		);
		assert!(said_text(b, "unfollow 4 0").starts_with("No longer following (4, 0)"));
	}

	#[test]
	fn a_node_that_follows_finds_others_that_do_by_its_peers() {
		// c follows as d does, and is b's peer alone; d is b's too.
		let nodes = ["a", "b", "c", "d"].map(|name| {
			let mut node = Node::new(&format!("keeper-find-{name}"));
			with_stamps(&mut node);
			said_text(&mut node, "unfollow 4 15");
			node
		});
		let mut net = Net::new(nodes.into());
		said_text(&mut net.nodes[2], "follow 4 0");
		net.connect(1, 2);
		net.connect(0, 1);
		net.connect(1, 3);
		let asks = |net: &Net| {
			net.nodes[0]
				.sent
				.to(1)
				.filter(|p| packet::Header::parse(p).unwrap().kind == Type::GetFollowers)
				.count()
		};
		// a follows nothing: it asks nobody.
		let mut asked = 0;
		net.run(|net| {
			asked += asks(net);
			net.now >= 10 * SECOND
		});
		assert_eq!(asked, 0);
		said_text(&mut net.nodes[0], "follow 4 0");
		let begun = net.now;
		net.run(|net| !net.nodes[0].sent.dials.is_empty());
		assert!(net.now - begun <= aux_node::FIND_NEXT + 2 * SECOND);
		let c = std::net::SocketAddrV4::new(Ipv4Addr::LOCALHOST, 1002);
		assert_eq!(net.nodes[0].sent.dials, [c]);
		// Not enough of its peers follow it yet, so it goes on, and seldom:
		// a minute after, then two, then four.
		net.run(|net| {
			asked += asks(net);
			net.now >= begun + 5 * 60 * SECOND
		});
		assert!((2..=3).contains(&asked), "{asked}");
		// An answer it didn't ask for is nothing to it.
		let at = |index| Position::new(4, index).unwrap();
		let local = |port| SocketAddrV4::new(Ipv4Addr::LOCALHOST, port);
		let tell = |net: &mut Net, asked, told: &[SocketAddrV4]| {
			let node = &mut net.nodes[0];
			node.keeper.aux_mut().unwrap().finding.asked = asked;
			node.sent.dials.clear();
			let mut packet = [0; MAX_PACKET_SIZE];
			let len = packet::followers(challenge(0, 1), at(0), told, &mut packet);
			net.nodes[1].sent.packets.push((0, len, packet));
			let then = net.now + SECOND;
			net.run(|net| net.now >= then);
			net.nodes[0].sent.dials.clone()
		};
		assert_eq!(tell(&mut net, None, &[local(999)]), []);
		assert_eq!(tell(&mut net, Some((1, at(1))), &[local(999)]), []);
		assert_eq!(tell(&mut net, Some((2, at(0))), &[local(999)]), []);
		// One it asked for is, but for the peers it has (b is 1001), and
		// two at most.
		let told = [local(1001), local(997), local(998), local(999)];
		let dialed = tell(&mut net, Some((1, at(0))), &told);
		assert!(dialed.len() == 2 && dialed[0] != dialed[1], "{dialed:?}");
		assert_eq!(tell(&mut net, Some((1, at(0))), &[local(1001)]), []);
		// Enough follow it: it asks no more.
		for node in [1, 3] {
			said_text(&mut net.nodes[node], "follow 4 0");
		}
		net.connect(0, 3);
		let (mut asked, then) = (0, net.now + 10 * 60 * SECOND);
		net.run(|net| {
			asked += asks(net);
			net.now >= then
		});
		assert_eq!(asked, 0);
	}

	#[test]
	fn an_aux_file_is_got_by_its_position_and_only_if_its_changed() {
		let mut a = Node::new("keeper-at-a");
		with_stamps(&mut a);
		let path = a.dir.join("consensus");
		let commit = |a: &mut Node, bytes: &[u8]| {
			said_text(a, "aux remove 4 0");
			fs::write(&path, bytes).unwrap();
			prompted(a, format!("publish 4 0 {}", path.display()));
			Hex(&crate::blake3::hash(bytes)).to_string()
		};
		// Blocks 1 and 2 name one file, 3 another, 4 none there, and 5 two
		// leaves beside it.
		let first = commit(&mut a, b"first");
		said_text(&mut a, &format!("aux keep 4 1 {}", Hex(&[1; 32])));
		a.mine(2);
		let second = commit(&mut a, b"second");
		a.mine(1);
		said_text(&mut a, "aux remove 4 0");
		a.mine(1);
		let mut b = Node::new("keeper-at-b");
		with_stamps(&mut b);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let asked = |net: &Net| {
			(net.nodes[1].sent.packets.iter())
				.filter(|(_, len, bytes)| {
					packet::Header::parse(&bytes[..*len]).unwrap().kind == Type::GetFile
				})
				.count()
		};
		let mut get = |line: &str, log: String| {
			let said = said_text(&mut net.nodes[1], line);
			assert!(said.starts_with("Fetching block "), "{said}");
			let mut asks = 0;
			net.run(|net| {
				asks += asked(net);
				net.nodes[1].logged(&log)
			});
			asks
		};
		let names = |height: u32| format!("Block {height}'s leaf under (4, 0) names file ");
		assert!(
			get(
				"aux get 1 4 0 files",
				format!("Fetched file {first}: 5 bytes")
			) > 0
		);
		// The same in the next: known from its hash, and not fetched.
		let held = format!("{}{first}: held already", names(2));
		assert_eq!(get("aux get 2 4 0 FILES", held), 0);
		// Another in the next, too big, then not.
		let skipped = format!("Skipped file {second}: 6 bytes, more than the most asked for, 5");
		get("aux get 3 4 0 files max=5", skipped);
		assert!(
			get(
				"aux get 3 4 0 files",
				format!("Fetched file {second}: 6 bytes")
			) > 0
		);
		// None there at the tip; and more than one under the root.
		let none = "No file fetched: block 4 has 0 leaves under (4, 0), not one";
		assert_eq!(get("aux get tip 4 0 files", none.into()), 0);
		let two = "No file fetched: block 3 has 2 leaves under (0, 0), not one";
		assert_eq!(get("aux get 3 0 0 files", two.into()), 0);
		// Without files, no file's fetched.
		let leaves = "Fetched the aux leaves of block 3 under (4, 1): 1 leaves";
		assert_eq!(get("aux get 3 4 1", leaves.into()), 0);
		let b = &mut net.nodes[1];
		assert!(b.keeper.aux().unwrap().file_get.is_none());
		assert!(said_text(b, "aux get 3 4 0 filed").starts_with("aux  "));
		// Where each is: a path that opens, of a block, and of all held.
		let place = |hex: &str| {
			let path = std::path::absolute(b.dir.join("files").join(hex)).unwrap();
			path.display().to_string()
		};
		let one = place(&first);
		assert_eq!(fs::read(&one).unwrap(), b"first");
		let said = said_text(b, "file at 2 4 0");
		assert_eq!(said, format!("(4, 0) {first}: 5 bytes, {one}"));
		// None there; one not held; no such block, nor position.
		assert!(said_text(b, "file at tip 4 0").starts_with("No leaf of block 4 is held at"));
		let said = said_text(b, "file at 3 4 1");
		assert!(
			said.ends_with(": not held\n'aux get 3 4 1 files' fetches it"),
			"{said}"
		);
		assert_eq!(said_text(b, "file at 9 4 0"), "There's no block 9");
		assert!(said_text(b, "file at 3 4 99").contains("isn't a position"));
		assert!(said_text(b, "aux get 3 4 0 files max=x").contains("isn't max=SIZE"));
	}

	#[test]
	fn a_peer_that_says_it_has_leaves_is_asked_at_once() {
		let hex = |byte: u8| Hex(&[byte; 32]).to_string();
		let mut a = Node::new("keeper-hint-a");
		with_aux(&mut a);
		said_text(&mut a, &format!("aux keep 4 15 {}", hex(1)));
		a.mine(1);
		let id = a.keeper.tip().id();
		let mut c = Node::new("keeper-hint-c");
		with_aux(&mut c);
		said_text(&mut c, "aux follow 4 15");
		let mut net = Net::new(vec![a, c]);
		net.connect(0, 1);
		// a hasn't them yet: c, having asked its only peer, waits for its next
		// round.
		let aux = net.nodes[0].keeper.world.aux.take();
		let served = net.nodes[0].reads.reads.aux.take();
		lost_ask(&mut net, 1, 0, Type::GetLeaves);
		let begun = net.now;
		net.run(|net| net.now >= begun + aux_node::LATER / 2);
		let line = "Fetched the aux leaves of block 1 under (4, 15), followed: 1 leaves";
		net.nodes[0].keeper.world.aux = aux;
		net.nodes[0].reads.reads.aux = served;
		let begun = net.now;
		net.run(|net| net.now >= begun + SECOND);
		assert!(!net.nodes[1].logged(line));
		// a says it has them: asked at once.
		let mut have = [0; MAX_PACKET_SIZE];
		let len = packet::have_leaves(challenge(1, 0), (&id, Position::ROOT, true), &mut have);
		net.nodes[0].sent.packets.push((1, len, have));
		let took = net.run(|net| net.nodes[1].logged(line));
		assert!(took < SECOND, "{took}");
		// It says it has the next block's too, but gives them to nobody: asked once more,
		// it isn't again however often it says so.
		said_text(&mut net.nodes[0], &format!("aux once {} 4 3", hex(2)));
		net.nodes[0].mine(1);
		let id = net.nodes[0].keeper.tip().id();
		let leaves = net.nodes[0].dir.join("leaves");
		fs::rename(&leaves, net.nodes[0].dir.join("away")).unwrap();
		let on_the_side = |net: &Net| {
			let aux = net.nodes[1].keeper.aux().unwrap();
			aux.follow.is_none() && aux.queue.iter().any(|wanted| wanted.block.0 == id)
		};
		net.run(on_the_side);
		let len = packet::have_leaves(challenge(1, 0), (&id, Position::ROOT, true), &mut have);
		let mut asks = [0; 50];
		for asks in &mut asks {
			net.nodes[0].sent.packets.push((1, len, have));
			let begun = net.now;
			net.run(|net| {
				*asks += asked_for(net, (1, 0), Type::GetLeaves).len();
				net.now >= begun + 20 * fetch::MILLI
			});
			assert!(on_the_side(&net));
		}
		assert!(asks[0] == 1 && asks[1..] == [0; 49], "{asks:?}");
	}

	#[test]
	fn a_false_answer_of_leaves_bans_its_sender_and_none_held_is_said() {
		use crate::aux_tree::{ANSWER_BYTES, Answer, Leaf};
		let hex = |byte: u8| Hex(&[byte; 32]).to_string();
		let mut a = Node::new("keeper-aux-false-a");
		with_stamps(&mut a);
		said_text(&mut a, &format!("aux keep 4 0 {}", hex(1)));
		a.mine(1);
		let mut b = Node::new("keeper-aux-false-b");
		with_stamps(&mut b);
		said_text(&mut b, "unfollow 4 15");
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0) && net.now >= SECOND);
		// b fetches block 1's: its ask, given to a with another block's id, is
		// answered that there are none.
		said_text(&mut net.nodes[1], "aux get 1");
		let (id, ask) = lost_ask(&mut net, 1, 0, Type::GetLeaves);
		assert_eq!(ask.asked, packet::Asked::Leaves(Position::ROOT));
		let mut other = [0; MAX_PACKET_SIZE];
		let block = [9; 32];
		let len = packet::get_block(id, &packet::GetBlock { block, ..ask }, &mut other);
		let at = (net.now, now());
		let a = &mut net.nodes[0];
		a.sent.packets.clear();
		a.packet(1, &other[..len], at);
		let (to, len, bytes) = a.sent.packets[0];
		assert_eq!((to, &bytes[..len]), (1, &packet::no_block(id)[..]));
		a.sent.packets.clear();
		// One that can't be read is as one not held, and the log says so.
		let held = a.dir.join("leaves");
		let away = a.dir.join("away");
		fs::rename(&held, &away).unwrap();
		let mut asked = [0; MAX_PACKET_SIZE];
		let len = packet::get_block(id, &ask, &mut asked);
		a.packet(1, &asked[..len], at);
		a.poll(at);
		a.poll(at);
		assert!(a.logged("Aux leaves or files, to serve: "));
		let (_, len, bytes) = a.sent.packets[0];
		assert_eq!(&bytes[..len], &packet::no_block(id)[..]);
		a.sent.packets.clear();
		fs::rename(&away, &held).unwrap();
		// a's true answer lost, and one that doesn't rebuild comes as if from
		// it: it's banned. So is one that isn't an answer.
		let at = Position::new(4, 0).unwrap();
		let value = [2; 32];
		let wrong = Answer::of(&[Leaf { at, value }], Position::ROOT);
		let mut bytes = vec![0; ANSWER_BYTES];
		let len = wrong.write(&mut bytes);
		answered_with(&mut net, 1, 0, (Type::Leaves, id), &bytes[..len]);
		assert_eq!(net.nodes[1].sent.bans, [0]);
		assert!(aux_tree::Answer::read(&[7; 9]).is_none());
		let b = &mut net.nodes[1];
		let leaves = packet::Asked::Leaves(Position::ROOT);
		let id = b.keeper.tip().id();
		assert!(!b.keeper.world.aux_came(&id, leaves, &[7; 9], &mut b.sent));
		// Pieces nobody's fetching are let be.
		assert!(
			b.keeper
				.world
				.aux_came(&[3; 32], leaves, &bytes[..len], &mut b.sent)
		);
	}

	#[test]
	fn a_miner_gathers_its_outputs_by_paying_itself() {
		let mut a = Node::new("keeper-gathers");
		let keys = with_wallet(&mut a, 1);
		a.mine_to(4, keys.addresses()[0]);
		let own = said_text(&mut a, "address");
		// A part: as few outputs as pay it, the rest still spendable.
		let sent = said_signed(&mut a, &keys, &format!("send 1 {own}"));
		assert!(sent.contains("?\nSent, as row "), "{sent}");
		a.mine(1);
		assert_eq!(a.wallet().outputs().len(), 5);
		// All: everything, into one.
		let sent = said_signed(&mut a, &keys, &format!("send all {own}"));
		assert!(sent.contains("?\nSent, as row "), "{sent}");
		a.mine(1);
		let wallet = a.wallet();
		let heights: Vec<u64> = wallet.outputs().iter().map(|owned| owned.height).collect();
		assert_eq!(heights, [6], "{:?}", wallet.outputs());
	}

	#[test]
	fn the_history_says_what_it_leaves_out() {
		let mut a = Node::new("keeper-txs-more");
		let keys = with_wallet(&mut a, 1);
		a.mine_to(21, keys.addresses()[0]);
		let lines = |a: &mut Node, line: &str| -> Vec<String> {
			said_text(a, line).lines().map(String::from).collect()
		};
		// The last 20 of 21, and the one left out said.
		let shown = lines(&mut a, "txs");
		assert_eq!(shown.len(), 1 + 20 + 1);
		assert!(shown[1].starts_with("1     received"), "{shown:?}");
		assert_eq!(
			shown[21],
			"1 additional row. Use txs all to see all transactions."
		);
		a.mine(1);
		let shown = lines(&mut a, "txs");
		assert_eq!(
			shown[21],
			"1 additional row. Use txs all to see all transactions."
		);
		a.mine_to(1, keys.addresses()[0]);
		let shown = lines(&mut a, "txs");
		assert_eq!(
			shown[21],
			"2 additional rows. Use txs all to see all transactions."
		);
		// All, or of one kind: nothing left out.
		let all = lines(&mut a, "txs all");
		assert_eq!(all.len(), 1 + 22);
		assert!(all.last().unwrap().starts_with("21    received"), "{all:?}");
		assert_eq!(lines(&mut a, "txs pending"), ["There are no rows"]);
	}

	#[test]
	fn syncing_is_said_only_of_more_than_the_next_block() {
		let mut a = Node::new("keeper-syncing-to-a");
		a.mine(5);
		let b = Node::new("keeper-syncing-to-b");
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		// The tip synced to, from the first: not the block after ours while
		// the headers come.
		let said = |net: &Net| {
			let to = net.nodes[1].keeper.syncing_to();
			assert!(matches!(to, None | Some(5)), "{to:?}");
			to
		};
		net.run(|net| said(net) == Some(5));
		net.run(|net| {
			said(net);
			net.synced(1, 0)
		});
		assert_eq!(net.nodes[1].keeper.syncing_to(), None);
		// The block after the tip, told of and fetched: syncing (nothing's
		// mined on the old tip), but not said to be.
		net.nodes[0].mine(1);
		net.run(|net| net.nodes[1].keeper.syncing());
		assert_eq!(net.nodes[1].keeper.syncing_to(), None);
		net.run(|net| net.synced(1, 0));
	}

	#[test]
	fn a_wallet_pays_another_and_each_follows_it() {
		use crate::console;
		let mut a = Node::new("keeper-wallet-pays-a");
		let payer = with_wallet(&mut a, 1);
		a.mine_to(2, payer.addresses()[0]);
		let mut b = Node::new("keeper-wallet-pays-b");
		let payee = with_wallet(&mut b, 2);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let to = payee.addresses()[2];
		let row = pay(&mut net.nodes[0], &payer, &to, 1_000_000_000);
		let wallet = net.nodes[0].wallet();
		let (reward, fee) = (wallet.outputs()[0].value(), wallet.row(row).unwrap().fee);
		// (One of address 0's pays it; the other stays spendable.)
		assert_eq!(wallet.balance(), (2 * reward, reward));
		// Passed on: pending for each, the change and what it pays.
		net.run(|net| net.nodes[1].pool().len() == 1);
		let lines = |net: &mut Net, node: usize, line: &str| -> Vec<String> {
			let request = console::Request::Line(line.into());
			match net.nodes[node].asked(request) {
				console::Reply::Text(text) => text.lines().map(String::from).collect(),
				_ => panic!("not text"),
			}
		};
		let change = console::coins(reward - 1_000_000_000 - fee);
		assert_eq!(
			lines(&mut net, 0, "outputs").last().unwrap(),
			&format!("-             pending        0  {change}")
		);
		// (Its own change isn't a row: what it sent is.)
		let rows = lines(&mut net, 0, "txs pending");
		assert_eq!(rows.len(), 2);
		assert!(
			rows[1].starts_with(&format!("{row:<5} sent      0.1 ")),
			"{rows:?}"
		);
		assert!(rows[1].ends_with(" pending"), "{rows:?}");
		assert_eq!(
			lines(&mut net, 1, "outputs"),
			[
				"position        block  address  value",
				"-             pending        2  0.1"
			]
		);
		for which in ["txs", "txs pending"] {
			let rows = lines(&mut net, 1, which);
			assert_eq!(
				rows[1],
				format!("{:<5} received  {:<15} {:<15} pending", "-", "0.1", "")
			);
			assert_eq!(rows.len(), 2);
		}
		assert_eq!(
			lines(&mut net, 1, "balance"),
			[
				"spendable    0  (in 0 outputs)",
				"unconfirmed  0.1  (paid to the wallet by payments in the pool, in no block yet)"
			]
		);
		// Mined by the other: what was spent, in block 3, shown with all.
		net.nodes[1].mine(1);
		net.run(|net| net.synced(0, 1));
		let all = lines(&mut net, 0, "outputs all");
		assert_eq!(
			all[0],
			"position        block  address  value           spent"
		);
		assert_eq!(all.len(), 4);
		assert_eq!(
			all.iter()
				.filter(|line| line.ends_with("  in block 3"))
				.count(),
			1
		);
		// The reward it didn't need, and the change.
		let plain = lines(&mut net, 0, "outputs");
		assert_eq!(plain.len(), 3);
		assert!(
			plain[2].ends_with(&format!("      3        0  {change}")),
			"{plain:?}"
		);
		assert_eq!(lines(&mut net, 0, "outputs x"), ["outputs [all]"]);
		let rows = lines(&mut net, 1, "txs");
		assert_eq!(rows.len(), 2);
		assert!(rows[1].ends_with(" in block 3"), "{rows:?}");
		let wallet = net.nodes[0].wallet();
		assert_eq!(wallet.row(row).unwrap().stage, Stage::Confirmed(3));
		let left = 2 * reward - 1_000_000_000 - fee;
		assert_eq!(wallet.balance(), (left, left));
		let theirs = net.nodes[1].wallet();
		assert_eq!(theirs.balance(), (1_000_000_000, 1_000_000_000));
		let received = theirs.rows()[0];
		assert_eq!(
			(received.kind, received.to, received.memo),
			(Kind::Received, to, ASKED)
		);
		assert_eq!(received.stage, Stage::Confirmed(3));
	}

	#[test]
	fn a_wallet_is_written_when_it_changes_and_told_what_the_pool_lets_go() {
		let mut a = Node::new("keeper-wallet-expiry");
		let keys = with_wallet(&mut a, 1);
		a.mine_to(2, keys.addresses()[0]);
		let reward = a.wallet().outputs()[0].value();
		let path = a.dir.join(wallet::FILE);
		let read = || Wallet::read(&path, &MAIN).unwrap().unwrap();
		a.poll((0, now()));
		let at = a.teller.saved().unwrap();
		let second = a.keeper.tip().id();
		assert_eq!(read().followed(), Some((2, second)));
		// A block not of the wallet's: written no sooner than a minute on.
		a.mine(1);
		a.poll((0, at + wallet_thread::SAVE_EVERY - 1));
		assert_eq!(read().followed(), Some((2, second)));
		a.poll((0, at + wallet_thread::SAVE_EVERY));
		assert_eq!(read().followed(), Some((3, a.keeper.tip().id())));
		// A payment: written at once. Held by the pool as long as it may be;
		// then let go, and dropped. (It came between the two times: signing takes a while.)
		let before = now();
		let row = pay(&mut a, &keys, &[9; 32], 1_000_000_000);
		let after = now();
		a.poll((0, after));
		assert_eq!(read().row(row).unwrap().stage, Stage::Pending);
		a.poll((0, before + pool::EXPIRY - 1));
		assert_eq!(a.pool_at_tip().len(), 1);
		a.poll((0, after + pool::EXPIRY + 2));
		assert!(a.pool_at_tip().is_empty());
		// (The wallet looks once a second.)
		a.poll((0, after + pool::EXPIRY + 3));
		let wallet = a.wallet();
		assert_eq!(wallet.row(row).unwrap().stage, Stage::Dropped);
		assert_eq!(wallet.balance(), (2 * reward, 2 * reward));
		assert_eq!(read().row(row).unwrap().stage, Stage::Dropped);
	}

	#[test]
	fn a_wallet_restarted_follows_the_blocks_it_missed() {
		let mut a = Node::new("keeper-wallet-restart");
		let keys = with_wallet(&mut a, 1);
		let ours = keys.addresses()[1];
		a.mine_to(2, ours);
		// Written as it follows those; then three that it doesn't come to, and the
		// node stops as if the power went.
		a.behind = true;
		a.mine_to(3, ours);
		let dir = a.dir.clone();
		std::mem::forget(a);
		let mut a = Node::open(dir);
		with_wallet(&mut a, 1);
		assert!(
			a.logged("The wallet followed 3 blocks it hadn't, to 5"),
			"{:?}",
			a.sent.lines
		);
		let wallet = a.wallet();
		let heights: Vec<u64> = wallet.outputs().iter().map(|owned| owned.height).collect();
		assert_eq!(heights, [1, 2, 3, 4, 5]);
		assert_eq!(wallet.rows().len(), 5);
		// A payment in the pool as it stopped is in it again.
		let row = pay(&mut a, &keys, &[9; 32], 1_000_000_000);
		a.poll((0, now()));
		let dir = a.dir.clone();
		std::mem::forget(a);
		let mut a = Node::open(dir);
		assert!(a.pool_at_tip().is_empty());
		with_wallet(&mut a, 1);
		assert_eq!(a.pool_at_tip().len(), 1);
		a.poll((0, now()));
		assert_eq!(a.wallet().row(row).unwrap().stage, Stage::Pending);
		a.mine(1);
		assert_eq!(a.wallet().row(row).unwrap().stage, Stage::Confirmed(6));
		// Written as it's polled, changed: there's nothing to follow again.
		a.poll((0, now()));
		let dir = a.dir.clone();
		std::mem::forget(a);
		let mut a = Node::open(dir);
		with_wallet(&mut a, 1);
		assert!(!a.logged("The wallet followed"));
		// (One of address 1's five spent, as few as pay it; the change, one.)
		assert_eq!(a.wallet().outputs().len(), 5);
		// One whose last block isn't the chain's reads the state.
		let path = a.dir.join(wallet::FILE);
		let mut wallet = Wallet::read(&path, &MAIN).unwrap().unwrap();
		wallet.scan((4, &[9; 32]), []);
		wallet.save().unwrap();
		let dir = a.dir.clone();
		std::mem::forget(a);
		let mut a = Node::open(dir);
		with_wallet(&mut a, 1);
		assert!(a.logged("The wallet read the state at 6: 5 outputs are its"));
		assert_eq!(a.wallet().outputs().len(), 5);
	}

	#[test]
	fn a_wallet_reads_the_state_its_node_takes() {
		let keys = Keys::<Signing>::new(&[5; 16], &MAIN, 3);
		let mut a = Node::spaced("keeper-wallet-state-a", 4);
		a.mine_to(5, keys.addresses()[1]);
		let mut b = Node::spaced("keeper-wallet-state-b", 4);
		with_wallet(&mut b, 5);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		assert_eq!(net.nodes[1].wallet().outputs().len(), 5);
		// It pays, where no other node hears of it; and falls far behind.
		net.nodes[0].disconnect(1);
		net.nodes[1].disconnect(0);
		let row = pay(&mut net.nodes[1], &keys, &[9; 32], 1_000_000_000);
		net.nodes[0].mine(17);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let b = &net.nodes[1];
		assert!(b.logged("Took the state at 16 "), "{:?}", b.sent.lines);
		assert!(b.logged("The wallet read the state at 16: 5 outputs are its"));
		let wallet = b.wallet();
		assert_eq!(wallet.outputs().len(), 5);
		assert_eq!(wallet.balance().0, wallet.balance().1);
		assert_eq!(wallet.row(row).unwrap().stage, Stage::Dropped);
		assert_eq!(wallet.followed(), Some((22, b.keeper.tip().id())));
	}

	#[test]
	fn the_prompt_waits_for_no_block_to_be_applied() {
		use crate::console::{Reply, Request};
		let mut b = Node::new("keeper-prompt-slow-b");
		let ours = with_wallet(&mut b, 1).addresses()[0];
		with_aux(&mut b);
		let mut a = Node::new("keeper-prompt-slow-a");
		a.mine_to(2, ours);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		// The next takes it long.
		net.nodes[1].slow = Some(SLOW);
		net.nodes[0].mine_to(1, ours);
		net.run(|net| net.nodes[1].keeper.is_applying());
		let mut text = |line: &str| match net.nodes[1].asked(Request::Line(line.into())) {
			Reply::Text(said) => said,
			_ => panic!("not text: {line}"),
		};
		let status = text("status");
		assert!(status.starts_with("Block 2 "), "{status}");
		let one = text("balance");
		assert!(one.contains("(in 2 outputs)"), "{one}");
		for line in [
			"help",
			"peers",
			"pool",
			"outputs",
			"txs",
			"names",
			"name whose",
		] {
			assert!(!text(line).is_empty());
		}
		for line in [
			"aux",
			"aux rules",
			"aux at 2 0 0",
			"aux get 2",
			"publish",
			"stamp",
		] {
			let said = text(line);
			assert!(!said.is_empty() && !said.starts_with("There's no command"));
		}
		assert!(net.nodes[1].keeper.is_applying());
		net.run(|net| net.synced(1, 0));
		assert_eq!(net.nodes[1].wallet().outputs().len(), 3);
	}

	#[test]
	fn the_prompt_is_answered_from_the_chain_the_pool_and_the_wallet() {
		use crate::console::{self, Reply, Request};
		let mut a = Node::new("keeper-prompt");
		let keys = with_wallet(&mut a, 1);
		let ours = keys.addresses();
		a.mine_to(2, ours[0]);
		let reward = a.wallet().outputs()[0].value();
		let ask = |a: &mut Node, line: &str| a.asked(Request::Line(line.into()));
		let text = |a: &mut Node, line: &str| match ask(a, line) {
			Reply::Text(text) => text,
			_ => panic!("not text: {line}"),
		};
		let status = text(&mut a, "status");
		assert!(
			status.starts_with(&format!("Block 2 {}", Hex(&a.keeper.tip().id()))),
			"{status}"
		);
		assert!(status.contains("The pool holds 0 transactions"), "{status}");
		let holds = format!("\nThe wallet: {} spendable", console::coins(2 * reward));
		assert!(status.ends_with(&holds), "{status}");
		assert!(!status.contains("syncing"), "{status}");
		assert_eq!(
			text(&mut a, "pool"),
			"The pool holds 0 transactions, 0 bytes"
		);
		assert_eq!(text(&mut a, ""), "");
		assert!(text(&mut a, "HELP").contains("send AMOUNT|all ADDRESS"));
		// Addresses, as they're written: those given out only.
		assert_eq!(text(&mut a, "address"), crate::address::encode(&ours[0]));
		assert_eq!(text(&mut a, "address 2"), crate::address::encode(&ours[2]));
		for wrong in ["address 3", "address x"] {
			assert_eq!(text(&mut a, wrong), "An address is a number from 0 to 2");
		}
		assert_eq!(
			text(&mut a, "balance"),
			format!(
				"spendable    {}  (in 2 outputs)",
				console::coins(2 * reward)
			)
		);
		assert_eq!(text(&mut a, "outputs").lines().count(), 3);
		let rows = text(&mut a, "txs");
		assert_eq!(
			(rows.lines().count(), rows.matches("received").count()),
			(3, 2)
		);
		assert!(text(&mut a, "txs 1").starts_with("Row 1: received "));
		assert_eq!(text(&mut a, "txs 9"), "There's no row '9'");
		assert_eq!(text(&mut a, "txs pending"), "There are no rows");
		// A payment: asked of the one who signs, signed, and given to the pool.
		let to = crate::address::encode(&[9; 32]);
		let Reply::Sign {
			plan,
			ask: asked,
			record,
		} = ask(&mut a, &format!("send 1.5 {to} 7"))
		else {
			panic!("nothing to sign");
		};
		assert!(
			asked.starts_with(&format!("Pay 1.5 to {to}, memo 7, fee: ")),
			"{asked}"
		);
		assert_eq!(
			(plan.memo, record.as_slice()),
			(7u128.to_be_bytes(), a.wallet().record())
		);
		let bytes = keys.sign(&plan, &MAIN);
		let sent = match a.asked(Request::Signed(plan.clone(), bytes.clone())) {
			Reply::Text(text) => text,
			_ => panic!("not text"),
		};
		assert!(sent.starts_with("Sent, as row 2: "), "{sent}");
		let again = a.asked(Request::Signed(plan, bytes));
		assert!(matches!(again, Reply::Text(text) if text == "The pool refused it: Known"));
		// One of address 0's spent, the change coming: in no block yet.
		let fee = a.wallet().row(2).unwrap().fee;
		let change = reward - console::units("1.5").unwrap() - fee;
		let (change, all) = (console::coins(change), console::coins(reward));
		assert_eq!(
			text(&mut a, "balance"),
			format!(
				"spendable    {all}  (in 1 output)\n\
				 unconfirmed  {change}  (paid to the wallet by payments in the pool, in no block yet)\n\
				 locked       {all}  (spent by the wallet's payments in the pool, in no block yet)"
			)
		);
		let status = text(&mut a, "status");
		let holds = format!("\nThe wallet: {all} spendable, {change} unconfirmed, {all} locked");
		assert!(status.ends_with(&holds), "{status}");
		assert!(text(&mut a, "txs pending").ends_with(" pending"));
		assert!(text(&mut a, "status").contains("The pool holds 1 transactions"));
		// Paid more for, then cancelled; and given again.
		let sign = |a: &mut Node, line: &str| {
			let Reply::Sign { plan, ask, .. } = ask(a, line) else {
				panic!("nothing to sign: {line}");
			};
			let bytes = keys.sign(&plan, &MAIN);
			let Reply::Text(sent) = a.asked(Request::Signed(plan, bytes)) else {
				panic!("not text");
			};
			(ask, sent)
		};
		let (asked, sent) = sign(&mut a, "bump 2 100");
		assert!(
			asked.starts_with(&format!("Replace row 2: pay 1.5 to {to}")),
			"{asked}"
		);
		assert!(sent.starts_with("Sent, as row 3: "), "{sent}");
		assert!(text(&mut a, "txs 2").contains(", replaced by row 3"));
		let (asked, sent) = sign(&mut a, "cancel 3");
		assert!(asked.starts_with("Cancel row 3: pay "), "{asked}");
		assert!(sent.starts_with("Sent, as row 4: "), "{sent}");
		assert_eq!(text(&mut a, "resend 4"), "Row 4 is in the pool");
		assert_eq!(
			text(&mut a, "resend 3"),
			"Row 3 is no payment of the wallet's that isn't in a block"
		);
		assert_eq!(
			text(&mut a, "bump 3"),
			"That's no row of a payment of the wallet's in the pool"
		);
		// What isn't so.
		let said = [
			("send", "send AMOUNT|all ADDRESS [MEMO] [FEE]"),
			("send 1", "send AMOUNT|all ADDRESS [MEMO] [FEE]"),
			("send x tab1", "'x' isn't an amount of coins"),
			("send 1 tab1", "'tab1' isn't an address"),
			("bump", "bump ROW [FEE]"),
			("cancel x", "cancel ROW [FEE]"),
			("resend", "resend ROW"),
			(
				"mine",
				"There's no command 'mine': 'help' says what there are",
			),
		];
		for (line, answer) in said {
			assert_eq!(text(&mut a, line), answer, "{line}");
		}
		let wrong = format!("send 1 {to} 7f");
		assert_eq!(
			text(&mut a, &wrong),
			"'7f' isn't a memo: a number below 2^128, or 0x and up to 32 digits in base sixteen"
		);
		let wrong = format!("send 1 {to} 7 x");
		assert_eq!(
			text(&mut a, &wrong),
			"'x' isn't a fee: a number of units a byte"
		);
		assert_eq!(
			text(&mut a, "bump 4 x"),
			"'x' isn't a fee: a number of units a byte"
		);
		// One reward locked: the other is spendable, but not as much again
		// with a fee.
		let short = text(&mut a, &format!("send {} {to}", console::coins(reward)));
		assert!(
			short.starts_with("There's not enough to be spent now"),
			"{short}"
		);
		let Reply::Sign { plan, .. } = ask(&mut a, &format!("send all {to}")) else {
			panic!("send all: nothing to sign");
		};
		assert_eq!(plan.amount + plan.fee, reward);
		// The secret, for its words or a password.
		assert!(matches!(
			ask(&mut a, "seed"),
			Reply::Secret { set: false, .. }
		));
		let Reply::Secret { record, set: true } = ask(&mut a, "password") else {
			panic!("no secret");
		};
		let entropy = wallet::unseal(&record, "").unwrap();
		let locked = wallet::seal(&entropy, "pass", &mut Rng::new().unwrap());
		let set = a.asked(Request::Record(locked.clone()));
		assert!(matches!(set, Reply::Text(text) if text == "The wallet's password is set."));
		assert_eq!(a.wallet().record(), locked);
		let path = a.dir.join(wallet::FILE);
		assert_eq!(
			Wallet::read(&path, &MAIN).unwrap().unwrap().record(),
			locked
		);
		// With no wallet: what's the chain's, and no more.
		let mut b = Node::new("keeper-prompt-none");
		assert!(text(&mut b, "status").starts_with("Block 0 "));
		for line in ["balance", "send 1 x", "seed"] {
			assert_eq!(
				text(&mut b, line),
				"There's no wallet: the node was started with --no-wallet."
			);
		}
		let none = b.asked(Request::Record(locked));
		assert!(matches!(none, Reply::Text(text) if text.starts_with("There's no wallet")));
		assert!(text(&mut b, "x").starts_with("There's no command 'x'"));
	}

	/// Of `key`, paying `fee`: a payment of the output at `at` in `node`'s
	/// state, to `to`, as it's offered to the pool.
	fn payment(node: &Node, key: &SecretKey<Signing>, at: u64, to: Address, fee: u64) -> Vec<u8> {
		let coin = node.keeper.store().state().get(at).unwrap().unwrap();
		let from = key.public_key().to_bytes();
		let value = u64::from_le_bytes(coin[32..40].try_into().unwrap());
		let paid = output(&to, value - fee, &ASKED);
		let mut draft = Draft::new(&[(from, Input::of(at, &coin))], &[paid]).unwrap();
		assert!(draft.sign(&MAIN, key));
		draft.as_bytes().to_vec()
	}

	#[test]
	fn a_payment_is_mined_and_comes_back_if_its_block_is_undone() {
		// A payment offered goes in the next block mined, and out of the
		// pool; that block undone, to go over to a chain of more work, it's
		// back, and in the block mined after.
		let key = SecretKey::<Signing>::generate(&mut Rng::new().unwrap());
		let mut b = Node::new("keeper-pays");
		b.mine_to(2, key.public_key().to_bytes());
		let a = Node::new("keeper-more-work");
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(0, 1));
		let b = &mut net.nodes[1];
		let paying = payment(b, &key, 0, [9; 32], 1_000_000);
		let id = b.offer(&paying, now()).unwrap();
		assert_eq!(b.offer(&paying, now()), Err(Refusal::Known));
		assert_eq!(b.pool_at_tip().len(), 1);
		b.mine(1);
		assert!(b.pool_at_tip().is_empty());
		let state = b.keeper.store().state();
		assert_eq!(state.next_position(), 4);
		let paid = state.get(2).unwrap().unwrap();
		assert_eq!(paid[..32], [9; 32]);
		assert_eq!(state.get(0).unwrap(), None);
		// Meanwhile a mines two, of more work than b's one.
		net.nodes[0].mine(2);
		net.run(|net| net.synced(1, 0));
		let b = &mut net.nodes[1];
		assert!(b.logged("Undid 1 blocks, to 2"), "{:?}", b.sent.lines);
		assert_eq!(b.pool_at_tip().len(), 1);
		assert_eq!(b.pool_at_tip().get(&id).as_deref(), Some(&paying[..]));
		net.nodes[1].mine(1);
		assert!(net.nodes[1].pool_at_tip().is_empty());
		net.run(|net| net.synced(0, 1));
		let a = &mut net.nodes[0];
		assert_eq!(a.keeper.store().state().get(0).unwrap(), None);
		assert!(a.pool_at_tip().is_empty());
	}

	/// While the mempool follows the chain to where it's gone, what an undone block
	/// had may be in neither: so the wallet isn't told that the pool dropped it.
	#[test]
	fn a_payment_undone_isnt_dropped_as_the_mempool_follows() {
		let mut a = Node::new("keeper-undone-pays");
		let keys = with_wallet(&mut a, 1);
		a.mine_to(2, keys.addresses()[0]);
		let b = Node::new("keeper-undone-more-work");
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let a = &mut net.nodes[0];
		let row = pay(a, &keys, &[9; 32], 1_000_000_000);
		a.mine(1);
		let stage = |a: &Node| a.wallet().row(row).unwrap().stage;
		assert_eq!(stage(a), Stage::Confirmed(3));
		net.nodes[1].mine(2);
		net.run(|net| net.nodes[0].logged("Undid 1 blocks, to 2"));
		let at = net.now;
		let a = &mut net.nodes[0];
		assert!(a.pool().is_empty() && !a.keeper.world.followed());
		// (It looks once a second.)
		a.keeper.poll((at, now() + 2), &mut a.sent).unwrap();
		assert_eq!(stage(a), Stage::Pending);
		assert_eq!(a.pool_at_tip().len(), 1);
		a.keeper.poll((at, now() + 4), &mut a.sent).unwrap();
		assert_eq!(stage(a), Stage::Pending);
	}

	/// A payment of the wallet's in a block that's undone is given to the pool again,
	/// which has nothing of the block's if the node was started since.
	#[test]
	fn a_payment_undone_comes_back_though_the_node_was_restarted() {
		let mut a = Node::new("keeper-again-pays");
		let keys = with_wallet(&mut a, 1);
		a.mine_to(2, keys.addresses()[0]);
		let b = Node::new("keeper-again-more-work");
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let a = &mut net.nodes[0];
		let row = pay(a, &keys, &[9; 32], 1_000_000_000);
		a.mine(1);
		a.poll((net.now, now()));
		let dir = a.dir.clone();
		std::mem::forget(std::mem::replace(a, Node::new("keeper-again-none")));
		*a = Node::open(dir);
		with_wallet(a, 1);
		let stage = |a: &Node| a.wallet().row(row).unwrap().stage;
		assert!(a.pool_at_tip().is_empty());
		assert_eq!(stage(a), Stage::Confirmed(3));
		net.nodes[1].disconnect(0);
		net.nodes[1].mine(2);
		net.connect(0, 1);
		net.run(|net| net.synced(0, 1));
		let a = &mut net.nodes[0];
		assert!(a.logged("Undid 1 blocks, to 2"), "{:?}", a.sent.lines);
		assert_eq!(a.pool_at_tip().len(), 1);
		assert_eq!(stage(a), Stage::Pending);
		a.mine(1);
		assert_eq!(stage(a), Stage::Confirmed(5));
	}

	/// A block that changes a name takes from the pool what changes it too, though
	/// they spend nothing alike.
	#[test]
	fn a_name_changed_in_a_block_is_changed_by_no_other_in_the_pool() {
		use crate::block_proof::tests::record;
		use crate::name::Op;
		let key = SecretKey::<Signing>::generate(&mut Rng::new().unwrap());
		let me = key.public_key().to_bytes();
		let mut a = Node::new("keeper-names-pool-a");
		a.mine_to(6, me);
		let (record, salt) = (record("alice", me), [8; 32]);
		let commitment = record.commit(&salt);
		let commit = naming(&a, &key, 0, &[Op::Commit { commitment }]);
		a.offer(&commit, now()).unwrap();
		a.mine(7);
		let reveal = Op::Reveal {
			record,
			salt,
			height: 7,
		};
		let reveal = naming(&a, &key, 1, &[reveal]);
		a.offer(&reveal, now()).unwrap();
		a.mine(1);
		let b = Node::new("keeper-names-pool-b");
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let [ours, its] =
			[2, 3].map(|at| naming(&net.nodes[0], &key, at, &[Op::Update { record }]));
		let b = &mut net.nodes[1];
		// (Held to the state it's changed from, not to one on the way there.)
		b.pool_at_tip();
		b.offer(&ours, now()).unwrap();
		let pays = naming(b, &key, 4, &[]);
		b.offer(&pays, now()).unwrap();
		net.nodes[0].offer(&its, now()).unwrap();
		net.nodes[0].mine(1);
		assert!(net.nodes[0].pool().is_empty());
		net.run(|net| net.synced(1, 0));
		let pool = net.nodes[1].pool_at_tip();
		let id = Transaction::read(&pays).unwrap().commitment(&MAIN);
		assert!(pool.len() == 1 && pool.get(&id).is_some());
	}

	#[test]
	fn a_payment_is_passed_on_and_mined_by_another() {
		// Told of in a HAVE, asked for, sent in parts, checked and taken:
		// then mined by the node it was passed to, and gone from both.
		let key = SecretKey::<Signing>::generate(&mut Rng::new().unwrap());
		let mut a = Node::new("keeper-tx-a");
		a.mine_to(2, key.public_key().to_bytes());
		let b = Node::new("keeper-tx-b");
		let c = Node::new("keeper-tx-c");
		let mut net = Net::new(vec![a, b, c]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let paying = payment(&net.nodes[0], &key, 0, [9; 32], 1_000_000);
		let id = net.nodes[0].offer(&paying, now()).unwrap();
		let took = net.run(|net| net.nodes[1].pool().len() == 1);
		assert!(took < SECOND, "{took}");
		assert_eq!(net.nodes[1].pool().get(&id).as_deref(), Some(&paying[..]));
		// One that connects later is told of the pool, and passes it on.
		net.connect(1, 2);
		net.run(|net| net.synced(2, 1) && net.nodes[2].pool().len() == 1);
		net.nodes[1].mine(1);
		assert!(net.nodes[1].pool_at_tip().is_empty());
		net.run(|net| net.synced(0, 1) && net.synced(2, 1));
		assert!(net.nodes.iter_mut().all(|n| n.pool_at_tip().is_empty()));
		assert!(net.nodes.iter().all(|n| n.sent.bans.is_empty()));
		// Nor is it told again, or fetched: what's mined is seen.
		net.run(|net| net.now >= 5 * SECOND);
		assert!(net.nodes[0].pool_at_tip().is_empty());
	}

	#[test]
	fn a_stamp_sent_with_a_payment_is_in_the_block_that_has_it() {
		// Sent at a, mined by b, whose block has it, to be had from b.
		let key = SecretKey::<Signing>::generate(&mut Rng::new().unwrap());
		let mut a = Node::new("keeper-sent-stamp-a");
		a.mine_to(2, key.public_key().to_bytes());
		let mut b = Node::new("keeper-sent-stamp-b");
		with_aux(&mut a);
		with_aux(&mut b);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let coin = net.nodes[0].keeper.store().state().get(0).unwrap().unwrap();
		let value = crate::transaction::value(&coin);
		let from = key.public_key().to_bytes();
		let change = output(&from, value - 1_000_000, &[0; 16]);
		let draft = Draft::new(&[(from, Input::of(0, &coin))], &[change]).unwrap();
		let mut draft = draft.stamped(&[5; 32]);
		assert!(draft.sign(&MAIN, &key));
		let bytes = draft.as_bytes().to_vec();
		let id = net.nodes[0].offer(&bytes, now()).unwrap();
		net.run(|net| net.nodes[1].pool().len() == 1);
		assert_eq!(net.nodes[1].pool().get(&id).as_deref(), Some(&bytes[..]));
		let b = &mut net.nodes[1];
		b.mine(1);
		let tip = *b.keeper.tip();
		let leaf = crate::aux_tree::Leaf {
			at: crate::stamp::BRANCH,
			value: [5; 32],
		};
		assert_eq!(tip.aux, crate::aux_tree::root(&[leaf]));
		let kept = &mut b.keeper.aux_mut().unwrap().kept;
		assert_eq!(kept.leaves(&tip.id()).unwrap(), [leaf]);
		// The next has none.
		b.mine(1);
		assert_eq!(b.keeper.tip().aux, [0; 32]);
		net.run(|net| net.synced(0, 1));
		assert!(net.nodes.iter().all(|n| n.sent.bans.is_empty()));
	}

	#[test]
	fn another_peers_copy_is_asked_for_when_one_isnt_good() {
		// Told first by one that put a stamp on it that it doesn't pay for:
		// that's refused, and the next that told of it is asked.
		let key = SecretKey::<Signing>::generate(&mut Rng::new().unwrap());
		let mut a = Node::new("keeper-copy-a");
		a.mine_to(2, key.public_key().to_bytes());
		let (b, c) = (Node::new("keeper-copy-b"), Node::new("keeper-copy-c"));
		let mut net = Net::new(vec![a, b, c]);
		net.connect(0, 1);
		net.connect(0, 2);
		net.run(|net| net.synced(1, 0) && net.synced(2, 0));
		let paying = payment(&net.nodes[0], &key, 0, [9; 32], 25 * 6_344);
		let id = Transaction::read(&paying).unwrap().commitment(&MAIN);
		let longer = [&paying[..], &[7; 48]].concat();
		let a = &mut net.nodes[0];
		let at = (net.now, now());
		for peer in [1, 2] {
			let mut have = [0; MAX_PACKET_SIZE];
			let entry = [(id, paying.len() as u32)];
			let len = packet::have(challenge(0, peer), &entry, &mut have);
			a.packet(peer, &have[..len], at);
		}
		for (peer, copy) in [(1, &longer), (2, &paying)] {
			assert!(a.pool_at_tip().is_empty());
			a.sent.packets.clear();
			a.poll(at);
			let asked = a.sent.packets.iter().find_map(|(to, len, bytes)| {
				let get = packet::read_get_block(&bytes[..*len])?;
				(*to == peer && get.asked == packet::Asked::Tx)
					.then(|| packet::Header::parse(&bytes[..*len]).unwrap().id)
			});
			let asked = asked.expect("asked for");
			for seq in 0..packet::parts_of(copy.len()) {
				let mut part = [0; MAX_PACKET_SIZE];
				let len = packet::tx_fragment(asked, copy, seq, &mut part);
				a.packet(peer, &part[..len], at);
			}
		}
		// (Of one that gave nothing before, it's held to the state after the rest.)
		a.poll(at);
		assert_eq!(a.pool_at_tip().get(&id).as_deref(), Some(&paying[..]));
		assert!(a.sent.bans.is_empty());
	}

	#[test]
	fn a_peer_that_sends_another_transaction_than_it_told_of_is_banned() {
		let key = SecretKey::<Signing>::generate(&mut Rng::new().unwrap());
		let mut a = Node::new("keeper-tx-liar-a");
		a.mine_to(2, key.public_key().to_bytes());
		let b = Node::new("keeper-tx-liar-b");
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let said = payment(&net.nodes[0], &key, 0, [9; 32], 1_000_000);
		let sent = payment(&net.nodes[0], &key, 1, [9; 32], 1_000_000);
		let id = Transaction::read(&said).unwrap().commitment(&MAIN);
		// As b: told of one, it's asked for, and another is sent.
		let a = &mut net.nodes[0];
		a.sent.packets.clear();
		let mut have = [0; MAX_PACKET_SIZE];
		let len = packet::have(challenge(0, 1), &[(id, said.len() as u32)], &mut have);
		let at = (net.now, now());
		a.packet(1, &have[..len], at);
		a.poll(at);
		let asked = a.sent.packets.iter().find_map(|(to, len, bytes)| {
			let get = packet::read_get_block(&bytes[..*len])?;
			(*to == 1 && get.asked == packet::Asked::Tx && get.block == id)
				.then(|| packet::Header::parse(&bytes[..*len]).unwrap().id)
		});
		let asked = asked.expect("asked for");
		for seq in 0..packet::parts_of(sent.len()) {
			let mut part = [0; MAX_PACKET_SIZE];
			let len = packet::tx_fragment(asked, &sent, seq, &mut part);
			a.packet(1, &part[..len], at);
		}
		assert_eq!(a.sent.bans, [1]);
		assert!(a.pool_at_tip().is_empty());
		// Nor does a part that isn't one go unbanned.
		net.connect(0, 1);
		let a = &mut net.nodes[0];
		a.sent.packets.clear();
		a.packet(1, &have[..len], at);
		a.poll(at);
		let asked = a.sent.packets.iter().find_map(|(to, len, bytes)| {
			let get = packet::read_get_block(&bytes[..*len])?;
			(*to == 1 && get.asked == packet::Asked::Tx)
				.then(|| packet::Header::parse(&bytes[..*len]).unwrap().id)
		});
		let mut part = [0; MAX_PACKET_SIZE];
		let len = packet::tx_fragment(asked.expect("asked again"), &said, 0, &mut part);
		a.packet(1, &part[..len - 1], at);
		assert_eq!(a.sent.bans, [1, 1]);
	}

	#[test]
	fn a_block_has_what_pays_best_and_fits() {
		// The best paying a byte first; one the block's leaves haven't room
		// for is passed over, and goes in a block after.
		let key = SecretKey::<Signing>::generate(&mut Rng::new().unwrap());
		let mut node = Node::new("keeper-fills");
		node.mine_to(3, key.public_key().to_bytes());
		let mut job = Job::new();
		let mut offered = Vec::new();
		for (at, fee) in [(0, 1_000_000), (1, 3_000_000), (2, 2_000_000)] {
			let paying = payment(&node, &key, at, [9; 32], fee);
			offered.push(node.offer(&paying, now()).unwrap());
		}
		let n = allocations_during(|| assert!(node.job(&mut job)));
		assert_eq!(n, 0);
		let ids: Vec<Hash> = job
			.transactions()
			.map(|signed| signed.transaction().commitment(&MAIN))
			.collect();
		assert_eq!(ids, [offered[1], offered[2], offered[0]]);
		// Of one leaf: the root's room is of 16 heads and 15 signers, and
		// the reward is a head.
		node.choosing.leaves = 1;
		assert!(node.job(&mut job));
		assert_eq!(job.transactions().count(), 3);
		node.mine(1);
		assert!(node.pool_at_tip().is_empty());
		assert_eq!(node.keeper.store().state().next_position(), 7);
		// A payout of 64 outputs fills the root's leaf, which then hasn't
		// room for the reward's: it takes two more, one ahead and one of the
		// state's.
		node.mine_to(1, key.public_key().to_bytes());
		let at = 7;
		let coin = node.keeper.store().state().get(at).unwrap().unwrap();
		let value = u64::from_le_bytes(coin[32..40].try_into().unwrap());
		let each = (value - 10_000_000) / 64;
		let paid: Vec<_> = (0..64).map(|_| output(&[9; 32], each, &[0; 16])).collect();
		let from = (key.public_key().to_bytes(), Input::of(at, &coin));
		let mut draft = Draft::new(&[from], &paid).unwrap();
		assert!(draft.sign(&MAIN, &key));
		node.offer(draft.as_bytes(), now()).unwrap();
		assert!(node.job(&mut job));
		assert_eq!(job.transactions().count(), 0);
		node.choosing.leaves = 2;
		assert!(node.job(&mut job));
		assert_eq!(job.transactions().count(), 0);
		node.choosing.leaves = 3;
		assert!(node.job(&mut job));
		assert_eq!(job.transactions().count(), 1);
	}

	/// What the miner's told is a tip, and it reads the rest when it comes to it: so
	/// its block has what the pool took in since, and none is made after a tip that's
	/// gone.
	#[test]
	fn what_a_block_has_is_chosen_as_it_s_begun() {
		let key = SecretKey::<Signing>::generate(&mut Rng::new().unwrap());
		let mut node = Node::new("keeper-chosen-late");
		node.mine_to(2, key.public_key().to_bytes());
		let post = node.keeper.post().unwrap().unwrap();
		let mut job = Job::new();
		for (at, held) in [(0, 1), (1, 2)] {
			let paying = payment(&node, &key, at, [9; 32], 1_000_000);
			node.offer(&paying, now()).unwrap();
			assert!(node.choosing.job(&post, &mut job, || false).unwrap());
			assert_eq!(job.transactions().count(), held);
			assert_eq!(job.header, *node.keeper.tip());
		}
		// Told to stop, it looks at no more: here, after the first.
		let asked = std::cell::Cell::new(0);
		let over = || asked.replace(asked.get() + 1) == 1;
		assert!(!node.choosing.job(&post, &mut job, over).unwrap());
		assert_eq!((asked.get(), job.transactions().count()), (2, 1));
		// The next block took them. After the one before there's none to make, but
		// after that there is; and again after the one before, if that's undone.
		node.mine(1);
		assert!(!node.choosing.job(&post, &mut job, || false).unwrap());
		let next = node.keeper.post().unwrap().unwrap();
		assert_eq!(next.header.before, post.header.id());
		assert!(node.choosing.job(&next, &mut job, || false).unwrap());
		assert_eq!((job.header, job.transactions().count()), (next.header, 0));
		let store = node.keeper.world.store.as_deref_mut();
		store.expect("the store is here").undo().unwrap();
		assert!(!node.choosing.job(&next, &mut job, || false).unwrap());
		assert!(node.choosing.job(&post, &mut job, || false).unwrap());
		assert_eq!(job.header, post.header);
	}

	/// The network thread says only what to mine on, whatever waits for a block.
	#[test]
	fn telling_the_miner_what_to_mine_on_allocates_nothing() {
		let mut node = Node::new("keeper-posts");
		with_aux(&mut node);
		let one = Hex(&[1; 32]).to_string();
		said_text(&mut node, &format!("aux keep 4 0 {one}"));
		node.mine(2);
		let exchange = crate::mining::Exchange::new();
		let mut tell = || exchange.post(node.keeper.post().unwrap().unwrap());
		tell();
		assert_eq!(allocations_during(tell), 0);
		let post = exchange.take().unwrap();
		assert_eq!(post.header, *node.keeper.tip());
		assert_eq!((post.known, post.times[2]), (3, post.header.time));
		// What our leaves were then the post has, whatever they are since.
		let mut job = Job::new();
		said_text(&mut node, "aux remove 4 0");
		assert!(node.choosing.job(&post, &mut job, || false).unwrap());
		assert_eq!((job.aux, job.leaves.len()), (post.header.aux, 1));
		assert_eq!(node.keeper.aux().unwrap().mine.root(), [0; 32]);
	}

	/// Spends `coin`, at `at`, by the first way of `policy`, which no key signs:
	/// all but `fee` to `to`.
	fn from_policy(
		policy: Policy,
		(at, coin): (u64, &crate::state_tree::Output),
		to: Address,
		fee: u64,
	) -> Vec<u8> {
		let using = Using {
			policy,
			way: 0,
			inputs: &[Input::of(at, coin)],
			updates: &[],
			signing: 0,
			secret: None,
			state: 0,
			covered: 0,
		};
		let value = crate::transaction::value(coin) - fee;
		let draft = Draft::with_policies(&[], &[using], &[output(&to, value, &[0; 16])]);
		draft.unwrap().as_bytes().to_vec()
	}

	/// What spends from policies goes in blocks as anything does: after what
	/// fills the leaves before, whatever it pays, and with more of the rest
	/// where its own leaf has room.
	#[test]
	fn policies_go_after_the_rest_in_a_block() {
		let ways = [Way::OPEN];
		let policy = Policy(&ways);
		let key = SecretKey::<Signing>::generate(&mut Rng::new().unwrap());
		let me = key.public_key().to_bytes();
		let mut node = Node::new("keeper-policies");
		node.mine_to(1, me);
		let coin = node.keeper.store().state().get(0).unwrap().unwrap();
		// 32 coins of ours, and two of the policy's.
		let each = crate::transaction::value(&coin) / 35;
		let paid: Vec<_> = (0..34)
			.map(|at| output([&me, &policy.address()][at / 32], each, &[0; 16]))
			.collect();
		let mut draft = Draft::new(&[(me, Input::of(0, &coin))], &paid).unwrap();
		assert!(draft.sign(&MAIN, &key));
		node.offer(draft.as_bytes(), now()).unwrap();
		node.mine(1);
		assert!(node.pool_at_tip().is_empty());
		// One of the policy's pays the most.
		let coin = node.keeper.store().state().get(33).unwrap().unwrap();
		let best = from_policy(policy, (33, &coin), [9; 32], 9_000_000);
		node.offer(&best, now()).unwrap();
		for at in 1..33 {
			let paying = payment(&node, &key, at, [9; 32], 1_000_000 + at);
			node.offer(&paying, now()).unwrap();
		}
		let mut job = Job::new();
		let mut order = |node: &mut Node, leaves: usize| {
			node.choosing.leaves = leaves;
			assert!(node.job(&mut job));
			let mut counted = crate::block_proof::Leaves::new(&crate::block_proof::OUR_ROOMS);
			let policies: Vec<bool> = (job.transactions())
				.map(|signed| {
					counted.add(&signed.transaction());
					signed.transaction().has_policies()
				})
				.collect();
			assert_eq!(counted.count(), leaves);
			policies
		};
		// The root's leaf alone has no room for a policy. With one of a block's
		// lists, it's after the 15 that the root's leaf takes, and 12 more go with
		// it, as many signers as it has room for. With two, those have a leaf of
		// their own, before it.
		assert_eq!(order(&mut node, 1), [false; 15]);
		let mut expected = vec![false; 33];
		expected[32] = true;
		assert_eq!(order(&mut node, 5), expected);
		let mut expected = vec![false; 28];
		expected[15] = true;
		assert_eq!(order(&mut node, 3), expected);
		// Mined, and gone from the pool.
		node.mine(1);
		assert_eq!(node.pool_at_tip().len(), 5);
		assert_eq!(node.keeper.store().state().get(33).unwrap(), None);
	}

	/// A transaction is quicker to pass on than the block it follows: a node
	/// that has it first keeps it for that block, and then passes it on.
	#[test]
	fn what_comes_before_its_block_is_kept_for_it() {
		// Of block 4, which a has and the others haven't: it's for block 5 at
		// the soonest.
		let ways = [Way {
			after: 5,
			..Way::OPEN
		}];
		let policy = Policy(&ways);
		let mut a = Node::new("keeper-early-a");
		a.mine_to(3, policy.address());
		let (b, c) = (Node::new("keeper-early-b"), Node::new("keeper-early-c"));
		let mut net = Net::new(vec![a, b, c]);
		net.connect(0, 1);
		net.connect(1, 2);
		net.run(|net| net.synced(1, 0) && net.synced(2, 0));
		let a = &mut net.nodes[0];
		let coin = a.keeper.store().state().get(0).unwrap().unwrap();
		let locked = from_policy(policy, (0, &coin), [9; 32], 1_000_000);
		let early = a.offer(&locked, now());
		assert_eq!(early, Err(Refusal::TooEarly));
		a.mine(1);
		let id = a.offer(&locked, now()).unwrap();
		// b has it before it's told of the block.
		for _ in 0..10_000 {
			if net.nodes[1].pool().knows(&id) {
				break;
			}
			(net.nodes[0].sent.packets)
				.retain(|(_, _, bytes)| packet::Header::parse(bytes).unwrap().kind != Type::Tip);
			net.step();
		}
		let b = &mut net.nodes[1];
		assert_eq!(b.pool_at_tip().waits_from(&id), Some(host(0)), "a's share");
		assert_eq!((b.keeper.tip().height, b.pool_at_tip().len()), (3, 0));
		net.run(|net| net.nodes[1].pool().get(&id).is_some());
		assert_eq!(net.nodes[1].keeper.tip().height, 4);
		net.run(|net| net.nodes[2].pool().get(&id).is_some());
		assert_eq!(net.nodes[2].keeper.tip().height, 4);
		net.nodes[2].mine(1);
		net.run(|net| net.synced(0, 2) && net.synced(1, 2));
		assert!(
			net.nodes
				.iter_mut()
				.all(|node| node.pool_at_tip().is_empty())
		);
	}

	#[test]
	fn a_sync_cut_short_goes_on_after_a_restart() {
		let mut a = Node::new("keeper-whole");
		a.mine(8);
		let b = Node::new("keeper-cut");
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		// Cut short once the headers are synced, and a block of them taken.
		net.run(|net| {
			let b = &net.nodes[1];
			b.dir.join("sync.dat").exists() && b.keeper.tip().height >= 1
		});
		let b = net.nodes.pop().unwrap();
		let height = b.keeper.tip().height;
		assert!(height < 8, "{height}");
		let dir = b.dir.clone();
		std::mem::forget(b);
		let b = Node::open(dir);
		assert!(b.keeper.syncing());
		assert_eq!(b.keeper.tip().height, height);
		net.nodes.push(b);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		assert_eq!(net.nodes[1].chain(), net.nodes[0].chain());
	}

	#[test]
	fn what_is_mined_as_a_chain_comes_or_on_an_old_tip_is_let_go() {
		let mut a = Node::new("keeper-old");
		a.mine(3);
		let mut b = Node::new("keeper-busy");
		// A block made on the tip before another came: of an old tip.
		let rules = begins().rules();
		let mut quick = Quick::new(false);
		let mut chained = quick.chained();
		let mut miner = Miner::new(DEV, 1024);
		let mut job = Job::new();
		let mut bytes = Vec::with_capacity(block_bytes::MOST);
		let mut rng = Rng::new().unwrap();
		assert!(b.job(&mut job));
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
		let made = made.unwrap().unwrap();
		b.mine(1);
		let moves = b.keeper.moves();
		assert_eq!(
			b.keeper
				.mined((&bytes, &[]), made, now(), &mut b.sent)
				.unwrap(),
			Mined::Old
		);
		assert_eq!(b.keeper.tip().height, 1);
		// While a chain's blocks come, nothing is mined, nor taken.
		let mut net = Net::new(vec![a, b]);
		net.nodes[1].slow = Some(SECOND);
		net.connect(0, 1);
		net.run(|net| !net.nodes[1].keeper.mines());
		let b = &mut net.nodes[1];
		assert_ne!(b.keeper.moves(), moves);
		assert!(!b.job(&mut job));
		assert_eq!(
			b.keeper
				.mined((&bytes, &[]), made, now(), &mut b.sent)
				.unwrap(),
			Mined::Syncing
		);
		net.run(|net| net.synced(1, 0));
		assert!(net.nodes[1].job(&mut job));
		assert_eq!(job.header, *net.nodes[0].keeper.tip());
	}

	/// Anybody can connect and answer nothing, and as many as a crew has places did, before
	/// the one peer that has a longer chain: it's gone over to all the same. At once if they
	/// told of nothing; and if they told of that chain as well, once each has been asked.
	#[test]
	fn peers_that_give_nothing_dont_keep_a_longer_chain_away() {
		for they_told in [false, true] {
			let mut nodes: Vec<Node> = (0..4)
				.map(|n| Node::new(&format!("keeper-mute-{they_told}-{n}")))
				.collect();
			nodes[2].mine(9);
			let own = nodes[3].mine(2);
			let mut net = Net::new(nodes);
			if they_told {
				for mute in [0, 1] {
					net.connect(mute, 2);
					net.run(|net| net.synced(mute, 2));
				}
			}
			net.mute = vec![0, 1];
			assert_eq!(SIZES.crew, net.mute.len());
			for peer in [0, 1, 2] {
				net.connect(peer, 3);
			}
			let took = net.run(|net| net.synced(3, 2));
			let most = if they_told { 20 } else { 2 };
			assert!(took < most * SECOND, "they told {they_told}: {took}");
			let it = &net.nodes[3];
			assert!(it.logged("Undid 2 blocks"), "{:?}", it.sent.lines);
			assert!(it.chain().iter().all(|header| !own.contains(&header.id())));
			assert!(it.sent.bans.is_empty());
		}
	}

	/// A chain synced is gone over to however far it goes: taking more of
	/// its blocks than a reorg is deep doesn't make it part too deep.
	#[test]
	fn a_chain_longer_than_a_reorg_is_synced() {
		let mut a = Node::new("keeper-long");
		a.mine(10);
		// Reorgs 3 deep, its tip at 0: the chain parts from 1.
		let b = Node::reorging(temp_dir("keeper-short"), 3);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		// More than 3 of its blocks taken, the chain goes on: it's synced on.
		net.run(|net| net.nodes[1].keeper.tip().height >= 6);
		assert!(net.nodes[1].keeper.syncing());
		net.nodes[0].mine(5);
		net.run(|net| net.synced(1, 0));
		assert_eq!(net.nodes[1].keeper.tip().height, 15);
		// And followed once synced.
		net.nodes[0].mine(5);
		net.run(|net| net.synced(1, 0));
		let b = &net.nodes[1];
		assert_eq!(b.keeper.tip().height, 20);
		assert!(!b.logged("Refused"), "{:?}", b.sent.lines);
		assert!(!b.dir.join("sync.dat").exists());
	}

	#[test]
	fn a_block_of_a_chain_that_parts_too_deep_is_let_go() {
		// Of a chain that parts below what can be undone, come whole all the
		// same (it was asked for before ours moved on, say): let go, and the
		// node goes on, its own chain as it was.
		let mut a = Node::new("keeper-deep-theirs");
		a.mine(6);
		let mut b = Node::reorging(temp_dir("keeper-deep-ours"), 3);
		b.mine(5);
		let theirs = a.chain();
		let tip = theirs[6];
		let headers: Vec<u8> = theirs[1..6].iter().flat_map(Header::to_bytes).collect();
		let work = a.keeper.world.known.work();
		let sync = &mut b.keeper.world.sync;
		sync.keep(&tip.id(), 1, &headers).unwrap();
		sync.synced(&tip, 1, work).unwrap();
		let mut bytes = vec![0; block_bytes::MOST];
		let len = a
			.keeper
			.world
			.store
			.as_mut()
			.unwrap()
			.block(1, &mut bytes)
			.unwrap()
			.unwrap()
			.len();
		bytes.truncate(len);
		let ours = b.chain();
		let mut acting = Acting {
			world: &mut b.keeper.world,
			out: &mut b.sent,
		};
		assert!(fetch::Net::whole(&mut acting, &theirs[1].id(), &bytes));
		b.keeper.world.after().unwrap();
		assert_eq!(b.chain(), ours);
	}

	/// A chain header sync refused for parting below the horizon is logged,
	/// once.
	#[test]
	fn a_chain_refused_is_logged_once() {
		let mut a = Node::new("keeper-refused");
		let tip = Header {
			height: 2_000,
			..Header::default()
		};
		a.keeper.world.headers.refuse(&tip);
		a.keeper.world.headers.refuse(&tip);
		for at in [0, SECOND] {
			a.poll((at, now()));
		}
		let line = format!(
			"Refused the chain to 2000 {}: it parts from ours more than 1008",
			Hex(&tip.id())
		);
		let lines = a.sent.lines.iter().filter(|l| l.starts_with(&line)).count();
		assert_eq!(lines, 1, "{:?}", a.sent.lines);
	}

	#[test]
	fn our_tip_is_told_as_a_peer_connects_when_it_moves_and_every_while() {
		let mut a = Node::new("keeper-tells");
		let b = Node::new("keeper-told");
		let tips = |sent: &Sent| {
			sent.to(1)
				.filter(|packet| packet::Header::parse(packet).unwrap().kind == Type::Tip)
				.count()
		};
		// None of the first header: there's no block to it.
		let mut net = Net::new(vec![Node::new("keeper-none"), b]);
		net.connect(0, 1);
		assert_eq!(tips(&net.nodes[0].sent), 0);
		a.mine(1);
		net.nodes[0] = a;
		net.connect(0, 1);
		let sent = &net.nodes[0].sent;
		assert_eq!(tips(sent), 1);
		let packet = sent.to(1).next().unwrap();
		assert_eq!(packet::Header::parse(packet).unwrap().id, challenge(1, 0));
		let tip = packet::read_tip(packet).unwrap();
		assert_eq!(tip.header, *net.nodes[0].keeper.tip());
		net.nodes[0].sent.packets.clear();
		// Polled: none more till 30 seconds on, though polled often.
		let node = &mut net.nodes[0];
		node.poll((0, now()));
		let told = tips(&node.sent);
		node.sent.packets.clear();
		let wake = node.poll((SECOND, now()));
		assert_eq!(tips(&node.sent), 0);
		assert!(wake <= TIPS_EVERY, "{wake}");
		node.keeper
			.poll((TIPS_EVERY, now()), &mut node.sent)
			.unwrap();
		assert_eq!(tips(&node.sent), 1);
		assert!(told <= 1);
	}

	/// A peer catching up, which lost the `TIP` of a block mined meanwhile,
	/// is told it again when it tells its own, of less work: at most one a
	/// second, but the last it tells always answered.
	#[test]
	fn a_peer_behind_is_told_our_tip_again() {
		let is_tip = |packet: &[u8]| packet::Header::parse(packet).unwrap().kind == Type::Tip;
		let mut a = Node::new("keeper-ahead");
		a.mine(40);
		let b = Node::new("keeper-behind");
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.nodes[1].keeper.tip().height >= 10);
		// The block's TIP, told as a polls, is lost.
		net.nodes[0].mine(1);
		let node = &mut net.nodes[0];
		node.poll((net.now, now()));
		let lost = node.sent.packets.len();
		node.sent
			.packets
			.retain(|(to, len, bytes)| *to != 1 || !is_tip(&bytes[..*len]));
		assert_eq!(node.sent.packets.len(), lost - 1);
		let (mut answers, mut last) = (0, None::<Micros>);
		let (mut behind, mut level) = (Vec::new(), Vec::new());
		let took = net.run(|net| {
			for (to, len, bytes) in &net.nodes[0].sent.packets {
				if *to == 1 && is_tip(&bytes[..*len]) {
					assert!(last.is_none_or(|last| net.now >= last + ANSWER_EVERY));
					(answers, last) = (answers + 1, Some(net.now));
				}
			}
			for (_, len, bytes) in &net.nodes[1].sent.packets {
				if is_tip(&bytes[..*len]) && behind.is_empty() {
					behind = bytes[..*len].to_vec();
				}
			}
			net.synced(1, 0)
		});
		assert!(answers >= 1 && took <= 2 * ANSWER_EVERY, "{answers} {took}");
		// Level, once b has told its last, they tell each other nothing more
		// till TIPS_EVERY: nor is the answer b was owed told it.
		let settled = net.now + 100 * fetch::MILLI;
		let mut more = 0;
		net.run(|net| {
			for (_, len, bytes) in &net.nodes[1].sent.packets {
				if is_tip(&bytes[..*len]) {
					level = bytes[..*len].to_vec();
				}
			}
			for node in &net.nodes {
				more += node
					.sent
					.packets
					.iter()
					.filter(|(_, len, bytes)| is_tip(&bytes[..*len]))
					.count();
			}
			net.now >= settled
		});
		assert!(more > 0 && !level.is_empty());
		let before = net.now;
		net.run(|net| {
			let tips = net.nodes.iter().flat_map(|node| &node.sent.packets);
			assert!(
				!tips
					.into_iter()
					.any(|(_, len, bytes)| is_tip(&bytes[..*len]))
			);
			net.now >= before + 5 * SECOND
		});
		// Told one behind three times in a second, then one level: answered
		// once, it's owed no more when the second's up.
		let node = &mut net.nodes[0];
		let at = net.now;
		node.keeper
			.packet(1, &behind, (at, now()), &mut node.sent)
			.unwrap();
		let answered = |sent: &Sent| sent.to(1).filter(|packet| is_tip(packet)).count();
		assert_eq!(answered(&node.sent), 1);
		// Owed, after the two: it's woken for it.
		let owed = (at + 2 * fetch::MILLI, now());
		let mut wake = 0;
		for packet in [&behind, &behind] {
			node.packet(1, packet, owed);
			wake = node.poll(owed);
		}
		assert!(wake <= at + ANSWER_EVERY, "{wake}");
		node.packet(1, &level, owed);
		assert_eq!(answered(&node.sent), 1);
		node.sent.packets.clear();
		node.keeper
			.poll((at + 2 * ANSWER_EVERY, now()), &mut node.sent)
			.unwrap();
		assert_eq!(answered(&node.sent), 0);
	}

	#[test]
	fn a_tip_that_isnt_bans_its_sender_and_what_it_sends_after_is_let_go() {
		let mut a = Node::new("keeper-liar");
		a.mine(2);
		let mut b = Node::new("keeper-wary");
		let mut net_a = Net::new(vec![a]);
		net_a.nodes.push(Node::new("keeper-unused"));
		net_a.connect(0, 1);
		let (_, len, bytes) = net_a.nodes[0].sent.packets.pop().unwrap();
		let mut packet = bytes[..len].to_vec();
		// A connected peer's, of our challenge: but its header's work isn't
		// done.
		let link = Link {
			addr: std::net::SocketAddrV4::new(Ipv4Addr::LOCALHOST, 1000),
			ours: challenge(1, 0),
			theirs: challenge(0, 1),
			outbound: false,
			rtt: None,
		};
		b.connect(0, &link);
		let at = (0, now());
		// Of another's challenge, it's let go.
		let mut forged = packet.clone();
		forged[2..18].copy_from_slice(&[9; 16]);
		assert!(packet::Header::parse(&forged).is_ok());
		b.packet(0, &forged, at);
		b.poll(at);
		assert!(b.sent.bans.is_empty() && !b.keeper.syncing());
		// The header's nonce changed: its work isn't done.
		let nonce = packet::HEADER_SIZE + crate::header::BYTES - 1;
		packet[nonce] ^= 1;
		b.packet(0, &packet, at);
		assert_eq!(b.sent.bans, [0]);
		// And after, nothing it sends is taken.
		packet[nonce] ^= 1;
		b.packet(0, &packet, at);
		b.poll(at);
		assert!(!b.keeper.syncing());
		assert_eq!(b.sent.bans, [0]);
		// Fetching has let it go too.
		let tip = packet::read_tip(&packet).unwrap();
		assert!(!b.keeper.fetch.offer(0, &tip));
	}

	#[test]
	fn blocks_no_longer_of_our_chain_are_forgotten() {
		let mut a = Node::new("keeper-forgets");
		let id = [5; 32];
		assert!(a.keeper.fetch.want(&id, 3));
		a.keeper.world.asking(id, 3);
		a.poll((0, now()));
		assert!(!a.keeper.fetch.wanted(&id));
		assert!(a.keeper.world.asked.is_empty());
	}

	#[test]
	fn a_block_of_another_chain_isnt_taken() {
		// Synced the headers of a chain of more work, the node fetches its
		// blocks, several at once; and a block that holds, but that isn't
		// of that chain, it doesn't take.
		let mut a = Node::new("keeper-theirs");
		a.mine(4);
		let mut c = Node::new("keeper-other");
		c.mine(1);
		let mut buf = vec![0; block_bytes::MOST];
		let other = c
			.keeper
			.world
			.store
			.as_mut()
			.unwrap()
			.block(1, &mut buf)
			.unwrap()
			.unwrap()
			.to_vec();
		let id = c.keeper.tip().id();
		let mut net = Net::new(vec![a, Node::new("keeper-between")]);
		net.connect(0, 1);
		net.run(|net| {
			let b = &net.nodes[1];
			b.dir.join("sync.dat").exists() && b.keeper.tip().height == 0
		});
		let b = &mut net.nodes[1];
		b.poll((net.now, now()));
		assert!(
			b.keeper.world.asked.len() >= 2,
			"{}",
			b.keeper.world.asked.len()
		);
		let mut acting = Acting {
			world: &mut b.keeper.world,
			out: &mut b.sent,
		};
		assert!(fetch::Net::whole(&mut acting, &id, &other));
		assert_eq!(b.keeper.tip().height, 0);
		net.run(|net| net.synced(1, 0));
		assert_eq!(net.nodes[1].chain(), net.nodes[0].chain());
	}

	#[test]
	fn a_block_whose_proof_isnt_one_isnt_taken_and_its_sender_is_banned() {
		// Of the header after the tip, told of: its block's proof refused.
		let mut a = Node::new("keeper-false-proof");
		a.mine(1);
		let refused = Rc::new(Cell::new([0; 32]));
		let statement = Rc::clone(&refused);
		let proof: Proof = Box::new(move |_, _, end| *end != statement.get());
		let b = Node::checking(temp_dir("keeper-refuses"), proof);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		net.nodes[0].mine(1);
		refused.set(net.nodes[0].keeper.tip().statement);
		net.run(|net| !net.nodes[1].sent.bans.is_empty());
		let b = &net.nodes[1];
		assert_eq!(b.sent.bans, [0]);
		assert_eq!(b.keeper.tip().height, 1);
	}

	/// How long the chain thread takes for each thing it does, where it's slow: as for
	/// a full block.
	const SLOW: Micros = 3 * SECOND;

	/// Three nodes in a row, all at the same tip, 2 blocks up. The first and the last
	/// apply blocks at once, and the one between takes [`SLOW`].
	fn slow_between(name: &str) -> Net {
		let mut nodes: Vec<_> = (0..3).map(|n| Node::new(&format!("{name}-{n}"))).collect();
		nodes[0].mine(2);
		let mut net = Net::new(nodes);
		net.connect(0, 1);
		net.connect(1, 2);
		net.run(|net| net.synced(1, 0) && net.synced(2, 0));
		net.nodes[1].slow = Some(SLOW);
		net
	}

	#[test]
	fn a_block_is_passed_on_before_its_applied() {
		let mut net = slow_between("keeper-early");
		// As many as it holds: each is passed on as it comes, after those that are
		// yet to be applied too.
		for _ in 0..3 {
			net.nodes[0].mine(1);
			let took = net.run(|net| net.synced(2, 0));
			assert!(took < SECOND / 4, "{took}");
			let between = &net.nodes[1].keeper;
			assert!(between.is_applying() && between.syncing());
			assert_eq!(between.tip().height, 2);
			assert_eq!(between.world.tip.header, *net.nodes[0].keeper.tip());
		}
		// Told to all once, not again as it's applied.
		let told = net.nodes[1].keeper.world.told_at;
		let took = net.run(|net| net.synced(1, 0));
		assert!((2 * SLOW..=3 * SLOW).contains(&took), "{took}");
		assert_eq!(net.nodes[1].keeper.world.told_at, told);
		assert_eq!(net.nodes[1].chain(), net.nodes[0].chain());
		// And it was all served to one that knew no more than the first two.
		assert_eq!(net.nodes[2].chain(), net.nodes[0].chain());
		assert!(net.nodes.iter().all(|node| node.sent.bans.is_empty()));
		// With more than it holds, the rest is passed on once there's room.
		net.nodes[0].mine(7);
		net.run(|net| net.synced(1, 0) && net.synced(2, 0));
		assert_eq!(net.nodes[2].chain(), net.nodes[0].chain());
	}

	/// What a block does to the state isn't known as it's passed on. One that does
	/// something else than it says is refused by each, whoever it's from, and is no
	/// reason to ban who passed it on.
	#[test]
	fn a_false_block_that_was_passed_on_is_refused_by_each() {
		let mut nodes: Vec<_> = (0..3)
			.map(|n| Node::new(&format!("keeper-false-{n}")))
			.collect();
		nodes[0].mine(1);
		let mut net = Net::new(nodes);
		net.connect(0, 1);
		net.connect(1, 2);
		net.run(|net| net.synced(1, 0) && net.synced(2, 0));
		net.nodes[1].slow = Some(SLOW);
		// (Whoever made it isn't there any more.)
		net.nodes[0].disconnect(1);
		net.nodes[1].disconnect(0);
		let (header, bytes, _) = forged(&mut net.nodes[0]);
		let between = &mut net.nodes[1];
		assert!(came(between, &[header], (&header.id(), &bytes)));
		between.wake = 0;
		assert_eq!(between.keeper.world.tip.header, header);
		net.run(|net| net.nodes[2].logged("Refused block 2 "));
		assert!(net.nodes[1].keeper.is_applying());
		net.run(|net| net.nodes[1].logged("Refused block 2 "));
		// The tip is what it was, for those they tell too: at once.
		let told = net.nodes[1].keeper.world.told_at;
		assert!(told.is_some_and(|at| at + 2 * fetch::MILLI >= net.now));
		for node in &net.nodes[1..] {
			let keeper = &node.keeper;
			assert!(!keeper.is_applying() && !keeper.syncing());
			assert_eq!(keeper.tip().height, 1);
			assert_eq!(keeper.world.tip.header, *keeper.tip());
			assert!(!keeper.world.held.iter().any(|held| held.live));
			assert!(node.sent.bans.is_empty());
		}
		// The next is taken as any is, and passed on before it's applied.
		net.connect(0, 1);
		net.run(|net| net.synced(2, 0));
		assert!(net.nodes[1].keeper.is_applying());
		assert_eq!(net.nodes[2].keeper.tip().height, 2);
		net.run(|net| net.synced(1, 0));
		assert!(net.nodes.iter().all(|node| node.sent.bans.is_empty()));
	}

	#[test]
	fn a_block_mined_is_passed_on_before_its_applied() {
		let mut net = slow_between("keeper-early-mined");
		let id = net.nodes[1].mine(1)[0];
		let took = net.run(|net| net.synced(0, 2) && net.nodes[0].keeper.tip().id() == id);
		assert!(took < SECOND / 4, "{took}");
		let miner = &mut net.nodes[1];
		assert!(miner.keeper.is_applying() && !miner.logged("Mined block 3 "));
		// There's nothing to mine on till it's the tip.
		assert!(miner.keeper.may_post() && miner.keeper.post().unwrap().is_none());
		net.run(|net| net.synced(1, 0));
		let miner = &mut net.nodes[1];
		assert!(miner.logged("Mined block 3 ") && !miner.logged("Took block 3 "));
		assert!(miner.job(&mut Job::new()) && !miner.keeper.is_unmade());
	}

	/// A block mined here that isn't one, which is seen only as it's applied.
	#[test]
	fn a_false_block_mined_stops_the_mining() {
		let mut a = Node::new("keeper-false-mined-a");
		a.mine(1);
		let b = Node::new("keeper-false-mined-b");
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let (_, bytes, _) = forged(&mut net.nodes[0]);
		let b = &mut net.nodes[1];
		let made = Made {
			proven: Duration::ZERO,
			worked: Duration::ZERO,
		};
		let mined = (b.keeper.mined((&bytes, &[]), made, now(), &mut b.sent)).unwrap();
		assert_eq!(mined, Mined::Taken(2));
		assert!(!b.keeper.is_unmade());
		b.apply((0, now()));
		assert!(b.keeper.is_unmade() && !b.keeper.syncing());
		assert!(b.logged("A block this node made isn't one: Change"));
		assert_eq!(
			(b.keeper.tip().height, b.keeper.world.tip.header.height),
			(1, 1)
		);
	}

	/// While a block is applied, one of another chain that has more work comes: it's
	/// gone over to once that's done.
	#[test]
	fn a_chain_of_more_work_is_gone_over_to_after_the_block_being_applied() {
		let mut net = slow_between("keeper-fork-slow");
		net.nodes[1].disconnect(2);
		net.nodes[2].disconnect(1);
		// The third is on its own, and gets further.
		net.nodes[2].mine(3);
		net.nodes[0].mine(1);
		net.run(|net| net.nodes[1].keeper.is_applying());
		net.connect(1, 2);
		let begun = net.now;
		net.run(|net| net.nodes[1].logged("Undid 1 blocks, to 2"));
		assert!(net.nodes[1].logged("Took block 3 "));
		// Not told of till what's after our tip is all that's to be applied: then at
		// once.
		net.run(|net| net.synced(0, 2));
		assert!(net.nodes[1].keeper.is_applying());
		let took = net.now - begun;
		assert!((2 * SLOW..3 * SLOW).contains(&took), "{took}");
		net.run(|net| net.synced(1, 2));
		assert_eq!(net.nodes[1].chain(), net.nodes[2].chain());
		assert!(net.nodes.iter().all(|node| node.sent.bans.is_empty()));
	}

	/// A miner may tell of a block and give it to nobody. The header's work is done, so
	/// it's our chain's next; but it stops nothing: neither our miner, nor what's mined
	/// at its height by another, or by us.
	#[test]
	fn a_block_told_of_that_never_comes_stops_nothing() {
		for ours in [false, true] {
			let name = |n| format!("keeper-withheld-{ours}-{n}");
			let nodes: Vec<_> = (0..3).map(|n| Node::new(&name(n))).collect();
			let mut net = Net::new(nodes);
			net.nodes[0].mine(1);
			net.connect(0, 1);
			net.connect(0, 2);
			net.run(|net| net.synced(1, 0) && net.synced(2, 0));
			// (The last doesn't hear of it.)
			net.nodes[0].disconnect(2);
			net.nodes[2].disconnect(0);
			let moves = net.nodes[1].keeper.moves();
			net.withheld = net.nodes[0].mine(1);
			net.run(|net| net.nodes[1].keeper.world.sync.tip() == Some(2));
			let mines = |net: &Net| {
				let keeper = &net.nodes[1].keeper;
				keeper.mines() && keeper.moves() == moves
			};
			for _ in 0..5_000 {
				net.step();
				assert!(mines(&net));
			}
			let other = match ours {
				true => net.nodes[1].mine(1),
				false => {
					let other = net.nodes[2].mine(1);
					net.connect(1, 2);
					other
				}
			};
			let took = net.run(|net| net.synced(1, if ours { 1 } else { 2 }));
			assert!(took < SECOND / 4, "{took}");
			let node = &net.nodes[1];
			assert_eq!(node.keeper.tip().id(), other[0]);
			assert_eq!(node.keeper.world.tip.header, *node.keeper.tip());
			assert!(node.keeper.moves() > moves);
			// Told of again, it's nothing.
			let withheld = net.withheld[0];
			net.run(|net| !net.nodes[1].keeper.fetch.wanted(&withheld));
			net.run(|net| net.now > 100 * SECOND);
			assert!(net.nodes[1].keeper.mines() && !net.nodes[1].keeper.syncing());
			assert_eq!(net.nodes[1].keeper.tip().id(), other[0]);
			assert!(net.nodes.iter().all(|node| node.sent.bans.is_empty()));
		}
	}

	/// The same, of the block after one that's being applied: another is taken all the
	/// same, once that's done.
	#[test]
	fn the_first_block_here_is_taken_though_the_one_before_is_being_applied() {
		let mut net = slow_between("keeper-first");
		net.nodes[1].disconnect(2);
		net.nodes[2].disconnect(1);
		net.nodes[0].mine(1);
		let id = net.nodes[0].keeper.tip().id();
		net.run(|net| net.nodes[1].keeper.world.doing == Some(id));
		// (It has the same first block: and then its own.)
		net.connect(0, 2);
		net.run(|net| net.synced(2, 0));
		net.nodes[0].disconnect(2);
		net.nodes[2].disconnect(0);
		net.withheld = net.nodes[0].mine(1);
		net.run(|net| net.nodes[1].keeper.world.sync.tip() == Some(4));
		let other = net.nodes[2].mine(1)[0];
		net.connect(1, 2);
		net.run(|net| net.nodes[1].keeper.world.is_held(&other));
		let world = &net.nodes[1].keeper.world;
		assert_eq!((world.known.tip().height, world.doing), (2, Some(id)));
		assert_eq!(world.tip.header, *net.nodes[2].keeper.tip());
		net.run(|net| net.synced(1, 2));
		assert_eq!(net.nodes[1].chain(), net.nodes[2].chain());
	}

	/// Two nodes at height 2, connected, and a third there, which isn't; and the ids of
	/// `more` blocks the first has told the second of, and gives to nobody.
	fn longer_withheld(name: &str, more: u32) -> Net {
		let nodes: Vec<_> = (0..3).map(|n| Node::new(&format!("{name}-{n}"))).collect();
		let mut net = Net::new(nodes);
		net.nodes[0].mine(2);
		net.connect(0, 1);
		net.connect(0, 2);
		net.run(|net| net.synced(1, 0) && net.synced(2, 0));
		net.nodes[0].disconnect(2);
		net.nodes[2].disconnect(0);
		// (Longer after they began than what's waited.)
		net.run(|net| net.now > 100 * SECOND);
		for height in 3..3 + more {
			let id = net.nodes[0].mine(1)[0];
			net.withheld.push(id);
			net.run(|net| net.nodes[1].keeper.world.sync.tip() == Some(height));
		}
		net
	}

	/// A chain of more work whose blocks don't come: after a minute what others mine is
	/// taken, and passed on, and that chain is let go once ours has as much work.
	#[test]
	fn a_longer_chain_that_doesnt_come_is_gone_on_without() {
		let mut net = longer_withheld("keeper-longer", 3);
		assert!(net.nodes[1].keeper.mines());
		let first = net.nodes[2].mine(1)[0];
		net.connect(1, 2);
		// Within the minute it's not fetched: the chain may be about to come.
		let begun = net.nodes[1].keeper.world.coming.since;
		net.run(|net| net.now >= begun + STALL - SECOND);
		let node = &net.nodes[1];
		assert!(node.keeper.mines() && !node.keeper.world.stalled);
		assert_eq!(node.keeper.tip().height, 2);
		assert!(!node.keeper.fetch.wanted(&first));
		// Then it is (told of every half a minute), beside the chain, which stays; and
		// told of as it's to be applied.
		with_aux(&mut net.nodes[1]);
		net.nodes[1].slow = Some(SLOW);
		let took = net.run(|net| net.nodes[1].keeper.world.doing == Some(first));
		assert!(took <= TIPS_EVERY + 2 * SECOND, "{took}");
		assert_eq!(net.nodes[1].keeper.world.tip.header.id(), first);
		// No other is, meanwhile.
		let (other, next) = rival(&net.nodes[1]);
		assert!(!tells(&mut net.nodes[1], (other, next), net.now));
		net.run(|net| net.nodes[1].keeper.tip().id() == first);
		net.nodes[1].slow = None;
		let world = &net.nodes[1].keeper.world;
		assert_eq!((world.sync.tip(), world.tip.header.height), (Some(5), 3));
		assert!(world.mines);
		// Leaves are followed on, though that chain is awaited.
		let followed = |net: &Net| net.nodes[1].keeper.aux().unwrap().followed == Some(first);
		net.run(followed);
		// So is our own, and the next: that makes as much work, so the other is gone.
		net.nodes[1].mine(1);
		net.run(|net| net.synced(2, 1) || net.nodes[2].keeper.tip().height == 4);
		let world = &net.nodes[1].keeper.world;
		assert_eq!((world.known.tip().height, world.sync.tip()), (4, Some(5)));
		net.nodes[2].mine(1);
		let took = net.run(|net| net.synced(1, 2) && net.nodes[1].keeper.tip().height == 5);
		assert!(took < SECOND / 4, "{took}");
		assert_eq!(net.nodes[1].keeper.world.sync.tip(), None);
		assert_eq!(net.nodes[1].chain(), net.nodes[2].chain());
		assert!(net.nodes.iter().all(|node| node.sent.bans.is_empty()));
	}

	/// The same, but its blocks come after all: it's gone over to, what was taken
	/// meanwhile undone.
	#[test]
	fn a_longer_chain_is_gone_over_to_once_it_comes() {
		let mut net = longer_withheld("keeper-late", 3);
		net.connect(1, 2);
		net.run(|net| net.nodes[1].keeper.world.stalled);
		net.nodes[1].mine(1);
		net.run(|net| net.synced(2, 1));
		assert_eq!(net.nodes[1].keeper.world.sync.tip(), Some(5));
		// Its first alone isn't worth it: nothing's undone for as much work as it has.
		let first = net.withheld.remove(0);
		net.run(|net| net.nodes[1].keeper.world.is_held(&first));
		let held = net.now;
		assert!(!net.nodes[1].keeper.mines());
		net.run(|net| net.now > held + 100 * SECOND);
		let node = &net.nodes[1];
		assert_eq!(node.keeper.tip().height, 3);
		assert!(node.keeper.mines() && node.keeper.world.is_held(&first));
		assert!(!node.logged("Undid"));
		// With its second it's more than ours, though not all of it is here.
		net.withheld.remove(0);
		let took = net.run(|net| net.nodes[1].keeper.tip().height == 4);
		assert!(took <= 2 * STALL, "{took}");
		assert!(net.nodes[1].logged("Undid 1 blocks, to 2"));
		assert_eq!(net.nodes[1].keeper.world.sync.tip(), Some(5));
		net.withheld.clear();
		net.run(|net| net.synced(1, 0) && net.synced(2, 0));
		assert_eq!(net.nodes[1].chain(), net.nodes[0].chain());
	}

	/// Undoing many blocks may take longer than the minute after which we go on without a
	/// chain: nothing's mined meanwhile, nor put after a tip that's about to go.
	#[test]
	fn nothing_is_mined_while_blocks_are_undone() {
		let mut net = longer_withheld("keeper-undoing", 4);
		net.run(|net| net.nodes[1].keeper.world.stalled);
		net.nodes[1].mine(2);
		net.withheld.clear();
		net.nodes[1].slow = Some(STALL + 10 * SECOND);
		net.run(|net| net.nodes[1].keeper.is_applying());
		// As the store's back, before the next is undone: a block of ours could come.
		let node = &mut net.nodes[1];
		node.apply((net.now + STALL + 10 * SECOND, now()));
		let world = &node.keeper.world;
		assert_eq!((world.undone, world.known.tip().height), (1, 3));
		assert!(world.store.is_some() && !world.mines && !world.stalled);
		net.nodes[1].slow = None;
		net.run(|net| net.synced(1, 0));
		assert_eq!(net.nodes[1].chain(), net.nodes[0].chain());
	}

	/// A block after `node`'s tip, by its header: with little in it but its work; and
	/// where the next output goes after it.
	fn rival(node: &Node) -> (Header, u64) {
		let (tip, next) = (*node.keeper.tip(), node.keeper.world.known.state().next + 1);
		let mut rival = Header {
			height: tip.height + 1,
			before: tip.id(),
			time: tip.time + 1,
			..tip
		};
		state_and_work(&mut rival, next, (&node.rules, &tip));
		(rival, next)
	}

	/// `node` is told of `header` by its first peer: whether it wants its block then.
	fn tells(node: &mut Node, (header, next): (Header, u64), now: Micros) -> bool {
		let hashes = [[0; packet::SECTION_HASH]];
		let told = Tip {
			header,
			len: 1_000,
			next,
			work: 1,
			hashes: &hashes,
		};
		let mut bytes = [0; MAX_PACKET_SIZE];
		let len = packet::tip(challenge(1, 0), &told, &mut bytes);
		node.packet(0, &bytes[..len], (now, crate::mining::now()));
		node.keeper.fetch.wanted(&header.id())
	}

	/// One taken beside a chain that's let go meanwhile isn't undone for another that's as
	/// good: whichever was here first stays.
	#[test]
	fn a_block_taken_beside_a_chain_stays_for_one_as_good() {
		let mut net = longer_withheld("keeper-as-good", 3);
		net.nodes[1].slow = Some(SLOW);
		let first = net.nodes[2].mine(1)[0];
		net.connect(1, 2);
		net.run(|net| net.nodes[1].keeper.world.doing == Some(first));
		let other = net.nodes[0].keeper.world.known.header(3).unwrap().unwrap();
		net.withheld.clear();
		net.nodes[0].disconnect(1);
		net.nodes[1].disconnect(0);
		let world = &mut net.nodes[1].keeper.world;
		world.sync.forget().unwrap();
		let work = (world.known.work()).with(&world.known.adds(world.known.tip()));
		world.with_ours_to(None, |_, ours| ours.extend(&other, work));
		assert_eq!(world.sync.tip(), Some(3));
		net.run(|net| !net.nodes[1].keeper.is_applying());
		let node = &net.nodes[1];
		assert_eq!(
			(node.keeper.tip().id(), node.keeper.world.sync.tip()),
			(first, None)
		);
	}

	/// The same block, mined here or elsewhere, that comes while what went of a state is
	/// being freed: it's applied next, and no other's taken meanwhile.
	#[test]
	fn a_block_beside_a_chain_waits_for_what_is_being_freed() {
		for ours in [true, false] {
			let mut net = longer_withheld(&format!("keeper-freed-{ours}"), 3);
			net.run(|net| net.nodes[1].keeper.world.stalled);
			let node = &mut net.nodes[1];
			(node.slow, node.did) = (Some(SECOND), Some(String::new()));
			some_went(node);
			net.run(|net| net.nodes[1].keeper.world.tidying);
			let first = match ours {
				true => net.nodes[1].mine(1)[0],
				false => {
					let first = net.nodes[2].mine(1)[0];
					net.connect(1, 2);
					// (As it's told, and then fetched, while there's still some to free.)
					net.run(|net| net.nodes[1].keeper.world.doing == Some(first));
					first
				}
			};
			let node = &mut net.nodes[1];
			let world = &node.keeper.world;
			assert_eq!((world.doing, world.tidying), (Some(first), true), "{ours}");
			assert_eq!((world.known.tip().height, world.sync.tip()), (2, Some(5)));
			assert!(!world.mines && world.tip.header.id() == first);
			let before = node.did.as_ref().unwrap().len();
			let (other, next) = rival(node);
			assert!(!tells(node, (other, next), net.now));
			net.run(|net| net.nodes[1].keeper.tip().id() == first);
			let did = &net.nodes[1].did.as_ref().unwrap()[before..];
			assert_eq!(did, "tb", "{ours}");
			assert_eq!(net.nodes[1].keeper.world.sync.tip(), Some(5));
		}
	}

	/// Our miner stops for a chain of more work only as its blocks come: for a minute
	/// after each at the most.
	#[test]
	fn mining_stops_for_a_minute_after_a_block_of_a_longer_chain() {
		let mut net = longer_withheld("keeper-minute", 4);
		for height in 3..=4 {
			net.withheld.remove(0);
			net.run(|net| net.nodes[1].keeper.tip().height == height);
			let begun = net.now;
			let took = net.run(|net| net.nodes[1].keeper.mines());
			assert!((STALL - SECOND..=STALL + SECOND).contains(&took), "{took}");
			let world = &net.nodes[1].keeper.world;
			assert!(world.stalled && world.sync.tip() == Some(6), "{begun}");
		}
		// But not with one left: ours would make as much work.
		net.withheld.remove(0);
		net.run(|net| net.nodes[1].keeper.tip().height == 5);
		let took = net.run(|net| net.nodes[1].keeper.mines());
		assert!(took < SECOND / 4, "{took}");
		// While they come, what's told of beside it isn't fetched: it's cheap to make,
		// after an old tip.
		let mut net = longer_withheld("keeper-cheap", 4);
		net.withheld.remove(0);
		net.run(|net| net.nodes[1].keeper.tip().height == 3);
		let node = &mut net.nodes[1];
		let cheap = rival(node);
		assert!(!tells(node, cheap, net.now));
		net.run(|net| net.nodes[1].keeper.world.stalled);
		assert!(tells(&mut net.nodes[1], cheap, net.now));
	}

	/// Two chains of more work, each of which gives its first block, and its last, which its
	/// headers are synced by: gone from one to the other as each stalls, the first comes
	/// again, and stops our miner no more. Till one gives a block that none had here.
	#[test]
	fn a_block_that_came_before_stops_no_mining() {
		let nodes = ["a", "b", "c"].map(|n| Node::new(&format!("keeper-again-{n}")));
		let mut net = Net::new(nodes.into());
		let theirs = [0, 2].map(|n| net.nodes[n].mine(5));
		net.nodes[1].mine(2);
		for ids in &theirs {
			net.withheld.extend(&ids[1..4]);
		}
		net.connect(0, 1);
		net.connect(1, 2);
		let firsts = theirs.each_ref().map(|ids| ids[0]);
		let mut came = 0;
		let mut stopped = 0;
		let mut last = None;
		net.run(|net| {
			let world = &net.nodes[1].keeper.world;
			let its = firsts.iter().position(|first| world.is_held(first));
			if its.is_some() && its != last {
				(came, last) = (came + 1, its);
			}
			stopped += u64::from(!world.mines);
			came == 4
		});
		let millis = STALL / fetch::MILLI;
		assert!((millis..millis + 1_000).contains(&stopped), "{stopped}");
		assert!(net.nodes[1].keeper.mines());
		// The one it has now gives another: that's new.
		net.withheld.retain(|id| *id != theirs[last.unwrap()][1]);
		net.run(|net| !net.nodes[1].keeper.mines());
		let took = net.run(|net| net.nodes[1].keeper.mines());
		assert!((STALL - SECOND..=STALL + SECOND).contains(&took), "{took}");
	}

	/// Gone over to a chain whose blocks come, they stop our miner though they've less work
	/// than the tip we had: for a minute after the last.
	#[test]
	fn blocks_of_a_reorg_stop_mining_though_ours_had_more_work() {
		let nodes = ["a", "b", "c"].map(|n| Node::new(&format!("keeper-less-{n}")));
		let mut net = Net::new(nodes.into());
		let theirs = net.nodes[0].mine(12);
		// Ours are another's, which came one by one.
		net.connect(1, 2);
		for _ in 0..8 {
			net.nodes[2].mine(1);
			net.run(|net| net.synced(1, 2));
		}
		net.nodes[1].disconnect(2);
		net.nodes[2].disconnect(1);
		// (More than a minute ago.)
		let since = net.now;
		net.run(|net| net.now >= since + 2 * STALL);
		let first = *net.nodes[1].keeper.world.next_blocks().end() - 8;
		assert!((2..7).contains(&first), "{first}");
		net.withheld.extend(&theirs[first as usize..11]);
		net.connect(0, 1);
		let tip = |net: &Net| net.nodes[1].keeper.tip().height;
		net.run(|net| tip(net) == first);
		let took = net.run(|net| net.nodes[1].keeper.mines());
		assert!((STALL - SECOND..=STALL + SECOND).contains(&took), "{took}");
		assert_eq!(tip(&net), first);
		assert!(net.nodes[1].logged("Undid 8 blocks, to 0"));
	}

	/// A tip of a chain of more work, as it's said to be, costs next to nothing to make:
	/// nobody can know its target. So our miner goes on as its block's awaited, and as its
	/// headers are; and what it makes is taken.
	#[test]
	fn a_tip_that_isnt_there_stops_no_mining() {
		let mut a = Node::new("keeper-fake-a");
		a.mine(1);
		let mut net = Net::new(vec![a, Node::new("keeper-fake-b")]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let node = &mut net.nodes[1];
		let before = Header {
			height: 900,
			time: now() - 1_000,
			..Header::default()
		};
		let mut fake = Header {
			height: 901,
			before: before.id(),
			time: now(),
			..Header::default()
		};
		state_and_work(&mut fake, 7, (&node.rules, &before));
		let told = Tip {
			header: fake,
			len: 1_000,
			next: 7,
			work: u64::MAX >> 8,
			hashes: &[[0; packet::SECTION_HASH]],
		};
		let mut bytes = [0; MAX_PACKET_SIZE];
		let len = packet::tip(challenge(1, 0), &told, &mut bytes);
		let moves = node.keeper.moves();
		node.packet(0, &bytes[..len], (net.now, now()));
		node.wake = 0;
		net.withheld.push(fake.id());
		net.step();
		let node = &mut net.nodes[1];
		assert_eq!(node.keeper.world.headers.syncing(), Some(fake.id()));
		assert!(node.keeper.mines() && node.keeper.moves() == moves);
		node.mine(1);
		assert_eq!(node.keeper.tip().height, 2);
		net.step();
		assert!(net.nodes[1].keeper.mines());
	}

	/// A node that's behind by more than a block, whose peers' chain has less work than one
	/// that doesn't come: it syncs theirs in that one's place.
	#[test]
	fn a_chain_that_comes_is_synced_in_place_of_one_that_doesnt() {
		let mut net = longer_withheld("keeper-place", 4);
		net.nodes[2].mine(3);
		net.connect(1, 2);
		net.run(|net| net.nodes[1].keeper.world.stalled);
		assert_eq!(net.nodes[1].keeper.tip().height, 2);
		let theirs = net.nodes[2].keeper.tip().id();
		let took = net.run(|net| net.nodes[1].keeper.tip().id() == theirs);
		assert!(took <= TIPS_EVERY + 2 * SECOND, "{took}");
		assert_eq!(net.nodes[1].chain(), net.nodes[2].chain());
		// (The other's tip is looked for again: that stops nothing.)
		net.step();
		assert!(net.nodes[1].keeper.mines());
		// And the other is still gone over to, if it comes.
		net.withheld.clear();
		net.run(|net| net.synced(1, 0) && net.synced(2, 0));
		assert_eq!(net.nodes[1].chain(), net.nodes[0].chain());
		assert!(net.nodes.iter().all(|node| node.sent.bans.is_empty()));
	}

	/// A block taken beside the chain we go by that isn't one after all is refused, and
	/// that chain stays.
	#[test]
	fn a_false_block_beside_the_chain_is_refused_and_the_chain_stays() {
		// As it's applied; or as it comes, making more outputs than it says.
		for as_it_comes in [false, true] {
			let name = format!("keeper-beside-false-{as_it_comes}");
			let mut net = longer_withheld(&name, 3);
			net.run(|net| net.nodes[1].keeper.world.stalled);
			// (`forged` is of a node of one block.)
			let mut node = Node::new(&format!("{name}-f"));
			node.mine(1);
			let (_, bytes, _) = forged(&mut node);
			let b = &mut net.nodes[1];
			let (tip, known) = (*b.keeper.tip(), b.keeper.world.known.state().next);
			let mut header = Header::from_bytes(bytes[..crate::header::BYTES].try_into().unwrap());
			(header.height, header.before) = (3, tip.id());
			header.time = tip.time + 1;
			let mut spent = Vec::with_capacity(MAX_CHANGES);
			let makes = block_bytes::read(&bytes, &mut spent).unwrap().outputs.len() as u64;
			let next = known + makes + u64::from(as_it_comes);
			state_and_work(&mut header, next, (&b.rules, &tip));
			let id = header.id();
			let mut bytes = bytes;
			bytes[..crate::header::BYTES].copy_from_slice(&header.to_bytes());
			let world = &mut b.keeper.world;
			world.add_beside(header, &mut b.keeper.fetch);
			let mut acting = Acting {
				world,
				out: &mut b.sent,
			};
			assert_eq!(fetch::Net::whole(&mut acting, &id, &bytes), !as_it_comes);
			b.apply((net.now, now()));
			assert!(b.logged("Refused block 3 "), "{:?}", b.sent.lines);
			assert_eq!(told_of(b, header, next), Told::Known);
			let world = &mut b.keeper.world;
			assert_eq!((*world.known.tip(), world.sync.tip()), (tip, Some(5)));
			assert_eq!(world.tip.header, tip);
			// It still comes.
			b.wake = 0;
			net.withheld.clear();
			net.run(|net| net.synced(1, 0));
		}
	}

	/// The next block of the chain we go by may be one that was fetched beside another
	/// before: it's wanted still, and what has come of it stays.
	#[test]
	fn a_block_beside_a_chain_may_be_of_the_next_we_go_by() {
		let mut net = longer_withheld("keeper-beside-next", 4);
		net.run(|net| net.nodes[1].keeper.world.stalled);
		let next = net.nodes[2].mine(1)[0];
		net.withheld.push(next);
		net.connect(1, 2);
		net.run(|net| net.nodes[1].keeper.world.beside_at(&next).is_some());
		// More after it: a chain that's synced in the other's place.
		net.nodes[2].mine(2);
		let theirs = net.nodes[2].keeper.world.known.header(3).unwrap();
		let order = net.nodes[1].keeper.fetch.order_of(&next);
		assert!(order.is_some());
		net.run(|net| net.nodes[1].keeper.world.sync.header(3).unwrap() == theirs);
		for _ in 0..1_000 {
			net.step();
			let node = &net.nodes[1];
			assert_eq!(node.keeper.fetch.order_of(&next), order);
			assert!(node.keeper.world.is_asked(&next));
			assert!(node.keeper.world.beside_at(&next).is_none());
		}
		// It may give way to others before that's seen; and it may come before.
		let node = &mut net.nodes[1];
		node.keeper.world.asked.retain(|(id, _)| *id != next);
		let world = &mut node.keeper.world;
		let of = |n: usize| Header {
			nonce: [n as u8; 32],
			..Header::default()
		};
		world.add_beside(theirs.unwrap(), &mut node.keeper.fetch);
		(0..BESIDE).for_each(|n| world.add_beside(of(n), &mut node.keeper.fetch));
		assert!(world.beside_at(&next).is_none() && world.is_asked(&next));
		assert_eq!(node.keeper.fetch.order_of(&next), order);
		world.add_beside(theirs.unwrap(), &mut node.keeper.fetch);
		let mut bytes = vec![0; block_bytes::MOST];
		let store = net.nodes[2].keeper.world.store.as_mut().unwrap();
		let block = store.block(3, &mut bytes).unwrap().unwrap();
		let node = &mut net.nodes[1];
		let mut acting = Acting {
			world: &mut node.keeper.world,
			out: &mut node.sent,
		};
		assert!(fetch::Net::whole(&mut acting, &next, block));
		assert!(node.keeper.world.is_held(&next));
		net.withheld.retain(|id| *id != next);
		let theirs = net.nodes[2].keeper.tip().id();
		net.run(|net| net.nodes[1].keeper.tip().id() == theirs);
	}

	/// Of the headers beside the chain, the oldest gives way to one more; and all go once
	/// they're after another tip than ours.
	#[test]
	fn headers_beside_the_chain_are_few() {
		let mut net = longer_withheld("keeper-few", 3);
		net.run(|net| net.nodes[1].keeper.world.stalled);
		let node = &mut net.nodes[1];
		let tip = *node.keeper.tip();
		let of = |n: u8| Header {
			height: 3,
			before: tip.id(),
			nonce: [n; 32],
			..Header::default()
		};
		let ids = |node: &Node| -> Vec<u8> {
			let live = node.keeper.world.beside.iter().filter(|b| b.live);
			live.map(|b| b.header.nonce[0]).collect()
		};
		let add = |node: &mut Node, n: u8| {
			(node.keeper.world).add_beside(of(n), &mut node.keeper.fetch);
		};
		for n in 0..BESIDE as u8 {
			add(node, n);
			add(node, n);
		}
		node.poll((net.now, now()));
		assert_eq!(ids(node), [0, 1, 2, 3]);
		assert!(node.keeper.fetch.wanted(&of(0).id()));
		// (More than one may be told of before it's polled.)
		add(node, 8);
		add(node, 9);
		node.poll((net.now, now()));
		assert_eq!(ids(node), [8, 9, 2, 3]);
		for (n, wanted) in [(0, false), (1, false), (2, true), (8, true), (9, true)] {
			assert_eq!(node.keeper.fetch.wanted(&of(n).id()), wanted, "{n}");
		}
		node.mine(1);
		node.poll((net.now, now()));
		assert!(ids(node).is_empty() && !node.keeper.fetch.wanted(&of(9).id()));
	}

	/// Nodes connected at random, each with a disk as slow as it happens to be, and
	/// mining at random: so blocks come while others are applied, and chains part and
	/// are gone over to. In the end they're all on one.
	fn round(seed: u64) {
		let mut rng = FuzzRng::new(seed);
		let count = 3 + rng.below(2);
		let mut nodes: Vec<_> = (0..count)
			.map(|n| Node::new(&format!("keeper-round-{seed}-{n}")))
			.collect();
		let slow = |rng: &mut FuzzRng| match rng.below(4) {
			0 => None,
			1 => Some(20 * fetch::MILLI),
			2 => Some(SECOND / 2),
			_ => Some(SLOW),
		};
		// Each has a wallet, which any may mine to.
		let of = |n: usize| [20 + n as u8; 32];
		for (n, node) in nodes.iter_mut().enumerate() {
			node.slow = slow(&mut rng);
			let path = node.dir.join(wallet::FILE);
			given(
				node,
				Wallet::new(&path, &MAIN, vec![0; 17], vec![of(n)], [6; 32]),
			);
		}
		let mut net = Net::new(nodes);
		// In a row, so all are, and a few more.
		for n in 1..count {
			net.connect(n - 1, n);
		}
		if rng.one_in(2) {
			net.connect(0, count - 1);
		}
		let mut told = vec![Work::default(); count];
		for _ in 0..4 + rng.below(12) {
			let n = rng.below(count);
			let node = &mut net.nodes[n];
			if node.keeper.mines() {
				let ids = node.mine_to(1, of(rng.below(count)));
				if rng.one_in(6) {
					net.withheld.extend(ids);
				}
			}
			// Some give nothing for a while, though they tell of what they have.
			if rng.one_in(6) {
				net.mute.push(rng.below(count));
			}
			if rng.one_in(6) {
				net.mute.clear();
				net.withheld.clear();
			}
			if rng.one_in(4) {
				net.nodes[n].slow = slow(&mut rng);
			}
			if rng.one_in(4) {
				let sent = &mut net.nodes[n].sent;
				sent.stuck = !sent.stuck;
			}
			if rng.one_in(4) {
				net.nodes[n].behind ^= true;
			}
			let steps = [3, 30, 300, 2_000][rng.below(4)];
			for _ in 0..steps {
				net.step();
				for (node, told) in net.nodes.iter_mut().zip(&mut told) {
					checked(node, told);
				}
			}
		}
		// Whatever's told of that isn't given, each mines on, after a minute at most.
		if !net.mute.is_empty() || !net.withheld.is_empty() {
			let quiet = net.now + 3 * STALL;
			while net.now < quiet {
				// (Little changes by now: looked at every so often.)
				(0..50).for_each(|_| net.step());
				for (node, told) in net.nodes.iter_mut().zip(&mut told) {
					checked(node, told);
				}
			}
			for (n, node) in net.nodes.iter().enumerate() {
				assert!(node.keeper.mines(), "{n}: {:?}", node.sent.lines);
			}
			net.mute.clear();
			net.withheld.clear();
		}
		// Two chains of the same work may be left: the next block says.
		let done = |net: &Net| (net.nodes.iter()).all(|n| !n.keeper.syncing());
		net.run(done);
		let most = (0..count).max_by_key(|&n| net.nodes[n].keeper.world.known.work());
		let most = most.unwrap();
		net.nodes[most].mine(1);
		net.run(|net| (0..count).all(|n| net.synced(n, most)));
		for node in &net.nodes {
			assert_eq!(node.chain(), net.nodes[most].chain());
			assert!(node.sent.bans.is_empty(), "{:?}", node.sent.lines);
			let world = &node.keeper.world;
			assert_eq!(world.tip.header, *world.known.tip());
			assert!(!world.held.iter().any(|held| held.live));
			assert_eq!((world.doing, world.undone), (None, 0));
		}
		// Each wallet has what's its own, whenever it followed.
		for (n, node) in net.nodes.iter_mut().enumerate() {
			node.follow(now());
			has_its_own(node, of(n));
		}
		// Nor was any block asked for again and again.
		let blocks: usize = net.nodes.iter().map(|node| node.sent.lines.len()).sum();
		assert!(net.asks < 10 * blocks, "{} asks for {blocks}", net.asks);
	}

	/// Nodes that mine many blocks at once, and lose each other for a while: so one's far
	/// behind another, and takes the state at a point, which goes on meanwhile, or is
	/// another chain's. Their disks are as slow as they happen to be. In the end they have
	/// one state, and its file is whole. How many times one was taken.
	fn round_of_states(seed: u64) -> usize {
		let mut rng = FuzzRng::new(seed);
		let count = 2 + rng.below(2);
		let written = rng.one_in(2);
		let mut nodes: Vec<_> = (0..count)
			.map(|n| {
				let name = format!("keeper-states-{seed}-{n}");
				Node::first(&name, MANY, n == 0 || written)
			})
			.collect();
		let slow = |rng: &mut FuzzRng| match rng.below(4) {
			0 => None,
			1 => Some(20 * fetch::MILLI),
			2 => Some(SECOND / 4),
			_ => Some(SECOND),
		};
		let of = |n: usize| [20 + n as u8; 32];
		for (n, node) in nodes.iter_mut().enumerate() {
			node.slow = slow(&mut rng);
			let path = node.dir.join(wallet::FILE);
			given(
				node,
				Wallet::new(&path, &MAIN, vec![0; 17], vec![of(n)], [6; 32]),
			);
		}
		// (Long enough for those that have only the root of the first state.)
		let was = nodes[0].slow.take();
		nodes[0].mine_to(9, of(0));
		nodes[0].slow = was;
		let mut net = Net::new(nodes);
		let pairs: Vec<_> = (0..count)
			.flat_map(|a| (0..a).map(move |b| (b, a)))
			.collect();
		let mut on = vec![false; pairs.len()];
		let mut told = vec![Work::default(); count];
		let taken = |node: &Node| {
			let lines = node.sent.lines.iter();
			lines
				.filter(|line| line.starts_with("Took the state at "))
				.count()
		};
		let mut took = vec![0; count];
		// What `sync.dat` has while a state's swapped in along it.
		let mut along: Vec<Option<Vec<u8>>> = vec![None; count];
		for _ in 0..3 + rng.below(6) {
			let pair = rng.below(pairs.len());
			let (a, b) = pairs[pair];
			on[pair] = match on[pair] {
				true => {
					net.nodes[a].disconnect(b);
					net.nodes[b].disconnect(a);
					false
				}
				false => {
					net.connect(a, b);
					true
				}
			};
			let n = rng.below(count);
			let node = &mut net.nodes[n];
			// (All of what's mined at once is applied at once.)
			if node.keeper.mines() && !node.keeper.is_applying() {
				let was = node.slow.take();
				node.mine_to(1 + rng.below(14) as u32, of(rng.below(count)));
				node.slow = was;
			}
			if rng.one_in(4) {
				net.nodes[n].slow = slow(&mut rng);
			}
			if rng.one_in(4) {
				net.nodes[n].behind ^= true;
			}
			let steps = [3, 30, 300, 3_000][rng.below(4)];
			for _ in 0..steps {
				net.step();
				for (n, node) in net.nodes.iter_mut().enumerate() {
					// (Gone over to another chain by its state, it's at the point, which may
					// be of less work than ours was, till the blocks after it are in.)
					if taken(node) > took[n] {
						(took[n], told[n]) = (taken(node), Work::default());
					}
					checked(node, &mut told[n]);
					if !node.keeper.world.taking.is_swapping() {
						along[n] = None;
						continue;
					}
					let has = fs::read(node.dir.join(sync_file::SYNC_FILE)).unwrap();
					assert_eq!(*along[n].get_or_insert_with(|| has.clone()), has);
				}
			}
		}
		for (&(a, b), on) in pairs.iter().zip(&on) {
			if !on {
				net.connect(a, b);
			}
		}
		let done = |net: &Net| (net.nodes.iter()).all(|n| !n.keeper.syncing());
		net.run(done);
		let most = (0..count).max_by_key(|&n| net.nodes[n].keeper.world.known.work());
		let most = most.unwrap();
		net.run(|net| {
			let keeper = &net.nodes[most].keeper;
			keeper.mines() && !keeper.is_applying()
		});
		// (So there's a point on it, above where any other parts from it.)
		net.nodes[most].slow = None;
		net.nodes[most].mine(9);
		net.run(|net| (0..count).all(|n| net.synced(n, most)));
		net.run(|net| {
			let mut keepers = net.nodes.iter().map(|node| &node.keeper);
			keepers.all(|keeper| !keeper.is_applying() && keeper.store().state().can_take())
		});
		let hash = net.nodes[most].keeper.store().state().hash();
		for (n, node) in net.nodes.iter_mut().enumerate() {
			assert!(node.sent.bans.is_empty(), "{:?}", node.sent.lines);
			let store = node.keeper.world.store.as_mut().unwrap();
			assert_eq!(store.state().hash(), hash);
			assert_eq!(store.state().taking(), None);
			store.state_mut().check(true).unwrap();
			node.follow(now());
			has_its_own(node, of(n));
		}
		net.nodes.iter().map(taken).sum()
	}

	/// The wallet of `node` has what's paid to `address`, whenever it followed.
	fn has_its_own(node: &mut Node, address: [u8; 32]) {
		let mut its = Vec::new();
		let view = node.teller.state_view();
		let each = view.reading().each(0, &mut |(position, output)| {
			if *crate::transaction::address(output) == address {
				its.push((*position, *output));
			}
			true
		});
		each.unwrap();
		drop(view);
		let has = node.wallet().outputs().iter();
		let has: Vec<_> = has.map(|owned| (owned.position, owned.output)).collect();
		assert_eq!(has, its);
	}

	#[test]
	fn nodes_far_behind_take_states_and_agree_in_the_end() {
		let took: usize = (0..10).map(round_of_states).sum();
		assert!(took >= 5, "{took}");
	}

	#[test]
	#[ignore = "fuzz: slow, has its own CI job"]
	#[cfg(not(coverage))]
	fn fuzz_keeper_states() {
		crate::test_support::fuzz("keeper-states", |seed| {
			round_of_states(seed);
		});
	}

	/// What's always so of `node`, which last told of a tip of the work `told`.
	fn checked(node: &mut Node, told: &mut Work) {
		let World {
			store,
			known,
			held,
			doing,
			tip,
			..
		} = &mut node.keeper.world;
		// It never goes back to telling of less.
		assert!(tip.work >= *told && tip.work >= known.work());
		*told = tip.work;
		if let Some(store) = store {
			assert_eq!(*store.tip(), *known.tip());
			assert_eq!(doing, &None);
		}
		if let Some(id) = doing {
			assert!(held.iter().any(|held| held.live && held.id == *id));
		}
		// What's mined is after the last block here, and that's applied: the chain thread
		// has nothing to do then, but free what went of a state.
		let world = &mut node.keeper.world;
		if world.mines {
			assert_eq!(world.here(), world.known.tip().height);
			assert!(world.store.is_some() || (world.tidying && world.doing.is_none()));
			assert!(world.undone == 0 && !world.taking.is_on());
		}
		// Each of the next blocks that isn't here has a room of its own. (Once it's
		// been polled.)
		if node.wake <= node.clock {
			return;
		}
		let world = &mut node.keeper.world;
		let next = world.next_blocks();
		let ids: Vec<_> = next
			.map(|height| world.ours(height).map(|h| h.id()))
			.collect();
		let live = || world.held.iter().filter(|held| held.live);
		let here = |id: &Option<Hash>| live().any(|held| Some(held.id) == *id);
		let away = ids.iter().filter(|id| !here(id)).count();
		assert!(live().count() + away <= world.held.len());
	}

	#[test]
	fn nodes_that_apply_blocks_slowly_agree_in_the_end() {
		// (The last few each found something once.)
		let found = [
			1_000_224,
			2_000_201,
			3_000_229,
			4_000_718,
			3_000_621,
			123_000_000_123,
			930_000_084,
			940_000_206,
		];
		for seed in (0..12).chain(found) {
			round(seed);
		}
	}

	#[test]
	#[ignore = "fuzz: slow, has its own CI job"]
	#[cfg(not(coverage))]
	fn fuzz_keeper() {
		crate::test_support::fuzz("keeper", round);
	}

	/// A block after `a`'s, which is of one block, whose work is done, but which
	/// doesn't do what its header says, as the state after it is another: its header,
	/// its bytes, and where the next output goes after it. (Of the block that `a` mines
	/// next, which it keeps.)
	fn forged(a: &mut Node) -> (Header, Vec<u8>, u64) {
		forged_as(a, |header, _| header.state = [9; 32])
	}

	/// The same, but false as `falsify` has it: it's given the header, and where the
	/// next output goes, as the header is to state it.
	fn forged_as(
		a: &mut Node,
		falsify: impl FnOnce(&mut Header, &mut u64),
	) -> (Header, Vec<u8>, u64) {
		a.mine(1);
		let mut bytes = vec![0; block_bytes::MOST];
		let store = a.keeper.world.store.as_mut().unwrap();
		let len = store.block(2, &mut bytes).unwrap().unwrap().len();
		bytes.truncate(len);
		// It states what it says, and the work is done again.
		let before = a.chain()[1];
		let mut header = Header::from_bytes(bytes[..crate::header::BYTES].try_into().unwrap());
		let mut next = a.keeper.store().state().next_position();
		falsify(&mut header, &mut next);
		state_and_work(&mut header, next, (&a.rules, &before));
		bytes[..crate::header::BYTES].copy_from_slice(&header.to_bytes());
		(header, bytes, next)
	}

	/// `b` has `chain`, after its tip, for its own; and `block` of it came whole:
	/// whether that holds.
	fn came(b: &mut Node, chain: &[Header], block: (&Hash, &[u8])) -> bool {
		let world = &mut b.keeper.world;
		if world.sync.tip().is_none() {
			let (mut work, mut before) = (world.known.work(), *world.known.tip());
			for header in chain {
				work = work.with(&world.known.adds(&before));
				world.sync.extend(header, work).unwrap();
				before = *header;
			}
		}
		let mut acting = Acting {
			world,
			out: &mut b.sent,
		};
		fetch::Net::whole(&mut acting, block.0, block.1)
	}

	/// What header sync makes of a `TIP` of `header` told to `b`, which says where the
	/// next output goes, `next`.
	fn told_of(b: &mut Node, header: Header, next: u64) -> Told {
		let tip = Tip {
			header,
			len: 1_000,
			next,
			work: u64::MAX,
			hashes: &[],
		};
		let world = &mut b.keeper.world;
		world.with_ours(|headers, ours| headers.tip(1, &tip, now(), ours))
	}

	/// A block may state that the chain comes to where it doesn't, with a proof that it
	/// does: of a block of more outputs, say, whose header has another's body. It costs
	/// a block's work. It's found as it comes, or if one before it is yet to come, once
	/// that has: it isn't passed on, and its header isn't waited for any more.
	#[test]
	fn a_block_that_states_what_isnt_so_is_refused_and_never_passed_on() {
		let mut a = Node::new("keeper-states-a");
		a.mine(1);
		let mut nodes = vec![a];
		nodes.extend((1..=3).map(|n| Node::new(&format!("keeper-states-{n}"))));
		let mut net = Net::new(nodes);
		(1..=3).for_each(|n| net.connect(0, n));
		net.run(|net| (1..=3).all(|n| net.synced(n, 0)));
		let (header, bytes, next) = forged_as(&mut net.nodes[0], |_, next| *next += 1);
		let id = header.id();
		let b = &mut net.nodes[1];
		assert!(!came(b, &[header], (&id, &bytes)));
		let lets_go = |b: &mut Node, header: &Header, next: u64, height: u32| {
			let line = format!("Refused block {} ", header.height);
			assert!(b.logged(&line), "{:?}", b.sent.lines);
			let world = &mut b.keeper.world;
			assert_eq!((world.sync.tip(), world.store.is_some()), (None, true));
			assert_eq!(world.tip.header, *world.known.tip());
			assert_eq!(world.tip.header.height, height);
			let mut reads = b.keeper.reads().unwrap().store;
			assert!(!reads.has_block(header.height, &header.id()).unwrap());
			assert_eq!(told_of(b, *header, next), Told::Known);
		};
		lets_go(b, &header, next, 1);
		// The same, of a block that comes before the one it goes on from.
		let mut second = vec![0; block_bytes::MOST];
		let a = &mut net.nodes[0];
		let (before, rules) = (a.chain()[2], a.rules);
		let store = a.keeper.world.store.as_mut().unwrap();
		let len = store.block(2, &mut second).unwrap().unwrap().len();
		second.truncate(len);
		let mut third = Header {
			height: 3,
			before: before.id(),
			time: before.time + 1,
			..header
		};
		state_and_work(&mut third, next + 1, (&rules, &before));
		let mut bytes = bytes;
		bytes[..crate::header::BYTES].copy_from_slice(&third.to_bytes());
		let c = &mut net.nodes[2];
		let chain = [before, third];
		assert!(came(c, &chain, (&third.id(), &bytes)));
		assert!(came(c, &chain, (&before.id(), &second)));
		// (What goes before it is passed on.)
		assert_eq!(c.keeper.world.tip.header, before);
		c.apply((0, now()));
		assert_eq!(*c.keeper.tip(), before);
		assert!(c.logged("Took block 2 "));
		c.wake = 0;
		let c = &mut net.nodes[2];
		c.poll((0, now()));
		c.apply((0, now()));
		lets_go(c, &third, next + 1, 2);
		// Or it comes as that one is applied: which is no longer of a chain that's
		// synced, but goes on.
		let d = &mut net.nodes[3];
		d.pool_at_tip();
		assert!(came(d, &chain, (&before.id(), &second)));
		assert!(!came(d, &chain, (&third.id(), &bytes)));
		assert!(d.keeper.is_applying() && !d.keeper.syncing());
		d.keeper.world.after().unwrap();
		// (There's no job for the miner till it's done.)
		d.keeper.world.look();
		assert!(!d.keeper.mines() && d.keeper.may_post());
		d.apply((0, now()));
		lets_go(d, &third, next + 1, 2);
		d.pool_at_tip();
		assert!(d.keeper.may_post() && d.job(&mut Job::new()));
	}

	#[test]
	fn a_block_that_doesnt_do_what_its_header_says_is_refused_and_its_chain_let_go() {
		// Its proof holds, as a miner's can, since a proof states how far
		// the chain comes and not the body: but the state after it isn't
		// the one its header says. Every copy is the same, so nobody is
		// banned; the chain through it is refused, and the node goes on.
		let mut a = Node::new("keeper-false-change");
		a.mine(1);
		let mut net = Net::new(vec![a, Node::new("keeper-takes-false")]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		let (header, bytes, next) = forged(&mut net.nodes[0]);
		// With another on it.
		let mut top = Header {
			height: 3,
			before: header.id(),
			time: header.time + 1,
			..header
		};
		state_and_work(&mut top, next, (&net.nodes[0].rules, &header));
		let b = &mut net.nodes[1];
		assert!(came(b, &[header, top], (&header.id(), &bytes)));
		b.apply((0, now()));
		assert_eq!(b.keeper.tip().height, 1);
		assert_eq!(b.keeper.world.sync.tip(), None);
		assert!(b.logged("Refused block 2 "));
		// Told of again, each is known: neither taken as the header after ours, nor
		// its chain synced.
		assert_eq!(told_of(b, header, next), Told::Known);
		assert_eq!(told_of(b, top, next), Told::Known);
		// And the chain that holds is followed.
		net.run(|net| net.synced(1, 0));
		assert_eq!(net.nodes[1].chain(), net.nodes[0].chain());
		assert!(net.nodes[1].sent.bans.is_empty());
	}

	#[test]
	fn an_ask_is_served_only_of_our_challenge() {
		let mut a = Node::new("keeper-asked");
		let link = Link {
			addr: std::net::SocketAddrV4::new(Ipv4Addr::LOCALHOST, 1001),
			ours: challenge(0, 1),
			theirs: challenge(1, 0),
			outbound: true,
			rtt: None,
		};
		a.connect(1, &link);
		let mut ask = packet::GetBlock {
			asked: packet::Asked::Block,
			challenge: [9; 16],
			block: [5; 32],
			height: 1,
			rate: 1_000_000,
			burst: 4,
			runs: [packet::Run::default(); packet::MAX_RUNS],
			len: 1,
		};
		ask.runs[0] = packet::Run { first: 0, count: 1 };
		let mut out = [0; MAX_PACKET_SIZE];
		let answers = |a: &mut Node, ask: &packet::GetBlock, out: &mut [u8; MAX_PACKET_SIZE]| {
			let len = packet::get_block([3; 16], ask, out);
			a.packet(1, &out[..len], (0, now()));
			let no = packet::no_block([3; 16]);
			a.sent.to(1).filter(|packet| *packet == no).count()
		};
		assert_eq!(answers(&mut a, &ask, &mut out), 0);
		ask.challenge = challenge(0, 1);
		assert_eq!(answers(&mut a, &ask, &mut out), 1);
		// What isn't asked of it: let go, and nothing's due soon.
		let at = (0, now());
		let ping = packet::ping(challenge(0, 1), [1; 8]);
		for packet in [&packet::no_block([4; 16])[..], &ping, &[1, 2, 3]] {
			assert!(!a.packet(1, packet, at));
		}
		// Nor of a peer gone.
		a.disconnect(1);
		a.sent.packets.clear();
		assert_eq!(answers(&mut a, &ask, &mut out), 0);
	}

	#[test]
	fn following_allocates_nothing() {
		// Once made, a node syncing a chain and following it, and the one
		// serving it, allocate nothing: from the headers synced, through
		// the blocks fetched and taken, to blocks told of and taken after.
		let key = SecretKey::<Signing>::generate(&mut Rng::new().unwrap());
		let mut a = Node::new("keeper-alloc-a");
		a.mine_to(5, key.public_key().to_bytes());
		let mut b = Node::new("keeper-alloc-b");
		// With a wallet none of it pays.
		with_wallet(&mut b, 1);
		(a.sent.quiet, b.sent.quiet) = (true, true);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		net.nodes[0].mine(1);
		net.run(|net| net.synced(1, 0));
		// A few at once: their headers are synced to a file again, and it goes again.
		net.nodes[0].mine(3);
		net.run(|net| net.synced(1, 0));
		// (And the headers synced, twice, and the wallet's reading the state, as it was
		// given.)
		assert_eq!(net.nodes[1].sent.logged, 12);
		for file in [sync_file::SYNC_FILE, "sync.new", "sync.old"] {
			assert!(!net.nodes[1].dir.join(file).exists(), "{file}");
		}
		// And payments passed on: told of, asked for, sent and taken.
		for at in 0..3 {
			let paying = payment(&net.nodes[0], &key, at, [9; 32], 1_000_000);
			net.nodes[0].offer(&paying, now()).unwrap();
		}
		net.run(|net| net.nodes[1].pool().len() == 3);
		assert_eq!(net.allocations, 0);
	}

	/// Nor do files and stamps, fetched, passed on and let go of in their turn: b follows a,
	/// that mines them, and c has them of b.
	#[test]
	fn following_files_and_stamps_allocates_nothing() {
		let at = |index| Position::new(4, index).unwrap();
		let rule = |at, files| Rule {
			at,
			files,
			keep: 2,
			..DEFAULTS[15]
		};
		let small = Rule {
			max: 100_000,
			..rule(at(2), true)
		};
		let rules = [
			rule(at(0), true),
			rule(at(1), true),
			small,
			rule(BRANCH, false),
		];
		let mut nodes = Vec::new();
		for name in ["a", "b", "c"] {
			let mut node = Node::new(&format!("keeper-alloc-aux-{name}"));
			with_rules(&mut node, (&rules, false));
			node.sent.quiet = true;
			node.sent.packets.reserve(4096);
			nodes.push(node);
		}
		let mut net = Net::new(nodes);
		net.connect(0, 1);
		net.connect(1, 2);
		let mut files = Vec::new();
		for block in 1..=7u8 {
			// (Two files, one of them as the last block's; one that's too large for its rule,
			// whose fetch comes to nothing; and stamps, more than one answer has.)
			let new = holds(
				&mut net.nodes[0],
				&vec![block; 300_000 + usize::from(block)],
			);
			files.push(new);
			let other = files[files.len().saturating_sub(2)];
			let large = holds(&mut net.nodes[0], &vec![100 + block; 200_000]);
			let stamp = |k: u32| {
				let mut value = [block; 32];
				value[..4].copy_from_slice(&k.to_le_bytes());
				(Position::new(16, (15 << 12) | k).unwrap(), value)
			};
			let stamps = (0..3_000).map(stamp);
			let leaves: Vec<_> = [(at(0), new), (at(1), other), (at(2), large)]
				.into_iter()
				.chain(stamps)
				.collect();
			commits_to(&mut net.nodes[0], &leaves);
			net.nodes[0].mine(1);
			let has = |net: &Net, node: usize| {
				let aux = net.nodes[node].keeper.aux().unwrap();
				let id = net.nodes[0].keeper.tip().id();
				let held = aux.kept.held();
				let all = held
					.iter()
					.any(|held| held.id == id && held.leaves == leaves.len());
				all && has_file(net, node, &new) && has_file(net, node, &other)
			};
			let took = net.run(|net| has(net, 1) && has(net, 2));
			assert!(took < 10 * SECOND, "{block}: {took}");
			let then = net.now + SECOND;
			net.run(|net| net.now >= then);
			assert_eq!(net.allocations, 0, "{block}");
			assert!(!has_file(&net, 1, &large) && !has_file(&net, 2, &large));
		}
		// What only the first blocks named is gone, and its bytes.
		for node in [1, 2] {
			let held: Vec<bool> = files
				.iter()
				.map(|file| has_file(&net, node, file))
				.collect();
			assert_eq!(
				held,
				[false, false, false, true, true, true, true],
				"{node}"
			);
			let there = net.nodes[node].dir.join(aux_file::DIR);
			assert_eq!(fs::read_dir(there).unwrap().count(), 2 * 4);
			assert_eq!(net.nodes[node].keeper.aux().unwrap().kept.held().len(), 3);
		}
	}

	#[test]
	fn taking_a_state_allocates_nothing() {
		// From the top through the pieces, the swap and freeing what went,
		// to the blocks after.
		let mut a = Node::spaced("keeper-alloc-state-a", 4);
		a.mine(22);
		let mut b = Node::spaced("keeper-alloc-state-b", 4);
		with_wallet(&mut b, 1);
		(a.sent.quiet, b.sent.quiet) = (true, true);
		let mut net = Net::new(vec![a, b]);
		net.connect(0, 1);
		net.run(|net| net.synced(1, 0));
		net.run(|net| net.nodes[1].keeper.store().state().can_take());
		// The headers synced; taking it, it, the wallet's reading it, and the 6
		// blocks after; and the wallet's reading the first, as it was given.
		assert_eq!(net.nodes[1].sent.logged, 11);
		assert_eq!(net.allocations, 0);
	}
}
