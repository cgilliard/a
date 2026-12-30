//! The threads that serve peers: blocks, batches of headers, the state at a
//! sync point, transactions, and aux leaves and files (`GET_BLOCK` and the
//! like). They answer whatever the chain thread is busy with, as nothing they
//! read is locked while it works. See "Threads" in `docs/protocol.md`.
//!
//! - **The serving thread** takes the asks from a queue of its own, which the
//!   reader puts them in, and sends what's due, by the rules of
//!   [`crate::serve`]. It never waits for a disk: a transaction is in memory,
//!   and what isn't is handed to the disk readers. (To say at once that there's
//!   no such block, it reads the few small pages that say which there are.)
//! - **The disk readers** read what it needs, whole, and give it back by the
//!   same queue. There are a few ([`DISK_READERS`]), so that one that has to
//!   wait for the disk doesn't hold up what's in the OS's memory.
//!
//! Each has a reader of its own of the chain's files ([`crate::store::Reader`]):
//! what it reads is the chain as it was after some block, whatever's being
//! written.
//!
//! A read of the chain that fails stops the chain, as one of the chain thread's
//! does, and this too. One of a leaf or a file is only logged.

use crate::aux_file;
use crate::aux_kept;
use crate::error::Error;
use crate::fetch::Micros;
use crate::links::{Change, LINKS_EVERY, Links, Wire};
use crate::logger::{ERROR_INTERVAL, Throttle};
use crate::packet::{self, Asked, GET_MOST, Type};
use crate::page_file::Disk;
use crate::panic_log::named_thread;
use crate::peers::Link;
use crate::pool::Texts;
use crate::serve::{self, Host, Out, Read, Serve, What, host_of};
use crate::store;
use std::fs::File;
use std::net::{SocketAddr, SocketAddrV4};
use std::sync::mpsc::{Receiver, RecvTimeoutError, SyncSender, TrySendError, sync_channel};
use std::sync::{Arc, Mutex, Weak};
use std::thread;
use std::time::{Duration, Instant};

/// Asks that can wait for the serving thread: about 180 bytes each.
pub const QUEUE: usize = 2048;
/// Threads that read from the disk what's served.
pub const DISK_READERS: usize = 4;
/// Messages taken between looks at what's due.
const BATCH: usize = 64;

/// How much is served at once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sizes {
	/// Hosts sent one resource at once; and blocks held to be sent, each a room
	/// of 2 MB (8 in a node).
	pub at_once: usize,
	/// What's sent in all, in bytes a second (`--serve-rate`), if it's held
	/// to a rate.
	pub rate: Option<u64>,
	pub disk_readers: usize,
}

/// What a thread reads all that's served by.
pub struct Reads<D: Disk> {
	pub store: store::Reader<D>,
	pub texts: Texts,
	/// The aux leaves and files, if the node keeps them.
	pub aux: Option<(aux_kept::Reader, aux_file::Reader)>,
}

impl<D: Disk> Reads<D> {
	/// Whether there's what `what` names, now.
	pub fn has(&mut self, what: &What) -> Result<bool, Error> {
		match what.asked {
			Asked::Block => self.store.has_block(what.height, &what.id),
			Asked::Headers => Ok(self.store.has_batch(&what.id, what.height)),
			Asked::State(unit) => self.store.has_unit(&what.id, unit),
			Asked::Tx => Ok(self.texts.has(&what.id)),
			Asked::Leaves(at) => {
				Ok((self.aux.as_ref()).is_some_and(|(leaves, _)| leaves.serves(&what.id, at)))
			}
			Asked::File(part) => {
				Ok((self.aux.as_ref()).is_some_and(|(_, files)| files.serves(&what.id, part)))
			}
		}
	}

	/// Reads what `read` names. An error is the chain's; one of a leaf or a file
	/// is given beside it, as if it weren't there.
	pub fn read(&mut self, mut read: Read) -> Result<(Read, Option<Error>), Error> {
		let (what, bytes) = (read.what, &mut read.bytes[..]);
		let mut trouble = None;
		read.len = match what.asked {
			Asked::Block => self.store.block(what.height, &what.id, bytes)?,
			Asked::Headers => self.store.batch(&what.id, what.height, bytes)?,
			Asked::State(unit) => self.store.unit(&what.id, unit, bytes)?,
			Asked::Tx => self.texts.read(&what.id, bytes),
			Asked::Leaves(_) | Asked::File(_) => {
				let read = self
					.aux
					.as_ref()
					.map_or(Ok(None), |(leaves, files)| match what.asked {
						Asked::Leaves(at) => leaves.answer(&what.id, at, bytes),
						Asked::File(part) => files.answer(&what.id, part, bytes),
						_ => Ok(None),
					});
				read.unwrap_or_else(|e| {
					trouble = Some(e);
					None
				})
			}
		};
		Ok((read, trouble))
	}
}

/// What the serving thread does, without the threads: it's told of peers as
/// they come and go, and of what they ask.
pub struct Serving {
	serve: Serve,
	/// Each peer's host, and our challenge to it, which its asks have.
	peers: Vec<Option<(Host, [u8; 16])>>,
}

impl Serving {
	/// Room for `peers` peers. Allocates: made once.
	pub fn new(peers: usize, sizes: &Sizes) -> Self {
		let serving = serve::Sizes {
			hosts: peers,
			jobs_each: serve::JOBS_EACH,
			at_once: sizes.at_once,
		};
		Self {
			serve: Serve::new(serving, sizes.rate),
			peers: vec![None; peers],
		}
	}

	pub fn connect(&mut self, peer: usize, link: &Link, host: Host) {
		self.peers[peer] = Some((host, link.ours));
	}

	pub fn disconnect(&mut self, peer: usize) {
		if self.peers[peer].take().is_some() {
			self.serve.disconnect(peer);
		}
	}

	/// The packet `bytes` from `peer`, at `now`: let go of if it isn't an ask, or
	/// not of us. What isn't there is answered at once, and the rest by
	/// [`Serving::poll`].
	pub fn packet(
		&mut self,
		peer: usize,
		bytes: &[u8],
		now: Micros,
		source: &mut impl serve::Source,
		out: &mut impl Out,
	) -> Result<(), Error> {
		let (Some((host, ours)), Ok(header)) = (self.peers[peer], packet::Header::parse(bytes))
		else {
			return Ok(());
		};
		match packet::read_get_block(bytes) {
			Some(ask) if ask.challenge == ours => {
				(self.serve).ask((peer, host), header.id, &ask, now, source, out)
			}
			_ => Ok(()),
		}
	}

	/// See [`Serve::came`].
	pub fn came(&mut self, read: Read, now: Micros, out: &mut impl Out) {
		self.serve.came(read, now, out);
	}

	/// Sends what's due at `now`: when something is next, if anything waits for
	/// a time to come.
	pub fn poll(
		&mut self,
		now: Micros,
		source: &mut impl serve::Source,
		out: &mut impl Out,
	) -> Result<Option<Micros>, Error> {
		self.serve.poll(now, source, out)?;
		Ok(self.serve.wake())
	}
}

/// What the serving thread is handed.
#[allow(clippy::large_enum_variant)]
enum Message {
	/// An ask, from a peer that was connected as it came.
	Ask(Inbound),
	/// What was to be read, which is; and what went wrong with a leaf or a file.
	Read(Read, Option<Error>),
	/// The chain can't be read.
	Failed(Error),
}

/// An ask: the first `len` bytes.
struct Inbound {
	from: SocketAddrV4,
	len: u8,
	bytes: [u8; GET_MOST],
}

const _: () = assert!(GET_MOST <= u8::MAX as usize);

/// The reader's end of the queue to the serving thread, which ends with the last
/// of these.
#[derive(Clone)]
pub struct Queue(Arc<SyncSender<Message>>);

/// The other end, for the serving thread.
pub struct Asks {
	messages: Receiver<Message>,
	/// The disk readers' way back. They don't keep the thread going.
	back: Weak<SyncSender<Message>>,
}

/// The queue to the serving thread, whose slots are made here, and its other
/// end.
pub fn queue() -> (Queue, Asks) {
	let (send, messages) = sync_channel(QUEUE);
	let send = Arc::new(send);
	let back = Arc::downgrade(&send);
	(Queue(send), Asks { messages, back })
}

impl Queue {
	/// Whether packets of the type `kind` go here.
	pub fn takes(kind: Type) -> bool {
		matches!(
			kind,
			Type::GetBlock
				| Type::GetHeaders
				| Type::GetState
				| Type::GetTx
				| Type::GetLeaves
				| Type::GetFile
		)
	}

	/// Hands over the ask `packet` from `from`, if there's room: whether there
	/// was, or why not.
	pub fn ask(&self, packet: &[u8], from: SocketAddrV4) -> Result<(), &'static str> {
		if packet.len() > GET_MOST {
			return Err("longer than any ask");
		}
		let mut bytes = [0; GET_MOST];
		bytes[..packet.len()].copy_from_slice(packet);
		let len = packet.len() as u8;
		match self.0.try_send(Message::Ask(Inbound { from, len, bytes })) {
			Ok(()) => Ok(()),
			Err(TrySendError::Full(_)) => Err("the queue of asks is full"),
			Err(TrySendError::Disconnected(_)) => Err("serving has stopped"),
		}
	}
}

/// What the serving thread reads by: what's in memory itself, and the rest by
/// the disk readers.
struct Source {
	reads: Reads<File>,
	disk: SyncSender<Read>,
}

impl serve::Source for Source {
	fn has(&mut self, what: &What) -> Result<bool, Error> {
		self.reads.has(what)
	}

	fn read(&mut self, read: Read) -> Result<Option<Read>, Error> {
		if read.what.asked == Asked::Tx {
			return self.reads.read(read).map(|(read, _)| Some(read));
		}
		// There's room for all there can be. (If the readers are gone, the
		// program is ending.)
		let _ = self.disk.try_send(read);
		Ok(None)
	}
}

/// Everything the serving thread needs, until it starts.
pub struct Parts {
	pub asks: Asks,
	pub sizes: Sizes,
	/// Room for as many peers as this has.
	pub peers: usize,
	pub links: Links,
	pub wire: Wire,
	/// What the serving thread reads by, and then each disk reader:
	/// `sizes.disk_readers` of them.
	pub reads: Reads<File>,
	pub disk: Vec<Reads<File>>,
}

/// Starts the serving thread and its disk readers. They run until every end of
/// the queue is gone; or until the chain can't be read, which is told to
/// `failed`.
pub fn spawn(parts: Parts, failed: impl FnOnce(Error) + Send + 'static) -> thread::JoinHandle<()> {
	let mut serving = Serving::new(parts.peers, &parts.sizes);
	let rooms = serving.serve.rooms();
	let (send, jobs) = sync_channel(rooms);
	let jobs = Arc::new(Mutex::new(jobs));
	let readers: Vec<_> = (parts.disk.into_iter())
		.map(|reads| {
			let (jobs, back) = (Arc::clone(&jobs), Weak::clone(&parts.asks.back));
			named_thread("disk reader", move || read_disk(reads, &jobs, &back))
		})
		.collect();
	named_thread("serving", move || {
		let mut source = Source {
			reads: parts.reads,
			disk: send,
		};
		let (mut links, mut wire) = (parts.links, parts.wire);
		let ended = run(
			&mut serving,
			&parts.asks.messages,
			&mut source,
			&mut links,
			&mut wire,
		);
		// The readers end with this, and are waited for: so their files are closed.
		drop((source, parts.asks));
		for reader in readers {
			let _ = reader.join();
		}
		if let Err(error) = ended {
			failed(error);
		}
	})
}

/// A disk reader: one read after another, of those `jobs` has, given back by
/// `back`.
fn read_disk(
	mut reads: Reads<File>,
	jobs: &Mutex<Receiver<Read>>,
	back: &Weak<SyncSender<Message>>,
) {
	loop {
		// Whoever has the lock waits for the next, and the others for the lock.
		let job = jobs.lock().unwrap().recv();
		let Ok(job) = job else {
			return;
		};
		let message = match reads.read(job) {
			Ok((read, trouble)) => Message::Read(read, trouble),
			Err(e) => Message::Failed(e),
		};
		let Some(back) = back.upgrade() else {
			return;
		};
		if back.send(message).is_err() {
			return;
		}
	}
}

/// The serving thread's loop: `Ok` once every end of the queue is gone.
fn run(
	serving: &mut Serving,
	messages: &Receiver<Message>,
	source: &mut Source,
	links: &mut Links,
	wire: &mut Wire,
) -> Result<(), Error> {
	let started = Instant::now();
	let clock = || started.elapsed().as_micros() as Micros;
	let mut troubles = Throttle::new(ERROR_INTERVAL);
	let mut wake = None;
	loop {
		let until = wake.unwrap_or(Micros::MAX).min(links.next());
		let wait = Duration::from_micros(until.saturating_sub(clock())).min(LINKS_EVERY);
		let mut next = match messages.recv_timeout(wait) {
			Ok(message) => Some(message),
			Err(RecvTimeoutError::Timeout) => None,
			Err(RecvTimeoutError::Disconnected) => return Ok(()),
		};
		let now = clock();
		links.look(now, |change| apply(&change, serving, wire));
		let mut taken = 0;
		while let Some(message) = next.take() {
			match message {
				Message::Ask(ask) => {
					let change = |change: Change| apply(&change, serving, wire);
					if let Some(peer) = links.slot(&ask.from, now, change) {
						let bytes = &ask.bytes[..usize::from(ask.len)];
						serving.packet(peer, bytes, now, source, wire)?;
					}
				}
				Message::Read(read, trouble) => {
					serving.came(read, now, wire);
					if let Some(e) = trouble
						&& let Some(held_back) = troubles.check(Instant::now())
					{
						wire.logger.log(format_args!("{}{held_back}", Trouble(e)));
					}
				}
				Message::Failed(error) => return Err(error),
			}
			taken += 1;
			// So many at the most, before what's due.
			if taken < BATCH {
				next = messages.try_recv().ok();
			}
		}
		wake = serving.poll(now, source, wire)?;
	}
}

/// `change`, told to `serving`, and where `wire` sends to each slot.
fn apply(change: &Change, serving: &mut Serving, wire: &mut Wire) {
	wire.change(change);
	match change {
		Change::Gone(slot) => serving.disconnect(*slot),
		Change::New(slot, link) => {
			serving.connect(*slot, link, host_of(&SocketAddr::V4(link.addr)));
		}
	}
}

/// What went wrong as an aux leaf or a file was read, as it's logged.
pub(crate) struct Trouble(pub Error);

impl std::fmt::Display for Trouble {
	fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
		write!(f, "Aux leaves or files, to serve: {}", self.0)
	}
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::logger::{LogConfig, Logger};
	use crate::packet::{GetBlock, MAX_PACKET_SIZE, MAX_RUNS, Run};
	use crate::peers::{Cookie, Peers};
	use crate::store::tests as stored;
	use crate::test_support::{HUNG, temp_dir};
	use std::net::{Ipv4Addr, UdpSocket};
	use std::path::PathBuf;
	use std::sync::mpsc::channel;

	/// All that's served, read as it's asked for, with no threads.
	pub(crate) struct AtOnce {
		pub reads: Reads<File>,
		/// What went wrong with a leaf or a file.
		pub trouble: Option<Error>,
	}

	impl AtOnce {
		pub fn new(reads: Reads<File>) -> Self {
			let trouble = None;
			Self { reads, trouble }
		}

		/// What `store` has, and nothing else.
		pub fn of_store(store: &store::Store<File>) -> Self {
			let rules = crate::pool::Rules::DEFAULT;
			let pool = crate::pool::Pool::<crate::keeper::Signing>::new(
				crate::network::MAIN,
				rules,
				1 << 20,
			);
			Self::new(Reads {
				store: store.file_reader().unwrap(),
				texts: pool.texts(),
				aux: None,
			})
		}
	}

	impl serve::Source for AtOnce {
		fn has(&mut self, what: &What) -> Result<bool, Error> {
			self.reads.has(what)
		}

		fn read(&mut self, read: Read) -> Result<Option<Read>, Error> {
			let (read, trouble) = self.reads.read(read)?;
			self.trouble = trouble.or(self.trouble.take());
			Ok(Some(read))
		}
	}
	/// A peer connected to a node, over real sockets, and what the node needs of
	/// it: its table of peers, and the socket it sends by.
	pub(crate) struct Asker {
		socket: UdpSocket,
		pub table: Arc<Mutex<Peers>>,
		pub ours: UdpSocket,
	}

	impl Asker {
		/// Our challenge to it.
		pub const OURS: [u8; 16] = [8; 16];

		pub fn new() -> Self {
			let [socket, ours] = [(); 2].map(|()| UdpSocket::bind("127.0.0.1:0").unwrap());
			socket.set_read_timeout(Some(HUNG)).unwrap();
			let stats = Arc::new(crate::stats::Counters::default());
			let limits = crate::config::NodeConfig::default().peer_limits();
			let table = Peers::new(limits, std::iter::empty(), Instant::now(), &stats);
			let table = Arc::new(Mutex::new(table));
			let asker = Self {
				socket,
				table,
				ours,
			};
			asker.join();
			asker
		}

		/// It introduces itself, and is connected.
		pub fn join(&self) {
			let (from, now) = (self.address(), Instant::now());
			let mut table = self.table.lock().unwrap();
			table.on_hello(from, [7; 16], Self::OURS, Cookie::Echoed(true), now);
			assert!(table.is_connected(&from));
		}

		/// It says goodbye.
		pub fn leave(&self) {
			let mut table = self.table.lock().unwrap();
			table
				.on_goodbye(&self.address(), Self::OURS, Instant::now())
				.unwrap();
			assert!(!table.is_connected(&self.address()));
		}

		pub fn address(&self) -> SocketAddrV4 {
			local(&self.socket)
		}

		/// The next packet it's sent.
		pub fn next(&self) -> Vec<u8> {
			let mut packet = vec![0; MAX_PACKET_SIZE];
			let len = self.socket.recv(&mut packet).expect("an answer");
			packet.truncate(len);
			packet
		}
	}

	fn local(socket: &UdpSocket) -> SocketAddrV4 {
		match socket.local_addr().unwrap() {
			SocketAddr::V4(addr) => addr,
			other => panic!("{other}"),
		}
	}

	/// The packet that asks for the first part of `what`, under the id `id`.
	pub(crate) fn asking(what: &What, id: u8, challenge: [u8; 16]) -> Vec<u8> {
		asking_parts(what, id, challenge, 1)
	}

	/// The packet that asks for the first `parts` of `what`, one at a time.
	fn asking_parts(what: &What, id: u8, challenge: [u8; 16], parts: u16) -> Vec<u8> {
		let mut runs = [Run { first: 0, count: 0 }; MAX_RUNS];
		runs[0].count = parts;
		let ask = GetBlock {
			asked: what.asked,
			challenge,
			block: what.id,
			height: what.height,
			rate: 1_000_000,
			burst: 1,
			runs,
			len: 1,
		};
		let mut out = [0; MAX_PACKET_SIZE];
		let len = packet::get_block([id; 16], &ask, &mut out);
		out[..len].to_vec()
	}

	/// The first part of `bytes` as an answer of the kind `make` makes.
	fn answer(
		make: fn([u8; 16], &[u8], u16, &mut [u8; MAX_PACKET_SIZE]) -> usize,
		id: u8,
		bytes: &[u8],
	) -> Vec<u8> {
		let mut out = [0; MAX_PACKET_SIZE];
		let len = make([id; 16], bytes, 0, &mut out);
		out[..len].to_vec()
	}

	/// What the test chain's block at `height` is asked for as.
	pub(crate) fn block_of(chain: &stored::Chain, height: u32) -> What {
		What {
			asked: Asked::Block,
			id: chain.headers[height as usize].id(),
			height,
		}
	}

	/// A chain of a few blocks in a directory named for `name`, a peer, and the
	/// serving threads, which can't be told of anything but by their queue.
	struct Served {
		dir: PathBuf,
		store: store::Store<File>,
		chain: stored::Chain,
		asker: Asker,
		queue: Queue,
		running: thread::JoinHandle<()>,
		/// What stopped them.
		failed: Receiver<Error>,
	}

	impl Served {
		fn new(name: &str, blocks: usize, texts: Texts) -> Self {
			let dir = temp_dir(name);
			let mut store =
				store::open_reorging(&dir, &stored::first(), &stored::rules(), 3).unwrap();
			let mut chain = stored::Chain::new();
			for _ in 0..blocks {
				chain.extend(&mut store, 0).unwrap();
			}
			let asker = Asker::new();
			let reads = || Reads {
				store: store.file_reader().unwrap(),
				texts: texts.clone(),
				aux: None,
			};
			let logger = Logger::without_stderr(LogConfig {
				path: Some(dir.join("main.log")),
				..LogConfig::default()
			});
			let (queue, asks) = queue();
			let (send, failed) = channel();
			let parts = Parts {
				asks,
				sizes: Sizes {
					at_once: 2,
					rate: None,
					disk_readers: 2,
				},
				peers: 2,
				links: Links::new(2, Arc::downgrade(&asker.table)),
				wire: Wire::new(2, asker.ours.try_clone().unwrap(), logger.unwrap(), None),
				reads: reads(),
				disk: vec![reads(), reads()],
			};
			let running = spawn(parts, move |e| send.send(e).unwrap());
			Self {
				dir,
				store,
				chain,
				asker,
				queue,
				running,
				failed,
			}
		}

		fn ask(&self, what: &What, id: u8) {
			let packet = asking(what, id, Asker::OURS);
			self.queue.ask(&packet, self.asker.address()).unwrap();
		}

		/// The threads end with the queue: whatever stopped them before.
		fn end(self) -> Option<Error> {
			drop(self.queue);
			self.running.join().unwrap();
			let failed = self.failed.try_recv().ok();
			drop(self.store);
			std::fs::remove_dir_all(&self.dir).unwrap();
			failed
		}
	}

	#[test]
	fn the_threads_serve_what_s_asked_as_blocks_are_applied() {
		let tx = What {
			asked: Asked::Tx,
			id: [5; 32],
			height: 0,
		};
		let texts = Texts::of(tx.id, &[6; 3000]);
		let mut served = Served::new("serving-asked", 3, texts);
		let (asker, chain) = (&served.asker, &served.chain);
		// What isn't of us, or of a peer, is let go of.
		let other = asking(&tx, 1, [9; 16]);
		served.queue.ask(&other, asker.address()).unwrap();
		let stranger = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 9);
		let good = asking(&tx, 2, Asker::OURS);
		served.queue.ask(&good, stranger).unwrap();
		served
			.queue
			.ask(&good[..good.len() - 1], asker.address())
			.unwrap();
		served.ask(&tx, 3);
		let part = answer(packet::tx_fragment, 3, &[6; 3000]);
		assert_eq!(asker.next(), part);
		served.ask(&block_of(chain, 2), 4);
		let part = answer(packet::block_fragment, 4, &chain.blocks[2]);
		assert_eq!(asker.next(), part);
		let batch = What {
			asked: Asked::Headers,
			id: chain.headers[3].id(),
			height: 0,
		};
		served.ask(&batch, 5);
		let headers: Vec<u8> = (chain.headers[..3].iter())
			.flat_map(|h| h.to_bytes())
			.collect();
		assert_eq!(asker.next(), answer(packet::headers_fragment, 5, &headers));
		// What isn't there, of each kind.
		let state = Asked::State(crate::state_unit::Unit::TOP);
		let absent = [
			(Asked::Block, 9),
			(Asked::Headers, 0),
			(state, 0),
			(Asked::Tx, 0),
			(Asked::Leaves(crate::aux_tree::Position::ROOT), 0),
			(Asked::File(aux_file::Part::ROOT), 0),
		];
		for (n, (asked, height)) in (10..).zip(absent) {
			let id = [n; 32];
			served.ask(&What { asked, id, height }, n);
			assert_eq!(asker.next(), packet::no_block([n; 16]), "{asked:?}");
		}
		// Each block, as it's added.
		for height in 4..20 {
			served.chain.extend(&mut served.store, 0).unwrap();
			served.ask(&block_of(&served.chain, height), height as u8);
			let block = &served.chain.blocks[height as usize];
			let part = answer(packet::block_fragment, height as u8, block);
			assert_eq!(served.asker.next(), part);
		}
		assert!(served.end().is_none());
	}

	/// What was sent, and to whom.
	#[derive(Default)]
	struct Sent(Vec<(usize, Vec<u8>)>);

	impl Out for Sent {
		fn send(&mut self, peer: usize, packet: &[u8]) {
			self.0.push((peer, packet.to_vec()));
		}
	}

	#[test]
	fn who_has_a_slot_after_another_isn_t_sent_what_that_one_asked_for() {
		let served = Served::new("serving-slot", 1, Texts::of([5; 32], &[6; 9]));
		let mut source = AtOnce::of_store(&served.store);
		source.reads.texts = Texts::of([5; 32], &[6; 3000]);
		let sizes = Sizes {
			at_once: 1,
			rate: None,
			disk_readers: 0,
		};
		let mut serving = Serving::new(1, &sizes);
		let mut sent = Sent::default();
		let link = |n: u8| Link {
			addr: SocketAddrV4::new(Ipv4Addr::new(10, 0, 0, n), 3737),
			ours: [n; 16],
			theirs: [n; 16],
			outbound: false,
			rtt: None,
		};
		let what = What {
			asked: Asked::Tx,
			id: [5; 32],
			height: 0,
		};
		let mut connect = |serving: &mut Serving, n: u8| {
			let host = host_of(&SocketAddr::V4(link(n).addr));
			serving.connect(0, &link(n), host);
			let ask = asking_parts(&what, n, [n; 16], 2);
			(serving.packet(0, &ask, 0, &mut source, &mut sent)).unwrap();
			serving.poll(0, &mut source, &mut sent).unwrap()
		};
		// The second part's due later: by then another has the slot.
		assert!(connect(&mut serving, 1).is_some());
		serving.disconnect(0);
		let wake = connect(&mut serving, 2);
		serving.poll(wake.unwrap(), &mut source, &mut sent).unwrap();
		let ids: Vec<u8> = sent.0.iter().map(|(_, packet)| packet[2]).collect();
		assert_eq!(ids, [1, 2, 2]);
		// And one with no peer takes nothing.
		serving.disconnect(0);
		let ask = asking(&what, 3, [2; 16]);
		(serving.packet(0, &ask, 0, &mut source, &mut sent)).unwrap();
		assert_eq!((serving.serve.jobs(), sent.0.len()), (0, 3));
		drop(source);
		assert!(served.end().is_none());
	}

	#[test]
	fn a_chain_that_can_t_be_read_stops_them_and_is_told_of() {
		// The final headers are read by a disk reader, and which blocks there
		// are by the serving thread itself.
		for (file, asked, problem) in [
			(store::HEADERS_FILE, Asked::Headers, "end of file"),
			(store::BLOCKS_FILE, Asked::Block, "blocks.dat': bad page"),
		] {
			let served = Served::new("serving-failed", 20, Texts::of([5; 32], &[6; 9]));
			let path = served.dir.join(file);
			let damaged = File::options().write(true).open(path).unwrap();
			damaged.set_len(0).unwrap();
			let mut what = block_of(&served.chain, 20);
			if asked == Asked::Headers {
				(what.asked, what.height) = (asked, 0);
			}
			served.ask(&what, 1);
			// They stop by themselves.
			let error = served.failed.recv_timeout(HUNG).expect("it to fail");
			assert!(error.to_string().contains(problem), "{error}");
			let gone = served
				.queue
				.ask(&asking(&what, 1, Asker::OURS), served.asker.address());
			assert_eq!(gone, Err("serving has stopped"));
			drop(damaged);
			assert!(served.end().is_none(), "told of twice");
		}
	}

	#[test]
	fn a_leaf_or_a_file_that_can_t_be_read_isn_t_there() {
		// It's told of, but it's not the chain's: so it doesn't stop it.
		let served = Served::new("serving-aux", 1, Texts::of([5; 32], &[6; 9]));
		let mut aux = crate::aux_node::Aux::open(&served.dir, 2, &[]).unwrap();
		let leaves = [crate::aux_tree::Leaf {
			at: crate::aux_tree::Position::new(4, 3).unwrap(),
			value: [1; 32],
		}];
		aux.kept.put_tree((&[7; 32], 5), &leaves).unwrap();
		let mut source = AtOnce::of_store(&served.store);
		source.reads.aux = Some((aux.kept.reader(), aux.files.reader()));
		let what = What {
			asked: Asked::Leaves(crate::aux_tree::Position::ROOT),
			id: [7; 32],
			height: 0,
		};
		let read = |source: &mut AtOnce| {
			assert!(serve::Source::has(source, &what).unwrap());
			let read = Read::of(what, crate::aux_tree::ANSWER_BYTES);
			serve::Source::read(source, read).unwrap().unwrap().len
		};
		assert!(read(&mut source).is_some() && source.trouble.is_none());
		for file in std::fs::read_dir(served.dir.join(aux_kept::DIR)).unwrap() {
			let path = file.unwrap().path();
			if path.is_file() {
				File::options()
					.write(true)
					.open(path)
					.unwrap()
					.set_len(1)
					.unwrap();
			}
		}
		let len = read(&mut source);
		assert_eq!(len, None);
		let trouble = Trouble(source.trouble.take().unwrap()).to_string();
		assert!(
			trouble.starts_with("Aux leaves or files, to serve: "),
			"{trouble}"
		);
		drop((source, aux));
		assert!(served.end().is_none());
	}
}
