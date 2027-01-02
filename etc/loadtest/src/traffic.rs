//! What the hosts of some logs do: when each connects, what it sends then,
//! and what they have between them that the node may ask for.
//!
//! Most is sent as it was. What isn't:
//!
//! - **Each side of a connection makes a number for it,** which what's sent
//!   to it carries. The hosts' are those of the log. The node's is another
//!   each time, so a packet with the logged one has a note of where it is
//!   ([`Do::Send`]).
//! - **What answers the node** isn't sent as it was: the node asks in its own
//!   order, and by other request IDs. It goes to the [`Store`].
//! - **A tip whose blocks aren't in the log** isn't told of. The logged node
//!   didn't fetch them, as another chain had more work by then, but another
//!   node may ask for them, and would wait for what nobody has.
//! - **`HELLO`s, `PING`s and `PONG`s** of a connection depend on the numbers,
//!   and are left to `play`.

use crate::log::{Line, Log, Way};
use crate::measure::Measured;
use std::collections::{HashMap, HashSet};
use std::net::SocketAddrV4;
use std::sync::Arc;
use std::time::Duration;
use tabminer::aux_tree::{Answer, Leaf, Position};
use tabminer::blake3;
use tabminer::block_bytes;
use tabminer::domain::Hash;
use tabminer::header::{self, Header as BlockHeader};
use tabminer::packet::{self, Asked, GetBlock, HEADER_SIZE, Header, NO_ECHO, Type};
use tabminer::state::MAX_CHANGES;
use tabminer::transaction::Transaction;

/// A connection's number, or a request's ID.
pub type Id = [u8; 16];

/// A host that has been silent this long is gone: of two that are connected,
/// each hears from the other every 25 seconds.
const GONE: Duration = Duration::from_secs(60);

/// Something the node tells of, before which nobody asks for it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Told {
	/// This block, or one after it.
	Block(Hash),
	Tx(Hash),
	/// What there is to ask for of this block's leaves here.
	Leaves(Hash, Position),
	/// The file whose hash this is.
	File(Hash),
}

/// What a host does.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Do {
	/// It connects, this being its number.
	Connect(Id),
	/// It sends `packet`, with the node's number put at `number`, if it had
	/// it. One that's an ask of something the node has told of is sent as long
	/// after that as it was, if that's later.
	Send {
		packet: Vec<u8>,
		number: Option<usize>,
		asks: bool,
		needs: Option<(Told, Duration)>,
	},
	/// It says and answers nothing more, until it connects again.
	Leave,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Event {
	/// How long after its log's first line.
	pub at: Duration,
	/// Which host: the hosts of every log are numbered together.
	pub host: usize,
	pub what: Do,
}

/// The hosts of some logs, and all they do.
#[derive(Debug, Default)]
pub struct Traffic {
	pub hosts: usize,
	/// In the order of their times.
	pub events: Vec<Event>,
	pub store: Store,
	/// How the nodes that wrote the logs did.
	pub measured: Measured,
	/// How many connections they ended.
	pub ended: usize,
	/// How many `TIP`s are left out, as their blocks aren't there.
	pub left_out: usize,
	/// The tip a node told of in any log that has the most work.
	pub tip: Option<Tip>,
	/// How long the longest log is.
	pub length: Duration,
	/// The transactions a node had at the end, if there's a host that shows it.
	pub pool: Option<Pool>,
	/// Those that are for hostile hosts to give.
	pub costly: Vec<Vec<u8>>,
}

/// All the transactions a node has, as it tells a host that connects.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Pool {
	/// The host, which connected after the last transaction was told of.
	pub host: usize,
	pub ids: HashSet<Hash>,
	/// Those the tip's block takes, which aren't in `ids`: a node that's still
	/// applying it has them too, and is right to tell of them.
	pub going: HashSet<Hash>,
}

/// A tip a node told of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tip {
	/// The chain's work, rounded: a node only ever goes over to more.
	work: u64,
	pub height: u32,
	pub id: Hash,
}

impl Tip {
	pub fn of(tip: &packet::Tip) -> Self {
		Self {
			work: tip.work,
			height: tip.header.height,
			id: tip.header.id(),
		}
	}

	/// This, or `other` if that has more work.
	pub fn or(self, other: Option<Self>) -> Option<Self> {
		let more = other.filter(|other| other.work > self.work);
		Some(more.unwrap_or(self))
	}
}

/// Where the receiver's number is in a packet of the type `kind`, if it
/// carries it.
fn number_at(kind: Type) -> Option<usize> {
	match kind {
		Type::Ping
		| Type::GetPeers
		| Type::Announce
		| Type::Tip
		| Type::Goodbye
		| Type::Have
		| Type::Follows
		| Type::GetFollowers
		| Type::Followers
		| Type::HaveLeaves => Some(2),
		_ if asks_parts(kind) => Some(HEADER_SIZE),
		_ => None,
	}
}

fn asks_parts(kind: Type) -> bool {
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

/// The block a `GET_BLOCK` is for, or none if it's not one.
pub fn blocks_id(packet: &[u8]) -> Option<Hash> {
	let ask = packet::read_get_block(packet)?;
	(ask.asked == Asked::Block).then_some(ask.block)
}

/// A host of a log, as its lines are gone through.
#[derive(Default)]
struct Host {
	/// Its number in the traffic.
	n: usize,
	/// The numbers of the connection it has, if it has one: its own, and the
	/// node's.
	link: Option<(Id, Id)>,
	/// It has had one.
	connected: bool,
	/// The number it had as the log began, if it was connected then.
	before: Option<Id>,
	/// When it last sent anything.
	last: Duration,
}

impl Traffic {
	/// The hosts of `log` too, all of them others than those of the logs
	/// before.
	pub fn add(&mut self, log: &Log) {
		let Some(began) = log.lines.first().map(|line| line.at) else {
			return;
		};
		let others = self.measured.transactions().0 > 0;
		self.costly.extend_from_slice(&log.costly);
		let mut hosts: HashMap<SocketAddrV4, Host> = HashMap::new();
		// Which numbers connections were made with.
		let mut shook: HashSet<(SocketAddrV4, Id)> = HashSet::new();
		for line in &log.lines {
			let host = hosts.entry(line.host).or_insert_with(|| {
				self.hosts += 1;
				Host {
					n: self.hosts - 1,
					..Host::default()
				}
			});
			let Ok(header) = Header::parse(&line.bytes) else {
				continue;
			};
			match (line.way, header.kind) {
				(Way::Sent, Type::Ping | Type::Tip | Type::Have) => {
					host.before.get_or_insert(header.id);
				}
				(Way::Came, Type::Hello) if echo(&line.bytes).is_some() => {
					shook.insert((line.host, header.id));
				}
				_ => {}
			}
			if let (Type::Tip, Some(tip)) = (header.kind, packet::read_tip(&line.bytes)) {
				self.store.header(&tip.header.to_bytes());
			}
		}
		let mut reading = Reading {
			traffic: self,
			asked: HashMap::new(),
			shook,
			told: HashMap::new(),
			first: None,
			tips: Vec::new(),
			parts: HashMap::new(),
			pool: None,
			shared: Vec::new(),
		};
		let mut length = Duration::ZERO;
		for line in &log.lines {
			let host = hosts.get_mut(&line.host).expect("added above");
			length = Duration::from_millis(line.at - began);
			match line.way {
				Way::Sent => reading.sent(host, length, line),
				_ => reading.came(host, length, line),
			}
		}
		let Reading {
			parts,
			first,
			tips,
			told,
			pool,
			shared,
			..
		} = reading;
		for (said, at) in shared {
			for what in self.store.shared(&said) {
				self.measured.offered(what, at);
			}
		}
		// (Of two logs with transactions, neither says what a node with both has.)
		self.pool = match others {
			true => None,
			false => pool.filter(|pool| !pool.ids.is_empty()),
		};
		for (ask, parts) in parts {
			self.store.add(&ask, parts);
		}
		if let (Some(pool), Some(tip)) = (&mut self.pool, &self.tip) {
			pool.going = self.store.taken(tip);
			pool.going.retain(|id| !pool.ids.contains(id));
		}
		// The node began with the blocks up to the first tip it told of, or
		// with those before it, if that came from a host.
		let begins = first.map_or(0, |tip| {
			tip.height - u32::from(self.store.has_block(&tip.id, tip.height))
		});
		for (tip, event) in tips {
			match self.store.backs(&tip, begins, &told) {
				true => self.events.push(event),
				false => self.left_out += 1,
			}
		}
		for host in hosts.values() {
			if host.link.is_some() && length - host.last > GONE {
				self.push(host, host.last, Do::Leave);
			}
		}
		self.length = self.length.max(length);
		self.events.sort_by_key(|event| event.at);
	}

	fn push(&mut self, host: &Host, at: Duration, what: Do) {
		let host = host.n;
		self.events.push(Event { at, host, what });
	}
}

/// The number a `HELLO` answers: none, of an introduction.
fn echo(packet: &[u8]) -> Option<Id> {
	packet::hello_echo(packet).filter(|echo| *echo != NO_ECHO)
}

/// The parts of a thing, as they come.
type Parts = Vec<Option<Vec<u8>>>;

/// A log, as it's gone through.
struct Reading<'a> {
	traffic: &'a mut Traffic,
	/// What the node last asked each host by each ID, which the answer has too.
	asked: HashMap<(usize, Id), Vec<u8>>,
	/// The numbers that hosts connected with.
	shook: HashSet<(SocketAddrV4, Id)>,
	/// What the node has told of, and when it first did.
	told: HashMap<Told, Duration>,
	/// The first tip it told of.
	first: Option<Tip>,
	/// What the hosts told of theirs: whether it's sent is seen once all that
	/// they have is known.
	tips: Vec<(Tip, Event)>,
	/// What came for each ask of the node, by [`name`].
	parts: HashMap<Vec<u8>, Parts>,
	/// Of the last host to connect: none once a transaction's told of after.
	pool: Option<Pool>,
	/// What the hosts told of having of blocks' leaves and files, and when.
	shared: Vec<(Said, Duration)>,
}

impl Reading<'_> {
	/// A packet the node sent.
	fn sent(&mut self, host: &mut Host, at: Duration, line: &Line) {
		let Ok(header) = Header::parse(&line.bytes) else {
			return;
		};
		match header.kind {
			Type::Tip => {
				if let Some(tip) = packet::read_tip(&line.bytes) {
					let tip = Tip::of(&tip);
					self.first.get_or_insert(tip);
					for id in self.traffic.store.back(tip.id) {
						// (With those before it, up to the last one told of.)
						if self.told.contains_key(&Told::Block(id)) {
							break;
						}
						self.told.insert(Told::Block(id), at);
					}
					self.traffic.measured.told(tip.id, at);
					self.traffic.tip = tip.or(self.traffic.tip);
				}
			}
			Type::Have => {
				let have = packet::read_have(&line.bytes);
				for (id, _) in have.into_iter().flatten() {
					self.told.entry(Told::Tx(id)).or_insert(at);
					self.traffic.measured.passed_on(Told::Tx(id), at);
					let pool = self.pool.as_mut().filter(|pool| pool.host == host.n);
					pool.map(|pool| pool.ids.insert(id));
				}
			}
			Type::HaveLeaves => {
				let said = packet::read_have_leaves(&line.bytes);
				let what = said.map(|said| self.traffic.store.shared(&said));
				for what in what.into_iter().flatten() {
					self.told.entry(what).or_insert(at);
					self.traffic.measured.passed_on(what, at);
				}
			}
			Type::Reset | Type::Goodbye => {
				if host.link.is_some_and(|(ours, _)| ours == header.id) {
					host.link = None;
					self.traffic.ended += 1;
				}
			}
			kind if asks_parts(kind) => {
				self.asked.insert((host.n, header.id), line.bytes.clone());
			}
			_ => {
				self.traffic.measured.answered(host.n, at, &header);
			}
		}
	}

	/// A packet that came to the node, or that it dropped.
	fn came(&mut self, host: &mut Host, at: Duration, line: &Line) {
		host.last = at;
		let taken = line.way == Way::Came;
		let header = Header::parse(&line.bytes).ok();
		let kind = header.map(|header| header.kind);
		if let (Some(header), Some(Type::Hello)) = (header, kind) {
			if let (true, Some(theirs)) = (taken, echo(&line.bytes)) {
				host.link = Some((header.id, theirs));
				host.connected = true;
				self.pool = Some(Pool {
					host: host.n,
					..Pool::default()
				});
				self.traffic.push(host, at, Do::Connect(header.id));
				return;
			}
			if echo(&line.bytes).is_none() && self.shook.contains(&(line.host, header.id)) {
				return;
			}
		}
		let carried = kind.and_then(number_at).and_then(|at| {
			let number = line.bytes.get(at..at + 16)?;
			Some((at, Id::try_from(number).ok()?))
		});
		if let (true, Some((_, theirs))) = (taken && !host.connected, carried) {
			// It was before the log began.
			let ours = host.before.unwrap_or_else(|| {
				let hash = blake3::hash(line.host.to_string().as_bytes());
				Id::try_from(&hash[..16]).expect("16 of 32 bytes")
			});
			host.link = Some((ours, theirs));
			host.connected = true;
			self.traffic.push(host, Duration::ZERO, Do::Connect(ours));
		}
		let theirs = host.link.map(|(_, theirs)| theirs);
		let number = carried.and_then(|(at, number)| (Some(number) == theirs).then_some(at));
		let (mut asks, mut needs) = (false, None);
		if let (true, Some(header), Some(kind)) = (taken, header, kind) {
			match kind {
				// Those of a connection are left to `play`.
				Type::Ping if number.is_some() => {
					let packet = (&header, &line.bytes[..]);
					self.traffic.measured.asked(host.n, at, packet);
					return;
				}
				Type::Pong | Type::Peers => return,
				Type::BlockFragment
				| Type::TxFragment
				| Type::Headers
				| Type::State
				| Type::Leaves
				| Type::File
				| Type::NoBlock => {
					if self.answer(host.n, at, &header, &line.bytes) {
						return;
					}
				}
				Type::GetPeers => asks = number.is_some(),
				Type::Have if number.is_some() => {
					self.pool = None;
					let have = packet::read_have(&line.bytes);
					for (id, _) in have.into_iter().flatten() {
						self.traffic.measured.offered(Told::Tx(id), at);
					}
				}
				Type::HaveLeaves if number.is_some() => {
					let said = packet::read_have_leaves(&line.bytes);
					self.shared.extend(said.map(|said| (said, at)));
				}
				_ if asks_parts(kind) => {
					asks = number.is_some();
					let ask = packet::read_get_block(&line.bytes);
					needs = ask.and_then(|ask| self.needs(&ask, at));
				}
				_ => {}
			}
			if asks {
				let packet = (&header, &line.bytes[..]);
				self.traffic.measured.asked(host.n, at, packet);
			}
		}
		let send = Do::Send {
			packet: line.bytes.clone(),
			number,
			asks,
			needs,
		};
		match packet::read_tip(&line.bytes) {
			Some(tip) if number.is_some() && kind == Some(Type::Tip) => {
				let (host, what) = (host.n, send);
				self.tips.push((Tip::of(&tip), Event { at, host, what }));
			}
			_ => self.traffic.push(host, at, send),
		}
		let ends = matches!(kind, Some(Type::Goodbye | Type::Reset));
		if taken && ends && host.link.take().is_some() {
			self.traffic.push(host, at, Do::Leave);
		}
	}

	/// What the node had told of that `ask`, sent at `at`, is for, if it had,
	/// and how long before.
	fn needs(&self, ask: &GetBlock, at: Duration) -> Option<(Told, Duration)> {
		let block = Told::Block(ask.block);
		let either = match ask.asked {
			Asked::Block | Asked::Headers | Asked::State(_) => [Some(block), None],
			Asked::Tx => [Some(Told::Tx(ask.block)), None],
			Asked::Leaves(at) => [Some(Told::Leaves(ask.block, at)), Some(block)],
			Asked::File(_) => [Some(Told::File(ask.block)), None],
		};
		let mut either = either.into_iter().flatten();
		either.find_map(|needs| Some((needs, at.saturating_sub(*self.told.get(&needs)?))))
	}

	/// A part of what the node asked for: kept, to answer it with. False if
	/// it didn't ask.
	fn answer(&mut self, host: usize, at: Duration, header: &Header, packet: &[u8]) -> bool {
		let Some(ask) = self.asked.get(&(host, header.id)) else {
			return false;
		};
		let Some(bytes) = packet::fragment_bytes(header, packet) else {
			return header.kind == Type::NoBlock;
		};
		if let Some(block) = blocks_id(ask) {
			let part = (header.seq, header.count);
			self.traffic.measured.gave(block, at, part);
		}
		if header.kind == Type::Headers {
			for header in bytes.as_chunks().0 {
				self.traffic.store.header(header);
			}
			return true;
		}
		let parts = self.parts.entry(name(ask)).or_default();
		parts.resize(usize::from(header.count).max(parts.len()), None);
		parts[usize::from(header.seq)] = Some(bytes.to_vec());
		if header.kind == Type::Leaves
			&& let Some(ask) = packet::read_get_block(ask)
			&& let Asked::Leaves(at) = ask.asked
			&& let Some(whole) = parts.iter().cloned().collect::<Option<Vec<_>>>()
		{
			self.traffic.store.leaves(ask.block, at, &whole.concat());
		}
		if header.kind == Type::File
			&& let Some(ask) = packet::read_get_block(ask)
		{
			self.traffic.store.files.insert(ask.block);
		}
		true
	}
}

/// What an ask for parts is for: its type, and what it says between the
/// receiver's number and the pace.
fn name(ask: &[u8]) -> Vec<u8> {
	let runs = packet::read_get_block(ask).map_or(0, |ask| ask.runs().len());
	let (from, to) = (HEADER_SIZE + 16, ask.len() - 4 * runs - 7);
	[&ask[1..2], &ask[from..to]].concat()
}

/// All that the hosts have, whichever of them had it.
#[derive(Debug, Default)]
pub struct Store {
	/// Blocks, transactions, and pieces of the state, of leaves and of
	/// files, by [`name`].
	things: HashMap<Vec<u8>, Arc<Vec<u8>>>,
	headers: HashMap<Hash, BlockHeader>,
	/// The leaves of blocks, as far as they're known: what there was to ask for of
	/// them, and they.
	leaves: HashMap<Hash, (Vec<Position>, Vec<Leaf>)>,
	/// The files there's any of.
	files: HashSet<Hash>,
}

/// What a `HAVE_LEAVES` says ([`packet::read_have_leaves`]).
pub type Said = (Hash, Position, bool);

impl Store {
	/// A header there is.
	pub fn header(&mut self, bytes: &[u8; header::BYTES]) {
		let header = BlockHeader::from_bytes(bytes);
		self.headers.insert(header.id(), header);
	}

	/// The block `id`, and those before it, as far down as they're known.
	pub fn back(&self, id: Hash) -> impl Iterator<Item = Hash> {
		std::iter::successors(Some(id), |id| Some(self.headers.get(id)?.before))
	}

	/// What the hosts answer of the leaves of `block` at `at`: those in it are known.
	fn leaves(&mut self, block: Hash, at: Position, answer: &[u8]) {
		let Some(answer) = Answer::read(answer) else {
			return;
		};
		let (asked, all) = self.leaves.entry(block).or_default();
		if !asked.contains(&at) {
			asked.push(at);
			all.extend_from_slice(answer.leaves());
		}
	}

	/// What whoever says so has, of what's known here: what there is to ask for of the
	/// block's leaves under that place, and above it; and the files they name, if it says
	/// so.
	pub fn shared(&self, (block, under, files): &Said) -> Vec<Told> {
		let Some((asked, leaves)) = self.leaves.get(block) else {
			return Vec::new();
		};
		let asked = asked.iter().filter(|at| at.overlaps(*under));
		let asked = asked.map(|at| Told::Leaves(*block, *at));
		let named = leaves
			.iter()
			.filter(|leaf| *files && under.contains(leaf.at) && self.files.contains(&leaf.value));
		asked
			.chain(named.map(|leaf| Told::File(leaf.value)))
			.collect()
	}

	/// The parts that came for the ask named `name`: kept, if all did.
	fn add(&mut self, name: &[u8], parts: Parts) {
		let Some(parts) = parts.into_iter().collect::<Option<Vec<_>>>() else {
			return;
		};
		let whole = parts.concat();
		if name[0] == Type::GetBlock as u8
			&& let Some(header) = whole.first_chunk()
		{
			self.header(header);
		}
		self.things.insert(name.to_vec(), Arc::new(whole));
	}

	/// The transactions there are.
	#[cfg(test)]
	pub fn transactions(&self) -> HashSet<Hash> {
		let whole = self.things.iter();
		let whole = whole.filter(|(name, _)| name[0] == Type::GetTx as u8);
		let id = |bytes: &[u8]| {
			let tx = Transaction::read(bytes).unwrap();
			tx.commitment(&tabminer::network::MAIN)
		};
		whole.map(|(_, bytes)| id(bytes)).collect()
	}

	fn block(&self, id: &Hash, height: u32) -> Option<&[u8]> {
		let kind = [Type::GetBlock as u8];
		let name = [&kind[..], id, &height.to_be_bytes()].concat();
		self.things.get(&name).map(|bytes| &bytes[..])
	}

	fn has_block(&self, id: &Hash, height: u32) -> bool {
		self.block(id, height).is_some()
	}

	/// The transactions that the block of `tip` takes out of those that wait: all
	/// that spend an output it spends.
	fn taken(&self, tip: &Tip) -> HashSet<Hash> {
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		let block = self.block(&tip.id, tip.height);
		if block
			.and_then(|bytes| block_bytes::read(bytes, &mut spent))
			.is_none()
		{
			return HashSet::new();
		}
		let spends = |bytes: &[u8]| {
			let tx = Transaction::read(bytes);
			tx.is_ok_and(|tx| tx.positions().any(|at| spent.binary_search(&at).is_ok()))
		};
		let things = self.things.iter();
		let taken = things.filter(|(name, bytes)| name[0] == Type::GetTx as u8 && spends(bytes));
		taken
			.filter_map(|(name, _)| name[1..].first_chunk().copied())
			.collect()
	}

	/// Whether a host can give all the blocks of the chain to `tip` that a node
	/// may not have: those above the height `begins`, down to one that's
	/// `told` of by the node of the log.
	fn backs(&self, tip: &Tip, begins: u32, told: &HashMap<Told, Duration>) -> bool {
		let (mut id, mut height) = (tip.id, tip.height);
		while height > begins && !told.contains_key(&Told::Block(id)) {
			let Some(header) = self.headers.get(&id) else {
				return false;
			};
			if !self.has_block(&id, height) {
				return false;
			}
			(id, height) = (header.before, height - 1);
		}
		true
	}

	/// What `ask` asks for, of `packet`: none, if the hosts don't have it.
	pub fn find(&self, ask: &GetBlock, packet: &[u8]) -> Option<Arc<Vec<u8>>> {
		match ask.asked {
			Asked::Headers => batch(&[self], &ask.block, ask.height).map(Arc::new),
			_ => self.things.get(&name(packet)).cloned(),
		}
	}
}

/// The headers of the chain to `tip`, from the height `first` on, as many as
/// are asked for at once: none, if one of them is in none of `stores`.
pub fn batch(stores: &[&Store], tip: &Hash, first: u32) -> Option<Vec<u8>> {
	let find = |id| stores.iter().find_map(|store| store.headers.get(id));
	let tip = find(tip)?;
	if first >= tip.height || !first.is_multiple_of(packet::BATCH) {
		return None;
	}
	let end = first + packet::batch_of(tip.height, first);
	let mut headers = Vec::new();
	let mut at = tip;
	while at.height > first {
		at = find(&at.before)?;
		if at.height < end {
			headers.push(at.to_bytes());
		}
	}
	headers.reverse();
	Some(headers.concat())
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::made::{Block, Made, ask, genesis};
	use tabminer::packet::MAX_PACKET_SIZE;

	const NODE: Id = [200; 16];

	fn traffic(log: Made) -> Traffic {
		let mut traffic = Traffic::default();
		traffic.add(&log.0);
		traffic
	}

	/// What the hosts do, in short.
	fn short(traffic: &Traffic) -> Vec<(u64, usize, String)> {
		let what = |what: &Do| match what {
			Do::Connect(ours) => format!("connects as {}", ours[0]),
			Do::Leave => "leaves".to_string(),
			Do::Send {
				packet,
				number,
				asks,
				..
			} => {
				let kind = Header::parse(packet).map(|header| header.kind.to_string());
				let kind = kind.unwrap_or("garbage".to_string());
				let number = number.map_or(String::new(), |at| format!(" number at {at}"));
				format!("{kind}{number}{}", if *asks { " asks" } else { "" })
			}
		};
		let events = traffic.events.iter();
		let short = events.map(|e| (e.at.as_millis() as u64, e.host, what(&e.what)));
		short.collect()
	}

	fn is(expected: &[(u64, usize, &str)]) -> Vec<(u64, usize, String)> {
		let expected = expected.iter();
		expected
			.map(|(at, host, what)| (*at, *host, what.to_string()))
			.collect()
	}

	#[test]
	fn what_a_connection_carries_is_known_and_the_rest_is_as_it_was() {
		let mut log = Made::default();
		let block = Block::after(None, 1);
		log.shakes(1000, 1, 5, 200);
		log.came(1001, 1, &packet::get_peers(NODE));
		log.came(1002, 1, &packet::ping(NODE, [1; 8]));
		log.sent(1003, 1, &packet::ping([5; 16], [2; 8]));
		log.came(1004, 1, &packet::pong([5; 16], [2; 8]));
		log.came(1005, 1, &block.ask([7; 16], NODE));
		// Of another connection, or of none; and what's no packet.
		log.dropped(1006, 1, &packet::ping([9; 16], [1; 8]));
		log.dropped(1007, 1, &packet::hello([6; 16], packet::NO_ECHO));
		log.dropped(1008, 1, &[1, 99, 0]);
		log.dropped(1009, 1, &packet::ping(NODE, [3; 8]));
		// The node connects to this one, which says goodbye.
		log.sent(1010, 2, &packet::hello([201; 16], packet::NO_ECHO));
		log.came(1011, 2, &packet::hello([8; 16], [201; 16]));
		let goodbye = Header::single(Type::Goodbye, [201; 16]).to_bytes();
		log.came(1012, 2, &goodbye);
		let traffic = traffic(log);
		assert_eq!(
			short(&traffic),
			is(&[
				(0, 0, "connects as 5"),
				(1, 0, "GET_PEERS number at 2 asks"),
				(5, 0, "GET_BLOCK number at 22 asks"),
				(6, 0, "PING"),
				(7, 0, "HELLO"),
				(8, 0, "garbage"),
				(9, 0, "PING number at 2"),
				(11, 1, "connects as 8"),
				(12, 1, "GOODBYE number at 2"),
				(12, 1, "leaves"),
			])
		);
		assert_eq!((traffic.hosts, traffic.ended), (2, 0));
	}

	#[test]
	fn hosts_may_be_connected_before_the_log_and_go_silent() {
		let mut log = Made::default();
		log.sent(5_000, 1, &packet::ping([5; 16], [2; 8]));
		log.came(5_001, 1, &packet::pong([5; 16], [2; 8]));
		log.came(6_000, 1, &packet::get_peers(NODE));
		log.came(70_000, 2, &packet::get_peers(NODE));
		// The node ends the one that's still there.
		let goodbye = |ours| Header::single(Type::Goodbye, ours).to_bytes();
		log.came(71_000, 3, &packet::hello([4; 16], NODE));
		log.sent(72_000, 3, &goodbye([3; 16]));
		log.sent(72_000, 3, &goodbye([4; 16]));
		let traffic = traffic(log);
		let short = short(&traffic);
		// (The number of the second was never seen: it's given one.)
		assert_eq!((short[0].0, short[1].0), (0, 0));
		assert!(
			short.contains(&(0, 0, "connects as 5".to_string())),
			"{short:?}"
		);
		assert!(
			short[..2]
				.iter()
				.all(|(_, _, what)| what.starts_with("connects"))
		);
		assert_eq!(
			short[2..],
			is(&[
				(1_000, 0, "GET_PEERS number at 2 asks"),
				(1_000, 0, "leaves"),
				(65_000, 1, "GET_PEERS number at 2 asks"),
				(66_000, 2, "connects as 4"),
			])
		);
		assert_eq!(
			(traffic.ended, traffic.length),
			(1, Duration::from_secs(67))
		);
	}

	#[test]
	fn what_the_node_asked_for_is_kept_whoever_gave_it() {
		let (one, two) = (Block::after(None, 1), Block::after(None, 2));
		let mut log = Made::default();
		// Each of two hosts gives some of one; of the other, a part's missing.
		log.sent(0, 1, &one.ask([1; 16], [5; 16]));
		log.sent(0, 2, &one.ask([2; 16], [6; 16]));
		log.sent(0, 2, &two.ask([3; 16], [6; 16]));
		log.came(1, 1, &one.part([1; 16], 2));
		log.came(1, 2, &one.part([2; 16], 0));
		log.came(1, 2, &one.part([2; 16], 1));
		log.came(1, 2, &two.part([3; 16], 1));
		// Nobody asked for this, so it's sent.
		log.came(2, 2, &two.part([4; 16], 0));
		let traffic = traffic(log);
		assert_eq!(short(&traffic), is(&[(2, 1, "BLOCK_FRAGMENT")]));
		let find = |block: &Block| {
			let packet = block.ask([9; 16], NODE);
			let ask = packet::read_get_block(&packet).unwrap();
			traffic.store.find(&ask, &packet)
		};
		assert_eq!(find(&one).as_deref(), Some(&one.bytes));
		assert_eq!(find(&two), None);
	}

	#[test]
	fn an_ask_comes_as_long_after_what_its_for_is_told_of() {
		let first = Block::after(None, 1);
		let second = Block::after(Some(&first), 1);
		let other = Block::after(None, 2);
		let mut log = Made::default();
		log.shakes(100, 1, 5, 200);
		// Their headers are known by a host's telling of them.
		for block in [&first, &second, &other] {
			log.dropped(100, 1, &block.tip(NODE));
		}
		log.sent(110, 1, &second.tip([5; 16]));
		let mut have = [0; MAX_PACKET_SIZE];
		let len = packet::have([5; 16], &[([3; 32], 500)], &mut have);
		log.sent(120, 1, &have[..len]);
		log.sent(125, 1, &second.tip([5; 16]));
		for (n, block) in (1..).zip([&first, &second, &other]) {
			log.came(130, 1, &block.ask([n; 16], NODE));
		}
		for tx in [3, 4] {
			log.came(150, 1, &ask([tx; 16], NODE, Asked::Tx, ([tx; 32], 0)));
		}
		log.came(
			160,
			1,
			&ask([9; 16], NODE, Asked::Headers, (second.id(), 0)),
		);
		let traffic = traffic(log);
		let needs = traffic.events.iter().filter_map(|event| match &event.what {
			Do::Send {
				asks: true, needs, ..
			} => Some(needs.map(|(told, after)| (told, after.as_millis()))),
			_ => None,
		});
		assert_eq!(
			needs.collect::<Vec<_>>(),
			[
				Some((Told::Block(first.id()), 20)),
				Some((Told::Block(second.id()), 20)),
				None,
				Some((Told::Tx([3; 32]), 30)),
				None,
				Some((Told::Block(second.id()), 50)),
			]
		);
		assert_eq!(traffic.tip.map(|tip| tip.id), Some(second.id()));
	}

	#[test]
	fn a_host_tells_only_of_blocks_the_log_has() {
		let first = Block::after(None, 1);
		let rival = Block::after(None, 2);
		let (second, on_rival) = (Block::after(Some(&first), 1), Block::after(Some(&rival), 1));
		let third = Block::after(Some(&second), 1);
		let mut log = Made::default();
		log.shakes(0, 1, 5, 200);
		// The node fetches the first, the one after it, and one that goes on
		// from a rival it doesn't.
		for (n, block) in (1..).zip([&first, &second, &on_rival]) {
			log.sent(n, 1, &block.ask([n as u8; 16], [5; 16]));
			for seq in 0..3 {
				log.came(n, 1, &block.part([n as u8; 16], seq));
			}
		}
		log.sent(5, 1, &first.tip([5; 16]));
		for (at, block) in (10..).zip([&first, &rival, &second, &on_rival, &third]) {
			log.came(at, 1, &block.tip(NODE));
		}
		let traffic = traffic(log);
		assert_eq!(
			short(&traffic),
			is(&[
				(0, 0, "connects as 5"),
				(10, 0, "TIP number at 2"),
				(12, 0, "TIP number at 2"),
			])
		);
		assert_eq!(traffic.left_out, 3);
	}

	#[test]
	fn the_last_to_connect_shows_what_the_node_has() {
		let have = |to: u8, ids: &[u8]| {
			let ids: Vec<_> = ids.iter().map(|&id| ([id; 32], 500)).collect();
			let mut out = [0; MAX_PACKET_SIZE];
			let len = packet::have([to; 16], &ids, &mut out);
			out[..len].to_vec()
		};
		let mut log = Made::default();
		log.shakes(0, 1, 5, 200);
		log.came(1, 1, &have(200, &[1, 2]));
		log.shakes(2, 2, 6, 201);
		log.sent(3, 2, &have(6, &[1]));
		// Another after it: so that wasn't the last.
		log.came(4, 1, &have(200, &[3]));
		log.sent(5, 2, &have(6, &[2, 3]));
		let mut traffic = self::traffic(Made(Log {
			lines: log.0.lines.clone(),
			..Log::default()
		}));
		assert_eq!(traffic.pool, None);
		log.shakes(6, 3, 7, 202);
		log.sent(7, 3, &have(7, &[1]));
		log.sent(7, 1, &have(5, &[3]));
		log.sent(8, 3, &have(7, &[3]));
		let whole = self::traffic(Made(Log {
			lines: log.0.lines.clone(),
			..Log::default()
		}));
		let ids = [[1; 32], [3; 32]].into();
		let going = HashSet::new();
		assert_eq!(
			whole.pool,
			Some(Pool {
				host: 2,
				ids,
				going
			})
		);
		assert_eq!(whole.measured.transactions().0, 3);
		// Beside another log with transactions it says nothing.
		traffic.add(&log.0);
		assert_eq!(traffic.pool, None);
	}

	#[test]
	fn the_headers_of_a_chain_are_put_together() {
		let mut blocks = vec![Block::after(None, 1)];
		for _ in 0..4 {
			blocks.push(Block::after(blocks.last(), 1));
		}
		let (mut logs, mut nodes) = (Store::default(), Store::default());
		for block in &blocks[2..] {
			logs.header(&block.header.to_bytes());
		}
		let tip = blocks[4].id();
		assert_eq!(batch(&[&logs, &nodes], &tip, 0), None);
		nodes.header(&genesis().to_bytes());
		for block in &blocks[..2] {
			nodes.header(&block.header.to_bytes());
		}
		// All but the tip's, which whoever asks has.
		let expected = [
			genesis(),
			blocks[0].header,
			blocks[1].header,
			blocks[2].header,
		];
		let expected: Vec<_> = expected.iter().map(|header| header.to_bytes()).collect();
		let expected = [&expected[..], &[blocks[3].header.to_bytes()]]
			.concat()
			.concat();
		assert_eq!(batch(&[&logs, &nodes], &tip, 0), Some(expected));
		for (tip, first) in [([1; 32], 0), (tip, 1), (tip, packet::BATCH)] {
			assert_eq!(batch(&[&logs, &nodes], &tip, first), None);
		}
	}
}
