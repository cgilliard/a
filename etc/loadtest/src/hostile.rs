//! Hostile hosts, beside those of a log: each [`Kind`] costs the node as much as it can, in
//! its own way, while the log's hosts are to be served as ever. See "Hostile hosts" in
//! `docs/load-test.md`.
//!
//! They have the log too. So they know each block and payment before the node does, are the
//! first to tell it of them, and give it false parts as long as the true ones. Each kind has
//! a thread and its own hosts, so what's done to one (a ban, say) is nothing to the others.

use crate::stage::Dice;
use crate::traffic::{Do, Id, Traffic};
use std::collections::{BTreeMap, HashSet, VecDeque};
use std::io;
use std::net::{Ipv4Addr, SocketAddrV4, UdpSocket};
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::thread;
use std::time::{Duration, Instant};
use tabminer::aux_follow::{DEFAULTS, Follows};
use tabminer::aux_tree::Position;
use tabminer::domain::Hash;
use tabminer::fetch::{ASKS, UNIT_ASKS};
use tabminer::network::MAIN;
use tabminer::packet::{
	self, Asked, GetBlock, HAVE_MOST, Header, MAX_ASKED, MAX_PACKET_SIZE, MAX_RUNS, NO_ECHO, Run,
	Type,
};
use tabminer::state_unit::{Tree, Unit};
use tabminer::transaction::Transaction;

/// What a hostile host does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
	/// Never connects, and sends introductions, asks and garbage.
	Strangers,
	/// Sends every kind of message at once, none of which it has a use for.
	Flood,
	/// Tells of transactions that are signed, and that the node looks up thousands of coins
	/// for before it can refuse them; again and again.
	Costly,
	/// Gives transactions whose signatures are false. It's banned, and comes again.
	Unsigned,
	/// Is the first to tell of each payment, and never gives one.
	Withheld,
	/// Is the first to tell of each block. Half of them give false parts of it, are banned
	/// and come again; the others never give any.
	Blocks,
	/// The same with each block's leaves and files.
	Leaves,
	/// Always asks for as much as a host may, and as fast.
	Greedy,
	/// Asks for as much, to be sent a byte a second.
	Slow,
}

impl Kind {
	/// All of them: what each is called, how many hosts it has, and what the node sends them
	/// if they do what they're for.
	const ALL: [(Self, &str, usize, &[&str]); 9] = [
		(Self::Strangers, "strangers", 4, &["HELLO", "RESET"]),
		(Self::Flood, "flood", 4, &["NO_BLOCK"]),
		(Self::Costly, "costly", 4, &["GET_TX"]),
		(Self::Unsigned, "unsigned", 2, &["GOODBYE"]),
		// (As many as a node remembers of those that tell it of a payment, and more.)
		(Self::Withheld, "withheld", 10, &["GET_TX"]),
		(Self::Blocks, "blocks", 4, &["GET_BLOCK"]),
		(Self::Leaves, "leaves", 4, &["GET_LEAVES", "GET_FILE"]),
		(Self::Greedy, "greedy", 4, &["BLOCK_FRAGMENT"]),
		(Self::Slow, "slow", 2, &["BLOCK_FRAGMENT"]),
	];

	fn about(self) -> (&'static str, usize, &'static [&'static str]) {
		let mut all = Self::ALL.into_iter();
		let (_, name, hosts, sent) = all.find(|(kind, ..)| *kind == self).expect("all kinds");
		(name, hosts, sent)
	}
}

/// How many hosts all kinds have that connect.
pub const MOST: usize = 34;

/// Which hostile hosts there are.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
	pub kinds: Vec<Kind>,
	/// How many packets a second [`Kind::Strangers`] send, and as many [`Kind::Flood`].
	pub flood: u32,
}

impl Plan {
	/// How many packets each of the two sends, if it isn't said.
	pub const FLOOD: u32 = 5_000;

	/// The kinds that `text` names, such as `costly,slow`, or `all`.
	pub fn kinds(text: &str) -> Option<Vec<Kind>> {
		if text == "all" {
			return Some(Kind::ALL.map(|(kind, ..)| kind).to_vec());
		}
		let find = |name| Kind::ALL.iter().find(|(_, called, ..)| *called == name);
		text.split(',').map(|name| Some(find(name)?.0)).collect()
	}
}

/// What the hosts of a kind did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Did {
	pub kind: Kind,
	/// How often one connected, and how often the node ended that.
	pub connected: usize,
	pub ended: usize,
	/// The packets they sent.
	pub sent: usize,
	/// What the node sent them, of each kind.
	pub got: BTreeMap<String, usize>,
}

impl Did {
	/// What it's called.
	pub fn name(&self) -> &'static str {
		self.kind.about().0
	}

	/// Whether the node had no part in it: so nothing was tested.
	pub fn in_vain(&self) -> bool {
		let (_, _, sent) = self.kind.about();
		!sent.iter().any(|kind| self.got.contains_key(*kind))
	}
}

/// How long before the first of the log's hosts a hostile one tells of something.
const AHEAD: Duration = Duration::from_millis(50);
/// How often it looks at what has come and what's due.
const LOOK: Duration = Duration::from_millis(1);
/// How long it waits for an answer to its `HELLO`, and to come again once it's let go.
const RETRY: Duration = Duration::from_millis(500);
const AGAIN: Duration = Duration::from_millis(200);
/// How often the side of a connection with the smaller number says it's there.
const PING_EVERY: Duration = Duration::from_secs(25);
/// How often costly transactions are told of.
const TELLS_EVERY: Duration = Duration::from_millis(250);
/// How often a greedy and a slow host ask again for all they may.
const GREEDY_EVERY: Duration = Duration::from_millis(200);
const SLOW_EVERY: Duration = Duration::from_secs(1);
/// How fast a greedy one asks to be sent, in bytes a second, and how many packets at once.
const GREEDY_PACE: (u32, u16) = (16 << 20, 16);
/// Of how many of the last blocks it asks for the state after them. A node has that of its
/// sync points only, and a host can't see which those are.
const STATES: usize = 6;
/// The most packets a host sends at each look, of what it's asked for and of a flood.
const AT_ONCE: usize = 8;
const FLOOD_AT_ONCE: usize = 64;

/// Something to tell the node of, and when: a packet, but for the number it's to have.
type Tell = (Instant, Vec<u8>);

/// What the log's hosts are to tell of, and hostile ones before them: of payments, or of
/// blocks. Each once.
fn ahead(traffic: &Traffic, kind: Type, due: impl Fn(Duration) -> Instant) -> Vec<Tell> {
	let mut known: HashSet<Hash> = HashSet::new();
	let mut tells = Vec::new();
	let mut out = [0; MAX_PACKET_SIZE];
	for event in &traffic.events {
		let Do::Send {
			packet,
			number: Some(_),
			..
		} = &event.what
		else {
			continue;
		};
		if packet.get(1) != Some(&(kind as u8)) {
			continue;
		}
		let at = due(event.at);
		let at = at.checked_sub(AHEAD).unwrap_or(at);
		if let Some(tip) = packet::read_tip(packet).filter(|_| kind == Type::Tip) {
			if known.insert(tip.header.id()) {
				tells.push((at, packet.clone()));
			}
		} else if let Some(have) = packet::read_have(packet).filter(|_| kind == Type::Have) {
			let new: Vec<_> = have.filter(|(id, _)| known.insert(*id)).collect();
			if !new.is_empty() {
				let len = packet::have([0; 16], &new, &mut out);
				tells.push((at, out[..len].to_vec()));
			}
		}
	}
	tells
}

/// A connection, as its host has it.
#[derive(Clone, Copy, PartialEq)]
enum Link {
	/// It says `HELLO` then.
	Off(Instant),
	On(Id),
}

struct Host {
	socket: UdpSocket,
	ours: Id,
	link: Link,
	/// When it says it's there.
	ping: Instant,
	/// When it does again what it does all the time, and how much of a flood it has sent.
	next: Instant,
	flooded: u64,
	/// Which of the timetable it tells of next.
	told: usize,
	/// What it's to send, as it's sent a few at a time.
	out: VecDeque<Vec<u8>>,
}

/// What all hosts of a kind share.
struct Gang<'a> {
	kind: Kind,
	node: SocketAddrV4,
	traffic: &'a Traffic,
	/// What they tell of, in the order of its times.
	tells: Vec<Tell>,
	/// The costly transactions, by their ids.
	costly: Vec<(Hash, &'a [u8])>,
	/// How many packets a second each of them floods the node with.
	flood: f64,
	dice: Dice,
	did: Did,
	/// The tip the node told of last: its block's id, height, parts, and the state's next
	/// position; and the `TIP`.
	tip: Option<(Hash, u32, u16, u64, Vec<u8>)>,
	/// The block the chain begins with.
	genesis: Option<Hash>,
}

/// Has the hosts of `plan` at the node `node`, each kind by a thread, until it's `over`. What
/// `traffic` has is due when `due` says.
pub fn attack(
	plan: &Plan,
	node: SocketAddrV4,
	traffic: &Traffic,
	due: impl Fn(Duration) -> Instant,
	over: &AtomicBool,
) -> io::Result<Vec<Did>> {
	let gang = |kind: &Kind| Gang::new(*kind, plan.flood, node, traffic, &due);
	let gangs: Vec<Gang> = plan.kinds.iter().map(gang).collect();
	thread::scope(|scope| {
		let gangs = gangs.into_iter().map(|gang| scope.spawn(|| gang.run(over)));
		let gangs: Vec<_> = gangs.collect();
		let did = gangs.into_iter().map(|gang| gang.join().expect("no panic"));
		did.collect()
	})
}

impl<'a> Gang<'a> {
	/// Those of `kind`, which send the node at `node` a flood of `flood` packets a second
	/// together, if that's what they do.
	fn new(
		kind: Kind,
		flood: u32,
		node: SocketAddrV4,
		traffic: &'a Traffic,
		due: impl Fn(Duration) -> Instant,
	) -> Self {
		let (_, hosts, _) = kind.about();
		let id = |bytes: &[u8]| Transaction::read(bytes).ok().map(|tx| tx.commitment(&MAIN));
		// The last is for those that give it unsigned, if there's another.
		let (last, others) = match &traffic.costly[..] {
			[] => (&[][..], &[][..]),
			[one] => (std::slice::from_ref(one), std::slice::from_ref(one)),
			[others @ .., last] => (std::slice::from_ref(last), others),
		};
		let costly = match kind {
			Kind::Costly => others,
			Kind::Unsigned => last,
			_ => &[],
		};
		let costly = costly.iter();
		Self {
			kind,
			node,
			traffic,
			tells: match kind {
				Kind::Withheld => ahead(traffic, Type::Have, due),
				Kind::Blocks => ahead(traffic, Type::Tip, due),
				_ => Vec::new(),
			},
			costly: costly
				.filter_map(|bytes| Some((id(bytes)?, &bytes[..])))
				.collect(),
			flood: f64::from(flood) / hosts as f64,
			dice: Dice::new(kind as u64 + 1000),
			did: Did {
				kind,
				connected: 0,
				ended: 0,
				sent: 0,
				got: BTreeMap::new(),
			},
			tip: None,
			genesis: (traffic.tip).and_then(|tip| traffic.store.back(tip.id).last()),
		}
	}

	fn run(mut self, over: &AtomicBool) -> io::Result<Did> {
		let (_, hosts, _) = self.kind.about();
		let now = Instant::now();
		let mut hosts = (0..hosts)
			.map(|_| self.host(now))
			.collect::<io::Result<Vec<_>>>()?;
		while !over.load(Relaxed) {
			for (n, host) in hosts.iter_mut().enumerate() {
				let mut bytes = [0; 2048];
				while let Ok(len) = host.socket.recv(&mut bytes) {
					self.came(n, host, &bytes[..len], Instant::now());
				}
				self.acts(host, Instant::now());
				for packet in host.out.drain(..host.out.len().min(AT_ONCE)) {
					let _ = host.socket.send(&packet);
					self.did.sent += 1;
				}
				if matches!(host.link, Link::Off(_)) && self.is_let_go(host) {
					*host = self.host(Instant::now() + AGAIN)?;
				}
			}
			thread::sleep(LOOK);
		}
		Ok(self.did)
	}

	/// A host that hasn't connected yet, and does from `at` on.
	fn host(&mut self, at: Instant) -> io::Result<Host> {
		let from = match self.node.ip().is_loopback() {
			true => Ipv4Addr::LOCALHOST,
			false => Ipv4Addr::UNSPECIFIED,
		};
		let socket = UdpSocket::bind((from, 0))?;
		socket.connect(self.node)?;
		socket.set_nonblocking(true)?;
		Ok(Host {
			socket,
			ours: self.dice.bytes(),
			link: Link::Off(at),
			ping: at,
			next: at,
			flooded: 0,
			told: 0,
			out: VecDeque::new(),
		})
	}

	/// Whether `host`, which isn't connected, was: so it comes again as another, as a ban
	/// is of its address.
	fn is_let_go(&self, host: &Host) -> bool {
		host.ours == [0; 16]
	}

	/// The node sent `host`, the `n`th, the packet `bytes`.
	fn came(&mut self, n: usize, host: &mut Host, bytes: &[u8], now: Instant) {
		let Ok(header) = Header::parse(bytes) else {
			return;
		};
		*self.did.got.entry(header.kind.to_string()).or_default() += 1;
		let Link::On(theirs) = host.link else {
			if header.kind == Type::Hello
				&& packet::hello_echo(bytes) == Some(host.ours)
				&& self.kind != Kind::Strangers
			{
				let _ = host.socket.send(&packet::hello(host.ours, header.id));
				host.link = Link::On(header.id);
				(host.ping, host.next) = (now + PING_EVERY, now);
				self.did.connected += 1;
			}
			return;
		};
		match header.kind {
			Type::Ping => {
				if let Some(nonce) = packet::nonce(bytes) {
					host.out.push_front(packet::pong(host.ours, nonce).to_vec());
				}
			}
			Type::Goodbye | Type::Reset => {
				self.did.ended += 1;
				(host.link, host.ours) = (Link::Off(now), [0; 16]);
				host.out.clear();
			}
			Type::Tip => {
				let Some(tip) = packet::read_tip(bytes) else {
					return;
				};
				let (id, parts) = (tip.header.id(), packet::parts_of(tip.len));
				self.tip = Some((id, tip.header.height, parts, tip.next, bytes.to_vec()));
				if self.kind == Kind::Leaves {
					let mut out = [0; MAX_PACKET_SIZE];
					let len = packet::have_leaves(theirs, (&id, Position::ROOT, true), &mut out);
					host.out.push_back(out[..len].to_vec());
				}
			}
			_ => {
				if let Some(ask) = packet::read_get_block(bytes) {
					self.asked(n, host, (&header, &ask), bytes);
				}
			}
		}
	}

	/// The node asks `host`, the `n`th, for something.
	fn asked(
		&mut self,
		n: usize,
		host: &mut Host,
		(header, ask): (&Header, &GetBlock),
		bytes: &[u8],
	) {
		let given = match (self.kind, ask.asked) {
			(Kind::Costly | Kind::Unsigned, Asked::Tx) => {
				let (_, tx) = match self.costly.iter().find(|(id, _)| *id == ask.block) {
					Some(known) => known,
					None => return,
				};
				let mut tx = tx.to_vec();
				if self.kind == Kind::Unsigned {
					// (Its signature ends it, and its id doesn't cover that.)
					*tx.last_mut().expect("a signature") ^= 1;
				}
				tx
			}
			(Kind::Blocks, Asked::Block) | (Kind::Leaves, Asked::Leaves(_) | Asked::File(_))
				if n.is_multiple_of(2) =>
			{
				let Some(whole) = self.traffic.store.find(ask, bytes) else {
					return;
				};
				let mut whole = whole.to_vec();
				let size = ask.asked.part_size();
				whole.chunks_mut(size).for_each(|part| part[0] ^= 1);
				whole
			}
			_ => return,
		};
		let count = given.len().div_ceil(ask.asked.part_size());
		let runs = ask.runs().iter();
		let seqs = runs.flat_map(|run| (run.first..).take(run.count.into()));
		for seq in seqs.filter(|&seq| usize::from(seq) < count) {
			let mut out = [0; MAX_PACKET_SIZE];
			let len = part((ask.asked.parts(), header.id), &given, seq, &mut out);
			host.out.push_back(out[..len].to_vec());
		}
	}

	/// What `host` does of itself at `now`.
	fn acts(&mut self, host: &mut Host, now: Instant) {
		if self.kind == Kind::Strangers {
			return self.floods(host, None, now);
		}
		let theirs = match host.link {
			Link::On(theirs) => theirs,
			Link::Off(at) => {
				if at <= now && !self.is_let_go(host) {
					let _ = host.socket.send(&packet::hello(host.ours, NO_ECHO));
					host.link = Link::Off(now + RETRY);
				}
				// (What it would have told of meanwhile, it doesn't.)
				host.told = self.tells.partition_point(|(at, _)| *at <= now);
				return;
			}
		};
		if host.ours < theirs && host.ping <= now {
			host.ping = now + PING_EVERY;
			let nonce = self.dice.bytes();
			host.out.push_front(packet::ping(theirs, nonce).to_vec());
		}
		while let Some((at, packet)) = self.tells.get(host.told)
			&& *at <= now
		{
			let mut packet = packet.clone();
			packet[2..2 + theirs.len()].copy_from_slice(&theirs);
			host.out.push_back(packet);
			host.told += 1;
		}
		if self.kind == Kind::Flood {
			return self.floods(host, Some(theirs), now);
		}
		if host.next > now {
			return;
		}
		let mut out = [0; MAX_PACKET_SIZE];
		match self.kind {
			Kind::Costly | Kind::Unsigned => {
				host.next = now + TELLS_EVERY;
				let all = self.costly.iter().map(|(id, tx)| (*id, tx.len() as u32));
				for some in all.collect::<Vec<_>>().chunks(HAVE_MOST) {
					let len = packet::have(theirs, some, &mut out);
					host.out.push_back(out[..len].to_vec());
				}
			}
			Kind::Greedy | Kind::Slow => {
				let (every, pace) = match self.kind {
					Kind::Greedy => (GREEDY_EVERY, GREEDY_PACE),
					_ => (SLOW_EVERY, (1, 1)),
				};
				host.next = now + every;
				// (Those past what the node keeps of a host's are nothing to it.)
				for n in 0..ASKS + UNIT_ASKS {
					if let Some(ask) = self.ask(n, (theirs, pace)) {
						let len = packet::get_block(self.dice.bytes(), &ask, &mut out);
						let _ = host.socket.send(&out[..len]);
						self.did.sent += 1;
					}
				}
			}
			_ => {}
		}
	}

	/// The `n`th of all that a host asks for at once: so many parts of the newest block, from
	/// anywhere in it, and then its leaves that nodes follow by default, and pieces of the
	/// state, from all over it.
	fn ask(&mut self, n: usize, (challenge, (rate, burst)): (Id, (u32, u16))) -> Option<GetBlock> {
		let (id, height, parts, next, _) = self.tip.clone()?;
		let (asked, block, height, parts) = match n.checked_sub(ASKS) {
			None => (Asked::Block, id, height, parts),
			Some(n) if n < DEFAULTS.len() => (Asked::Leaves(DEFAULTS[n].at), id, 0, 1),
			Some(_) => {
				let (tree, lowest) = (Tree::Outputs, Tree::Outputs.lowest());
				let at = self.dice.of(0..=next.saturating_sub(1)) >> lowest;
				let unit = Unit::new(tree, lowest, at.into())?;
				let last = self.traffic.store.back(id).take(STATES);
				let last: Vec<Hash> = last.collect();
				let of = last[self.dice.of(0..=last.len() as u64 - 1) as usize];
				(Asked::State(unit), of, 0, 1)
			}
		};
		let count = parts.min(MAX_ASKED);
		let first = self.dice.of(0..=u64::from(parts - count)) as u16;
		let mut runs = [Run::default(); MAX_RUNS];
		runs[0] = Run { first, count };
		Some(GetBlock {
			asked,
			challenge,
			block,
			height,
			rate,
			burst,
			runs,
			len: 1,
		})
	}

	/// Sends as much of its flood as is due at `now`: as a stranger, or to the node that gave
	/// it the number `theirs`.
	fn floods(&mut self, host: &mut Host, theirs: Option<Id>, now: Instant) {
		let due = (now.saturating_duration_since(host.next).as_secs_f64() * self.flood) as u64;
		// (What a slow machine didn't get to isn't made up for.)
		let count = (due - host.flooded).min(FLOOD_AT_ONCE as u64);
		host.flooded = due;
		for _ in 0..count {
			let mut out = [0; MAX_PACKET_SIZE];
			let len = match theirs {
				None => self.strange(&mut out),
				Some(theirs) => self.useless(theirs, &mut out),
			};
			let _ = host.socket.send(&out[..len]);
			self.did.sent += 1;
		}
	}

	/// A packet of no connection, into `out`: its length.
	fn strange(&mut self, out: &mut [u8; MAX_PACKET_SIZE]) -> usize {
		let id: Id = self.dice.bytes();
		let mut put = |bytes: &[u8]| {
			out[..bytes.len()].copy_from_slice(bytes);
			bytes.len()
		};
		match self.dice.of(0..=5) {
			0 => put(&packet::hello(id, NO_ECHO)),
			1 => put(&packet::hello(id, self.dice.bytes())),
			2 => put(&packet::ping(id, self.dice.bytes())),
			3 => put(&packet::get_peers(id)),
			4 => self.asks_for_nothing(Asked::Tx, self.genesis.unwrap_or_default(), id, out),
			_ => self.garbage(out),
		}
	}

	/// A packet of a connection, whose number is `theirs`, that's of no use, into `out`: its
	/// length. None is what a host's banned for.
	fn useless(&mut self, theirs: Id, out: &mut [u8; MAX_PACKET_SIZE]) -> usize {
		// (An address that's nobody's.)
		let nobody = SocketAddrV4::new(Ipv4Addr::new(203, 0, 113, 9), 3737);
		let (made, tip): (Hash, _) = (self.dice.bytes(), self.tip.clone());
		let tip_id = tip.as_ref().map_or(made, |(id, ..)| *id);
		let at = DEFAULTS[self.dice.of(0..=15) as usize].at;
		let mut put = |bytes: &[u8]| {
			out[..bytes.len()].copy_from_slice(bytes);
			bytes.len()
		};
		match self.dice.of(0..=17) {
			0 => put(&packet::ping(theirs, self.dice.bytes())),
			1 => put(&packet::get_peers(theirs)),
			2 => packet::peers(theirs, self.node, &[nobody; 228], out),
			3 => packet::announce(theirs, &[nobody; 10], out),
			4 | 5 => match tip {
				Some((.., mut tip)) => {
					tip[2..2 + theirs.len()].copy_from_slice(&theirs);
					put(&tip)
				}
				None => self.garbage(out),
			},
			6 | 7 => {
				let some = [(); HAVE_MOST].map(|()| (self.dice.bytes(), 6_400));
				packet::have(theirs, &some, out)
			}
			8 => {
				let follows: Follows =
					std::array::from_fn(|n| DEFAULTS.get(n).map(|rule| rule.follow()));
				packet::follows(theirs, &follows, out)
			}
			9 => packet::get_followers(theirs, at, out),
			10 => packet::have_leaves(theirs, (&made, at, true), out),
			11 => self.asks_for_nothing(Asked::Tx, made, theirs, out),
			12 => self.asks_for_nothing(Asked::Block, tip_id, theirs, out),
			13 => self.asks_for_nothing(Asked::Headers, tip_id, theirs, out),
			14 => self.asks_for_nothing(Asked::Leaves(at), made, theirs, out),
			15 => self.asks_for_nothing(Asked::State(Unit::TOP), made, theirs, out),
			16 => part(
				(Type::TxFragment, made[..16].try_into().expect("16 bytes")),
				&made,
				0,
				out,
			),
			_ => self.garbage(out),
		}
	}

	/// An ask for a part of `asked` of `block`, into `out`: its length.
	fn asks_for_nothing(
		&mut self,
		asked: Asked,
		block: Hash,
		challenge: Id,
		out: &mut [u8; MAX_PACKET_SIZE],
	) -> usize {
		let mut runs = [Run::default(); MAX_RUNS];
		runs[0] = Run { first: 0, count: 1 };
		let ask = GetBlock {
			asked,
			challenge,
			block,
			height: 0,
			rate: u32::MAX,
			burst: 1,
			runs,
			len: 1,
		};
		packet::get_block(self.dice.bytes(), &ask, out)
	}

	fn garbage(&mut self, out: &mut [u8; MAX_PACKET_SIZE]) -> usize {
		*out = self.dice.bytes();
		self.dice.of(0..=MAX_PACKET_SIZE as u64) as usize
	}
}

/// The part `seq` of `whole`, as a packet of this kind that answers the ask `id`, into `out`:
/// its length.
pub fn part(
	(kind, id): (Type, Id),
	whole: &[u8],
	seq: u16,
	out: &mut [u8; MAX_PACKET_SIZE],
) -> usize {
	match kind {
		Type::BlockFragment => packet::block_fragment(id, whole, seq, out),
		Type::Headers => packet::headers_fragment(id, whole, seq, out),
		Type::State => packet::state_fragment(id, whole, seq, out),
		Type::TxFragment => packet::tx_fragment(id, whole, seq, out),
		kind => packet::piece_fragment((kind, id), whole, seq, out),
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::made::{Block, Made};
	use crate::payments::{Signer, read};
	use tabminer::transaction::{Draft, Input, output};

	/// What a node would be: it only takes in what comes.
	struct Node(UdpSocket, SocketAddrV4);

	impl Node {
		fn new() -> Self {
			let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
			let hung = Some(Duration::from_secs(60));
			socket.set_read_timeout(hung).unwrap();
			let port = socket.local_addr().unwrap().port();
			Self(socket, SocketAddrV4::new(Ipv4Addr::LOCALHOST, port))
		}

		fn came(&self) -> Vec<u8> {
			let mut bytes = [0; 2048];
			let len = self.0.recv(&mut bytes).expect("a packet");
			bytes[..len].to_vec()
		}
	}

	/// The node's number in all of it.
	const NODE: Id = [200; 16];

	/// `gang`'s `n`th host, connected at `now` to `node`.
	fn connected(gang: &mut Gang, n: usize, node: &Node, now: Instant) -> Host {
		let mut host = gang.host(now).unwrap();
		gang.acts(&mut host, now);
		let hello = node.came();
		assert_eq!(packet::hello_echo(&hello), Some(NO_ECHO));
		let hello = packet::hello(NODE, host.ours);
		gang.came(n, &mut host, &hello, now);
		assert_eq!(packet::hello_echo(&node.came()), Some(NODE));
		host
	}

	#[test]
	fn kinds_are_told_by_name() {
		let all = Plan::kinds("all").unwrap();
		let names: Vec<_> = all.iter().map(|kind| kind.about().0).collect();
		assert_eq!(Plan::kinds(&names.join(",")), Some(all.clone()));
		let some = Some(vec![Kind::Slow, Kind::Costly]);
		assert_eq!(Plan::kinds("slow,costly"), some);
		for bad in ["", "slow,", "slow, costly", "fast", "all,slow"] {
			assert_eq!(Plan::kinds(bad), None, "{bad}");
		}
		let connects = all.iter().filter(|kind| **kind != Kind::Strangers);
		let hosts: usize = connects.map(|kind| kind.about().1).sum();
		assert_eq!(hosts, MOST);
	}

	/// A log of a block and three payments, each told of by two hosts: one tells of the
	/// second in a packet with the third.
	fn told() -> Traffic {
		let have = |ids: &[u8]| {
			let entries: Vec<_> = ids.iter().map(|id| ([*id; 32], 6_400)).collect();
			let mut out = [0; MAX_PACKET_SIZE];
			let len = packet::have(NODE, &entries, &mut out);
			out[..len].to_vec()
		};
		let block = Block::after(None, 1);
		let mut log = Made::default();
		log.shakes(0, 1, 5, NODE[0]);
		log.shakes(0, 2, 6, NODE[0]);
		// (The node asks for it, so the log has it.)
		log.sent(900, 1, &block.ask([1; 16], [5; 16]));
		log.sent(950, 2, &block.tip([6; 16]));
		(0..3).for_each(|seq| log.came(900, 1, &block.part([1; 16], seq)));
		for (at, host, packet) in [
			(1000, 1, have(&[1])),
			(1010, 2, have(&[1, 2])),
			(1500, 1, block.tip(NODE)),
			(1501, 2, block.tip(NODE)),
			(2000, 1, have(&[2, 3])),
		] {
			log.came(at, host, &packet);
		}
		let mut traffic = Traffic::default();
		traffic.add(&log.0);
		traffic
	}

	#[test]
	fn they_tell_of_all_before_the_logs_hosts_do() {
		let (traffic, node, began) = (told(), Node::new(), Instant::now());
		let due = |at| began + at;
		let ms = Duration::from_millis;
		let ids = |packet: &[u8]| -> Vec<u8> {
			let have = packet::read_have(packet).unwrap();
			have.map(|(id, _)| id[0]).collect()
		};
		let mut gang = Gang::new(Kind::Withheld, 0, node.1, &traffic, due);
		let tells = gang.tells.iter().map(|(at, packet)| (*at, ids(packet)));
		let each = [(950, vec![1]), (960, vec![2]), (1950, vec![3])];
		assert_eq!(
			tells.collect::<Vec<_>>(),
			each.map(|(at, ids)| (due(ms(at)), ids))
		);
		let mut host = connected(&mut gang, 0, &node, began);
		gang.acts(&mut host, due(ms(949)));
		assert!(host.out.is_empty());
		gang.acts(&mut host, due(ms(960)));
		let out: Vec<_> = host.out.drain(..).collect();
		assert_eq!(
			out.iter().map(|have| ids(have)).collect::<Vec<_>>(),
			[[1], [2]]
		);
		assert!(
			out.iter()
				.all(|have| Header::parse(have).unwrap().id == NODE)
		);
		// It's asked for one, and gives nothing.
		let ask = crate::made::ask([7; 16], host.ours, Asked::Tx, ([1; 32], 0));
		gang.came(0, &mut host, &ask, due(ms(970)));
		gang.acts(&mut host, due(ms(970)));
		assert!(host.out.is_empty());
		// Of what's over when it connects, it tells nothing.
		let mut late = gang.host(due(ms(1000))).unwrap();
		gang.acts(&mut late, due(ms(1000)));
		assert_eq!(late.told, 2);
		// Those of blocks tell of the one.
		let blocks = Gang::new(Kind::Blocks, 0, node.1, &traffic, due);
		let [(at, tip)] = &blocks.tells[..] else {
			panic!("one block");
		};
		assert_eq!(*at, due(ms(1450)));
		assert_eq!(packet::read_tip(tip).unwrap().header.height, 1);
	}

	/// Half of those that tell of blocks give false parts, all as long as the true ones. One
	/// that's banned for it is another as it comes again.
	#[test]
	fn false_parts_are_as_long_as_the_true_ones() {
		let (traffic, node, now) = (told(), Node::new(), Instant::now());
		let mut gang = Gang::new(Kind::Blocks, 0, node.1, &traffic, |at| now + at);
		let mut hosts = [0, 1].map(|n| connected(&mut gang, n, &node, now));
		let block = Block::after(None, 1);
		for (n, host) in hosts.iter_mut().enumerate() {
			gang.came(n, host, &block.ask([7; 16], host.ours), now);
		}
		assert!(hosts[1].out.is_empty());
		assert_eq!(hosts[0].out.len(), 3);
		for (seq, part) in (0..).zip(&hosts[0].out) {
			let mut part = part.clone();
			let real = block.part([7; 16], seq);
			assert_ne!(part, real);
			part[packet::HEADER_SIZE] ^= 1;
			assert_eq!(part, real);
		}
		let was = hosts[0].ours;
		let goodbye = Header::single(Type::Goodbye, was).to_bytes();
		gang.came(0, &mut hosts[0], &goodbye, now);
		assert!(gang.is_let_go(&hosts[0]) && hosts[0].out.is_empty());
		assert_eq!((gang.did.connected, gang.did.ended), (2, 1));
		let again = connected(&mut gang, 0, &node, now);
		assert_ne!(again.ours, was);
		let ports = [&again, &hosts[0]].map(|host| host.socket.local_addr().unwrap());
		assert_ne!(ports[0], ports[1]);
	}

	#[test]
	fn costly_ones_are_given_as_they_are_and_one_unsigned() {
		let (node, now) = (Node::new(), Instant::now());
		let mut signer = Signer::new(1, 2);
		let coin = output(&signer.address, 10_000_000, &[0; 16]);
		let drafts = (0..3).map(|at| {
			let input = (signer.address, Input::of(at, &coin));
			Draft::new(&[input], &[output(&signer.address, 1_000_000, &[0; 16])]).unwrap()
		});
		let costly = signer.sign(drafts.collect()).unwrap();
		let traffic = Traffic {
			costly: costly.clone(),
			..Traffic::default()
		};
		for (kind, which) in [(Kind::Costly, 0..2), (Kind::Unsigned, 2..3)] {
			let mut gang = Gang::new(kind, 0, node.1, &traffic, |at| now + at);
			let mut host = connected(&mut gang, 0, &node, now);
			// It tells of them, and again.
			for at in [now, now + TELLS_EVERY] {
				gang.acts(&mut host, at);
				let told = host.out.pop_front().unwrap();
				let told: Vec<_> = packet::read_have(&told).unwrap().collect();
				let own = costly[which.clone()].iter();
				let own = own.map(|tx| (read(tx).commitment(&MAIN), tx.len() as u32));
				assert_eq!(told, own.collect::<Vec<_>>());
				gang.acts(&mut host, at);
				assert!(host.out.is_empty());
			}
			let tx = &costly[which.start];
			let id = read(tx).commitment(&MAIN);
			let ask = crate::made::ask([7; 16], host.ours, Asked::Tx, (id, 0));
			gang.came(0, &mut host, &ask, now);
			let given: Vec<u8> = (host.out.iter())
				.flat_map(|part| part[packet::HEADER_SIZE..].to_vec())
				.collect();
			assert_eq!(
				(given.len(), &given == tx),
				(tx.len(), kind == Kind::Costly)
			);
			assert_eq!(read(&given).commitment(&MAIN), id);
			assert_eq!(read(&given).verify(&MAIN).is_ok(), kind == Kind::Costly);
		}
	}

	/// A greedy one and a slow one ask for as much as a node keeps of a host's asks: of the
	/// tip they were told of.
	#[test]
	fn they_ask_for_all_a_host_may() {
		let (traffic, node, now) = (told(), Node::new(), Instant::now());
		let block = Block::after(None, 1);
		for (kind, pace) in [(Kind::Greedy, GREEDY_PACE), (Kind::Slow, (1, 1))] {
			let mut gang = Gang::new(kind, 0, node.1, &traffic, |at| now + at);
			let mut host = connected(&mut gang, 0, &node, now);
			gang.acts(&mut host, now);
			assert_eq!(gang.did.sent, 0, "it knows of no block yet");
			let tip = block.tip(host.ours);
			gang.came(0, &mut host, &tip, now);
			host.next = now;
			gang.acts(&mut host, now);
			assert_eq!(gang.did.sent, ASKS + UNIT_ASKS);
			for n in 0..ASKS + UNIT_ASKS {
				let ask = packet::read_get_block(&node.came()).unwrap();
				assert_eq!((ask.rate, ask.burst), pace);
				assert_eq!(ask.challenge, NODE);
				assert_eq!(ask.asked == Asked::Block, n < ASKS);
				let states = matches!(ask.asked, Asked::State(_));
				assert_eq!(states, n >= ASKS + DEFAULTS.len());
				if n < ASKS {
					assert_eq!((ask.block, ask.height), (block.id(), 1));
					assert_eq!(ask.runs(), [Run { first: 0, count: 3 }]);
				}
			}
		}
	}

	/// A flood is as many packets as it's to be, of all kinds: of a stranger's none has the
	/// node's number, and of another's all that need it.
	#[test]
	fn a_flood_is_of_every_kind() {
		let (traffic, node, now) = (told(), Node::new(), Instant::now());
		for (kind, kinds) in [(Kind::Strangers, 4), (Kind::Flood, 14)] {
			let mut gang = Gang::new(kind, 40_000, node.1, &traffic, |at| now + at);
			let mut host = match kind {
				Kind::Strangers => gang.host(now).unwrap(),
				_ => connected(&mut gang, 0, &node, now),
			};
			let block = Block::after(None, 1);
			let tip = block.tip(host.ours);
			gang.came(0, &mut host, &tip, now);
			let mut seen = HashSet::new();
			for ms in 1..=100 {
				let sent = gang.did.sent;
				gang.acts(&mut host, now + Duration::from_millis(ms));
				// (As it's reckoned, one may be a moment late.)
				assert!((gang.did.sent as u64).abs_diff(10 * ms) <= 1);
				for _ in sent..gang.did.sent {
					let bytes = node.came();
					if let Ok(header) = Header::parse(&bytes) {
						seen.insert(header.kind as u8);
						assert!(kind == Kind::Flood || header.id != NODE);
					}
				}
			}
			assert!(seen.len() >= kinds, "{kind:?}: {seen:?}");
			// A second in which it did nothing isn't made up for.
			let sent = gang.did.sent;
			gang.acts(&mut host, now + Duration::from_millis(1_100));
			assert_eq!(gang.did.sent, sent + FLOOD_AT_ONCE);
			(0..FLOOD_AT_ONCE).for_each(|_| drop(node.came()));
		}
	}

	/// All kinds at once, by their threads, until it's over.
	#[test]
	fn each_kind_says_what_it_did() {
		let (traffic, node, now) = (told(), Node::new(), Instant::now());
		let plan = Plan {
			kinds: Plan::kinds("all").unwrap(),
			flood: 100,
		};
		let over = AtomicBool::new(false);
		let did = thread::scope(|scope| {
			let did = scope.spawn(|| attack(&plan, node.1, &traffic, |at| now + at, &over));
			// All that connect say so; and strangers send theirs.
			let mut hosts = HashSet::new();
			while hosts.len() < MOST + Kind::Strangers.about().1 {
				let mut bytes = [0; 2048];
				hosts.insert(node.0.recv_from(&mut bytes).expect("a packet").1);
			}
			over.store(true, Relaxed);
			did.join().unwrap().unwrap()
		});
		assert_eq!(
			did.iter().map(|did| did.kind).collect::<Vec<_>>(),
			plan.kinds
		);
		// (Nothing came of it, as the node said nothing.)
		assert!(did.iter().all(|did| did.in_vain() && did.connected == 0));
		let mut one = did[2].clone();
		one.got.insert("GET_TX".into(), 1);
		assert!(!one.in_vain() && one.name() == "costly");
	}
}
