//! The traffic, sent to a node: each host from a socket of its own.
//!
//! One thread does all: it sends what the hosts did, when they did it, and
//! what they answer. A thread for each host only takes in what the node sends
//! it, with the time it came: one that did more would be late for the next,
//! and the system drops what isn't taken in.

use crate::hostile::{self, Did, Plan, attack};
use crate::measure::Measured;
use crate::memory::{Memory, Process};
use crate::traffic::{Do, Id, Said, Store, Tip, Told, Traffic, batch};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap, HashMap, HashSet, VecDeque};
use std::net::{Ipv4Addr, SocketAddrV4, UdpSocket};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::thread;
use std::time::{Duration, Instant};
use tabminer::domain::Hash;
use tabminer::fetch::{ASKS, UNIT_ASKS};
use tabminer::ip::is_local;
use tabminer::packet::{
	self, Asked, BATCH, GetBlock, Header, MAX_ASKED, MAX_PACKET_SIZE, MAX_RUNS, NO_ECHO, Run, Type,
};
use tabminer::rand::Rng;

/// How often the side of a connection with the smaller number says it's
/// there.
const PING_EVERY: Duration = Duration::from_secs(25);
/// A host whose `HELLO` isn't answered says it again after this, so often.
const RETRY: Duration = Duration::from_millis(if cfg!(test) { 200 } else { 1000 });
const TRIES: u32 = 10;
/// It's over when all has been sent, and the node has done all that's
/// expected or been silent this long.
const QUIET: Duration = Duration::from_secs(10);
/// How much of what it's late with a host makes up for, sending what it's
/// asked for: as the node does.
const CATCH_UP: Duration = Duration::from_millis(50);
/// How many asks a host has out at once at the most, as a node does: for blocks and headers,
/// and for what's smaller, units of the state, leaves and files. Those past it wait until
/// one is answered: the node under test keeps no more of a host's.
const OUT: [usize; 2] = [ASKS, UNIT_ASKS];
/// An ask that isn't answered for so long is given up: it has no place among those.
const GIVES_UP: Duration = Duration::from_secs(60);
/// How far below its tip a node can go over to another chain: it has the
/// headers from there up, and may ask for them.
const REORG: u32 = 1008;
/// The most that anything is waited for before looking whether it's over.
const LOOK: Duration = Duration::from_millis(100);

/// How it went.
#[derive(Debug, Default)]
pub struct Played {
	pub measured: Measured,
	/// How long it took.
	pub took: Duration,
	/// How many hosts were ever connected.
	pub connected: usize,
	/// Connections the node ended.
	pub ended: usize,
	/// Packets not sent, as their host's connection had ended.
	pub unsent: usize,
	/// Asks that waited for the node to tell of what they're for, the
	/// longest wait, and those it never told of.
	pub held: usize,
	pub longest_held: Duration,
	pub never: usize,
	/// Asks that waited as their host had as many out as it may ([`OUT`]), and the longest
	/// wait.
	pub queued: usize,
	pub longest_queued: Duration,
	/// Asks of the node for what no log has, of each kind.
	pub lacking: BTreeMap<String, usize>,
	/// Parts the node sent of what the logs have too, and those of them that
	/// weren't the same, of each kind.
	pub compared: usize,
	pub wrong: BTreeMap<String, usize>,
	/// How late a packet was sent, at the most.
	pub late: Duration,
	/// The tip the node told of last.
	pub tip: Option<Tip>,
	/// The transactions it told the host of that shows what it has
	/// ([`Traffic::pool`]).
	pub pool: HashSet<Hash>,
	/// Packets the system dropped, as whoever they were for didn't take them in
	/// time: the node, and the hosts. None, if it doesn't say.
	pub lost: Option<(u64, u64)>,
	/// The node's memory: if it's on this machine, which says.
	pub memory: Option<Memory>,
	/// What hostile hosts did meanwhile, each kind.
	pub hostile: Vec<Did>,
}

/// How many packets have been dropped at each port of this machine, as Linux
/// has it in `/proc/net/udp`: `text`, whose lines are of a socket each, the
/// second word its address and the last how many.
fn drops(text: &str) -> HashMap<u16, u64> {
	let lines = text.lines().skip(1).filter_map(|line| {
		let (_, port) = line.split_whitespace().nth(1)?.split_once(':')?;
		let dropped = line.split_whitespace().last()?.parse().ok()?;
		Some((u16::from_str_radix(port, 16).ok()?, dropped))
	});
	lines.fold(HashMap::new(), |mut ports, (port, dropped): (_, u64)| {
		*ports.entry(port).or_default() += dropped;
		ports
	})
}

/// Sends `traffic` to the node at `node`, `speed` times as fast as it was
/// logged; and has the hostile hosts of `plan` there meanwhile.
pub fn play(
	traffic: &Traffic,
	node: SocketAddrV4,
	speed: f64,
	plan: Option<&Plan>,
) -> Result<Played, String> {
	if !is_local(*node.ip()) {
		return Err(format!("{node} isn't on this machine or its network"));
	}
	let from = match node.ip().is_loopback() {
		true => Ipv4Addr::LOCALHOST,
		false => Ipv4Addr::UNSPECIFIED,
	};
	let socket = || -> std::io::Result<UdpSocket> {
		let socket = UdpSocket::bind((from, 0))?;
		socket.connect(node)?;
		socket.set_read_timeout(Some(LOOK))?;
		Ok(socket)
	};
	let sockets: Result<Vec<_>, _> = (0..traffic.hosts).map(|_| socket()).collect();
	let sockets = sockets.map_err(|error| format!("a host's socket: {error}"))?;
	let mut rng = Rng::new().map_err(|error| error.to_string())?;
	let below = [rng.bytes(), rng.bytes()];
	let over = AtomicBool::new(false);
	let dropped = || Some(drops(&std::fs::read_to_string("/proc/net/udp").ok()?));
	let at = |ports: &HashMap<u16, u64>, port| ports.get(&port).copied().unwrap_or(0);
	// (A node elsewhere isn't among them.)
	let before = dropped().filter(|_| node.ip().is_loopback());
	let process = (node.ip().is_loopback()).then(|| Process::at(node.port()));
	let mut played = thread::scope(|scope| {
		let (hears, heard) = channel();
		for (host, socket) in sockets.iter().enumerate() {
			let (hears, over) = (hears.clone(), &over);
			scope.spawn(move || hear(host, socket, &hears, over));
		}
		let play = Play::new(traffic, &sockets, speed, below);
		let (began, over) = (play.began, &over);
		let hostile = plan.map(|plan| {
			let due = move |at: Duration| began + at.div_f64(speed);
			scope.spawn(move || attack(plan, node, traffic, due, over))
		});
		let played = play.run(&heard);
		over.store(true, Relaxed);
		let mut played = played?;
		if let Some(hostile) = hostile {
			let did = hostile.join().expect("no panic");
			played.hostile = did.map_err(|error| format!("a hostile host's socket: {error}"))?;
		}
		Ok::<_, String>(played)
	})?;
	if let Some((before, after)) = before.zip(dropped()) {
		let ports = sockets.iter().filter_map(|socket| socket.local_addr().ok());
		let hosts = ports.map(|addr| at(&after, addr.port())).sum();
		let node = at(&after, node.port()).saturating_sub(at(&before, node.port()));
		played.lost = Some((node, hosts));
	}
	played.memory = process.flatten().and_then(|process| process.memory());
	Ok(played)
}

/// A packet the node sent: to which host, and when it came.
struct Heard {
	host: usize,
	at: Instant,
	packet: Vec<u8>,
}

/// Takes in what the node sends `host`, until it's over.
fn hear(host: usize, socket: &UdpSocket, hears: &Sender<Heard>, over: &AtomicBool) {
	let mut bytes = [0; 2048];
	while !over.load(Relaxed) {
		// (An error is nothing in time, or no node there, or not yet.)
		if let Ok(len) = socket.recv(&mut bytes) {
			let (at, packet) = (Instant::now(), bytes[..len].to_vec());
			let _ = hears.send(Heard { host, at, packet });
		}
	}
}

/// A connection, as its host has it.
#[derive(Clone, Copy)]
enum Link {
	Off,
	/// It has said `HELLO`, so many times.
	Shaking(Id, u32),
	On {
		ours: Id,
		theirs: Id,
	},
}

/// What the node asked a host for, being sent.
struct Answer {
	id: Id,
	kind: Type,
	/// The block, if it's one.
	block: Option<Hash>,
	bytes: Arc<Vec<u8>>,
	/// The parts still to be sent.
	seqs: VecDeque<u16>,
	/// Bytes a second, and packets at once.
	rate: u32,
	burst: u16,
}

struct Host<'a> {
	socket: &'a UdpSocket,
	link: Link,
	/// What it did while it was connecting.
	queue: VecDeque<usize>,
	/// What it's sending the node, the first first: the node takes a part of
	/// a later answer to say that the one before is over.
	answers: VecDeque<Answer>,
	/// When it sends more of that.
	next: Instant,
	/// Its asks that are out, by what they're for ([`OUT`]): their IDs, and when they were
	/// sent, the first first.
	out: [VecDeque<(Id, Instant)>; 2],
	/// Those that wait to be: the events they are, and since when.
	waits: [VecDeque<(usize, Instant)>; 2],
}

/// Which of a host's asks (see [`OUT`]) one of `asked` is among: none, if it has any number of
/// those out, as of transactions.
fn among(asked: Asked) -> Option<usize> {
	match asked {
		Asked::Tx => None,
		Asked::Block | Asked::Headers => Some(0),
		_ => Some(1),
	}
}

/// Something to do at a time that isn't the log's.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Job {
	/// Say `HELLO` again, if it's still not answered.
	Retry(usize, Id),
	/// Say it's there, if that's still its number.
	Ping(usize, Id),
	/// Send more of what it's asked for.
	Answer(usize),
	/// Send the ask that's this event.
	Ask(usize),
	/// Send those of the host's asks that wait, if what's out is to be given up.
	GiveUp(usize, usize),
}

/// An ask of something the node tells of.
struct Held {
	event: usize,
	/// How long after the node told of it, in the log.
	after: Duration,
	/// When it was due.
	since: Instant,
}

/// Something whole, and how many bytes each part of it has.
type Whole = (Arc<Vec<u8>>, usize);

struct Play<'a> {
	traffic: &'a Traffic,
	speed: f64,
	began: Instant,
	hosts: Vec<Host<'a>>,
	jobs: BinaryHeap<Reverse<(Instant, Job)>>,
	/// What the node has told of, and when it first did.
	told: HashMap<Told, Instant>,
	/// What it has said it has of leaves and files.
	shared: HashSet<Said>,
	/// The asks that wait for the node to tell of what they're for.
	held: Vec<(Told, Held)>,
	/// What each host's asks are to be answered, by their IDs, if the logs
	/// have it.
	expected: HashMap<(usize, Id), Whole>,
	/// The IDs of the asks for the headers from before the logs, until they're
	/// asked.
	below: Option<[Id; 2]>,
	below_ids: [Id; 2],
	/// Headers from before the logs, by their ids: the node's own.
	store: Store,
	/// When it was last sent anything the logs have, or sent anything but to
	/// say it's there.
	stirred: Instant,
	so_far: Played,
}

impl<'a> Play<'a> {
	fn new(traffic: &'a Traffic, sockets: &'a [UdpSocket], speed: f64, below: [Id; 2]) -> Self {
		let now = Instant::now();
		let host = |socket| Host {
			socket,
			link: Link::Off,
			queue: VecDeque::new(),
			answers: VecDeque::new(),
			next: now,
			out: Default::default(),
			waits: Default::default(),
		};
		Self {
			traffic,
			speed,
			began: now,
			hosts: sockets.iter().map(host).collect(),
			jobs: BinaryHeap::new(),
			told: HashMap::new(),
			shared: HashSet::new(),
			held: Vec::new(),
			expected: HashMap::new(),
			below: Some(below),
			below_ids: below,
			store: Store::default(),
			stirred: now,
			so_far: Played::default(),
		}
	}

	/// Does all there is to do as it's due, and hears what the node sends,
	/// until it's over.
	fn run(mut self, heard: &Receiver<Heard>) -> Result<Played, String> {
		let mut next = 0;
		loop {
			let now = Instant::now();
			let event = self
				.traffic
				.events
				.get(next)
				.map(|event| self.due(event.at));
			let job = self.jobs.peek().map(|Reverse((at, _))| *at);
			if let Some(due) = event.filter(|due| *due <= now) {
				self.so_far.late = self.so_far.late.max(now - due);
				self.event(next, now);
				next += 1;
			} else if job.is_some_and(|due| due <= now) {
				if let Some(Reverse((_, job))) = self.jobs.pop() {
					self.job(job, now);
				}
			} else if self.so_far.connected == 0 && now - self.began > RETRY * TRIES {
				return Err("nothing answers there: is the node running?".to_string());
			} else if event.is_none() && self.is_done(now) {
				break;
			}
			// What has come is taken between any two things that are due.
			let until = [event, job].into_iter().flatten().min();
			let wait = until.map_or(LOOK, |due| LOOK.min(due.saturating_duration_since(now)));
			if let Ok(Heard { host, at, packet }) = heard.recv_timeout(wait) {
				self.came(host, &packet, at);
			}
		}
		self.so_far.took = self.began.elapsed();
		self.so_far.never = self.held.len();
		// What was never sent was never answered.
		for host in 0..self.hosts.len() {
			let waits = std::mem::take(&mut self.hosts[host].waits);
			for (n, since) in waits.into_iter().flatten() {
				if let Do::Send { packet, .. } = &self.traffic.events[n].what
					&& let Ok(header) = Header::parse(packet)
				{
					let at = self.at(since);
					self.so_far.measured.asked(host, at, (&header, packet));
				}
			}
		}
		Ok(self.so_far)
	}

	fn due(&self, at: Duration) -> Instant {
		self.began + at.div_f64(self.speed)
	}

	fn at(&self, now: Instant) -> Duration {
		now - self.began
	}

	fn later(&mut self, at: Instant, job: Job) {
		self.jobs.push(Reverse((at, job)));
	}

	/// Whether nothing more is to come: all is answered, and the node has the
	/// tip the logs end with; or it isn't going to.
	fn is_done(&self, now: Instant) -> bool {
		let idle = |host: &Host| {
			host.answers.is_empty()
				&& host.waits.iter().all(VecDeque::is_empty)
				&& !matches!(host.link, Link::Shaking(..))
		};
		let tip = self.so_far.tip.map(|tip| tip.id);
		let expected = self.traffic.tip.map(|tip| tip.id);
		let asks = |Reverse((_, job)): &_| matches!(job, Job::Ask(_));
		let all = self.held.is_empty()
			&& !self.jobs.iter().any(asks)
			&& self.so_far.measured.is_done()
			&& self.traffic.measured.lost(&self.so_far.measured) == 0
			&& self.traffic.measured.lost_files(&self.so_far.measured) == 0
			&& (self.traffic.pool.as_ref())
				.is_none_or(|pool| pool.ids.is_subset(&self.so_far.pool))
			&& self.hosts.iter().all(idle)
			&& (expected.is_none() || tip == expected);
		all || now - self.stirred > QUIET
	}

	/// A socket's send: one that fails is a packet lost, as any may be.
	fn say(&self, host: usize, bytes: &[u8]) {
		let _ = self.hosts[host].socket.send(bytes);
	}

	/// The event `n` is due.
	fn event(&mut self, n: usize, now: Instant) {
		self.stirred = now;
		let event = &self.traffic.events[n];
		let host = &mut self.hosts[event.host];
		match &event.what {
			Do::Connect(ours) => {
				host.link = Link::Shaking(*ours, 0);
				self.job(Job::Retry(event.host, *ours), now);
			}
			_ if matches!(host.link, Link::Shaking(..)) => host.queue.push_back(n),
			Do::Leave => self.leave(event.host),
			Do::Send { needs, .. } => match needs {
				None => self.packet(n, now),
				Some((needs, after)) => {
					let held = Held {
						event: n,
						after: after.div_f64(self.speed),
						since: now,
					};
					match self.told.get(needs) {
						Some(told) => self.release(held, *told, now),
						None => self.held.push((*needs, held)),
					}
				}
			},
		}
	}

	/// Sends the packet of the event `n`; or if it's an ask and its host has as many out as it
	/// may, once one of those is answered.
	fn packet(&mut self, n: usize, now: Instant) {
		let event = &self.traffic.events[n];
		let ask = match &event.what {
			Do::Send { packet, asks, .. } if *asks => packet::read_get_block(packet),
			_ => None,
		};
		let Some(which) = ask.and_then(|ask| among(ask.asked)) else {
			return self.send(n, now);
		};
		self.hosts[event.host].waits[which].push_back((n, now));
		self.ask_more(event.host, which, now);
		if self.hosts[event.host].waits[which].len() == 1 {
			self.give_up_later(event.host, which);
		}
	}

	/// Sends those of `host`'s asks that wait, as many as it may have out.
	fn ask_more(&mut self, host: usize, which: usize, now: Instant) {
		let old = |sent: Instant| now.saturating_duration_since(sent) >= GIVES_UP;
		while let Some(&(_, sent)) = self.hosts[host].out[which].front()
			&& old(sent)
		{
			self.hosts[host].out[which].pop_front();
		}
		while self.hosts[host].out[which].len() < OUT[which]
			&& let Some((n, since)) = self.hosts[host].waits[which].pop_front()
		{
			if let (Link::On { .. }, Do::Send { packet, .. }) =
				(self.hosts[host].link, &self.traffic.events[n].what)
				&& let Ok(header) = Header::parse(packet)
			{
				self.hosts[host].out[which].push_back((header.id, now));
			}
			let waited = now.saturating_duration_since(since);
			if !waited.is_zero() {
				self.so_far.queued += 1;
				self.so_far.longest_queued = self.so_far.longest_queued.max(waited);
			}
			self.send(n, now);
		}
	}

	/// The first of `host`'s asks that are out is given up when its time comes, if it's
	/// still out, for one that waits.
	fn give_up_later(&mut self, host: usize, which: usize) {
		if let Some(&(_, sent)) = self.hosts[host].out[which].front() {
			self.later(sent + GIVES_UP, Job::GiveUp(host, which));
		}
	}

	/// Sends the packet of the event `n`.
	fn send(&mut self, n: usize, now: Instant) {
		let event = &self.traffic.events[n];
		let Do::Send {
			packet,
			number,
			asks,
			..
		} = &event.what
		else {
			return;
		};
		let link = self.hosts[event.host].link;
		let mut packet = packet.clone();
		match (link, number) {
			(Link::On { theirs, .. }, Some(at)) => {
				packet[*at..at + theirs.len()].copy_from_slice(&theirs);
			}
			(_, None) => {}
			(_, Some(_)) => {
				self.so_far.unsent += 1;
				return;
			}
		}
		if let (true, Ok(header)) = (*asks, Header::parse(&packet)) {
			if let Some(ask) = packet::read_get_block(&packet) {
				// As much faster as all else: the rate is before the burst (2),
				// the count of runs (1) and the runs (4 each).
				let rate = (f64::from(ask.rate) * self.speed).max(1.0) as u32;
				let at = packet.len() - 4 * ask.runs().len() - 7;
				packet[at..at + 4].copy_from_slice(&rate.to_be_bytes());
				if let Some(bytes) = self.traffic.store.find(&ask, &packet) {
					let size = ask.asked.part_size();
					self.expected.insert((event.host, header.id), (bytes, size));
				}
			}
			let at = self.at(now);
			self.so_far
				.measured
				.asked(event.host, at, (&header, &packet));
		}
		for (id, _) in packet::read_have(&packet)
			.filter(|_| number.is_some() && packet[1] == Type::Have as u8)
			.into_iter()
			.flatten()
		{
			let at = self.at(now);
			self.so_far.measured.offered(Told::Tx(id), at);
		}
		if let (Some(Type::HaveLeaves), true) = (Type::from_u8(packet[1]), number.is_some())
			&& let Some(said) = packet::read_have_leaves(&packet)
		{
			let at = self.at(now);
			for what in self.traffic.store.shared(&said) {
				self.so_far.measured.offered(what, at);
			}
		}
		self.say(event.host, &packet);
	}

	/// The node tells of `what`: the asks that waited for it can be sent.
	fn told(&mut self, what: Told, now: Instant) {
		if self.told.contains_key(&what) {
			return;
		}
		self.told.insert(what, now);
		let (held, rest) = std::mem::take(&mut self.held)
			.into_iter()
			.partition(|(needs, _)| *needs == what);
		self.held = rest;
		let held: Vec<(Told, Held)> = held;
		for (_, held) in held {
			self.release(held, now, now);
		}
	}

	/// Sends `held`, what it's for being told of at `told`: as long after as
	/// it was in the log, if that isn't past.
	fn release(&mut self, held: Held, told: Instant, now: Instant) {
		let at = told + held.after;
		// (In the log it was as long after, to the millisecond.)
		let waited = at.saturating_duration_since(held.since);
		if waited < Duration::from_millis(1) {
			return self.packet(held.event, now);
		}
		self.so_far.held += 1;
		self.so_far.longest_held = self.so_far.longest_held.max(waited);
		self.later(at, Job::Ask(held.event));
	}

	/// `host` has no connection any more.
	fn leave(&mut self, host: usize) {
		let host = &mut self.hosts[host];
		host.link = Link::Off;
		host.answers.clear();
		for (out, waits) in host.out.iter_mut().zip(&mut host.waits) {
			out.clear();
			self.so_far.unsent += waits.len();
			waits.clear();
		}
	}

	fn job(&mut self, job: Job, now: Instant) {
		match job {
			Job::Retry(host, ours) => match self.hosts[host].link {
				Link::Shaking(id, tries) if id == ours && tries < TRIES => {
					self.hosts[host].link = Link::Shaking(ours, tries + 1);
					self.say(host, &packet::hello(ours, NO_ECHO));
					self.later(now + RETRY, job);
				}
				Link::Shaking(id, _) if id == ours => {
					// It never answered, so nothing it did can be done.
					self.leave(host);
					self.unqueue(host, now);
				}
				_ => {}
			},
			Job::Ping(host, ours) => match self.hosts[host].link {
				Link::On { ours: id, theirs } if id == ours => {
					let nonce = (self.at(now).as_nanos() as u64).to_be_bytes();
					let packet = packet::ping(theirs, nonce);
					let header = Header::single(Type::Ping, theirs);
					let at = self.at(now);
					self.so_far.measured.asked(host, at, (&header, &packet));
					self.say(host, &packet);
					self.later(now + PING_EVERY, job);
				}
				_ => {}
			},
			Job::Answer(host) => self.answer(host, now),
			Job::Ask(event) => self.packet(event, now),
			Job::GiveUp(host, which) => {
				self.ask_more(host, which, now);
				if !self.hosts[host].waits[which].is_empty() {
					self.give_up_later(host, which);
				}
			}
		}
	}

	/// What `host` did while it was connecting, done.
	fn unqueue(&mut self, host: usize, now: Instant) {
		while let Some(event) = self.hosts[host].queue.pop_front() {
			self.event(event, now);
		}
	}

	/// `host` is sent `packet` by the node.
	fn came(&mut self, host: usize, bytes: &[u8], now: Instant) {
		let Ok(header) = Header::parse(bytes) else {
			return;
		};
		// (What it says again and again isn't of what's waited for.)
		let again = matches!(
			header.kind,
			Type::Ping | Type::Pong | Type::Tip | Type::GetFollowers | Type::Followers
		);
		if !again {
			self.stirred = now;
		}
		let link = self.hosts[host].link;
		if let (Link::Shaking(ours, _), Type::Hello) = (link, header.kind)
			&& packet::hello_echo(bytes) == Some(ours)
		{
			let theirs = header.id;
			self.say(host, &packet::hello(ours, theirs));
			self.hosts[host].link = Link::On { ours, theirs };
			self.so_far.connected += 1;
			if ours < theirs {
				self.later(now + PING_EVERY, Job::Ping(host, ours));
			}
			self.unqueue(host, now);
			return;
		}
		let Link::On { ours, theirs } = link else {
			return;
		};
		match header.kind {
			Type::Ping if header.id == ours => {
				if let Some(nonce) = packet::nonce(bytes) {
					self.say(host, &packet::pong(ours, nonce));
				}
			}
			Type::Reset | Type::Goodbye if header.id == ours => {
				self.so_far.ended += 1;
				self.leave(host);
			}
			Type::Tip if header.id == ours => {
				let Some(tip) = packet::read_tip(bytes) else {
					return;
				};
				self.store.header(&tip.header.to_bytes());
				let tip = Tip::of(&tip);
				let at = self.at(now);
				self.so_far.measured.told(tip.id, at);
				// (Each host has a thread, so one's may be behind.)
				self.so_far.tip = tip.or(self.so_far.tip);
				if let Some(ids) = self.below.take() {
					self.ask_below(host, theirs, &tip, ids);
				}
				// With those before it, up to the last one told of.
				let new = |id: &Hash| !self.told.contains_key(&Told::Block(*id));
				let blocks = self.traffic.store.back(tip.id).take_while(new);
				let blocks: Vec<Hash> = blocks.collect();
				for id in blocks {
					self.stirred = now;
					self.told(Told::Block(id), now);
				}
			}
			Type::Have if header.id == ours => {
				let have = packet::read_have(bytes);
				let at = self.at(now);
				let pool = self.traffic.pool.as_ref();
				let shows = pool.is_some_and(|pool| pool.host == host);
				for (id, _) in have.into_iter().flatten() {
					self.told(Told::Tx(id), now);
					self.so_far.measured.passed_on(Told::Tx(id), at);
					if shows {
						self.so_far.pool.insert(id);
					}
				}
			}
			Type::HaveLeaves if header.id == ours => {
				// (It says so to each that follows: once is enough, as it's the first that
				// counts.)
				let said = packet::read_have_leaves(bytes);
				let at = self.at(now);
				if let Some(said) = said.filter(|said| self.shared.insert(*said)) {
					for what in self.traffic.store.shared(&said) {
						self.told(what, now);
						self.so_far.measured.passed_on(what, at);
					}
				}
			}
			_ => match packet::read_get_block(bytes) {
				Some(ask) if ask.challenge == ours => self.asked(host, &header, &ask, (bytes, now)),
				_ => self.answered(host, &header, bytes, now),
			},
		}
	}

	/// The node sent `host` something it asked for.
	fn answered(&mut self, host: usize, header: &Header, bytes: &[u8], now: Instant) {
		let part = packet::fragment_bytes(header, bytes);
		if self.below_ids.contains(&header.id) {
			for header in part.unwrap_or_default().as_chunks().0 {
				self.store.header(header);
			}
			return;
		}
		if header.kind != Type::NoBlock
			&& let Some((whole, size)) = self.expected.get(&(host, header.id))
		{
			let expected = whole.chunks(*size).nth(header.seq.into());
			let count = whole.len().div_ceil(*size);
			let same = part.is_some() && part == expected && count == usize::from(header.count);
			self.so_far.compared += 1;
			if !same {
				*self
					.so_far
					.wrong
					.entry(header.kind.to_string())
					.or_default() += 1;
			}
		}
		let at = self.at(now);
		if self.so_far.measured.answered(host, at, header) {
			for which in 0..OUT.len() {
				self.hosts[host].out[which].retain(|(id, _)| *id != header.id);
				self.ask_more(host, which, now);
			}
		}
	}

	/// The node asks `host` for something.
	fn asked(
		&mut self,
		host: usize,
		header: &Header,
		ask: &GetBlock,
		(bytes, now): (&[u8], Instant),
	) {
		let found = match ask.asked {
			Asked::Headers => {
				let stores = [&self.traffic.store, &self.store];
				batch(&stores, &ask.block, ask.height).map(Arc::new)
			}
			_ => self.traffic.store.find(ask, bytes),
		};
		let Some(whole) = found else {
			*self
				.so_far
				.lacking
				.entry(header.kind.to_string())
				.or_default() += 1;
			self.say(host, &packet::no_block(header.id));
			return;
		};
		let count = whole.len().div_ceil(ask.asked.part_size());
		let seqs = ask
			.runs()
			.iter()
			.flat_map(|run| (run.first..).take(run.count.into()));
		let answer = Answer {
			id: header.id,
			kind: ask.asked.parts(),
			block: (ask.asked == Asked::Block).then_some(ask.block),
			seqs: seqs.filter(|&seq| usize::from(seq) < count).collect(),
			bytes: whole,
			rate: ask.rate,
			burst: ask.burst,
		};
		// Pieces of leaves and files go after all else.
		let last = |kind| matches!(kind, Type::Leaves | Type::File);
		let host_ = &mut self.hosts[host];
		let idle = host_.answers.is_empty();
		let before = host_
			.answers
			.iter()
			.skip(1)
			.position(|other| last(other.kind));
		match before {
			Some(n) if !last(answer.kind) => host_.answers.insert(n + 1, answer),
			_ => host_.answers.push_back(answer),
		}
		if idle {
			host_.next = host_.next.max(now);
			let next = host_.next;
			self.later(next, Job::Answer(host));
		}
	}

	/// Sends a burst of what `host` is asked for.
	fn answer(&mut self, host: usize, now: Instant) {
		let at = self.at(now);
		let mut sent = 0;
		let Some(answer) = self.hosts[host].answers.front_mut() else {
			return;
		};
		let (rate, burst) = (f64::from(answer.rate), answer.burst);
		let mut packets = Vec::new();
		for _ in 0..burst {
			let Some(seq) = answer.seqs.pop_front() else {
				break;
			};
			let mut out = [0; MAX_PACKET_SIZE];
			let len = hostile::part((answer.kind, answer.id), &answer.bytes, seq, &mut out);
			packets.push((seq, out, len));
		}
		let (block, count) = (answer.block, answer.bytes.len().div_ceil(packet::PART_SIZE));
		if answer.seqs.is_empty() {
			self.hosts[host].answers.pop_front();
		}
		for (seq, out, len) in packets {
			sent += len;
			self.say(host, &out[..len]);
			if let Some(block) = block {
				self.so_far.measured.gave(block, at, (seq, count as u16));
			}
		}
		let took = Duration::from_secs_f64(sent as f64 / rate);
		let host_ = &mut self.hosts[host];
		let from = now
			.checked_sub(CATCH_UP)
			.map_or(now, |least| host_.next.max(least));
		host_.next = from + took;
		if !host_.answers.is_empty() {
			let next = host_.next;
			self.later(next, Job::Answer(host));
		}
	}

	/// Asks the node for the headers of its chain that the logs may not have,
	/// as `host`: those below its first tip that another chain may part from.
	/// It has them from before the logs began, and if it falls behind it asks
	/// the hosts for some of them.
	fn ask_below(&mut self, host: usize, challenge: Id, tip: &Tip, ids: [Id; 2]) {
		let Some(last) = tip.height.checked_sub(1) else {
			return;
		};
		let top = last - last % BATCH;
		let low = last.saturating_sub(REORG);
		let batches = [Some(top), (low < top).then(|| top - BATCH)];
		for (first, id) in batches.into_iter().flatten().zip(ids) {
			let headers = packet::batch_of(tip.height, first) as usize;
			let mut from = 0;
			let mut left = packet::headers_parts_of(headers);
			while left > 0 {
				let count = left.min(MAX_ASKED);
				let mut runs = [Run::default(); MAX_RUNS];
				runs[0] = Run { first: from, count };
				let ask = GetBlock {
					asked: Asked::Headers,
					challenge,
					block: tip.id,
					height: first,
					rate: 10 << 20,
					burst: 16,
					runs,
					len: 1,
				};
				let mut out = [0; MAX_PACKET_SIZE];
				let len = packet::get_block(id, &ask, &mut out);
				self.say(host, &out[..len]);
				from += count;
				left -= count;
			}
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::made::{Block, Made, ask, genesis};
	use std::net::SocketAddr;
	use tabminer::aux_file::Part;

	/// The other side: a node that does what a test says.
	struct Fake {
		socket: UdpSocket,
		/// Its hosts, by the numbers they gave.
		hosts: HashMap<u8, SocketAddr>,
		/// What came while it waited for another to connect.
		kept: VecDeque<(u8, Header, Vec<u8>)>,
	}

	impl Fake {
		fn new() -> (Self, SocketAddrV4) {
			let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
			let hung = Some(Duration::from_secs(60));
			socket.set_read_timeout(hung).unwrap();
			let SocketAddr::V4(at) = socket.local_addr().unwrap() else {
				unreachable!()
			};
			let node = Self {
				socket,
				hosts: HashMap::new(),
				kept: VecDeque::new(),
			};
			(node, at)
		}

		/// The node's number for the host whose own is `ours`.
		fn number(ours: u8) -> Id {
			[ours + 100; 16]
		}

		/// Takes a packet: it's kept, or it's of a host that connects.
		fn take(&mut self) {
			let mut bytes = [0; 2048];
			let (len, from) = self.socket.recv_from(&mut bytes).expect("a packet");
			let header = Header::parse(&bytes[..len]).unwrap();
			let ours = header.id[0];
			if header.kind != Type::Hello {
				let mut hosts = self.hosts.iter();
				let (ours, _) = hosts.find(|(_, host)| **host == from).expect("connected");
				self.kept.push_back((*ours, header, bytes[..len].to_vec()));
			} else if packet::hello_echo(&bytes[..len]) == Some(NO_ECHO) {
				let hello = packet::hello(Self::number(ours), header.id);
				self.socket.send_to(&hello, from).unwrap();
			} else {
				self.hosts.insert(ours, from);
			}
		}

		/// Waits until `count` hosts are connected.
		fn connects(&mut self, count: usize) {
			while self.hosts.len() < count {
				self.take();
			}
		}

		/// The next packet that's `kind`, from the host `ours`. What else comes before it
		/// is for later: what a host does at a time of its own may come between the
		/// answers it gives, if this machine is slow.
		fn expect(&mut self, ours: u8, kind: Type) -> (Header, Vec<u8>) {
			let is =
				|(from, header, _): &(u8, Header, Vec<u8>)| (*from, header.kind) == (ours, kind);
			loop {
				if let Some(at) = self.kept.iter().position(is) {
					let (_, header, bytes) = self.kept.remove(at).expect("there");
					return (header, bytes);
				}
				self.take();
			}
		}

		fn send(&self, ours: u8, packet: &[u8]) {
			self.socket.send_to(packet, self.hosts[&ours]).unwrap();
		}
	}

	/// A log in which the node fetches `block` of the host 5.
	fn fetched(log: &mut Made, block: &Block) {
		log.sent(1, 1, &block.ask([1; 16], [5; 16]));
		for seq in 0..3 {
			log.came(1, 1, &block.part([1; 16], seq));
		}
	}

	#[test]
	fn hosts_do_what_they_did_and_answer_what_theyre_asked() {
		const BOTH: Id = [42; 16];
		let block = Block::after(None, 1);
		let mut log = Made::default();
		log.shakes(0, 1, 5, 200);
		log.shakes(0, 2, 6, 201);
		fetched(&mut log, &block);
		log.came(2, 1, &block.tip([200; 16]));
		log.sent(10, 1, &block.tip([5; 16]));
		// 40 ms after it's told of; and one of the other host, by the same ID.
		let taken = block.ask(BOTH, [201; 16]);
		log.came(50, 2, &taken);
		log.came(60, 1, &ask(BOTH, [200; 16], Asked::Tx, ([3; 32], 0)));
		let mut traffic = Traffic::default();
		traffic.add(&log.0);

		let (mut node, at) = Fake::new();
		let played = thread::scope(|scope| {
			let played = scope.spawn(|| play(&traffic, at, 2.0, None));
			node.connects(2);
			let (tip, bytes) = node.expect(5, Type::Tip);
			assert_eq!((tip.id, &bytes), (Fake::number(5), &block.tip(tip.id)));
			// It asks for that, and for one that nobody has.
			node.send(5, &block.ask([7; 16], [5; 16]));
			for seq in 0..3 {
				let (_, bytes) = node.expect(5, Type::BlockFragment);
				assert_eq!(bytes, block.part([7; 16], seq));
			}
			node.send(5, &Block::after(None, 2).ask([8; 16], [5; 16]));
			assert_eq!(node.expect(5, Type::NoBlock).0.id, [8; 16]);
			// Of another connection: not answered.
			node.send(5, &block.ask([9; 16], [4; 16]));
			let (tx, _) = node.expect(5, Type::GetTx);
			assert_eq!(tx.id, BOTH);
			node.send(5, &packet::no_block(BOTH));
			// The other host waits until it's told, and then half of 40 ms.
			let told = Instant::now();
			node.send(5, &block.tip([5; 16]));
			// (It wants the headers from before the log, now there's a tip.)
			node.expect(5, Type::GetHeaders);
			let (_, bytes) = node.expect(6, Type::GetBlock);
			assert!(told.elapsed() >= Duration::from_millis(20));
			let asked = packet::read_get_block(&bytes).unwrap();
			assert_eq!((asked.challenge, asked.rate), (Fake::number(6), 200 << 20));
			node.send(6, &packet::ping([6; 16], [1; 8]));
			let (_, pong) = node.expect(6, Type::Pong);
			assert_eq!(pong, packet::pong([6; 16], [1; 8]));
			// With the last of these, it's over.
			for seq in 0..3 {
				let mut part = block.part(BOTH, seq);
				// One isn't what it should be.
				part[100] ^= u8::from(seq == 1);
				node.send(6, &part);
			}
			played.join().unwrap().unwrap()
		});
		let one = |kind: Type| BTreeMap::from([(kind.to_string(), 1)]);
		assert_eq!((played.connected, played.held, played.never), (2, 1, 0));
		assert_eq!(
			(played.compared, &played.wrong),
			(3, &one(Type::BlockFragment))
		);
		assert_eq!(played.lacking, one(Type::GetBlock));
		assert_eq!(played.tip.map(|tip| tip.id), Some(block.id()));
		let kinds = played.measured.by_kind();
		let how = |kind: &str| {
			(
				kinds[kind].asked,
				kinds[kind].refused,
				kinds[kind].unanswered,
			)
		};
		assert_eq!((how("GET_BLOCK"), how("GET_TX")), ((1, 0, 0), (1, 1, 0)));
	}

	#[test]
	fn headers_from_before_the_log_are_the_nodes_own() {
		let mut blocks = vec![Block::after(None, 1)];
		for _ in 0..3 {
			blocks.push(Block::after(blocks.last(), 1));
		}
		// It has three, and is given a fourth.
		let mut log = Made::default();
		log.shakes(0, 1, 5, 200);
		log.sent(0, 1, &blocks[2].tip([5; 16]));
		fetched(&mut log, &blocks[3]);
		log.came(2, 1, &blocks[3].tip([200; 16]));
		log.sent(3, 1, &blocks[3].tip([5; 16]));
		let mut traffic = Traffic::default();
		traffic.add(&log.0);

		let headers = |count: usize| {
			let chain = blocks.iter().map(|block| block.header);
			let chain = std::iter::once(genesis()).chain(chain).take(count);
			chain
				.map(|header| header.to_bytes())
				.collect::<Vec<_>>()
				.concat()
		};
		let (mut node, at) = Fake::new();
		thread::scope(|scope| {
			let played = scope.spawn(|| play(&traffic, at, 1.0, None));
			node.expect(5, Type::Tip);
			node.send(5, &blocks[2].tip([5; 16]));
			let (asked, bytes) = node.expect(5, Type::GetHeaders);
			let ask = packet::read_get_block(&bytes).unwrap();
			assert_eq!((ask.block, ask.height), (blocks[2].id(), 0));
			assert_eq!(ask.runs(), [Run { first: 0, count: 1 }]);
			let mut out = [0; MAX_PACKET_SIZE];
			let len = packet::headers_fragment(asked.id, &headers(3), 0, &mut out);
			node.send(5, &out[..len]);
			let of = (blocks[3].id(), 0);
			node.send(5, &crate::made::ask([7; 16], [5; 16], Asked::Headers, of));
			let (_, bytes) = node.expect(5, Type::Headers);
			assert_eq!(bytes[packet::HEADER_SIZE..], headers(4));
			node.send(5, &blocks[3].tip([5; 16]));
			let played = played.join().unwrap().unwrap();
			assert!(played.lacking.is_empty() && played.wrong.is_empty());
		});
	}

	#[test]
	fn a_host_whose_connection_ended_sends_nothing_more() {
		let mut log = Made::default();
		log.shakes(0, 1, 5, 200);
		log.came(1, 1, &packet::get_peers([200; 16]));
		log.came(2, 1, &packet::get_peers([200; 16]));
		let garbage = [1, 99];
		log.dropped(3, 1, &garbage);
		let mut traffic = Traffic::default();
		traffic.add(&log.0);
		let (node, at) = Fake::new();
		let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
		socket.connect(at).unwrap();
		let sockets = [socket];
		let (mut play, now) = (
			Play::new(&traffic, &sockets, 1.0, [[0; 16]; 2]),
			Instant::now(),
		);
		// What it does before it's connected waits until it is.
		play.event(0, now);
		play.event(1, now);
		play.came(0, &packet::hello([9; 16], [4; 16]), now);
		assert!(!play.is_done(now) && play.so_far.connected == 0);
		play.came(0, &packet::hello([9; 16], [5; 16]), now);
		let goodbye = |ours| Header::single(Type::Goodbye, ours).to_bytes();
		play.came(0, &goodbye([4; 16]), now);
		assert_eq!((play.so_far.connected, play.so_far.ended), (1, 0));
		play.came(0, &goodbye([5; 16]), now);
		play.event(2, now);
		play.event(3, now);
		assert_eq!((play.so_far.ended, play.so_far.unsent), (1, 1));
		let mut came = Vec::new();
		for _ in 0..4 {
			let mut bytes = [0; 2048];
			let len = node.socket.recv(&mut bytes).unwrap();
			came.push(bytes[..len].to_vec());
		}
		let expected = [
			&packet::hello([5; 16], NO_ECHO)[..],
			&packet::hello([5; 16], [9; 16]),
			&packet::get_peers([9; 16]),
			&garbage,
		];
		assert_eq!(came, expected);
	}

	/// A host asks for no more at once than a node does: the rest once it's answered, or has
	/// waited too long. Of transactions it asks for any number.
	#[test]
	fn a_host_has_only_so_many_asks_out() {
		let (files, blocks, txs) = (UNIT_ASKS + 7, ASKS + 2, 100);
		let mut log = Made::default();
		log.shakes(0, 1, 5, 200);
		let all = [
			(Asked::File(Part::ROOT), files),
			(Asked::Block, blocks),
			(Asked::Tx, txs),
		];
		let id = |kind: usize, n: usize| [kind as u8 + 1, n as u8, 7, 7].repeat(4).try_into();
		let id = |kind, n| -> Id { id(kind, n).unwrap() };
		for (kind, (asked, count)) in all.into_iter().enumerate() {
			for n in 0..count {
				let (of, run) = (([9; 32], 0), Run { first: 0, count: 1 });
				let to = [200; 16];
				let packet = crate::stage::ask(id(kind, n), to, asked, of, (1 << 20, 4), run);
				log.came(1, 1, &packet);
			}
		}
		let mut traffic = Traffic::default();
		traffic.add(&log.0);
		let (_node, at) = Fake::new();
		let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
		socket.connect(at).unwrap();
		let sockets = [socket];
		let (mut play, now) = (
			Play::new(&traffic, &sockets, 1.0, [[0; 16]; 2]),
			Instant::now(),
		);
		play.event(0, now);
		play.came(0, &packet::hello([9; 16], [5; 16]), now);
		(1..traffic.events.len()).for_each(|n| play.event(n, now));
		let asked = |play: &Play| {
			let kinds = play.so_far.measured.by_kind();
			["GET_FILE", "GET_BLOCK", "GET_TX"].map(|kind| kinds[kind].asked)
		};
		assert_eq!(asked(&play), [UNIT_ASKS, ASKS, txs]);
		assert!(!play.is_done(now));
		// Another goes for each that's answered, whole or that there's none.
		let soon = now + Duration::from_secs(1);
		let mut bytes = [0; MAX_PACKET_SIZE];
		let parts = Asked::File(Part::ROOT).parts();
		let len = packet::piece_fragment((parts, id(0, 3)), &[1; 2000], 0, &mut bytes);
		play.came(0, &bytes[..len], soon);
		play.came(0, &packet::no_block(id(1, 1)), soon);
		assert_eq!(asked(&play), [UNIT_ASKS + 1, ASKS + 1, txs]);
		assert_eq!(
			(play.so_far.queued, play.so_far.longest_queued),
			(2, soon - now)
		);
		// The same answer again is nothing.
		play.came(0, &packet::no_block(id(1, 1)), soon);
		assert_eq!(asked(&play), [UNIT_ASKS + 1, ASKS + 1, txs]);
		// Those that are never answered keep the others waiting for so long only.
		let due = |play: &Play| {
			let jobs = play.jobs.iter().map(|Reverse(job)| *job);
			let mut due: Vec<_> = jobs
				.filter(|(_, job)| matches!(job, Job::GiveUp(..)))
				.collect();
			due.sort();
			due
		};
		let gives_up = now + GIVES_UP;
		let both = [0, 1].map(|which| (gives_up, Job::GiveUp(0, which)));
		assert_eq!(due(&play), both);
		play.job(both[1].1, gives_up);
		assert_eq!(asked(&play), [files, ASKS + 1, txs]);
		// And what waits as the connection ends is never sent.
		let goodbye = Header::single(Type::Goodbye, [5; 16]).to_bytes();
		play.came(0, &goodbye, gives_up);
		assert_eq!(play.so_far.unsent, 1);
	}

	#[test]
	fn dropped_packets_are_read_for_each_port() {
		let text = "\
   sl  local_address rem_address   st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout inode ref pointer drops
  218: 0100007F:F277 00000000:0000 07 00000000:00000000 00:00000000 00000000  1000        0 1 2 0 12
  219: 0200007F:F277 00000000:0000 07 00000000:00000000 00:00000000 00000000  1000        0 1 2 0 5
  220: 00000000:0035 00000000:0000 07 00000000:00000000 00:00000000 00000000   101        0 1 2 0 0
";
		assert_eq!(drops(text), HashMap::from([(62071, 17), (53, 0)]));
		assert_eq!(drops("nothing"), HashMap::new());
	}

	#[test]
	fn it_needs_a_node_and_one_nearby() {
		let mut log = Made::default();
		log.shakes(0, 1, 5, 200);
		let mut traffic = Traffic::default();
		traffic.add(&log.0);
		let far = play(&traffic, "8.8.8.8:3737".parse().unwrap(), 1.0, None);
		assert!(far.unwrap_err().contains("isn't on this machine"));
		let (nobody, at) = Fake::new();
		assert!(
			play(&traffic, at, 1.0, None)
				.unwrap_err()
				.contains("nothing answers")
		);
		drop(nobody);
	}
}
