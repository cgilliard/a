//! The peers a thread sends to: a slot for each while it's connected, as the
//! peer table has them. The network thread, the serving thread and the mempool
//! thread each have their own, so none waits for another to know who's there.
//!
//! The peer table is looked at every [`LINKS_EVERY`], under its lock (a copy,
//! [`Peers::links_into`]), and as a packet comes from an address not known
//! yet. A peer whose challenges changed (it restarted) is a new one.

use crate::fetch::Micros;
use crate::logger::{ERROR_INTERVAL, Logger, Throttle};
use crate::packet::MAX_PACKET_SIZE;
use crate::peers::{Gave, Link, Peers};
use crate::request_log::PacketLog;
use crate::serve;
use crate::touch;
use std::collections::HashMap;
use std::net::{Ipv4Addr, SocketAddrV4, UdpSocket};
use std::sync::{Mutex, Weak};
use std::time::{Duration, Instant};

/// How often the peer table's connections are looked at.
pub const LINKS_EVERY: Duration = Duration::from_millis(250);

/// A packet from an address with no slot looks at them again, but no more
/// often than this.
const UNKNOWN_EVERY: Micros = 50_000;

/// A packet, as a queue to a thread has it: in the queue's own slot, as boxing
/// it would allocate.
pub struct Inbound {
	pub from: SocketAddrV4,
	len: u16,
	bytes: [u8; MAX_PACKET_SIZE],
}

impl Inbound {
	/// The packet `packet`, which came from `from`.
	pub fn new(packet: &[u8], from: SocketAddrV4) -> Self {
		let mut bytes = [0; MAX_PACKET_SIZE];
		bytes[..packet.len()].copy_from_slice(packet);
		let len = packet.len() as u16;
		Self { from, len, bytes }
	}

	pub fn bytes(&self) -> &[u8] {
		&self.bytes[..usize::from(self.len)]
	}
}

/// The peers with slots: each slot's link, and each address's slot.
pub struct Links {
	slots: Vec<Option<Link>>,
	of: HashMap<SocketAddrV4, usize>,
	/// Room for the peer table's copy.
	copy: Vec<Link>,
	peers: Weak<Mutex<Peers>>,
	/// When they're looked at next; and the soonest for an address not known.
	next: Micros,
	unknown: Micros,
}

/// What changed of the peers with slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Change {
	Gone(usize),
	New(usize, Link),
}

impl Links {
	/// Room for `count` of the peers of `peers`.
	pub fn new(count: usize, peers: Weak<Mutex<Peers>>) -> Self {
		let mut of = HashMap::with_capacity(count);
		touch::map(&mut of, count, |n| {
			(SocketAddrV4::new(Ipv4Addr::from(n), 0), 0)
		});
		Self {
			slots: vec![None; count],
			of,
			copy: Vec::with_capacity(count),
			peers,
			next: 0,
			unknown: 0,
		}
	}

	/// When they're to be looked at next ([`Links::look`]).
	pub fn next(&self) -> Micros {
		self.next
	}

	/// Looks at the peer table, if it's time to at `now`: each change is told to
	/// `change`.
	pub fn look(&mut self, now: Micros, change: impl FnMut(Change)) {
		if now >= self.next {
			self.refresh(change);
			self.next = now + LINKS_EVERY.as_micros() as Micros;
		}
	}

	/// The slot of the peer at `addr`, from which a packet came at `now`. If it
	/// has none, the table is looked at, unless it was a moment ago.
	pub fn slot(
		&mut self,
		addr: &SocketAddrV4,
		now: Micros,
		change: impl FnMut(Change),
	) -> Option<usize> {
		let slot = self.of.get(addr).copied();
		if slot.is_some() || now < self.unknown {
			return slot;
		}
		self.refresh(change);
		self.unknown = now + UNKNOWN_EVERY;
		self.of.get(addr).copied()
	}

	/// As the peer table has them: those gone, or changed, are let go, and
	/// those new are given slots, as many as there are.
	fn refresh(&mut self, change: impl FnMut(Change)) {
		let Some(peers) = self.peers.upgrade() else {
			return;
		};
		peers.lock().unwrap().links_into(&mut self.copy);
		self.update(change);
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

/// Where a thread sends to its peers, each by its slot, and logs.
pub struct Wire {
	socket: UdpSocket,
	addrs: Vec<Option<SocketAddrV4>>,
	pub logger: Logger,
	verbose: Option<PacketLog>,
	send_errors: Throttle,
}

impl Wire {
	/// Room for `count` peers. With `verbose`, what's sent goes there too.
	pub fn new(
		count: usize,
		socket: UdpSocket,
		logger: Logger,
		verbose: Option<PacketLog>,
	) -> Self {
		Self {
			socket,
			addrs: vec![None; count],
			logger,
			verbose,
			send_errors: Throttle::new(ERROR_INTERVAL),
		}
	}

	/// The address of the peer at `slot`, if there's one.
	pub fn addr(&self, slot: usize) -> Option<SocketAddrV4> {
		self.addrs[slot]
	}

	/// Sends to who's at each slot after `change`.
	pub fn change(&mut self, change: &Change) {
		match change {
			Change::Gone(slot) => self.addrs[*slot] = None,
			Change::New(slot, link) => self.addrs[*slot] = Some(link.addr),
		}
	}

	/// Bans the peer at `slot`, in `peers`: every thread lets go of it as it looks
	/// there next.
	pub fn ban(&mut self, slot: usize, peers: &Weak<Mutex<Peers>>) {
		let (Some(addr), Some(peers)) = (self.addrs[slot], peers.upgrade()) else {
			return;
		};
		let lasts = peers.lock().unwrap().ban(addr, Instant::now());
		let (n, unit) = length(lasts);
		self.logger.log(format_args!(
			"Banned {addr} for {n} {unit}: it sent what isn't"
		));
	}

	/// The peer at `slot` gave us `what`, which was new to us: `peers` is told.
	pub fn gave(&mut self, slot: usize, what: Gave, peers: &Weak<Mutex<Peers>>) {
		if let (Some(addr), Some(peers)) = (self.addrs[slot], peers.upgrade()) {
			peers.lock().unwrap().gave(&addr, what, Instant::now());
		}
	}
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

/// Whether it counts that the peer at slot 0 of the wire gave something, as `give` has it
/// told: of two inbound peers, the newer then isn't the one let go for the next.
#[cfg(test)]
pub fn counts(give: impl FnOnce(Wire, Weak<Mutex<Peers>>)) -> bool {
	use crate::peers::{Cookie, Limits};
	use std::sync::Arc;
	let limits = Limits {
		max_peers: 3,
		max_outbound: 0,
		// (They're of one IP: then it's as told, whatever networks are safe.)
		max_inbound_per_ip: 2,
		max_inbound_per_16: 8,
		enough_peers: 1,
	};
	let now = Instant::now();
	let after = |secs| now + Duration::from_secs(secs);
	let addr = |port| SocketAddrV4::new(Ipv4Addr::new(20, 0, 0, 1), port);
	let peers = Peers::new(limits, [].into_iter(), now, &Default::default());
	let peers = Arc::new(Mutex::new(peers));
	let connect = |port: u16, at: Instant| {
		let cookie = Cookie::Echoed(true);
		let mut peers = peers.lock().unwrap();
		peers.on_hello(addr(port), [port as u8; 16], [9; 16], cookie, at)
	};
	connect(1, now);
	connect(2, after(5));
	let logger = Logger::without_stderr(crate::logger::LogConfig::default()).unwrap();
	let socket = UdpSocket::bind("127.0.0.1:0").unwrap();
	let mut wire = Wire::new(2, socket, logger, None);
	wire.addrs[0] = Some(addr(2));
	give(wire, Arc::downgrade(&peers));
	let gone = connect(3, after(70)).let_go;
	assert!(gone == Some(addr(1)) || gone == Some(addr(2)));
	gone == Some(addr(1))
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn what_a_peer_gave_counts_at_the_table() {
		assert!(!counts(|_, _| ()));
		for what in [Gave::Block, Gave::Payment] {
			assert!(counts(|mut wire, peers| wire.gave(0, what, &peers)));
			// (Nobody's at that slot.)
			assert!(!counts(|mut wire, peers| wire.gave(1, what, &peers)));
		}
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
	fn a_bans_length_is_told_in_minutes_and_then_hours() {
		let told = |minutes: u64| length(Duration::from_secs(60 * minutes));
		assert_eq!(
			[10, 60, 240].map(told),
			[(10, "minutes"), (1, "hour"), (4, "hours")]
		);
	}

	#[test]
	fn peers_are_given_slots_and_let_go() {
		let mut links = Links::new(2, Weak::new());
		let update = |links: &mut Links, copy: &[Link]| {
			links.copy.clear();
			links.copy.extend_from_slice(copy);
			let mut changes = Vec::new();
			links.update(|change| changes.push(change));
			changes
		};
		let slot = |links: &Links, link: &Link| links.of.get(&link.addr).copied();
		let (a, b, c, d) = (link(1, 1), link(2, 2), link(3, 3), link(4, 4));
		assert_eq!(
			update(&mut links, &[a, b]),
			[Change::New(0, a), Change::New(1, b)]
		);
		assert_eq!((slot(&links, &a), slot(&links, &b)), (Some(0), Some(1)));
		// The same again: nothing.
		assert_eq!(update(&mut links, &[b, a]), []);
		// One gone: its slot is the next's.
		assert_eq!(
			update(&mut links, &[b, c]),
			[Change::Gone(0), Change::New(0, c)]
		);
		assert_eq!(slot(&links, &a), None);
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
		assert_eq!(slot(&links, &d), None);
		assert_eq!(update(&mut links, &[]), [Change::Gone(0), Change::Gone(1)]);
	}
	#[test]
	fn the_table_is_looked_at_now_and_then_and_as_an_unknown_address_sends() {
		use crate::serving::tests::Asker;
		let asker = Asker::new();
		let other = SocketAddrV4::new(Ipv4Addr::LOCALHOST, 9);
		let mut links = Links::new(2, std::sync::Arc::downgrade(&asker.table));
		let mut changes = 0;
		let mut count = |_: Change| changes += 1;
		// One that isn't a peer has it looked at, but not again so soon: so the
		// peer that's there by then is only found by the next look.
		asker.leave();
		assert_eq!(links.slot(&other, 0, &mut count), None);
		asker.join();
		let addr = asker.address();
		assert_eq!(links.slot(&addr, UNKNOWN_EVERY - 1, &mut count), None);
		assert_eq!(links.slot(&addr, UNKNOWN_EVERY, &mut count), Some(0));
		// It's looked at every so often, whoever sends.
		links.look(0, &mut count);
		let every = LINKS_EVERY.as_micros() as Micros;
		assert_eq!(links.next(), every);
		asker.leave();
		links.look(every - 1, &mut count);
		assert_eq!(links.slot(&addr, every - 1, &mut count), Some(0));
		links.look(every, &mut count);
		assert_eq!((links.next(), links.of.len()), (2 * every, 0));
		assert_eq!(changes, 2);
	}
}
