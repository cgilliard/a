//! The peer table: who we're connected to, and the fixed peers we're introducing
//! ourselves to. See `docs/protocol.md`, "Connecting (HELLO)".
//!
//! The reader and the timer thread share it behind one `Mutex`. Everything
//! here is bookkeeping that takes nanoseconds: no system calls, allocation,
//! logging, random numbers or hashing, so the lock is never held for long. (But
//! for a stranger there's no place for: who's to go is looked for among all there
//! are, which takes about 45 microseconds for 240 inbound peers. See `evict`.)
//! Callers send whatever a call returns after unlocking. The current time
//! is passed in, so tests can use a made-up clock.
//!
//! Each side of a connection has a challenge for the other: the ID of its
//! HELLOs. Once connected, both sides know both challenges, and nobody else
//! does (unless they're on the path). So every packet between two peers
//! proves who sent it by carrying the receiver's challenge: a HELLO echoes
//! it, a `PING` carries it, and a `PONG` repeats the `PING`'s.
//!
//! A stranger gets no entry until it completes the handshake. Our challenge
//! to it is a cookie (see `cookie`), which the reader makes and checks before
//! taking the lock, so forged introductions take no room here.
//!
//! The table also owns the address book (see `address_book`), so it's kept
//! up to date under the same lock: every connection we make adds or
//! refreshes an address, and our outbound connections are its anchors. Our
//! outbound connections are to fixed peers (`--peer`) and to addresses the dialer
//! picks from the book (`dial`). Connected outbound peers are asked for the
//! addresses they know (`GET_PEERS`; again while no answer comes, as it may
//! be lost), which go in the book untried, and
//! each tells us the address it sees us at. Once two agree, that's our
//! address; if it's reachable (see `observed`), we tell it to each
//! outbound peer once connected, and to every peer daily
//! (`Due::Advertise`). An inbound peer's address by itself isn't added to
//! the book: it's where the peer sent from, which a NAT may have rewritten,
//! not necessarily where it can be reached; the peer tells us its own
//! address if it's reachable, which makes it tried (it vouches for it; see
//! `on_announce`). An address new to us from a peer's `ANNOUNCE` is queued
//! to be passed on (`ANNOUNCE`s, sent by the timer). Connecting to an
//! address announces nothing: we learned it from the network, which has it,
//! and its node advertises it itself.

use crate::address_book::{AddressBook, MAX_ADDRESSES};
use crate::bans::Bans;
use crate::evict::{self, Rival};
use crate::ip::{is_local, is_unusable, slash_16};
use crate::packet::{MAX_ANNOUNCED, MAX_PEERS, NO_ECHO, NONCE_SIZE};
use crate::seeds::MAX_SEED_ADDRESSES;
use crate::stats::Counters;
use crate::touch;
use std::collections::HashMap;
use std::hash::{BuildHasher, RandomState};
use std::net::{Ipv4Addr, SocketAddrV4};
use std::num::NonZeroU32;
use std::sync::Arc;
use std::time::{Duration, Instant};

/// How long a handshake may take. A stranger's cookie is good for 30 to 60
/// seconds (see `cookie::WINDOW`), and a connected peer that restarted must
/// send its final HELLO within this long of our answering its introduction.
pub const HANDSHAKE_TIME: Duration = Duration::from_secs(60);

/// Introductions are resent after 1, 2, 4, ... seconds, up to this.
pub const MAX_RETRY_INTERVAL: Duration = Duration::from_secs(60);

/// Of each connected pair, the side whose challenge is smaller (the pinger)
/// sends a `PING` this often, on a fixed schedule from connecting, whatever
/// it hears in between. The other side (the ponger) only answers, unless a
/// `PING` is overdue (see `PROBE_AFTER`). That's one packet each way per
/// round: the `PING` tells the ponger the pinger is still there, and the
/// `PONG` tells the pinger the ponger is.
///
/// 25 seconds keeps NAT mappings alive. A NAT forgets a quiet UDP mapping,
/// often after 30 seconds to 2 minutes, and then nothing reaches the node
/// behind it, not even a block. Each side sends a packet every round, so its
/// mapping stays fresh. (WireGuard recommends 25-second keepalives for the
/// same reason. Bitcoin Core pings every 2 minutes, but over TCP, whose NAT
/// mappings last hours.)
pub const PING_AFTER: Duration = Duration::from_secs(25);

/// The ponger, having had no `PING` for this long (since the last one, or
/// the handshake), sends one itself: a probe. A pinger that has forgotten us
/// (it restarted, say, or never got our final HELLO) answers with a `RESET`,
/// so we find out within this long instead of `DEAD_AFTER`. A live pinger
/// drops it, as not from the pinger, and its next `PING` follows. A bit
/// more than `PING_AFTER`, for network delay and the timer's ticks.
pub const PROBE_AFTER: Duration = Duration::from_secs(40);

/// The shortest time between two `PING`s we accept from a peer: half of
/// `PING_AFTER`, leaving room for jitter. Anything sooner is dropped
/// unanswered, so a connected peer can't make us answer or log packets as
/// fast as it can send them.
pub const MIN_PING_GAP: Duration = Duration::from_secs(PING_AFTER.as_secs() / 2);

/// The shortest time between two restarts of a peer that go in the request
/// log and start its address exchange over (`GET_PEERS`, both ways, and
/// telling it our address). Every restart is accepted, since dropping one
/// would leave the two sides disagreeing about the peer's challenge, but one
/// sooner than this changes nothing else.
pub const RESTART_GAP: Duration = Duration::from_secs(60);

/// A connected peer we haven't heard from for this long is dropped (a fixed peer
/// is introduced to again): nearly 50 missed rounds, so lost packets or an
/// outage of a few minutes don't drop it. Bitcoin Core's timeout is also 20
/// minutes.
pub const DEAD_AFTER: Duration = Duration::from_secs(20 * 60);

/// Messages for the other threads, but for what was asked for, are passed on from one peer
/// no faster than this, 20,000 a second: the threads' queues are shared by all peers, and
/// one that sends ever more would fill them. They take 60,000 a second of any kind and
/// still answer everybody; and the busiest a peer has been, taking a whole state from a
/// node on the same machine, is about 4,600 asks a second.
pub const MESSAGE_RATE: Duration = Duration::from_micros(50);

/// As many at once: half the shortest of those queues ([`crate::mempool::QUEUE`]).
pub const MESSAGE_BURST: u32 = 512;

/// If nobody could be let go for a stranger, whoever comes next in so long and would need
/// the same isn't looked for: looking takes time, and it would be in vain.
const NO_ROOM_FOR: Duration = Duration::from_secs(1);

/// Our address, if we advertise it, goes to each outbound peer once
/// connected (and again, see `ADVERTISE_AGAIN`), to each inbound one this
/// long after (it dialed our address, so it has it), then to every peer
/// this often, so a peer that forgot it learns it again. (Bitcoin
/// advertises its own to each peer about daily too.)
pub const ADVERTISE_EVERY: Duration = Duration::from_secs(24 * 60 * 60);

/// After telling a peer our address the first time, the waits before
/// telling it again, until `ADVERTISE_EVERY` takes over: so 1 minute and 10
/// minutes after the first. An `ANNOUNCE` gets no reply, so a lost one would
/// go unnoticed; three make losing all of them unlikely.
const ADVERTISE_AGAIN: [Duration; 2] = [Duration::from_secs(60), Duration::from_secs(9 * 60)];

/// How many times we send a connected outbound peer `GET_PEERS` while no
/// `PEERS` comes (the request or the answer can be lost), `GET_PEERS_RETRY`
/// apart; and how many a peer's `GET_PEERS` we answer per connection.
pub const GET_PEERS_TRIES: u8 = 3;

/// How long we wait for a `PEERS` before asking again.
pub const GET_PEERS_RETRY: Duration = Duration::from_secs(5);

/// An outbound peer that has answered isn't asked again this soon, however
/// often it restarts: it could otherwise fill our address book, 228
/// addresses at a time. While we're short of peers, it's asked again this
/// often: otherwise, if none of the addresses came to anything, we'd never
/// hear of others.
pub const REASK_GAP: Duration = Duration::from_secs(60 * 60);

/// The dialer gives up on an address that hasn't answered this many
/// introductions (sent 1, 2 and 4 seconds apart, so after about 7 seconds),
/// records the failure, and picks another.
pub const DIAL_TRIES: u32 = 3;

/// The addresses we answer `GET_PEERS` with are picked afresh this often:
/// the same list until then, so a peer that reconnects to ask again learns
/// little more of the book. (Bitcoin keeps its answers for about a day.)
pub const SHARE_REFRESH: Duration = Duration::from_secs(60 * 60);

/// Our own addresses that we know for sure: the listener's, and
/// `--external`'s.
const MAX_OWN_ADDRESSES: usize = 2;

/// After a seed turned out to be ourselves (a seed node has its own name in
/// its list), how long before it's dialed again. Not never: anyone on the
/// path can send our introduction back to us, which looks the same.
const SELF_DIAL_GAP: Duration = Duration::from_secs(10 * 60);

/// How many peers' reports of our address we keep: the latest from each, up
/// to this many peers.
const MAX_OBSERVATIONS: usize = 16;

/// How many peers must report the same address before it's ours, each
/// connected and in a /16 network of its own: so one lying peer can't decide
/// it, nor one machine on two ports.
pub const OBSERVATIONS_TO_AGREE: usize = 2;

/// The most addresses waiting to be announced; more are dropped.
pub const ANNOUNCE_QUEUE: usize = 64;

/// Each peer may announce one address per this long, on average...
pub const ANNOUNCE_RATE: Duration = Duration::from_secs(10);

/// ...and this many at once (one full `ANNOUNCE`). Addresses beyond a peer's
/// allowance are dropped. Bitcoin limits addresses from each peer to the
/// same average rate.
pub const ANNOUNCE_BURST: u32 = MAX_ANNOUNCED as u32;

/// A new connection starts with room for this many, not the whole burst: its
/// own address, and one to spare. Otherwise reconnecting would refill the
/// allowance.
pub const ANNOUNCE_START: u32 = 2;

/// The connection limits (see `NodeConfig`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
	/// Most connections in all.
	pub max_peers: usize,
	/// Room kept for the connections we start (to fixed peers, and to addresses
	/// the dialer picks), so strangers filling the inbound slots can't cut us
	/// off. Inbound connections get the rest of `max_peers`.
	pub max_outbound: usize,
	/// Most inbound connections from one IP address.
	pub max_inbound_per_ip: usize,
	/// Most inbound connections from one /16 network, like Bitcoin's network
	/// groups. Filling the inbound slots then takes addresses in many
	/// networks, not just many servers rented from one provider.
	///
	/// Neither per-address limit applies to local addresses (see
	/// `is_local`): a handshake proves the address, and those can only
	/// complete one from this machine or its own network.
	pub max_inbound_per_16: usize,
	/// Outbound connections, besides seeds, that are enough: below it, the
	/// seeds are used; at it, they're let go (see `--enough-peers`).
	pub enough_peers: usize,
}

impl Limits {
	pub fn max_inbound(&self) -> usize {
		self.max_peers.saturating_sub(self.max_outbound)
	}
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
	/// A fixed peer or a dialed address we sent an introduction to, waiting for an
	/// answer echoing our challenge.
	Introducing,
	/// Each side has echoed the other's challenge, so both addresses are
	/// real. On the side that dialed, that's all it means until the peer
	/// shows it took us (see `Peer::accepted`).
	Connected,
}

/// Why an entry is in the table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
	/// Given with `--peer`: introduced to until it answers, and again
	/// whenever it drops. Never forgotten. Outbound.
	Fixed,
	/// Picked from the address book by the dialer: introduced to
	/// `DIAL_TRIES` times. If it doesn't answer (a failure, in the book), or
	/// it connects and later drops, its entry goes, and the dialer picks
	/// another. Outbound.
	Dialed,
	/// A seed (`--seed`, or a built-in one), dialed when we're short of
	/// peers: introduced to `DIAL_TRIES` times, kept as a peer until there
	/// are enough others, then let go (see `drop_seeds`). Never in the
	/// address book. Outbound.
	Seed,
	/// Connected to us.
	Inbound,
}

impl Kind {
	pub fn outbound(self) -> bool {
		self != Kind::Inbound
	}
}

/// Asking a connected outbound peer for addresses: up to `GET_PEERS_TRIES`
/// times, until it answers. Later again if we're short of peers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Exchange {
	NotAsked,
	/// `GET_PEERS` sent `tries` times, the last at `at`; a `PEERS` is
	/// accepted once.
	Asked {
		at: Instant,
		tries: u8,
	},
	Answered {
		at: Instant,
	},
}

struct Peer {
	state: State,
	kind: Kind,
	/// Our challenge to this peer, the ID of our HELLOs: random for a fixed peer or
	/// a dialed address, a cookie for a stranger. A HELLO answering ours must echo it, and the
	/// peer's `PING`s must carry it.
	our_id: [u8; 16],
	/// The peer's challenge to us: the ID of its HELLOs. Our `PING`s carry
	/// it, so the `PONG`s answering them do too. While introducing, it's the
	/// last introduction we answered (`NO_ECHO` if none), so we know whether
	/// we've already echoed it.
	their_id: [u8; 16],
	/// When we last heard from the peer in a way that proved it was the peer.
	last_heard: Instant,
	/// Connected: when it last pinged us, or answered our `PING`, whichever it's to do; or
	/// it connected. What else it sends doesn't show that it takes part.
	last_beat: Instant,
	/// Connected: when it last gave us a block, or a payment, that was new to us.
	gave_block: Option<Instant>,
	gave_payment: Option<Instant>,
	/// Since when it's been in its state: connected, or being introduced to.
	since: Instant,
	/// The last introduction sent while introducing, or once connected, the
	/// last `PING` we sent: on schedule if we're the pinger, a probe if we're
	/// the ponger (starting at the handshake).
	last_sent: Option<Instant>,
	/// Introductions sent since the peer last took us, for the backoff.
	attempts: u32,
	/// Connected: our last `PING` (the pinger's on schedule, or the ponger's
	/// probe), while it waits for an answer. Only then is a `PONG` repeating
	/// its nonce, or a `RESET`, accepted: one answer per `PING`. A new `PING`
	/// replaces it, so a late answer to an older one is rejected. A probe is
	/// cleared when the pinger's next `PING` arrives.
	waiting_ping: Option<SentPing>,
	/// Connected: the round trips our `PING`s measured. Only the pinger's are
	/// answered with `PONG`s, so only the pinger has any.
	round_trip: Option<StoredRoundTrip>,
	/// Connected, and we're the ponger: the last `PING` we accepted. The
	/// next must come at least `MIN_PING_GAP` later.
	last_ping_in: Option<Instant>,
	/// Connected: the last restart (a HELLO with a new challenge) that went
	/// in the request log. Another is logged only `RESTART_GAP` later.
	last_hello_in: Option<Instant>,
	/// Connected: when we last answered an introduction from this peer. A
	/// peer that restarted introduces itself again, and only within
	/// `HANDSHAKE_TIME` of that is a HELLO with a new challenge accepted.
	/// Otherwise it's a late copy of an answer to our own introduction (on a
	/// slow link, answers to resent introductions can carry different
	/// cookies), which mustn't replace the challenge we connected with.
	intro_answered: Option<Instant>,
	/// Connected: the peer showed it took us as a peer, with something only
	/// a connection gets: a `PEERS`, `PING`, `PONG`, ... Answering our
	/// introduction doesn't show it: a node with no room answers too (it
	/// can't tell yet whether we're real), and so can anyone. Until then, an
	/// outbound peer isn't tried in the address book, or one of the peers
	/// that make seeds unnecessary; and it's soon given up on.
	accepted: bool,
	/// Connected, outbound: our `GET_PEERS`, each answered once.
	exchange: Exchange,
	/// Connected: how many of the peer's `GET_PEERS` we've answered, up to
	/// `GET_PEERS_TRIES` (it asks again if our `PEERS` is lost), and when
	/// the last was. It starts over after half of `REASK_GAP`, comfortably
	/// before a peer that's short of peers asks again.
	peers_answered: u8,
	peers_answered_at: Option<Instant>,
	/// Connected: when to tell the peer our address next, if we advertise
	/// it (`None`: as soon as we do), and how many times we've told it since
	/// that schedule started: a new connection or instance, or our address
	/// changing (see `start_advertising`).
	advertise_at: Option<Instant>,
	advertised: u8,
	/// Connected: the peer's allowance for announcing addresses, as the time
	/// its next address would be due if it kept to `ANNOUNCE_RATE` (a
	/// "generic cell rate" token bucket in one field). An address is taken if
	/// that's no more than `ANNOUNCE_BURST - 1` addresses ahead of now.
	announce_at: Instant,
	/// Its allowance of messages for the other threads, likewise: see `MESSAGE_RATE`.
	message_at: Instant,
}

impl Peer {
	/// A new connection or instance: when it's first told our address. An
	/// outbound peer at once (then again, see `ADVERTISE_AGAIN`), since it
	/// may not know how to reach us (Bitcoin does the same); an inbound one
	/// only a day on, and then daily, since it dialed our address to
	/// connect, so it has it.
	fn start_advertising(&mut self, now: Instant) {
		if self.kind.outbound() {
			self.advertise_at = None;
			self.advertised = 0;
		} else {
			self.advertise_at = Some(now + ADVERTISE_EVERY);
			self.advertised = ADVERTISE_AGAIN.len() as u8;
		}
	}

	fn new(state: State, kind: Kind, our_id: [u8; 16], their_id: [u8; 16], now: Instant) -> Self {
		Self {
			state,
			kind,
			our_id,
			their_id,
			last_heard: now,
			last_beat: now,
			gave_block: None,
			gave_payment: None,
			since: now,
			// A new connection's PING schedule starts now; an introduction is
			// due at once.
			last_sent: (state == State::Connected).then_some(now),
			attempts: 0,
			waiting_ping: None,
			round_trip: None,
			last_ping_in: None,
			last_hello_in: None,
			intro_answered: None,
			accepted: false,
			exchange: Exchange::NotAsked,
			peers_answered: 0,
			peers_answered_at: None,
			advertise_at: None,
			advertised: 0,
			announce_at: now + ANNOUNCE_RATE * (ANNOUNCE_BURST - ANNOUNCE_START),
			message_at: now,
		}
	}

	/// An outbound peer that answered our introduction, but none of our
	/// `GET_PEERS` or anything else since: it's no peer of ours.
	fn never_took_us(&self, now: Instant) -> bool {
		matches!(self.exchange, Exchange::Asked { at, tries }
			if tries >= GET_PEERS_TRIES && !too_soon(Some(at), now, GET_PEERS_RETRY))
			&& !self.accepted
	}

	/// Whether we're the side that pings. Both sides know both challenges, so
	/// they agree with no extra state: the side whose challenge is smaller.
	fn we_ping(&self) -> bool {
		self.our_id < self.their_id
	}
}

/// The reader's cookie work for a HELLO, done before taking the lock (see
/// `cookie::Cookies`). It only matters if the HELLO is from a stranger.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cookie {
	/// For an introduction: the cookie to answer a stranger with.
	Answer([u8; 16]),
	/// For a HELLO with an echo: whether the echo is a cookie we gave this
	/// sender for this challenge, and it's still good.
	Echoed(bool),
}

/// The addresses in `batch` (each with where it came from) for peer `to`:
/// all but those that came from it, or are its own. Returns how many, put
/// at the start of `out`.
pub fn addresses_for(
	to: SocketAddrV4,
	batch: &[(SocketAddrV4, SocketAddrV4)],
	out: &mut [SocketAddrV4; MAX_ANNOUNCED],
) -> usize {
	let mut n = 0;
	for &announced in batch.iter().take(MAX_ANNOUNCED) {
		if gets(to, announced) {
			out[n] = announced.0;
			n += 1;
		}
	}
	n
}

/// Whether peer `to` is sent `addr`, which came from `source`: not if it's
/// `to`'s own, or `to` sent it, or it's an address on our network and `to`
/// isn't (it would be useless there, and tell strangers about our network).
fn gets(to: SocketAddrV4, (addr, source): (SocketAddrV4, SocketAddrV4)) -> bool {
	addr != to && source != to && (!is_local(*addr.ip()) || is_local(*to.ip()))
}

/// Our address, as our peers see it (or as `--external` says).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OurAddress {
	pub addr: SocketAddrV4,
	/// Whether we advertise it: no NAT rewrote its port (or it's
	/// `--external`).
	pub advertised: bool,
}

/// What came of a `PEERS`: how many addresses were new to the book, and our
/// address, if this answer made it known (or changed it).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeersTaken {
	pub added: usize,
	pub our_address: Option<OurAddress>,
}

/// What came of an `ANNOUNCE`: addresses taken (within the sender's
/// allowance), how many of those were new to the book, and how many were
/// dropped for being beyond it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Announced {
	pub taken: usize,
	pub new: usize,
	pub dropped: usize,
}

/// What the reader does after a HELLO.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HelloOutcome {
	/// A HELLO to send back: our challenge, and the echo.
	pub reply: Option<([u8; 16], [u8; 16])>,
	pub event: HelloEvent,
	/// Who was let go to make room for it (see [`crate::evict`]).
	pub let_go: Option<SocketAddrV4>,
}

/// Something a peer gave us that was new to us, and hard to make.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gave {
	Block,
	Payment,
}

/// A connected peer, as the network thread knows it: its address; our
/// challenge to it, which what it sends us carries; its challenge to us,
/// which what we send it carries; whether we connected to it; and the
/// least round trip measured, if any was.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Link {
	pub addr: SocketAddrV4,
	pub ours: [u8; 16],
	pub theirs: [u8; 16],
	pub outbound: bool,
	pub rtt: Option<Duration>,
}

/// An entry of the table, as `peers` at the prompt shows it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shown {
	pub addr: SocketAddrV4,
	pub kind: Kind,
	pub state: State,
	/// Connected, and it showed it took us as a peer (see `Peer::accepted`).
	pub accepted: bool,
	/// How long it's been in its state.
	pub since: Duration,
	/// Connected: how long since we last heard from it.
	pub heard: Duration,
	/// Connected, and we're the pinger: its round trips.
	pub rtt: Option<RoundTrip>,
	/// Being introduced to: introductions sent since it last took us.
	pub attempts: u32,
}

/// An address of the book that isn't in the table, as `peers all` shows it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Known {
	pub addr: SocketAddrV4,
	/// We've connected to it, or it was vouched for.
	pub tried: bool,
	/// Failed attempts to connect since the last success.
	pub attempts: u8,
	/// How long ago we last heard from it, or learned of it.
	pub seen: Duration,
}

/// The peer table as `peers` at the prompt shows it: its entries,
/// connected first; the book's addresses not in it, if asked for; how
/// many the book has and how many are tried; and who's banned, for how much
/// longer (an IP, with its port for a local one, else 0).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Report {
	pub peers: Vec<Shown>,
	pub known: Vec<Known>,
	pub book: usize,
	pub tried: usize,
	pub bans: Vec<(Ipv4Addr, u16, Duration)>,
}

/// What a HELLO did, for debug logging.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HelloEvent {
	/// An introduction, answered.
	Answered,
	/// The handshake completed.
	Connected,
	/// From a connected peer that restarted: echoing our challenge, with a
	/// new challenge of its own. Always accepted, since it's proven, but
	/// `log` is false for one within `RESTART_GAP` of the last one logged, so
	/// a connected peer can't make us log lines as fast as it can restart.
	Restarted { log: bool },
	/// A stranger completed the handshake, but there's no room for it, for
	/// this reason. It thinks it's connected, so it's told with a `RESET`.
	Refused(&'static str),
	/// Ignored, for this reason.
	Dropped(&'static str),
}

/// A `PING` we sent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SentPing {
	/// The tick that sent it.
	at: Instant,
	/// Its random bytes, which the `PONG` must repeat.
	nonce: [u8; NONCE_SIZE],
}

/// Round trips to a peer, each from sending a `PING` to its `PONG` arriving.
/// Only the pinger measures them.
///
/// They can't be faked low: a `PONG` must repeat its `PING`'s random nonce,
/// which doesn't exist until the `PING` is sent, so a peer can't send a
/// `PONG` ahead of the `PING` to seem closer than it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RoundTrip {
	/// The latest.
	pub last: Duration,
	/// The smallest since connecting: the nearest to the path's own delay,
	/// since queues only ever add to it.
	pub min: Duration,
}

/// Round trips as the table keeps them: whole microseconds in 32 bits, 8
/// bytes in all, where two `Duration`s take 32. Plenty: a `PONG` only counts
/// while its `PING` waits, which is never longer than `PROBE_AFTER`, and 32
/// bits hold 71 minutes (more saturates). Stored as at least 1 µs, which
/// costs nothing (no real round trip is shorter) and lets `Option` use 0 for
/// "none", so it adds no bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct StoredRoundTrip {
	last: NonZeroU32,
	min: NonZeroU32,
}

impl StoredRoundTrip {
	/// `rtt` in whole microseconds, between 1 and `u32::MAX`.
	fn micros(rtt: Duration) -> NonZeroU32 {
		let micros = u32::try_from(rtt.as_micros()).unwrap_or(u32::MAX);
		NonZeroU32::new(micros).unwrap_or(NonZeroU32::MIN)
	}

	fn get(self) -> RoundTrip {
		let duration = |micros: NonZeroU32| Duration::from_micros(micros.get().into());
		RoundTrip {
			last: duration(self.last),
			min: duration(self.min),
		}
	}
}

/// The reader's answer to a `PING`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PingReply {
	/// From a connected peer: a `PONG`.
	Pong,
	/// From an address we have no entry for, or a connected peer whose view
	/// of the connection is out of date: a `RESET`, so the sender knows the
	/// connection is gone at our end.
	Reset,
}

/// Something the timer thread does after a `due` call: a packet to send, or
/// an event to log.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Due {
	/// An introduction: a HELLO with our challenge and `NO_ECHO`.
	Hello { to: SocketAddrV4, id: [u8; 16] },
	/// A `PING` carrying the peer's challenge and a nonce.
	Ping {
		to: SocketAddrV4,
		id: [u8; 16],
		nonce: [u8; NONCE_SIZE],
	},
	/// A `GOODBYE` carrying the peer's challenge: we dropped it on purpose
	/// (see `Peers::ban`, `Peers::drop_seeds`).
	Goodbye { to: SocketAddrV4, id: [u8; 16] },
	/// A connected peer not heard from in `DEAD_AFTER` was dropped. A fixed peer is
	/// introduced to again (a `Hello` follows).
	Dropped { peer: SocketAddrV4, fixed: bool },
	/// A `GET_PEERS` for a newly connected outbound peer, carrying its
	/// challenge.
	GetPeers { to: SocketAddrV4, id: [u8; 16] },
	/// An `ANNOUNCE` of our address (`addr`), carrying the peer's challenge,
	/// if we advertise it, so the peer can vouch for it: see
	/// `ADVERTISE_EVERY`.
	Advertise {
		to: SocketAddrV4,
		id: [u8; 16],
		addr: SocketAddrV4,
	},
	/// The dialer gave up on an address: no answer to `DIAL_TRIES`
	/// introductions.
	GaveUp { peer: SocketAddrV4 },
	/// Gave up on an outbound peer that answered our introduction, and then
	/// nothing: it didn't take us as a peer. (A fixed peer is introduced to
	/// again.)
	NotTaken { peer: SocketAddrV4 },
}

pub struct Peers {
	map: HashMap<SocketAddrV4, Peer>,
	limits: Limits,
	/// Where the counts of connections are kept (connected strangers, at
	/// most `limits.max_inbound()`; connected fixed peers, at most
	/// `limits.max_outbound`; and fixed peers not connected), so the stat thread
	/// can read them without this table's lock. Only this table's methods
	/// change them.
	stats: Arc<Counters>,
	/// The most entries there can be: every fixed peer, the inbound limit, and the
	/// outbound limit (for dialed addresses).
	max_entries: usize,
	/// Inbound connections per IP and per /16, for their limits.
	inbound_counts: InboundCounts,
	/// Every address we know, connected or not: saved to the peers file and
	/// loaded from it at startup.
	book: AddressBook,
	/// The /16 networks of our outbound connections, filled for each `dial`
	/// (kept only so it doesn't allocate).
	outbound_nets: Vec<[u8; 2]>,
	/// The peers file's anchors, dialed first, once each (`queue_anchors`).
	anchors: Vec<SocketAddrV4>,
	/// Our own addresses, as configured: the listener's, if it's a specific
	/// one, and `--external`. Never dialed or added to the book. Nothing a
	/// peer sends gets in here.
	own: Vec<SocketAddrV4>,
	/// Seeds that turned out to be ourselves, and when (`SELF_DIAL_GAP`).
	self_dialed: Vec<(SocketAddrV4, Instant)>,
	/// The seeds' addresses, looked up at startup (`set_seeds`). Never added
	/// to the book.
	seeds: Vec<SocketAddrV4>,
	/// The port we listen on (`set_listener`). A reported address of ours
	/// with another port was rewritten by a NAT: nobody can dial us at it.
	listen_port: u16,
	/// What our outbound peers report seeing us at, in their `PEERS`: (the
	/// peer, our address as it sees it), its latest, from up to
	/// `MAX_OBSERVATIONS` peers.
	observations: Vec<(SocketAddrV4, SocketAddrV4)>,
	/// Our address, once known, and whether we advertise it. Unless it's
	/// `--external`, it's only what our peers say, so it's replaceable, and
	/// all it does to an address is keep us from dialing or learning it
	/// meanwhile: it erases nothing, and doesn't stop a seed being used.
	our_address: Option<OurAddress>,
	/// `--external` was given: our address is that, whatever peers report.
	external: bool,
	/// The addresses we answer `GET_PEERS` with (`refresh_shared`), when
	/// they were picked, and the book's `became_tried` then.
	shared: Vec<SocketAddrV4>,
	shared_at: Option<Instant>,
	shared_from: u64,
	/// Addresses waiting to be announced, oldest first, each with where it
	/// came from (never sent back there): at most `ANNOUNCE_QUEUE`. The
	/// timer takes them a batch at a time (`take_announcements`).
	announce: Vec<(SocketAddrV4, SocketAddrV4)>,
	/// Who sent what isn't, and is refused for a while (`ban`).
	bans: Bans,
	/// Connections we dropped on purpose (a seed let go, a peer banned):
	/// each peer and its challenge, to be told with a `GOODBYE` at the
	/// timer's next pass (`due`). At most `max_entries`.
	goodbyes: Vec<(SocketAddrV4, [u8; 16])>,
	/// Who may be let go for a stranger (kept only so it doesn't allocate), and by what
	/// some networks' peers are safe then: nobody else knows which.
	rivals: Vec<Rival>,
	nets: RandomState,
	/// When nobody was found last, by a hash of what there was no room for.
	no_room: [Option<Instant>; 64],
}

/// Which limit there's no more room in for a stranger.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Full {
	Ip,
	Net,
	All,
}

impl Full {
	fn reason(self) -> &'static str {
		match self {
			Self::Ip => "too many from this IP",
			Self::Net => "too many from this network",
			Self::All => "too many inbound peers",
		}
	}
}

/// Inbound connections per IP address and per /16 network, kept up to date
/// as strangers connect and are dropped, so checking their limits is two
/// hash lookups however big the table is. Local addresses aren't counted,
/// since their limits don't apply.
struct InboundCounts {
	per_ip: HashMap<Ipv4Addr, u32>,
	per_16: HashMap<[u8; 2], u32>,
}

impl InboundCounts {
	/// Room for `max_inbound` addresses in each map, reserved now, twice
	/// over, so adding and removing never allocates (see `Peers::new`).
	fn new(max_inbound: usize) -> Self {
		let mut new = Self {
			per_ip: HashMap::with_capacity(2 * max_inbound),
			per_16: HashMap::with_capacity(2 * max_inbound),
		};
		let ip = Ipv4Addr::from_bits;
		touch::map(&mut new.per_ip, max_inbound, |i| (ip(i), 0));
		touch::map(&mut new.per_16, max_inbound, |i| (slash_16(ip(i << 16)), 0));
		new
	}

	/// Inbound connections from `ip`, and from its /16.
	fn get(&self, ip: Ipv4Addr) -> (usize, usize) {
		let count = |n: Option<&u32>| n.map_or(0, |&n| n as usize);
		(
			count(self.per_ip.get(&ip)),
			count(self.per_16.get(&slash_16(ip))),
		)
	}

	/// A stranger at `ip` connected.
	fn add(&mut self, ip: Ipv4Addr) {
		if !is_local(ip) {
			*self.per_ip.entry(ip).or_insert(0) += 1;
			*self.per_16.entry(slash_16(ip)).or_insert(0) += 1;
		}
	}

	/// A stranger at `ip` was dropped. A count reaching zero is removed, so
	/// neither map holds more addresses than there are inbound connections.
	fn remove(&mut self, ip: Ipv4Addr) {
		if !is_local(ip) {
			decrement(&mut self.per_ip, ip);
			decrement(&mut self.per_16, slash_16(ip));
		}
	}
}

fn decrement<K: std::hash::Hash + Eq>(counts: &mut HashMap<K, u32>, key: K) {
	if let Some(n) = counts.get_mut(&key) {
		*n -= 1;
		if *n == 0 {
			counts.remove(&key);
		}
	}
}

impl Peers {
	/// A table with these limits, and the `--peer` addresses (each with a
	/// random challenge) waiting to be introduced to. It keeps its counts of
	/// connections in `stats`.
	///
	/// Allocates once, here. The map gets room for twice `max_entries`: std's
	/// `HashMap` reorganizes in place, without allocating, as long as it's at
	/// most half full, so adding and removing entries never allocates.
	pub fn new(
		limits: Limits,
		fixed_peers: impl ExactSizeIterator<Item = (SocketAddrV4, [u8; 16])>,
		now: Instant,
		stats: &Arc<Counters>,
	) -> Self {
		let max_entries =
			limits.max_inbound() + fixed_peers.len() + limits.max_outbound + MAX_SEED_ADDRESSES;
		let mut map = HashMap::with_capacity(2 * max_entries);
		let room = map.capacity();
		touch::map(&mut map, room, |i| {
			let addr = SocketAddrV4::new(Ipv4Addr::from_bits(i), 0);
			let peer = Peer::new(State::Introducing, Kind::Fixed, NO_ECHO, NO_ECHO, now);
			(addr, peer)
		});
		for (addr, our_id) in fixed_peers {
			map.insert(
				addr,
				Peer::new(State::Introducing, Kind::Fixed, our_id, NO_ECHO, now),
			);
		}
		stats.fixed_peers(map.len());
		Self {
			map,
			limits,
			stats: Arc::clone(stats),
			max_entries,
			inbound_counts: InboundCounts::new(limits.max_inbound()),
			book: AddressBook::new(MAX_ADDRESSES, now),
			outbound_nets: Vec::with_capacity(max_entries),
			anchors: Vec::with_capacity(limits.max_outbound),
			own: Vec::with_capacity(MAX_OWN_ADDRESSES),
			self_dialed: Vec::with_capacity(MAX_SEED_ADDRESSES),
			seeds: Vec::with_capacity(MAX_SEED_ADDRESSES),
			listen_port: 0,
			observations: Vec::with_capacity(MAX_OBSERVATIONS),
			our_address: None,
			external: false,
			shared: Vec::with_capacity(MAX_PEERS),
			shared_at: None,
			shared_from: 0,
			announce: Vec::with_capacity(ANNOUNCE_QUEUE),
			bans: Bans::new(),
			goodbyes: Vec::with_capacity(max_entries),
			rivals: Vec::with_capacity(limits.max_inbound()),
			nets: RandomState::new(),
			no_room: [None; 64],
		}
	}

	/// The peer at `addr` sent what isn't, at `now`: it's banned (see
	/// `crate::bans`), and dropped if it's in the table. A fixed peer isn't
	/// introduced to till its ban ends; any other's entry goes. Till then
	/// its HELLOs are dropped, and it isn't dialed. Returns for how long.
	pub fn ban(&mut self, addr: SocketAddrV4, now: Instant) -> Duration {
		let lasts = self.bans.ban(&addr, now);
		self.say_goodbye(&addr);
		self.drop_entry(&addr, now);
		lasts
	}

	/// A `GOODBYE` is owed to the peer at `addr`, if it's connected: it's
	/// about to be dropped on purpose.
	fn say_goodbye(&mut self, addr: &SocketAddrV4) {
		if let Some(peer) = self.map.get(addr)
			&& peer.state == State::Connected
			&& self.goodbyes.len() < self.goodbyes.capacity()
		{
			self.goodbyes.push((*addr, peer.their_id));
		}
	}

	/// Handles a `GOODBYE`: a connected peer dropped us on purpose. It must
	/// carry our challenge, which nobody off the path knows, so a forged one
	/// changes nothing. The connection is dropped at once, as a `RESET` drops
	/// it; but it didn't want us, so it isn't asked again at once: a fixed peer
	/// is introduced to again at the slowest pace, and an address that was dialed
	/// waits like one that's full. Never answered. Returns whether it was a fixed
	/// peer, or why it's dropped.
	pub fn on_goodbye(
		&mut self,
		from: &SocketAddrV4,
		id: [u8; 16],
		now: Instant,
	) -> Result<bool, &'static str> {
		let peer = match self.map.get(from) {
			Some(peer) if peer.state == State::Connected => peer,
			_ => return Err("not connected"),
		};
		if id != peer.our_id {
			return Err("not carrying our challenge");
		}
		let (fixed, dialed) = (peer.kind == Kind::Fixed, peer.kind == Kind::Dialed);
		self.drop_entry(from, now);
		if dialed {
			self.book.refused(from, now);
		} else if let Some(peer) = self.map.get_mut(from) {
			(peer.attempts, peer.last_sent) = (SLOWEST_RETRY, Some(now));
		}
		Ok(fixed)
	}

	/// Whether `addr` is banned at `now`.
	pub fn is_banned(&self, addr: &SocketAddrV4, now: Instant) -> bool {
		self.bans.is_banned(addr, now)
	}

	/// The entry at `addr`, if any, is dropped, as its kind is: a fixed
	/// peer is introduced to again; a dialed address's entry goes, and the
	/// dialer picks another; a seed's goes; an inbound peer is removed,
	/// freeing its place in the limits.
	fn drop_entry(&mut self, addr: &SocketAddrV4, now: Instant) {
		let Some(peer) = self.map.get_mut(addr) else {
			return;
		};
		let (stats, book) = (&self.stats, &mut self.book);
		match (peer.kind, peer.state == State::Connected) {
			// Starts afresh with no introduction sent yet, so one is due at
			// once.
			(Kind::Fixed, true) => move_to(peer, *addr, State::Introducing, now, stats, book),
			(Kind::Fixed, false) => {}
			(Kind::Dialed, true) => {
				ended(peer, addr, now, stats, book);
				self.map.remove(addr);
				self.stats.dialed_disconnected();
			}
			(Kind::Dialed, false) => {
				self.map.remove(addr);
				self.stats.dial_ended();
			}
			(Kind::Seed, connected) => {
				self.map.remove(addr);
				match connected {
					true => self.stats.seed_disconnected(),
					false => self.stats.seed_dial_ended(),
				}
			}
			(Kind::Inbound, _) => {
				self.map.remove(addr);
				drop_inbound(&self.stats, &mut self.inbound_counts, *addr.ip());
			}
		}
	}

	pub fn limits(&self) -> Limits {
		self.limits
	}

	/// The most items one `due` call can produce: three per entry (a
	/// dropped fixed peer and its new introduction, or a `PING`, a
	/// `GET_PEERS` and our address).
	pub fn max_due(&self) -> usize {
		4 * self.max_entries
	}

	/// The most `PING`s one `due` call can send: one per entry.
	pub fn max_pings(&self) -> usize {
		self.max_entries
	}

	pub fn is_connected(&self, addr: &SocketAddrV4) -> bool {
		self.map
			.get(addr)
			.is_some_and(|p| p.state == State::Connected)
	}

	pub fn state(&self, addr: &SocketAddrV4) -> Option<State> {
		self.map.get(addr).map(|p| p.state)
	}

	/// A message for another thread came from `from`, with `challenge` if its kind carries
	/// one: whether it's to be passed on, or why not. It must be from a connected peer. One
	/// that carries a challenge must carry ours to it, so nobody can send it in its name;
	/// and it uses up some of its allowance (`MESSAGE_RATE`). The others answer what was
	/// asked for: who asked tells whether they do.
	pub fn on_message(
		&mut self,
		from: &SocketAddrV4,
		challenge: Option<[u8; 16]>,
		now: Instant,
	) -> Result<(), &'static str> {
		let peer = connected(&mut self.map, from)?;
		let Some(challenge) = challenge else {
			return Ok(());
		};
		if challenge != peer.our_id {
			return Err("not carrying our challenge");
		}
		let due = peer.message_at.max(now);
		if due.saturating_duration_since(now) > MESSAGE_RATE * (MESSAGE_BURST - 1) {
			return Err("over its allowance");
		}
		peer.message_at = due + MESSAGE_RATE;
		Ok(())
	}

	/// Handles a HELLO from `from` carrying `id` and `echo`, with the reader's
	/// `cookie` work.
	///
	/// - An introduction (`echo` is `NO_ECHO`) is answered with a HELLO
	///   echoing `id`. From a stranger, our challenge is the cookie, and
	///   nothing is stored. It never changes an existing entry's state, so a
	///   forged one can't disconnect a peer or stall a handshake.
	/// - From a stranger, a HELLO echoing a good cookie proves the sender's
	///   address and completes the handshake: it becomes an inbound
	///   connection, if the inbound and per-IP limits allow.
	/// - From a fixed peer we're introducing to, a HELLO echoing our challenge is
	///   the answer: it connects, if the outbound limit allows, and we send
	///   the final HELLO echoing its `id`, unless we already have: when both
	///   sides introduce themselves at once, each answer to the other's
	///   introduction already echoes it.
	/// - From a connected peer, a HELLO echoing our challenge with a new
	///   challenge means the peer restarted. It's accepted only shortly after
	///   the peer introduced itself, however often it restarts: dropping one
	///   would leave the two sides disagreeing about its challenge.
	/// - Anything else is dropped.
	pub fn on_hello(
		&mut self,
		from: SocketAddrV4,
		id: [u8; 16],
		echo: [u8; 16],
		cookie: Cookie,
		now: Instant,
	) -> HelloOutcome {
		if self.bans.is_banned(&from, now) {
			return dropped("banned");
		}
		// No node's challenge: an answer to it would look like an
		// introduction of ours.
		if id == NO_ECHO {
			return dropped("no challenge");
		}
		if echo == NO_ECHO {
			let Some(peer) = self.map.get_mut(&from) else {
				// A stranger: answer with a cookie, and remember nothing.
				return match cookie {
					Cookie::Answer(cookie) => outcome(Some((cookie, id)), HelloEvent::Answered),
					Cookie::Echoed(_) => dropped("no cookie"),
				};
			};
			match peer.state {
				// Our own introduction, come back: we dialed ourselves.
				State::Introducing if id == peer.our_id => return self.found_ourselves(from, now),
				State::Introducing => peer.their_id = id,
				State::Connected => peer.intro_answered = Some(now),
			}
			return outcome(Some((peer.our_id, id)), HelloEvent::Answered);
		}
		let Some(peer) = self.map.get_mut(&from) else {
			return match cookie {
				Cookie::Echoed(true) => self.connect_stranger(from, id, echo, now),
				_ => dropped("not our cookie"),
			};
		};
		if echo != peer.our_id {
			return dropped("echo doesn't match");
		}
		match peer.state {
			State::Connected if id == peer.their_id => dropped("repeated HELLO"),
			State::Connected
				if peer
					.intro_answered
					.is_none_or(|t| now.saturating_duration_since(t) >= HANDSHAKE_TIME) =>
			{
				dropped("not after an introduction")
			}
			// The peer restarted. The connection carries on (the pinger's
			// schedule, the limits on it, such as its ANNOUNCE allowance),
			// but the new instance hasn't asked us for addresses, or been
			// asked: per connection means per instance. At most once in
			// RESTART_GAP, though: "restarting" is two small packets, so a
			// peer could otherwise lift those limits as often as it liked.
			// (One that really restarts twice in a minute still has the
			// rest of its GET_PEERS_TRIES answers.)
			State::Connected => {
				peer.their_id = id;
				(peer.last_heard, peer.last_beat) = (now, now);
				peer.intro_answered = None;
				took_us(peer, from, now, &self.stats, &mut self.book);
				if matches!(peer.kind, Kind::Fixed | Kind::Dialed) {
					self.book.connected(from, now);
				}
				let log = !too_soon(peer.last_hello_in, now, RESTART_GAP);
				if log {
					peer.last_hello_in = Some(now);
					peer.peers_answered = 0;
					match peer.exchange {
						Exchange::Answered { at } if too_soon(Some(at), now, REASK_GAP) => {}
						_ => peer.exchange = Exchange::NotAsked,
					}
					peer.start_advertising(now);
				}
				outcome(None, HelloEvent::Restarted { log })
			}
			// An answer from ourselves, to an introduction to ourselves.
			State::Introducing if id == peer.our_id => self.found_ourselves(from, now),
			// No room: the fixed peer keeps introducing itself, and connects once
			// there's room. (Never a dialed address: dials only start when
			// every fixed peer and dial has a slot; see `room_to_dial`.)
			State::Introducing if self.stats.connections().outbound >= self.limits.max_outbound => {
				dropped("too many outbound peers")
			}
			State::Introducing => {
				let owe_final = peer.their_id != id;
				peer.their_id = id;
				move_to(
					peer,
					from,
					State::Connected,
					now,
					&self.stats,
					&mut self.book,
				);
				let reply = owe_final.then_some((peer.our_id, id));
				outcome(reply, HelloEvent::Connected)
			}
		}
	}

	/// A stranger echoed a good cookie (`our_id`): it becomes an inbound
	/// connection. If there's no room, or its IP or its /16 has all it may have,
	/// another is let go for it, unless all of those are worth more
	/// ([`crate::evict`]).
	fn connect_stranger(
		&mut self,
		from: SocketAddrV4,
		their_id: [u8; 16],
		our_id: [u8; 16],
		now: Instant,
	) -> HelloOutcome {
		let ip = *from.ip();
		let let_go = match self.full_for(ip) {
			None => None,
			Some(full) => match self.make_room(ip, full, now) {
				None => return refused(full.reason()),
				gone => gone,
			},
		};
		let mut peer = Peer::new(State::Connected, Kind::Inbound, our_id, their_id, now);
		peer.start_advertising(now);
		self.map.insert(from, peer);
		self.stats.inbound_connected();
		self.inbound_counts.add(ip);
		HelloOutcome {
			let_go,
			..outcome(None, HelloEvent::Connected)
		}
	}

	/// Which limit a stranger at `ip` would be over, if any: the narrowest first, as one
	/// let go for it makes room in the others too.
	fn full_for(&self, ip: Ipv4Addr) -> Option<Full> {
		let limits = &self.limits;
		if !is_local(ip) {
			let (same_ip, same_16) = self.inbound_counts.get(ip);
			if same_ip >= limits.max_inbound_per_ip {
				return Some(Full::Ip);
			}
			if same_16 >= limits.max_inbound_per_16 {
				return Some(Full::Net);
			}
		}
		let all = self.stats.connections().inbound >= limits.max_inbound();
		all.then_some(Full::All)
	}

	/// Which place of `no_room` is for a stranger at `ip` that there's no room for by `full`.
	fn no_room_at(&self, ip: Ipv4Addr, full: Full) -> usize {
		let whose = match full {
			Full::Ip => ip.octets(),
			Full::Net => {
				let [a, b] = slash_16(ip);
				[a, b, 0, 0]
			}
			Full::All => [0; 4],
		};
		self.nets.hash_one((full, whose)) as usize % self.no_room.len()
	}

	/// Lets an inbound peer go, for a stranger at `ip`: of those that count toward `full`.
	/// It's told so with a `GOODBYE`. Who it was; `None` if none of them is to go.
	fn make_room(&mut self, ip: Ipv4Addr, full: Full, now: Instant) -> Option<SocketAddrV4> {
		let counts = |addr: &SocketAddrV4| match full {
			Full::Ip => *addr.ip() == ip,
			Full::Net => !is_local(*addr.ip()) && slash_16(*addr.ip()) == slash_16(ip),
			Full::All => true,
		};
		let at = self.no_room_at(ip, full);
		if too_soon(self.no_room[at], now, NO_ROOM_FOR) {
			return None;
		}
		self.no_room[at] = Some(now);
		let (limits, rivals) = (&self.limits, &mut self.rivals);
		rivals.clear();
		for (addr, peer) in &self.map {
			if peer.kind == Kind::Inbound && counts(addr) && rivals.len() < rivals.capacity() {
				let mut rival = Rival::new(*addr, peer.since);
				rival.beat = peer.last_beat;
				rival.rtt = peer.round_trip.map(|r| r.get().min);
				(rival.block, rival.payment) = (peer.gave_block, peer.gave_payment);
				rivals.push(rival);
			}
		}
		let places = match full {
			Full::Ip => limits.max_inbound_per_ip,
			Full::Net => limits.max_inbound_per_16,
			Full::All => limits.max_inbound(),
		};
		let gone = evict::let_go(rivals, (full == Full::All, places), &self.nets, now)?;
		self.no_room[at] = None;
		self.say_goodbye(&gone);
		self.drop_entry(&gone, now);
		Some(gone)
	}

	/// The peer at `addr` gave us `what`, which was new to us.
	pub fn gave(&mut self, addr: &SocketAddrV4, what: Gave, now: Instant) {
		if let Ok(peer) = connected(&mut self.map, addr) {
			match what {
				Gave::Block => peer.gave_block = Some(now),
				Gave::Payment => peer.gave_payment = Some(now),
			}
		}
	}

	/// Handles a `PING`, returning the answer, which carries the same ID, or
	/// why there's none.
	///
	/// - From an address we have no entry for, it's a `RESET`: the sender
	///   thinks it's connected to us, but we don't know it (we restarted,
	///   say). Nothing is stored.
	/// - From a fixed peer we're introducing ourselves to, there's none: our
	///   introduction will reconnect us.
	/// - From a connected peer, but not carrying our challenge, it's a
	///   `RESET`: the sender's view of the connection is out of date (it
	///   restarted, say, and the final HELLO that would have told us its new
	///   challenge was lost). It accepts the `RESET` only if it repeats the
	///   ID it sent, so a forged `PING` gets one the peer ignores.
	/// - Otherwise it must come from the pinger (its challenge is the smaller
	///   one), at least `MIN_PING_GAP` after the last one. It counts as hearing
	///   from the peer, and the answer is a `PONG`.
	pub fn on_ping(
		&mut self,
		from: &SocketAddrV4,
		id: [u8; 16],
		now: Instant,
	) -> Result<PingReply, &'static str> {
		let peer = match self.map.get_mut(from) {
			None => return Ok(PingReply::Reset),
			Some(peer) if peer.state == State::Connected => peer,
			Some(_) => return Err("not connected yet"),
		};
		if id != peer.our_id {
			return Ok(PingReply::Reset);
		}
		if peer.we_ping() {
			return Err("not the pinger");
		}
		if too_soon(peer.last_ping_in, now, MIN_PING_GAP) {
			return Err("too soon");
		}
		(peer.last_heard, peer.last_beat) = (now, now);
		peer.last_ping_in = Some(now);
		// The pinger is there and knows us, so a probe of ours is moot.
		peer.waiting_ping = None;
		took_us(peer, *from, now, &self.stats, &mut self.book);
		Ok(PingReply::Pong)
	}

	/// Handles a `PONG`: it must come from a connected peer, answer a `PING`
	/// of ours that's still waiting (one `PONG` per `PING`), and repeat its
	/// ID (the peer's challenge) and its nonce. It counts as hearing from the
	/// peer, and its round trip is recorded (see `RoundTrip`). Returns the
	/// round trip, or why not.
	pub fn on_pong(
		&mut self,
		from: &SocketAddrV4,
		id: [u8; 16],
		nonce: [u8; NONCE_SIZE],
		now: Instant,
	) -> Result<Duration, &'static str> {
		let peer = connected(&mut self.map, from)?;
		if id != peer.their_id {
			return Err("not an answer to our PING");
		}
		let Some(ping) = peer.waiting_ping else {
			return Err("no PING waiting for it");
		};
		// Too early to be an answer, or a late one to an older PING. Either
		// way the PING keeps waiting.
		if nonce != ping.nonce {
			return Err("wrong nonce");
		}
		peer.waiting_ping = None;
		let rtt = now.saturating_duration_since(ping.at);
		(peer.last_heard, peer.last_beat) = (now, now);
		let micros = StoredRoundTrip::micros(rtt);
		peer.round_trip = Some(StoredRoundTrip {
			last: micros,
			min: peer.round_trip.map_or(micros, |r| r.min.min(micros)),
		});
		took_us(peer, *from, now, &self.stats, &mut self.book);
		Ok(rtt)
	}

	/// Handles a `RESET`: a connected peer doesn't know us (it restarted,
	/// say, or had no room for us), so the connection is gone at its end, or
	/// never was. It answers something of ours (a `PING`, a `TIP`, our final
	/// HELLO), and must repeat its ID: the peer's challenge, which nobody off
	/// the path knows, so a forged `RESET` changes nothing. (One on the path
	/// could forge one, but could as well drop every packet.)
	///
	/// The connection is dropped at once, as if it had gone silent for
	/// `DEAD_AFTER`. A fixed peer is introduced to again, at the timer's next
	/// tick. A dialed address's entry goes, and the dialer picks another. An
	/// inbound peer is removed, freeing its place in the limits; it chose to
	/// connect to us, so connecting again is up to it. Returns whether it was
	/// a fixed peer, or why not.
	pub fn on_reset(
		&mut self,
		from: &SocketAddrV4,
		id: [u8; 16],
		now: Instant,
	) -> Result<bool, &'static str> {
		let peer = match self.map.get_mut(from) {
			Some(peer) if peer.state == State::Connected => peer,
			_ => return Err("not connected"),
		};
		if id != peer.their_id {
			return Err("not repeating its challenge");
		}
		let fixed = peer.kind == Kind::Fixed;
		self.drop_entry(from, now);
		Ok(fixed)
	}

	/// The round trips measured to a connected peer, in whole microseconds:
	/// only if we're its pinger, and once a `PONG` has come back.
	pub fn round_trip(&self, addr: &SocketAddrV4) -> Option<RoundTrip> {
		Some(self.map.get(addr)?.round_trip?.get())
	}

	/// Into `out`, the connected peers, as many as it has room for: so the
	/// network thread has them with no lock held. Allocates nothing.
	pub fn links_into(&self, out: &mut Vec<Link>) {
		out.clear();
		let connected = self.map.iter().filter(|(_, p)| p.state == State::Connected);
		for (&addr, peer) in connected.take(out.capacity()) {
			out.push(Link {
				addr,
				ours: peer.our_id,
				theirs: peer.their_id,
				outbound: peer.kind.outbound(),
				rtt: peer.round_trip.map(|r| r.get().min),
			});
		}
	}

	/// The timer's work, once a second: adds to `out` the introductions,
	/// `PING`s, `GET_PEERS` and advertisements of our address that are
	/// due, drops connected peers that haven't pinged us, or answered our
	/// `PING`s, in `DEAD_AFTER` (introducing to fixed peers again), and gives up on
	/// dialed addresses that didn't answer, adding those events too. Adds at
	/// most `max_due` items, so `out` never grows if it has that capacity.
	///
	/// Each `PING` takes a nonce from `nonces`. The caller draws them before
	/// locking, since the lock is never held while generating random numbers;
	/// `max_pings` of them are enough for any call. If they run out, a `PING`
	/// waits for the next call.
	pub fn due(&mut self, now: Instant, out: &mut Vec<Due>, nonces: &mut Vec<[u8; NONCE_SIZE]>) {
		out.extend(
			self.goodbyes
				.drain(..)
				.map(|(to, id)| Due::Goodbye { to, id }),
		);
		let stats = &self.stats;
		let inbound_counts = &mut self.inbound_counts;
		let book = &mut self.book;
		// Hearing from someone, at least: then an address that doesn't answer
		// is to blame for it, not our own network. (A live peer is heard from
		// every PING_AFTER.) For an address out on the internet, someone out
		// there: a peer on our own network answers through any outage.
		let (mut online, mut on_internet) = (false, false);
		for (addr, p) in &self.map {
			if p.state == State::Connected && too_soon(Some(p.last_heard), now, 2 * PING_AFTER) {
				online = true;
				on_internet |= !is_local(*addr.ip());
			}
		}
		let short = stats.accepted() < self.limits.enough_peers;
		let advertised = self.our_address.filter(|o| o.advertised).map(|o| o.addr);
		let bans = &self.bans;
		self.map.retain(|&to, peer| match peer.state {
			// A fixed peer banned: not introduced to till the ban ends.
			State::Introducing if bans.is_banned(&to, now) => true,
			State::Introducing => {
				let wait = retry_interval(peer.attempts);
				if peer
					.last_sent
					.is_some_and(|t| now.saturating_duration_since(t) < wait)
				{
					return true;
				}
				// A dialed address or seed that hasn't answered: given up on.
				if peer.kind != Kind::Fixed && peer.attempts >= DIAL_TRIES {
					if peer.kind == Kind::Seed {
						stats.seed_dial_ended();
					} else {
						stats.dial_ended();
						if on_internet || (online && is_local(*to.ip())) {
							book.failed(&to, now);
						} else {
							book.failed_offline(&to, now);
						}
					}
					out.push(Due::GaveUp { peer: to });
					return false;
				}
				out.push(Due::Hello {
					to,
					id: peer.our_id,
				});
				peer.last_sent = Some(now);
				peer.attempts = peer.attempts.saturating_add(1);
				true
			}
			State::Connected => {
				// (Whatever else it sends: it has the place to take part.)
				if !too_soon(Some(peer.last_beat), now, DEAD_AFTER) {
					out.push(Due::Dropped {
						peer: to,
						fixed: peer.kind == Kind::Fixed,
					});
					match peer.kind {
						Kind::Inbound => {
							drop_inbound(stats, inbound_counts, *to.ip());
							return false;
						}
						Kind::Dialed => {
							stats.dialed_disconnected();
							ended(peer, &to, now, stats, book);
							return false;
						}
						Kind::Seed => {
							stats.seed_disconnected();
							return false;
						}
						Kind::Fixed => {}
					}
					move_to(peer, to, State::Introducing, now, stats, book);
					out.push(Due::Hello {
						to,
						id: peer.our_id,
					});
					peer.last_sent = Some(now);
					peer.attempts = 1;
				} else if peer.never_took_us(now) {
					out.push(Due::NotTaken { peer: to });
					match peer.kind {
						Kind::Fixed => {
							move_to(peer, to, State::Introducing, now, stats, book);
							return true;
						}
						Kind::Seed => stats.seed_disconnected(),
						_ => {
							stats.dialed_disconnected();
							ended(peer, &to, now, stats, book);
						}
					}
					return false;
				} else {
					// The pinger's PING on schedule, or the ponger's probe
					// once the pinger's is overdue.
					let (since, wait) = if peer.we_ping() {
						(peer.last_sent, PING_AFTER)
					} else {
						(peer.last_sent.max(peer.last_ping_in), PROBE_AFTER)
					};
					if since.is_none_or(|t| now.saturating_duration_since(t) >= wait)
						&& let Some(nonce) = nonces.pop()
					{
						out.push(Due::Ping {
							to,
							id: peer.their_id,
							nonce,
						});
						peer.last_sent = Some(now);
						peer.waiting_ping = Some(SentPing { at: now, nonce });
					}
					// A new outbound connection: ask for the addresses it
					// knows; again while no answer comes (the request or
					// the answer may have been lost), up to GET_PEERS_TRIES
					// times. And every REASK_GAP while we're short of peers.
					let ask = match peer.exchange {
						Exchange::NotAsked => Some(1),
						Exchange::Asked { at, tries }
							if tries < GET_PEERS_TRIES
								&& now.saturating_duration_since(at) >= GET_PEERS_RETRY =>
						{
							Some(tries + 1)
						}
						Exchange::Asked { at, .. } | Exchange::Answered { at }
							if short && !too_soon(Some(at), now, REASK_GAP) =>
						{
							Some(1)
						}
						_ => None,
					};
					if peer.kind.outbound()
						&& let Some(tries) = ask
					{
						out.push(Due::GetPeers {
							to,
							id: peer.their_id,
						});
						peer.exchange = Exchange::Asked { at: now, tries };
					}
					// Our address, to every peer: it vouches for it (see
					// `AddressBook::vouched`), and shares it from then on.
					// (A LAN address only to peers on the LAN.)
					if let Some(addr) = advertised
						&& (!is_local(*addr.ip()) || is_local(*to.ip()))
						&& peer.advertise_at.is_none_or(|t| now >= t)
					{
						out.push(Due::Advertise {
							to,
							id: peer.their_id,
							addr,
						});
						let wait = ADVERTISE_AGAIN
							.get(usize::from(peer.advertised))
							.copied()
							.unwrap_or(ADVERTISE_EVERY);
						peer.advertised = peer.advertised.saturating_add(1);
						peer.advertise_at = Some(now + wait);
					}
				}
				true
			}
		});
	}

	/// An introduction of ours came back to us (an introduction, or an
	/// answer, carrying our own challenge), so `from` is our own address: or
	/// so it seems. The peer there, and anyone on the path, sees our
	/// challenge too, and can send it back. So nothing lasting comes of it:
	///
	/// - a fixed peer is introduced to again, at the slowest pace;
	/// - for a dialed address, it's a failed attempt;
	/// - a seed is left alone for `SELF_DIAL_GAP`.
	fn found_ourselves(&mut self, from: SocketAddrV4, now: Instant) -> HelloOutcome {
		let kind = self.map.get(&from).map(|peer| peer.kind);
		match kind {
			Some(Kind::Fixed) => {
				if let Some(peer) = self.map.get_mut(&from) {
					peer.attempts = peer.attempts.max(SLOWEST_RETRY);
				}
			}
			Some(Kind::Dialed) => {
				self.map.remove(&from);
				self.stats.dial_ended();
				self.book.failed(&from, now);
			}
			Some(Kind::Seed) => {
				self.map.remove(&from);
				self.stats.seed_dial_ended();
				self.self_dialed.retain(|(addr, _)| *addr != from);
				if self.self_dialed.len() < self.self_dialed.capacity() {
					self.self_dialed.push((from, now));
				}
			}
			// Never introducing.
			Some(Kind::Inbound) | None => {}
		}
		dropped("our own address")
	}

	/// Whether `addr` is ours, as far as we know: configured, or the one our
	/// peers agree on.
	fn is_ours(&self, addr: &SocketAddrV4) -> bool {
		self.own.contains(addr) || self.our_address.is_some_and(|ours| ours.addr == *addr)
	}

	/// Remembers `addr` as one of ours, for sure (from our configuration, not
	/// a peer): never dialed, or added to the book.
	pub fn add_own_address(&mut self, addr: SocketAddrV4) {
		self.book.forget(&addr);
		if self.own.len() < self.own.capacity() && !self.own.contains(&addr) {
			self.own.push(addr);
		}
	}

	/// At startup: the seeds' addresses (see `seeds::resolve`), up to
	/// `MAX_SEED_ADDRESSES`, less any that are fixed peers or ours. They're
	/// taken out of the address book, which never has them.
	pub fn set_seeds(&mut self, addrs: &[SocketAddrV4]) {
		self.seeds.clear();
		for &addr in addrs {
			if self.seeds.len() < MAX_SEED_ADDRESSES
				&& !self.map.contains_key(&addr)
				&& !self.own.contains(&addr)
				&& !self.seeds.contains(&addr)
			{
				self.seeds.push(addr);
			}
			self.book.forget(&addr);
		}
	}

	/// How many seed addresses there are.
	pub fn seed_count(&self) -> usize {
		self.seeds.len()
	}

	/// The timer's, when we're short of peers: starts introducing us to every
	/// seed that isn't already being dialed or connected, while there's room
	/// in the outbound slots. `ids` are their random challenges, one per seed,
	/// drawn before locking. Returns how many were started.
	pub fn dial_seeds(&mut self, ids: &[[u8; 16]], now: Instant) -> usize {
		let mut started = 0;
		for (&addr, &our_id) in self.seeds.iter().zip(ids) {
			if !self.seed_dialable(&addr, now) {
				continue;
			}
			if !self.room_to_dial() {
				break;
			}
			let peer = Peer::new(State::Introducing, Kind::Seed, our_id, NO_ECHO, now);
			self.map.insert(addr, peer);
			self.stats.seed_dial_started();
			started += 1;
		}
		started
	}

	/// Whether the seed at `addr` may be dialed: it isn't in the table
	/// already, it isn't ours, and it hasn't lately turned out to be us.
	fn seed_dialable(&self, addr: &SocketAddrV4, now: Instant) -> bool {
		let ourselves = (self.self_dialed.iter())
			.any(|&(a, t)| a == *addr && too_soon(Some(t), now, SELF_DIAL_GAP));
		!self.map.contains_key(addr)
			&& !self.own.contains(addr)
			&& !ourselves
			&& !self.bans.is_banned(addr, now)
	}

	/// The timer's, once there are enough other peers: lets every seed go,
	/// connected or being dialed; but with `wait`, not a connected one that
	/// has yet to be told our address (see `untold`). A seed is where a new
	/// node is first heard of, and the one place every newcomer asks: let go
	/// before it's told, it would know us only if gossip happened to reach
	/// it. A connected seed is told with a `GOODBYE` at the timer's next pass,
	/// so it frees our slot at once (or, if that's lost, when its next `PING`,
	/// or probe, gets a `RESET`). Returns how many were let go.
	pub fn drop_seeds(&mut self, wait: bool) -> usize {
		let mut dropped = 0;
		for addr in &self.seeds {
			match self.map.get(addr) {
				Some(peer) if peer.kind == Kind::Seed => {
					if wait && peer.state == State::Connected && self.untold(addr, peer) {
						continue;
					}
					if peer.state == State::Connected {
						self.stats.seed_disconnected();
						if self.goodbyes.len() < self.goodbyes.capacity() {
							self.goodbyes.push((*addr, peer.their_id));
						}
					} else {
						self.stats.seed_dial_ended();
					}
					self.map.remove(addr);
					dropped += 1;
				}
				_ => {}
			}
		}
		dropped
	}

	/// Whether the peer `peer`, at `to`, is yet to be told our address: we
	/// don't know it yet, or we advertise it, `to` is one we tell it to (a
	/// LAN address only to peers on the LAN), and it hasn't been told it
	/// since it connected. (Told is queued: it's sent as the timer's pass
	/// that queued it ends.)
	fn untold(&self, to: &SocketAddrV4, peer: &Peer) -> bool {
		match self.our_address {
			None => true,
			Some(ours) => {
				ours.advertised
					&& (!is_local(*ours.addr.ip()) || is_local(*to.ip()))
					&& peer.advertised == 0
			}
		}
	}

	/// At startup, after loading the peers file: its anchors, to be dialed
	/// first. (Only as many as there are outbound slots.)
	pub fn queue_anchors(&mut self) {
		self.anchors.clear();
		let room = self.anchors.capacity();
		self.anchors.extend(self.book.anchors().take(room));
	}

	/// The connected peer `from` told of `addr`, to be connected to for what
	/// it does (it follows aux leaves we follow): put in the book, if it can
	/// be a peer's, and dialed next, as an anchor is: if there's room, and
	/// it's in no network another outbound connection is in. Whether it is.
	/// Allocates nothing.
	pub fn suggest(&mut self, from: &SocketAddrV4, addr: SocketAddrV4, now: Instant) -> bool {
		if !usable(addr, is_local(*from.ip()))
			|| self.is_ours(&addr)
			|| self.seeds.contains(&addr)
			|| self.map.contains_key(&addr)
			|| self.anchors.contains(&addr)
			|| self.anchors.len() == self.anchors.capacity()
		{
			return false;
		}
		if self.book.learned(addr, now) {
			self.stats.learned(1);
		}
		let known = self.book.get(&addr).is_some();
		if known {
			self.anchors.push(addr);
		}
		known
	}

	/// Whether there's room to dial another address: every fixed peer has its slot,
	/// connected or not, and the rest of the outbound slots aren't all taken
	/// by connections and dials.
	pub fn room_to_dial(&self) -> bool {
		let c = self.stats.connections();
		c.outbound + c.introducing + c.dialing < self.limits.max_outbound
	}

	/// The dialer's, from the timer: if there's room, starts introducing us
	/// to an address from the book, with challenge `our_id`, and returns it.
	/// Anchors come first, each once; then a good one of the addresses at the
	/// random positions `picks` (drawn before locking), skipping ones already
	/// in the table and our own (see `AddressBook::pick`). The timer sends
	/// the introduction with the rest of what's due.
	///
	/// Never one in the /16 network of another outbound connection, made or
	/// under way: otherwise one machine (it's as many addresses as it has
	/// ports), or a few with one provider, could take every slot, and we'd
	/// see only what they show us. (Local addresses aside, and fixed peers
	/// and seeds are whatever the operator says.)
	pub fn dial(&mut self, picks: &[u32], our_id: [u8; 16], now: Instant) -> Option<SocketAddrV4> {
		if !self.room_to_dial() {
			return None;
		}
		self.outbound_nets.clear();
		let outbound = self.map.iter().filter(|(_, p)| p.kind.outbound());
		self.outbound_nets
			.extend(outbound.map(|(addr, _)| slash_16(*addr.ip())));
		let nets = &self.outbound_nets;
		let (map, own, seeds, bans) = (&self.map, &self.own, &self.seeds, &self.bans);
		let ours = self.our_address.map(|o| o.addr);
		let skip = |addr: &SocketAddrV4| {
			map.contains_key(addr)
				|| bans.is_banned(addr, now)
				|| own.contains(addr)
				|| ours == Some(*addr)
				|| seeds.contains(addr)
				|| (!is_local(*addr.ip()) && nets.contains(&slash_16(*addr.ip())))
		};
		let mut anchor = None;
		while let Some(addr) = self.anchors.pop() {
			if !skip(&addr) && self.book.get(&addr).is_some() {
				anchor = Some(addr);
				break;
			}
		}
		let addr = match anchor {
			Some(addr) => addr,
			None => self.book.pick(picks, now, skip)?,
		};
		let peer = Peer::new(State::Introducing, Kind::Dialed, our_id, NO_ECHO, now);
		self.map.insert(addr, peer);
		self.stats.dial_started();
		self.book.attempted(&addr, now);
		Some(addr)
	}

	/// Handles a `GET_PEERS` from `from`, carrying `id`: from a connected
	/// peer, carrying our challenge, and no more than `GET_PEERS_TRIES` at a
	/// time (it asks again if our answer is lost). Copies the
	/// addresses to answer with (see `refresh_shared`) into `out`, and
	/// returns how many.
	pub fn on_get_peers(
		&mut self,
		from: &SocketAddrV4,
		id: [u8; 16],
		out: &mut [SocketAddrV4; MAX_PEERS],
		now: Instant,
	) -> Result<usize, &'static str> {
		let peer = connected(&mut self.map, from)?;
		if id != peer.our_id {
			return Err("not our challenge");
		}
		if !too_soon(peer.peers_answered_at, now, REASK_GAP / 2) {
			peer.peers_answered = 0;
		}
		if peer.peers_answered >= GET_PEERS_TRIES {
			return Err("already answered 3 times");
		}
		peer.peers_answered += 1;
		peer.peers_answered_at = Some(now);
		peer.last_heard = now;
		took_us(peer, *from, now, &self.stats, &mut self.book);
		// Addresses on our network aren't for strangers (see `gets`).
		let to_local = is_local(*from.ip());
		let mut n = 0;
		for &addr in &self.shared {
			if to_local || !is_local(*addr.ip()) {
				out[n] = addr;
				n += 1;
			}
		}
		Ok(n)
	}

	/// Handles a `PEERS` from `from`, carrying `id`, listing `addrs`: it must
	/// answer our `GET_PEERS` to this outbound peer, repeating its ID (the
	/// peer's challenge), once. The addresses we don't know go in the book,
	/// untried, except ones that can't be a peer's (see `usable`) and our
	/// own. Returns how many were added.
	pub fn on_peers(
		&mut self,
		from: &SocketAddrV4,
		id: [u8; 16],
		seen: SocketAddrV4,
		addrs: impl Iterator<Item = SocketAddrV4>,
		now: Instant,
	) -> Result<PeersTaken, &'static str> {
		let peer = connected(&mut self.map, from)?;
		if id != peer.their_id {
			return Err("not an answer to our GET_PEERS");
		}
		if !matches!(peer.exchange, Exchange::Asked { .. }) {
			return Err("no GET_PEERS waiting for it");
		}
		peer.exchange = Exchange::Answered { at: now };
		peer.last_heard = now;
		took_us(peer, *from, now, &self.stats, &mut self.book);
		let local_sender = is_local(*from.ip());
		let mut added = 0;
		for addr in addrs {
			if usable(addr, local_sender)
				&& !self.is_ours(&addr)
				&& !self.seeds.contains(&addr)
				&& self.book.learned(addr, now)
			{
				added += 1;
			}
		}
		self.stats.learned(added);
		let our_address = self.observed(*from, seen);
		Ok(PeersTaken { added, our_address })
	}

	/// The port we listen on; and, if the listener names an address, that's
	/// one of ours.
	pub fn set_listener(&mut self, listener: SocketAddrV4) {
		self.listen_port = listener.port();
		if !listener.ip().is_unspecified() {
			self.add_own_address(listener);
		}
	}

	/// `--external`: our address is `addr`, and it's advertised, whatever
	/// peers report.
	pub fn set_external(&mut self, addr: SocketAddrV4) {
		self.external = true;
		self.our_address = Some(OurAddress {
			addr,
			advertised: true,
		});
		self.add_own_address(addr);
	}

	/// Our address, if known.
	pub fn our_address(&self) -> Option<OurAddress> {
		self.our_address
	}

	/// Outbound peer `by` reports seeing us at `seen`. It's our address once
	/// it has the `support` of `OBSERVATIONS_TO_AGREE` peers, and more than
	/// the address we have now does. If no NAT rewrote its port (it's the
	/// port we listen on), it's advertised: every connected peer is told it
	/// at the next `due`. Returns our address if that made it new, for the
	/// log. With `--external`, reports change nothing.
	fn observed(&mut self, by: SocketAddrV4, seen: SocketAddrV4) -> Option<OurAddress> {
		if self.external || !usable(seen, is_local(*by.ip())) {
			return None;
		}
		match self.observations.iter_mut().find(|(peer, _)| *peer == by) {
			Some(observation) => observation.1 = seen,
			None => {
				if self.observations.len() == MAX_OBSERVATIONS {
					self.observations.remove(0);
				}
				self.observations.push((by, seen));
			}
		}
		let support = self.support(seen);
		if support < OBSERVATIONS_TO_AGREE {
			return None;
		}
		if let Some(OurAddress { addr, .. }) = self.our_address {
			// On both a LAN and the internet, it's the internet's that
			// matters.
			let (from_lan, to_lan) = (is_local(*addr.ip()), is_local(*seen.ip()));
			let better = from_lan && !to_lan || from_lan == to_lan && support > self.support(addr);
			if addr == seen || !better {
				return None;
			}
		}
		let ours = OurAddress {
			addr: seen,
			advertised: seen.port() == self.listen_port,
		};
		self.our_address = Some(ours);
		// Everyone told the old one, if any, is told the new one.
		if ours.advertised {
			for peer in self.map.values_mut() {
				peer.advertise_at = None;
				peer.advertised = 0;
			}
		}
		Some(ours)
	}

	/// How many peers say they see us at `addr`: only ones we're still
	/// connected out to, and only one from each /16 network, since one
	/// machine can be as many peers as it has ports. (Local peers count
	/// each: a test network is all in one.)
	fn support(&self, addr: SocketAddrV4) -> usize {
		let says = |by: &SocketAddrV4, seen: &SocketAddrV4| {
			*seen == addr
				&& self
					.map
					.get(by)
					.is_some_and(|p| p.state == State::Connected && p.kind.outbound())
		};
		let network = |by: &SocketAddrV4| (!is_local(*by.ip())).then(|| slash_16(*by.ip()));
		self.observations
			.iter()
			.enumerate()
			.filter(|(_, (by, seen))| says(by, seen))
			.filter(|(i, (by, _))| {
				let net = network(by);
				let earlier = &self.observations[..*i];
				net.is_none() || !earlier.iter().any(|(b, s)| says(b, s) && network(b) == net)
			})
			.count()
	}

	/// Handles an `ANNOUNCE` from `from`, carrying `id`, listing `addrs`: it
	/// must come from a connected peer and carry our challenge. Each address
	/// uses up some of the peer's allowance (`ANNOUNCE_RATE`,
	/// `ANNOUNCE_BURST`); ones beyond it are dropped. Those taken go through
	/// the same filters as a `PEERS`'s; each new to the book goes in untried
	/// and is queued to be passed on, never back to `from`. Except `from`
	/// itself: the peer advertising its own address, the one it's connected
	/// from, vouches for it, so it goes in tried (see `AddressBook::vouched`),
	/// and is shared in `PEERS` from then on.
	///
	/// One with nothing within the allowance, or empty, is dropped, and
	/// doesn't count as hearing from the peer. So the request log, which has
	/// a line for each that isn't, grows no faster than the allowance.
	pub fn on_announce(
		&mut self,
		from: &SocketAddrV4,
		id: [u8; 16],
		addrs: impl Iterator<Item = SocketAddrV4>,
		now: Instant,
	) -> Result<Announced, &'static str> {
		let peer = match self.map.get_mut(from) {
			Some(peer) if peer.state == State::Connected => peer,
			_ => return Err("not connected"),
		};
		if id != peer.our_id {
			return Err("not our challenge");
		}
		let local_sender = is_local(*from.ip());
		let ours = self.our_address.map(|o| o.addr);
		let ahead = ANNOUNCE_RATE * (ANNOUNCE_BURST - 1);
		let mut announced = Announced::default();
		for addr in addrs {
			let due = peer.announce_at.max(now);
			if due.saturating_duration_since(now) > ahead {
				announced.dropped += 1;
				continue;
			}
			peer.announce_at = due + ANNOUNCE_RATE;
			peer.last_heard = now;
			announced.taken += 1;
			if !usable(addr, local_sender)
				|| self.own.contains(&addr)
				|| ours == Some(addr)
				|| self.seeds.contains(&addr)
			{
				continue;
			}
			let new = if addr == *from {
				self.book.vouched(addr, now)
			} else {
				self.book.learned(addr, now)
			};
			if new {
				announced.new += 1;
				queue_announcement(&mut self.announce, &self.stats, addr, *from);
			}
		}
		if announced.taken == 0 {
			return Err("nothing within its allowance");
		}
		took_us(peer, *from, now, &self.stats, &mut self.book);
		self.stats.learned(announced.new);
		Ok(announced)
	}

	/// The timer's, when a batch is due: takes up to `MAX_ANNOUNCED` queued
	/// addresses, oldest first, into `batch` (each with where it came from),
	/// and picks two connected peers to send them to, with the random numbers
	/// `picks` (drawn before locking), into `to` (each with its challenge).
	/// Only peers the batch has something for are picked (see
	/// `addresses_for`): one that sent every address in it, or whose own
	/// they are, would be sent nothing. With no such peer, the batch goes
	/// nowhere.
	pub fn take_announcements(
		&mut self,
		picks: [u32; 2],
		batch: &mut Vec<(SocketAddrV4, SocketAddrV4)>,
		to: &mut Vec<(SocketAddrV4, [u8; 16])>,
	) {
		batch.clear();
		to.clear();
		let n = self.announce.len().min(MAX_ANNOUNCED);
		batch.extend(self.announce.drain(..n));
		self.stats.set_queued_announcements(self.announce.len());
		let batch = &batch[..];
		let candidates = || {
			self.map.iter().filter(|&(&addr, p)| {
				p.state == State::Connected && batch.iter().any(|&a| gets(addr, a))
			})
		};
		let count = candidates().count();
		if count == 0 {
			return;
		}
		// Two different positions among them.
		let first = picks[0] as usize % count;
		let second = (count > 1).then(|| (first + 1 + picks[1] as usize % (count - 1)) % count);
		for (i, (&addr, peer)) in candidates().enumerate() {
			if i == first || Some(i) == second {
				to.push((addr, peer.their_id));
			}
		}
	}

	/// The timer's, now and then: picks the addresses to answer `GET_PEERS`
	/// with afresh, from the book at the random positions `picks` (see
	/// `AddressBook::sample`), if the last pick is `SHARE_REFRESH` old, or
	/// wasn't full and an address has become tried since (only tried ones
	/// are shared).
	pub fn refresh_shared(&mut self, picks: &[u32], now: Instant) {
		let stale = self
			.shared_at
			.is_none_or(|t| now.saturating_duration_since(t) >= SHARE_REFRESH);
		let short = self.shared.len() < MAX_PEERS && self.book.became_tried() > self.shared_from;
		if !stale && !short {
			return;
		}
		self.book.sample(picks, now, MAX_PEERS, &mut self.shared);
		self.shared_at = Some(now);
		self.shared_from = self.book.became_tried();
	}

	/// The addresses we answer `GET_PEERS` with, for now.
	pub fn shared(&self) -> &[SocketAddrV4] {
		&self.shared
	}

	pub fn address_book(&self) -> &AddressBook {
		&self.book
	}

	/// For loading the peers file at startup.
	pub fn address_book_mut(&mut self) -> &mut AddressBook {
		&mut self.book
	}

	/// The timer's, every `--peers-write-interval`: brings connected peers'
	/// last-seen times up to date, then, if the address book changed (or
	/// `force`, after a failed write), encodes it into `out` for writing and
	/// returns true. Takes longer than the rest of this table's work, a scan
	/// of every peer and every address, but only once an interval, like the
	/// timer's own pass.
	pub fn encode_addresses(&mut self, force: bool, out: &mut Vec<u8>) -> bool {
		for (addr, peer) in &self.map {
			if peer.state == State::Connected {
				self.book.seen(addr, peer.last_heard);
			}
		}
		if !force && !self.book.changed() {
			return false;
		}
		self.book.encode(out);
		true
	}

	/// Makes a new connection one that's been there a little while, for
	/// tests: the peer showed it took us (it answered our GET_PEERS, say),
	/// and has its full announcing allowance.
	#[cfg(test)]
	pub fn settle(&mut self, addr: &SocketAddrV4, now: Instant) {
		if let Some(peer) = self.map.get_mut(addr) {
			took_us(peer, *addr, now, &self.stats, &mut self.book);
			peer.announce_at = now;
		}
	}

	/// The table as `peers` at the prompt shows it, at `now`; with the book's
	/// other addresses if `all`. Allocates, as the prompt may: it isn't on
	/// any path a packet takes, and holds the lock no longer than copying.
	pub fn report(&self, now: Instant, all: bool) -> Report {
		let ago = |t: Instant| now.saturating_duration_since(t);
		let mut peers: Vec<Shown> = (self.map.iter())
			.map(|(&addr, p)| Shown {
				addr,
				kind: p.kind,
				state: p.state,
				accepted: p.accepted,
				since: ago(p.since),
				heard: ago(p.last_heard),
				rtt: p.round_trip.map(StoredRoundTrip::get),
				attempts: p.attempts,
			})
			.collect();
		let order = |p: &Shown| (p.state != State::Connected, !p.kind.outbound(), p.addr);
		peers.sort_by_key(order);
		let unix = self.book.unix(now);
		let known = (self.book.entries().iter())
			.filter(|(addr, _)| all && !self.map.contains_key(addr))
			.map(|&(addr, e)| Known {
				addr,
				tried: e.tried,
				attempts: e.attempts,
				seen: Duration::from_secs(unix.saturating_sub(e.last_seen)),
			})
			.collect();
		let mut bans: Vec<_> = self.bans.each(now).collect();
		bans.sort_by_key(|&(ip, port, _)| (ip, port));
		Report {
			peers,
			known,
			book: self.book.len(),
			tried: self.book.tried_count(),
			bans,
		}
	}

	/// Our challenge to `addr`, for tests that play the peer.
	#[cfg(test)]
	pub fn our_id(&self, addr: &SocketAddrV4) -> Option<[u8; 16]> {
		self.map.get(addr).map(|p| p.our_id)
	}

	/// Connections: (inbound, outbound, fixed peers being introduced to), as the
	/// stat log sees them.
	#[cfg(test)]
	pub fn counts(&self) -> (usize, usize, usize) {
		let c = self.stats.connections();
		(c.inbound, c.outbound, c.introducing)
	}
}

/// The attempt from which the wait is `MAX_RETRY_INTERVAL`.
const SLOWEST_RETRY: u32 = 7;

/// How long to wait after the `attempts`-th introduction before the next:
/// 1, 2, 4, ... seconds, up to `MAX_RETRY_INTERVAL`.
fn retry_interval(attempts: u32) -> Duration {
	let doubling = Duration::from_secs(1 << attempts.saturating_sub(1).min(6));
	doubling.min(MAX_RETRY_INTERVAL)
}

/// Whether an address in a `PEERS` could be a peer's: it has a port, and an
/// address a machine can have (see `is_unusable`), and if it's local (see
/// `is_local`), so is the peer that sent it. A peer on the internet listing
/// `127.0.0.1` or `192.168.1.5` means a machine on our network, not its.
fn usable(addr: SocketAddrV4, local_sender: bool) -> bool {
	let ip = *addr.ip();
	addr.port() != 0 && !is_unusable(ip) && (local_sender || !is_local(ip))
}

/// Whether `last` was less than `gap` before `now`.
fn too_soon(last: Option<Instant>, now: Instant, gap: Duration) -> bool {
	last.is_some_and(|t| now.saturating_duration_since(t) < gap)
}

/// Moves the outbound peer at `addr` between introducing and connected (a
/// dialed one only to connected), keeping the counts and the address book
/// right, and starting the new state afresh.
fn move_to(
	peer: &mut Peer,
	addr: SocketAddrV4,
	state: State,
	now: Instant,
	stats: &Counters,
	book: &mut AddressBook,
) {
	match state {
		State::Connected => match peer.kind {
			Kind::Seed => stats.seed_connected(),
			Kind::Dialed => stats.dial_connected(),
			_ => stats.fixed_connected(),
		},
		// Only fixed peers go back to introducing.
		State::Introducing => {
			stats.fixed_disconnected();
			ended(peer, &addr, now, stats, book);
		}
	}
	// While introducing, `their_id` is the last introduction we answered:
	// none yet, after a drop. Keeping the old challenge there would make an
	// answer carrying it again look like one we'd already echoed, and we'd
	// skip the final HELLO.
	let their_id = match state {
		State::Connected => peer.their_id,
		State::Introducing => NO_ECHO,
	};
	let new = Peer::new(state, peer.kind, peer.our_id, their_id, now);
	*peer = if peer.accepted {
		new
	} else {
		// Until a peer takes us, its answers don't restart the backoff, so
		// one with no room isn't asked every second.
		Peer {
			attempts: peer.attempts,
			last_sent: Some(now),
			..new
		}
	};
}

/// `peer`, at `addr`, showed it took us as a peer (see `Peer::accepted`). The
/// first time, an outbound one counts as one of the peers we have, and is
/// tried in the address book. (Seeds stay out of both.)
fn took_us(
	peer: &mut Peer,
	addr: SocketAddrV4,
	now: Instant,
	stats: &Counters,
	book: &mut AddressBook,
) {
	if !peer.accepted {
		peer.accepted = true;
		if matches!(peer.kind, Kind::Fixed | Kind::Dialed) {
			stats.peer_accepted();
			book.connected(addr, now);
		}
	}
}

/// The connection to `peer`, a fixed peer or a dialed address, ended. If it
/// never took us as a peer, most likely because it's full, that was a failed
/// attempt; but it did answer, so it isn't given up as dead.
fn ended(peer: &Peer, addr: &SocketAddrV4, now: Instant, stats: &Counters, book: &mut AddressBook) {
	if peer.accepted {
		stats.accepted_ended();
		book.disconnected(addr);
	} else {
		book.refused(addr, now);
	}
}

fn connected<'a>(
	map: &'a mut HashMap<SocketAddrV4, Peer>,
	addr: &SocketAddrV4,
) -> Result<&'a mut Peer, &'static str> {
	match map.get_mut(addr) {
		Some(peer) if peer.state == State::Connected => Ok(peer),
		_ => Err("not connected"),
	}
}

/// Queues `addr` to be announced to other peers, never to `source` (the
/// peer it came from, or the address itself). If the queue is full, it's
/// dropped; except that a node announcing itself takes the place of the
/// latest address that came secondhand, so nobody can keep nodes from being
/// heard of by filling the queue with made-up addresses.
fn queue_announcement(
	queue: &mut Vec<(SocketAddrV4, SocketAddrV4)>,
	stats: &Counters,
	addr: SocketAddrV4,
	source: SocketAddrV4,
) {
	if queue.len() == ANNOUNCE_QUEUE
		&& addr == source
		&& let Some(i) = queue.iter().rposition(|(a, s)| a != s)
	{
		queue.remove(i);
	}
	if queue.len() < ANNOUNCE_QUEUE {
		queue.push((addr, source));
		stats.set_queued_announcements(queue.len());
	}
}

/// Updates the counts for an inbound peer being removed.
fn drop_inbound(stats: &Counters, counts: &mut InboundCounts, ip: Ipv4Addr) {
	stats.inbound_dropped();
	counts.remove(ip);
}

fn outcome(reply: Option<([u8; 16], [u8; 16])>, event: HelloEvent) -> HelloOutcome {
	HelloOutcome {
		reply,
		event,
		let_go: None,
	}
}

fn refused(reason: &'static str) -> HelloOutcome {
	outcome(None, HelloEvent::Refused(reason))
}

fn dropped(reason: &'static str) -> HelloOutcome {
	outcome(None, HelloEvent::Dropped(reason))
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::address_book::{HEADER_SIZE, RECORD_SIZE, SEEN_STEP};
	use crate::bans;
	use crate::test_support::allocations_during;

	const A: SocketAddrV4 = SocketAddrV4::new(Ipv4Addr::new(10, 0, 0, 1), 3737);
	const B: SocketAddrV4 = SocketAddrV4::new(Ipv4Addr::new(10, 0, 0, 2), 3737);
	const C: SocketAddrV4 = SocketAddrV4::new(Ipv4Addr::new(10, 0, 0, 3), 3737);

	/// The challenges in the tests: A's to B, and B's to A (B's cookie for
	/// A, when A is a stranger to B).
	const A_ID: [u8; 16] = [1; 16];
	const B_ID: [u8; 16] = [2; 16];
	/// No cookie: for HELLOs where the cookie mustn't matter.
	const NO_COOKIE: Cookie = Cookie::Echoed(false);
	/// Where a `PEERS` says it sees us, in tests not about that: an address
	/// no test otherwise uses, on no port a test listens on.
	const ELSEWHERE: SocketAddrV4 = SocketAddrV4::new(Ipv4Addr::new(192, 0, 2, 99), 9);

	/// The nonce in every PING `due` sends, unless a test gives its own.
	const NONCE: [u8; NONCE_SIZE] = [5; NONCE_SIZE];

	fn secs(s: u64) -> Duration {
		Duration::from_secs(s)
	}

	/// Room for 8 connections, 4 of them outbound; 2 inbound per IP and 4
	/// per /16.
	const LIMITS: Limits = Limits {
		max_peers: 8,
		max_outbound: 4,
		max_inbound_per_ip: 2,
		max_inbound_per_16: 4,
		enough_peers: 8,
	};

	/// Public addresses (from the ranges reserved for documentation), so the
	/// per-address limits apply.
	fn public(a: u8, b: u8, c: u8, d: u8, port: u16) -> SocketAddrV4 {
		SocketAddrV4::new(Ipv4Addr::new(a, b, c, d), port)
	}

	fn table(fixed_peers: &[(SocketAddrV4, [u8; 16])], now: Instant) -> Peers {
		Peers::new(LIMITS, fixed_peers.iter().copied(), now, &Arc::default())
	}

	fn due(peers: &mut Peers, now: Instant) -> Vec<Due> {
		due_with(peers, now, NONCE)
	}

	/// `due`, with `nonce` for any PINGs. Leaves out the `GET_PEERS` asking a
	/// new outbound connection for addresses, which have tests of their own
	/// (see `due_all`).
	fn due_with(peers: &mut Peers, now: Instant, nonce: [u8; NONCE_SIZE]) -> Vec<Due> {
		let mut out = due_all(peers, now, nonce);
		out.retain(|d| !matches!(d, Due::GetPeers { .. }));
		out
	}

	fn due_all(peers: &mut Peers, now: Instant, nonce: [u8; NONCE_SIZE]) -> Vec<Due> {
		let mut out = Vec::new();
		peers.due(now, &mut out, &mut vec![nonce; peers.max_pings()]);
		out
	}

	fn answered(reply: ([u8; 16], [u8; 16])) -> HelloOutcome {
		outcome(Some(reply), HelloEvent::Answered)
	}

	/// All that are connected answer our `PING`s, or ping us, as of `now`.
	fn all_answer(a: &mut Peers, now: Instant) {
		for peer in a.map.values_mut() {
			(peer.last_heard, peer.last_beat) = (now, now);
		}
	}

	/// Connects `a` (with B as a fixed peer, challenge `A_ID`) and `b` (to which A
	/// is a stranger; its cookie for A is `B_ID`) with the three HELLOs,
	/// checking each step.
	fn handshake(a: &mut Peers, b: &mut Peers, now: Instant) {
		// Other fixed peers may be introduced to as well, in any order.
		assert!(due(a, now).contains(&Due::Hello { to: B, id: A_ID }));
		// 1. A → B: introduction. B answers with a cookie, echoing A's
		// challenge, and stores nothing.
		assert_eq!(
			b.on_hello(A, A_ID, NO_ECHO, Cookie::Answer(B_ID), now),
			answered((B_ID, A_ID))
		);
		assert_eq!(b.state(&A), None);
		// 2. B → A: the answer proves B's address; A sends the final HELLO.
		assert_eq!(
			a.on_hello(B, B_ID, A_ID, NO_COOKIE, now),
			outcome(Some((A_ID, B_ID)), HelloEvent::Connected)
		);
		assert!(a.is_connected(&B));
		// 3. A → B: the final HELLO echoes B's cookie, which proves A's
		// address. No reply.
		assert_eq!(
			b.on_hello(A, A_ID, B_ID, Cookie::Echoed(true), now),
			outcome(None, HelloEvent::Connected)
		);
		assert!(b.is_connected(&A));
		a.settle(&B, now);
		b.settle(&A, now);
	}

	#[test]
	fn the_report_has_every_entry_connected_first_and_the_bans_and_the_book() {
		let start = Instant::now();
		let mut a = table(&[(C, A_ID), (B, A_ID)], start);
		let mut b = table(&[], start);
		handshake(&mut a, &mut b, start);
		let d = public(203, 0, 113, 4, 3737);
		assert!(a.address_book_mut().learned(d, start));
		a.ban(public(198, 51, 100, 7, 3737), start);
		let now = start + secs(5);
		let report = a.report(now, false);
		let shown: Vec<_> = (report.peers.iter())
			.map(|p| (p.addr, p.kind, p.state, p.accepted, p.since, p.heard))
			.collect();
		assert_eq!(
			shown,
			[
				(B, Kind::Fixed, State::Connected, true, secs(5), secs(5)),
				(C, Kind::Fixed, State::Introducing, false, secs(5), secs(5)),
			]
		);
		assert!(report.peers[1].attempts > 0);
		assert_eq!(report.known, []);
		assert_eq!((report.book, report.tried), (2, 1));
		let banned = Ipv4Addr::new(198, 51, 100, 7);
		assert_eq!(report.bans, [(banned, 0, bans::STEPS[0] - secs(5))]);
		// All: the book's addresses not in the table too.
		let all = a.report(now, true);
		assert_eq!(all.known.len(), 1);
		let known = all.known[0];
		assert_eq!((known.addr, known.tried, known.seen), (d, false, secs(5)));
		// An inbound one, from B's side; and once the ban runs out, none.
		let inbound = b.report(now, false).peers;
		assert_eq!((inbound[0].addr, inbound[0].kind), (A, Kind::Inbound));
		assert_eq!(a.report(start + bans::STEPS[0], false).bans, []);
	}

	#[test]
	fn handshakes_we_dial_fill_the_address_book_and_fixed_peers_are_anchors() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		// A fixed peer comes from the config, and gets in once it answers.
		assert!(a.address_book().is_empty());
		handshake(&mut a, &mut b, now);
		// A connected out to B: an anchor. B has an inbound peer, whose
		// address stays out of B's book: it's where A sent from, which a NAT
		// may have rewritten, not necessarily where A can be reached.
		let fixed_peer = a.address_book().get(&B).unwrap();
		assert!(fixed_peer.tried && fixed_peer.anchor);
		assert_eq!(b.state(&A), Some(State::Connected));
		assert!(b.address_book().is_empty());
		// Both go quiet. A drops B and introduces itself again: B is
		// remembered, but no longer an anchor. B removes A.
		let t = now + DEAD_AFTER;
		assert!(due(&mut a, t).contains(&Due::Dropped {
			peer: B,
			fixed: true
		}));
		let fixed_peer = a.address_book().get(&B).unwrap();
		assert!(fixed_peer.tried && !fixed_peer.anchor);
		due(&mut b, t);
		assert_eq!(b.state(&A), None);
		assert!(b.address_book().is_empty());
	}

	#[test]
	fn the_address_book_is_encoded_only_when_it_changed() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		let mut out = Vec::new();
		assert!(!a.encode_addresses(false, &mut out));
		// Forced (after a failed write), even so: an empty book.
		assert!(a.encode_addresses(true, &mut out));
		assert_eq!(out.len(), HEADER_SIZE);
		handshake(&mut a, &mut b, now);
		assert!(a.encode_addresses(false, &mut out));
		assert_eq!(out.len(), HEADER_SIZE + RECORD_SIZE);
		assert!(!a.encode_addresses(false, &mut out));
		// A (the pinger, with the smaller challenge) hears from B with each
		// PONG. Its last-seen time only moves once it's SEEN_STEP behind.
		let pong = |a: &mut Peers, t| {
			assert!(matches!(due(a, t)[..], [Due::Ping { .. }]));
			a.on_pong(&B, B_ID, NONCE, t).unwrap();
		};
		pong(&mut a, now + PING_AFTER);
		assert!(!a.encode_addresses(false, &mut out));
		let t = now + SEEN_STEP;
		pong(&mut a, t);
		assert!(a.encode_addresses(false, &mut out));
		let last_seen = a.address_book().get(&B).unwrap().last_seen;
		let last_success = a.address_book().get(&B).unwrap().last_success;
		assert_eq!(last_seen - last_success, SEEN_STEP.as_secs());
	}

	#[test]
	fn three_hellos_connect_both_sides() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		assert_eq!(a.counts(), (0, 0, 1));
		handshake(&mut a, &mut b, now);
		assert_eq!(a.counts(), (0, 1, 0));
		assert_eq!(b.counts(), (1, 0, 0));
		// A repeated final HELLO is dropped.
		assert_eq!(
			b.on_hello(A, A_ID, B_ID, NO_COOKIE, now),
			dropped("repeated HELLO")
		);
	}

	#[test]
	fn introductions_from_strangers_take_no_room() {
		let now = Instant::now();
		let mut b = table(&[], now);
		// However many, from however many addresses: each is answered with
		// its cookie, and nothing is stored.
		for n in 0..1000u32 {
			let stranger = SocketAddrV4::new(Ipv4Addr::from_bits(0x0B00_0000 + n), 3737);
			let cookie = [n as u8 | 1; 16];
			assert_eq!(
				b.on_hello(stranger, A_ID, NO_ECHO, Cookie::Answer(cookie), now),
				answered((cookie, A_ID))
			);
		}
		assert_eq!(b.counts(), (0, 0, 0));
		assert_eq!(b.map.len(), 0);
	}

	#[test]
	fn a_hello_with_no_challenge_is_dropped() {
		let now = Instant::now();
		let mut b = table(&[], now);
		let cookie = Cookie::Answer([3; 16]);
		assert_eq!(
			b.on_hello(A, NO_ECHO, NO_ECHO, cookie, now),
			dropped("no challenge")
		);
	}

	#[test]
	fn a_strangers_final_hello_must_echo_a_good_cookie() {
		let now = Instant::now();
		let mut b = table(&[], now);
		assert_eq!(
			b.on_hello(A, A_ID, B_ID, Cookie::Echoed(false), now),
			dropped("not our cookie")
		);
		assert_eq!(b.state(&A), None);
		assert_eq!(
			b.on_hello(A, A_ID, B_ID, Cookie::Echoed(true), now).event,
			HelloEvent::Connected
		);
	}

	#[test]
	fn crossing_introductions_connect_with_four_hellos() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[(A, B_ID)], now);
		// The introductions cross; each is answered, without changing state.
		assert_eq!(
			b.on_hello(A, A_ID, NO_ECHO, NO_COOKIE, now),
			answered((B_ID, A_ID))
		);
		assert_eq!(
			a.on_hello(B, B_ID, NO_ECHO, NO_COOKIE, now),
			answered((A_ID, B_ID))
		);
		assert_eq!(a.state(&B), Some(State::Introducing));
		// Each answer completes one side. Each side has already echoed the
		// other's challenge in its own answer, so no final HELLOs.
		assert_eq!(
			a.on_hello(B, B_ID, A_ID, NO_COOKIE, now),
			outcome(None, HelloEvent::Connected)
		);
		assert_eq!(
			b.on_hello(A, A_ID, B_ID, NO_COOKIE, now),
			outcome(None, HelloEvent::Connected)
		);
		assert_eq!((a.counts(), b.counts()), ((0, 1, 0), (0, 1, 0)));
	}

	#[test]
	fn crossing_introductions_survive_a_lost_answer() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[(A, B_ID)], now);
		b.on_hello(A, A_ID, NO_ECHO, NO_COOKIE, now);
		a.on_hello(B, B_ID, NO_ECHO, NO_COOKIE, now);
		// B's answer reaches A, but A's answer to B is lost.
		a.on_hello(B, B_ID, A_ID, NO_COOKIE, now);
		assert!(a.is_connected(&B));
		assert_eq!(b.state(&A), Some(State::Introducing));
		// B introduces itself again; connected A answers, which completes B.
		let resent = due(&mut b, now + secs(1));
		assert_eq!(resent, [Due::Hello { to: A, id: B_ID }]);
		assert_eq!(
			a.on_hello(B, B_ID, NO_ECHO, NO_COOKIE, now),
			answered((A_ID, B_ID))
		);
		assert_eq!(
			b.on_hello(A, A_ID, B_ID, NO_COOKIE, now),
			outcome(None, HelloEvent::Connected)
		);
	}

	#[test]
	fn a_late_copy_of_an_answer_does_not_replace_the_challenge() {
		// On a slow link, A's resent introductions can be answered in
		// different cookie windows, so the answers carry different cookies.
		// A connects with the first; a later one mustn't look like a restart.
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		a.on_hello(B, B_ID, A_ID, NO_COOKIE, now);
		assert!(a.is_connected(&B));
		let later_cookie = [3; 16];
		assert_eq!(
			a.on_hello(B, later_cookie, A_ID, NO_COOKIE, now + secs(2)),
			dropped("not after an introduction")
		);
		// A's PINGs still carry the cookie B connected with.
		let pings = due(&mut a, now + PING_AFTER);
		assert_eq!(
			pings,
			[Due::Ping {
				to: B,
				id: B_ID,
				nonce: NONCE
			}]
		);
	}

	#[test]
	fn forged_introductions_change_nothing() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID), (C, [3; 16])], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		// Someone claiming to be B, or C, introduces themselves to A. The
		// answers go to the real B and C, and nothing else changes.
		assert_eq!(
			a.on_hello(B, [9; 16], NO_ECHO, NO_COOKIE, now),
			answered((A_ID, [9; 16]))
		);
		assert_eq!(
			a.on_hello(C, [9; 16], NO_ECHO, NO_COOKIE, now),
			answered(([3; 16], [9; 16]))
		);
		assert!(a.is_connected(&B));
		assert_eq!(a.state(&C), Some(State::Introducing));
		assert_eq!(a.counts(), (0, 1, 1));
		// B's challenge is unchanged: our PINGs still carry it.
		let pings = due(&mut a, now + PING_AFTER);
		assert!(pings.contains(&Due::Ping {
			to: B,
			id: B_ID,
			nonce: NONCE
		}));
		// When the real C answers, A still owes it the final HELLO.
		assert_eq!(
			a.on_hello(C, [4; 16], [3; 16], NO_COOKIE, now),
			outcome(Some(([3; 16], [4; 16])), HelloEvent::Connected)
		);
	}

	#[test]
	fn answers_that_dont_echo_our_challenge_are_dropped() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		assert_eq!(
			a.on_hello(B, [5; 16], [7; 16], NO_COOKIE, now),
			dropped("echo doesn't match")
		);
		assert_eq!(a.state(&B), Some(State::Introducing));
	}

	/// Connects a stranger at `addr` to `b`, as if its final HELLO echoed a
	/// good cookie.
	fn connect_stranger(b: &mut Peers, addr: SocketAddrV4, now: Instant) -> HelloOutcome {
		let outcome = b.on_hello(addr, A_ID, B_ID, Cookie::Echoed(true), now);
		b.settle(&addr, now);
		outcome
	}

	#[test]
	fn inbound_connections_are_limited_and_outbound_keeps_its_room() {
		let now = Instant::now();
		let fixed_peers: Vec<_> = (1..=5u8)
			.map(|n| (SocketAddrV4::new(Ipv4Addr::new(10, 9, 0, n), 3737), [n; 16]))
			.collect();
		let mut a = table(&fixed_peers, now);
		// Inbound gets 8 - 4 = 4 slots.
		for n in 1..=4u8 {
			let stranger = SocketAddrV4::new(Ipv4Addr::new(10, 1, 0, n), 3737);
			assert_eq!(
				connect_stranger(&mut a, stranger, now).event,
				HelloEvent::Connected
			);
		}
		let fifth = SocketAddrV4::new(Ipv4Addr::new(10, 1, 0, 5), 3737);
		assert_eq!(
			connect_stranger(&mut a, fifth, now),
			refused("too many inbound peers")
		);
		// Inbound being full doesn't stop our fixed peers: 4 outbound slots.
		for (addr, id) in &fixed_peers[..4] {
			let answer = a.on_hello(*addr, [0xAA; 16], *id, NO_COOKIE, now);
			assert_eq!(answer.event, HelloEvent::Connected);
		}
		// A fifth fixed peer waits for room, still introducing.
		let (addr, id) = fixed_peers[4];
		assert_eq!(
			a.on_hello(addr, [0xAA; 16], id, NO_COOKIE, now),
			dropped("too many outbound peers")
		);
		assert_eq!(a.state(&addr), Some(State::Introducing));
		assert_eq!(a.counts(), (4, 4, 1));
	}

	fn connected(outcome: HelloOutcome) -> bool {
		outcome.event == HelloEvent::Connected
	}

	#[test]
	fn inbound_connections_per_ip_are_limited() {
		let now = Instant::now();
		let limits = Limits {
			max_peers: 16,
			..LIMITS
		};
		let mut b = Peers::new(limits, [].into_iter(), now, &Arc::default());
		assert!(connected(connect_stranger(
			&mut b,
			public(198, 51, 100, 1, 1),
			now
		)));
		assert!(connected(connect_stranger(
			&mut b,
			public(198, 51, 100, 1, 2),
			now
		)));
		assert_eq!(
			connect_stranger(&mut b, public(198, 51, 100, 1, 3), now),
			refused("too many from this IP")
		);
		// Another IP is fine.
		assert!(connected(connect_stranger(
			&mut b,
			public(198, 51, 100, 2, 1),
			now
		)));
		assert_eq!(b.counts(), (3, 0, 0));
	}

	#[test]
	fn inbound_connections_per_16_are_limited() {
		let now = Instant::now();
		let limits = Limits {
			max_peers: 16,
			..LIMITS
		};
		// A fixed peer in the same /16, connected. Fixed peers are our own choice, so it
		// doesn't count toward the limit.
		let fixed_peer = public(198, 51, 200, 1, 3737);
		let mut b = Peers::new(
			limits,
			[(fixed_peer, [9; 16])].into_iter(),
			now,
			&Arc::default(),
		);
		b.on_hello(fixed_peer, [8; 16], [9; 16], NO_COOKIE, now);
		assert!(b.is_connected(&fixed_peer));
		// Four different IPs in 198.51.0.0/16: the limit.
		for c in 1..=4 {
			assert!(connected(connect_stranger(
				&mut b,
				public(198, 51, c, 1, 3737),
				now
			)));
		}
		assert_eq!(
			connect_stranger(&mut b, public(198, 51, 5, 1, 3737), now),
			refused("too many from this network")
		);
		// Another /16 is fine.
		assert!(connected(connect_stranger(
			&mut b,
			public(203, 0, 113, 1, 3737),
			now
		)));
		assert_eq!(b.counts(), (5, 1, 0));
	}

	#[test]
	fn a_dropped_stranger_frees_its_place_in_the_limits() {
		let now = Instant::now();
		let mut b = table(&[], now);
		let ip = |port| public(198, 51, 100, 1, port);
		assert!(connected(connect_stranger(&mut b, ip(1), now)));
		assert!(connected(connect_stranger(&mut b, ip(2), now)));
		assert_eq!(
			connect_stranger(&mut b, ip(3), now),
			refused("too many from this IP")
		);
		// Both go silent and are dropped; the IP's count goes back to zero.
		due(&mut b, now + DEAD_AFTER);
		assert_eq!(b.counts(), (0, 0, 0));
		assert_eq!(b.inbound_counts.get(*ip(1).ip()), (0, 0));
		let later = now + DEAD_AFTER;
		assert!(connected(connect_stranger(&mut b, ip(3), later)));
		assert_eq!(b.inbound_counts.get(*ip(1).ip()), (1, 1));
	}

	#[test]
	fn local_addresses_are_not_limited_per_ip_or_network() {
		let now = Instant::now();
		let limits = Limits {
			max_peers: 32,
			..LIMITS
		};
		let mut b = Peers::new(limits, [].into_iter(), now, &Arc::default());
		// More than both limits from one loopback, private, and link-local
		// address each.
		for ip in [
			Ipv4Addr::LOCALHOST,
			Ipv4Addr::new(10, 0, 0, 1),
			Ipv4Addr::new(172, 16, 0, 1),
			Ipv4Addr::new(192, 168, 1, 1),
			Ipv4Addr::new(169, 254, 0, 1),
		] {
			for port in 1..=5 {
				let addr = SocketAddrV4::new(ip, port);
				assert!(connected(connect_stranger(&mut b, addr, now)), "{addr}");
			}
		}
		assert_eq!(b.counts(), (25, 0, 0));
	}

	#[test]
	fn local_and_network_addresses() {
		assert!(is_local(Ipv4Addr::new(127, 1, 2, 3)));
		assert!(is_local(Ipv4Addr::new(10, 255, 0, 1)));
		assert!(is_local(Ipv4Addr::new(172, 31, 0, 1)));
		assert!(!is_local(Ipv4Addr::new(172, 32, 0, 1)));
		assert!(is_local(Ipv4Addr::new(192, 168, 0, 1)));
		assert!(is_local(Ipv4Addr::new(169, 254, 9, 9)));
		assert!(!is_local(Ipv4Addr::new(198, 51, 100, 1)));
		assert!(!is_local(Ipv4Addr::new(8, 8, 8, 8)));
		assert_eq!(slash_16(Ipv4Addr::new(198, 51, 100, 7)), [198, 51]);
	}

	#[test]
	fn introductions_back_off_to_once_a_minute() {
		let start = Instant::now();
		let mut a = table(&[(B, A_ID)], start);
		// Sent at once, then 1, 2, 4, 8, 16, 32, 60, 60 seconds apart.
		let mut sent_at = Vec::new();
		for t in 0..=250 {
			if !due(&mut a, start + secs(t)).is_empty() {
				sent_at.push(t);
			}
		}
		assert_eq!(sent_at, [0, 1, 3, 7, 15, 31, 63, 123, 183, 243]);
		assert_eq!(
			due(&mut a, start + secs(303)),
			[Due::Hello { to: B, id: A_ID }]
		);
	}

	#[test]
	fn pings_carry_the_receivers_challenge() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		// A's PING to B carries B's challenge, and B accepts it; the PONG
		// repeats it, and A accepts that.
		assert_eq!(
			due(&mut a, now + PING_AFTER),
			[Due::Ping {
				to: B,
				id: B_ID,
				nonce: NONCE
			}]
		);
		let t = now + PING_AFTER;
		assert_eq!(b.on_ping(&A, B_ID, t), Ok(PingReply::Pong));
		assert_eq!(a.on_pong(&B, B_ID, NONCE, t), Ok(Duration::ZERO));
		// A PING without B's challenge gets a RESET (see below); a PONG
		// without A's PING's ID is rejected.
		assert_eq!(b.on_ping(&A, A_ID, t), Ok(PingReply::Reset));
		assert_eq!(
			a.on_pong(&B, A_ID, NONCE, t),
			Err("not an answer to our PING")
		);
		assert_eq!(a.on_pong(&C, B_ID, NONCE, t), Err("not connected"));
		// (A stranger's PING gets a RESET: see below.)
	}

	#[test]
	fn only_the_pinger_may_ping_and_not_too_often() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		// A is the pinger, so a PING from B is dropped, even with the right
		// challenge.
		assert_eq!(a.on_ping(&B, A_ID, now), Err("not the pinger"));
		// B takes A's PINGs at most once per MIN_PING_GAP; the first is fine.
		assert_eq!(b.on_ping(&A, B_ID, now), Ok(PingReply::Pong));
		assert_eq!(b.on_ping(&A, B_ID, now + secs(1)), Err("too soon"));
		let next = now + MIN_PING_GAP;
		assert_eq!(b.on_ping(&A, B_ID, next - secs(1)), Err("too soon"));
		assert_eq!(b.on_ping(&A, B_ID, next), Ok(PingReply::Pong));
		// A dropped PING doesn't count as hearing from A.
		assert_eq!(b.on_ping(&A, B_ID, next + secs(5)), Err("too soon"));
		assert_eq!(
			due(&mut b, next + DEAD_AFTER),
			[Due::Dropped {
				peer: A,
				fixed: false
			}]
		);
	}

	#[test]
	fn a_pong_is_accepted_only_for_a_ping_waiting_for_it() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		// No PING sent yet.
		assert_eq!(
			a.on_pong(&B, B_ID, NONCE, now),
			Err("no PING waiting for it")
		);
		due(&mut a, now + PING_AFTER);
		let t = now + PING_AFTER;
		assert_eq!(a.on_pong(&B, B_ID, NONCE, t), Ok(Duration::ZERO));
		// One PONG per PING.
		assert_eq!(a.on_pong(&B, B_ID, NONCE, t), Err("no PING waiting for it"));
		due(&mut a, t + PING_AFTER);
		assert_eq!(
			a.on_pong(&B, B_ID, NONCE, t + PING_AFTER),
			Ok(Duration::ZERO)
		);
	}

	#[test]
	fn the_smaller_challenge_pings_every_25_seconds_and_the_other_only_answers() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		// A's challenge is smaller, so A is the pinger. Every second for ten
		// minutes, with each PING answered: A pings exactly every 25
		// seconds, and B never does.
		let mut pinged_at = Vec::new();
		for s in 1..=600 {
			let t = now + secs(s);
			let a_sent = due(&mut a, t);
			assert_eq!(due(&mut b, t), [], "B at {s} s");
			if !a_sent.is_empty() {
				assert_eq!(
					a_sent,
					[Due::Ping {
						to: B,
						id: B_ID,
						nonce: NONCE
					}]
				);
				b.on_ping(&A, B_ID, t).unwrap();
				a.on_pong(&B, B_ID, NONCE, t).unwrap();
				pinged_at.push(s);
			}
		}
		let every_25: Vec<u64> = (1..=24).map(|n| n * 25).collect();
		assert_eq!(pinged_at, every_25);
	}

	#[test]
	fn the_pinger_keeps_its_schedule_whatever_it_hears() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		let ping_b = [Due::Ping {
			to: B,
			id: B_ID,
			nonce: NONCE,
		}];
		assert_eq!(due(&mut a, now + PING_AFTER), ping_b);
		// A late PONG, and a restarted B's introduction and HELLO, don't
		// move A's schedule: hearing from B mustn't stop A pinging, or B
		// would stop hearing from A.
		a.on_pong(&B, B_ID, NONCE, now + secs(30)).unwrap();
		let t = now + secs(40);
		a.on_hello(B, [9; 16], NO_ECHO, NO_COOKIE, t);
		let restarted = a.on_hello(B, [9; 16], A_ID, NO_COOKIE, t);
		assert_eq!(restarted.event, HelloEvent::Restarted { log: true });
		assert_eq!(due(&mut a, now + PING_AFTER * 2 - secs(1)), []);
		// On schedule, carrying B's new challenge.
		assert_eq!(
			due(&mut a, now + PING_AFTER * 2),
			[Due::Ping {
				to: B,
				id: [9; 16],
				nonce: NONCE
			}]
		);
	}

	#[test]
	fn an_unanswered_pinger_drops_the_peer_after_20_minutes() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		let ping_b = [Due::Ping {
			to: B,
			id: B_ID,
			nonce: NONCE,
		}];
		for n in 1..10 {
			assert_eq!(due(&mut a, now + PING_AFTER * n), ping_b, "PING {n}");
		}
		assert_eq!(a.state(&B), Some(State::Connected));
		// 20 minutes without a PONG: B, a fixed peer, is introduced to again.
		assert_eq!(
			due(&mut a, now + DEAD_AFTER),
			[
				Due::Dropped {
					peer: B,
					fixed: true
				},
				Due::Hello { to: B, id: A_ID }
			]
		);
		assert_eq!(a.state(&B), Some(State::Introducing));
		assert_eq!(a.counts(), (0, 0, 1));
	}

	#[test]
	fn a_ponger_probes_a_silent_pinger_and_drops_it_after_20_minutes() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		// No PINGs arrive from A. B, the ponger, probes every 40 seconds from
		// the handshake, then drops A, a stranger to it, after 20 minutes.
		let mut probed_at = Vec::new();
		for s in 1..DEAD_AFTER.as_secs() {
			let sent = due(&mut b, now + secs(s));
			if !sent.is_empty() {
				assert_eq!(
					sent,
					[Due::Ping {
						to: A,
						id: A_ID,
						nonce: NONCE
					}]
				);
				probed_at.push(s);
			}
		}
		let every_40: Vec<u64> = (1..=29).map(|n| n * 40).collect();
		assert_eq!(probed_at, every_40);
		assert!(b.is_connected(&A));
		assert_eq!(
			due(&mut b, now + DEAD_AFTER),
			[Due::Dropped {
				peer: A,
				fixed: false
			}]
		);
		assert_eq!(b.state(&A), None);
		assert_eq!(b.counts(), (0, 0, 0));
	}

	#[test]
	fn pongs_record_round_trips() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		let ms = Duration::from_millis;
		assert_eq!(a.round_trip(&B), None);
		// Each PONG is timed from its PING, and the smallest is kept.
		for (n, rtt, min) in [
			(1, ms(30), ms(30)),
			(2, ms(50), ms(30)),
			(3, ms(10), ms(10)),
		] {
			let sent = now + PING_AFTER * n;
			assert_eq!(
				due(&mut a, sent),
				[Due::Ping {
					to: B,
					id: B_ID,
					nonce: NONCE
				}]
			);
			assert_eq!(a.on_pong(&B, B_ID, NONCE, sent + rtt), Ok(rtt));
			assert_eq!(a.round_trip(&B), Some(RoundTrip { last: rtt, min }));
		}
		// The ponger only probes, and a probe isn't answered with a PONG, so
		// it measures nothing.
		assert_eq!(b.round_trip(&A), None);
	}

	#[test]
	fn round_trips_are_kept_in_whole_microseconds() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		let pong_after = |a: &mut Peers, n: u32, rtt: Duration| {
			let sent = now + PING_AFTER * n;
			due(a, sent);
			// The PONG's own round trip is exact; the stored one isn't.
			assert_eq!(a.on_pong(&B, B_ID, NONCE, sent + rtt), Ok(rtt));
			a.round_trip(&B).unwrap()
		};
		let (us, ns) = (Duration::from_micros, Duration::from_nanos);
		// Rounded down to whole microseconds.
		let got = pong_after(&mut a, 1, ns(250_900));
		assert_eq!((got.last, got.min), (us(250), us(250)));
		// At least 1 µs.
		let got = pong_after(&mut a, 2, Duration::ZERO);
		assert_eq!((got.last, got.min), (us(1), us(1)));
		// At most 32 bits' worth, about 71 minutes.
		let got = pong_after(&mut a, 3, Duration::from_secs(5 * 60 * 60));
		assert_eq!((got.last, got.min), (us(u32::MAX.into()), us(1)));
	}

	#[test]
	fn a_pong_must_repeat_the_pings_nonce() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		let ms = Duration::from_millis;
		let sent = now + PING_AFTER;
		let ping = Due::Ping {
			to: B,
			id: B_ID,
			nonce: [1; 8],
		};
		assert_eq!(due_with(&mut a, sent, [1; 8]), [ping]);
		// A PONG sent ahead of the PING can't know its nonce. It's dropped,
		// and the PING keeps waiting for the real one.
		assert_eq!(a.on_pong(&B, B_ID, [2; 8], sent), Err("wrong nonce"));
		assert_eq!(a.on_pong(&B, B_ID, [1; 8], sent + ms(40)), Ok(ms(40)));
		// A PING whose PONG never comes is replaced by the next: a late PONG
		// to the first is dropped, and the PONG to the second is timed from
		// it.
		due_with(&mut a, now + PING_AFTER * 2, [3; 8]);
		let sent = now + PING_AFTER * 3;
		due_with(&mut a, sent, [4; 8]);
		assert_eq!(a.on_pong(&B, B_ID, [3; 8], sent), Err("wrong nonce"));
		assert_eq!(a.on_pong(&B, B_ID, [4; 8], sent + ms(20)), Ok(ms(20)));
		assert_eq!(
			a.round_trip(&B),
			Some(RoundTrip {
				last: ms(20),
				min: ms(20)
			})
		);
	}

	#[test]
	fn pings_wait_for_nonces() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		// With none to hand, a PING waits for the next call. (The GET_PEERS
		// asking B for addresses needs no nonce.)
		let mut out = Vec::new();
		a.due(now + PING_AFTER, &mut out, &mut Vec::new());
		let get_peers = Due::GetPeers { to: B, id: B_ID };
		assert_eq!(out, [get_peers]);
		let mut nonces = vec![[6; 8], [7; 8]];
		a.due(now + PING_AFTER + secs(1), &mut out, &mut nonces);
		let ping = Due::Ping {
			to: B,
			id: B_ID,
			nonce: [7; 8],
		};
		assert_eq!((out, nonces), (vec![get_peers, ping], vec![[6; 8]]));
	}

	#[test]
	fn a_ponger_probes_when_a_ping_is_overdue() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		// B is the ponger. Its first probe is 40 seconds after the handshake,
		// if no PING has come.
		assert_eq!(due(&mut b, now + PROBE_AFTER - secs(1)), []);
		let t = now + PROBE_AFTER;
		let probe = [Due::Ping {
			to: A,
			id: A_ID,
			nonce: NONCE,
		}];
		assert_eq!(due(&mut b, t), probe);
		// A, alive, drops it: B isn't the pinger. No answer.
		assert_eq!(a.on_ping(&B, A_ID, t), Err("not the pinger"));
		// A's PING arrives: the probe is moot, and the next probe is 40
		// seconds after this PING.
		let t = t + secs(10);
		assert_eq!(b.on_ping(&A, B_ID, t), Ok(PingReply::Pong));
		assert_eq!(due(&mut b, t + PROBE_AFTER - secs(1)), []);
		assert_eq!(due(&mut b, t + PROBE_AFTER), probe);
	}

	#[test]
	fn a_probe_finds_a_pinger_that_forgot_us() {
		let now = Instant::now();
		// A introduces itself to B. B's cookie is the smaller challenge, so
		// B is the pinger and A the ponger.
		let a_id = [9; 16];
		let mut a = table(&[(B, a_id)], now);
		let mut b = table(&[], now);
		assert_eq!(due(&mut a, now), [Due::Hello { to: B, id: a_id }]);
		b.on_hello(A, a_id, NO_ECHO, Cookie::Answer(B_ID), now);
		a.on_hello(B, B_ID, a_id, NO_COOKIE, now);
		b.on_hello(A, a_id, B_ID, Cookie::Echoed(true), now);
		assert!(a.is_connected(&B) && b.is_connected(&A));
		// B restarts and forgets A (or never got A's final HELLO). A isn't
		// B's fixed peer, so B never contacts it, and nothing comes for A to answer.
		let mut b = table(&[], now);
		// A's probe gets a RESET, and A, whose fixed peer B is, reconnects.
		let t = now + PROBE_AFTER;
		assert_eq!(
			due(&mut a, t),
			[Due::Ping {
				to: B,
				id: B_ID,
				nonce: NONCE
			}]
		);
		assert_eq!(b.on_ping(&A, B_ID, t), Ok(PingReply::Reset));
		assert_eq!(a.on_reset(&B, B_ID, t), Ok(true));
		assert_eq!(a.state(&B), Some(State::Introducing));
		assert_eq!(due(&mut a, t + secs(1)), [Due::Hello { to: B, id: a_id }]);
	}

	#[test]
	fn a_ping_from_a_stranger_gets_a_reset() {
		let now = Instant::now();
		// B has no entry for A (it restarted, say): it answers with a RESET,
		// and stores nothing.
		let mut b = table(&[], now);
		assert_eq!(b.on_ping(&A, B_ID, now), Ok(PingReply::Reset));
		assert_eq!(b.state(&A), None);
		// But not to a fixed peer it's introducing itself to: its introduction
		// will reconnect them.
		let mut a = table(&[(B, A_ID)], now);
		assert_eq!(a.on_ping(&B, A_ID, now), Err("not connected yet"));
	}

	#[test]
	fn a_ping_with_an_out_of_date_id_gets_a_reset() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		// A restarts and introduces itself again, but its final HELLO is
		// lost, so B still has A's old challenge, and A's new one doesn't
		// match B's view.
		let new_a_id = [7; 16];
		let mut a = table(&[(B, new_a_id)], now);
		due(&mut a, now);
		let t = now + secs(10);
		let answer = b.on_hello(A, new_a_id, NO_ECHO, NO_COOKIE, t);
		a.on_hello(B, answer.reply.unwrap().0, new_a_id, NO_COOKIE, t);
		assert!(a.is_connected(&B));
		assert_eq!(b.map[&A].their_id, A_ID);
		// Now each thinks it's the ponger. B's probe carries A's old
		// challenge; A answers with a RESET repeating it, which B accepts,
		// since it's what B sent.
		let t = now + PROBE_AFTER;
		let ping = due(&mut b, t);
		let [Due::Ping { id, .. }] = ping[..] else {
			panic!("{ping:?}")
		};
		assert_eq!(id, A_ID);
		assert_eq!(a.on_ping(&B, id, t), Ok(PingReply::Reset));
		assert_eq!(b.on_reset(&A, id, t), Ok(false));
		assert_eq!(b.state(&A), None);
		// A forged PING from B's address gets a RESET too, but it repeats
		// the forger's ID, which B, still connected, ignores.
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		due(&mut b, t);
		assert_eq!(a.on_ping(&B, [0xAB; 16], t), Ok(PingReply::Reset));
		assert_eq!(
			b.on_reset(&A, [0xAB; 16], t),
			Err("not repeating its challenge")
		);
		assert!(a.is_connected(&B) && b.is_connected(&A));
	}

	#[test]
	fn a_fixed_peer_dropped_back_to_introducing_is_owed_a_final_hello_again() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		// A hears nothing from B for 20 minutes and introduces itself again.
		// B, still connected, answers with the same challenge as before. A
		// must still send the final HELLO: it hasn't echoed B's challenge
		// since falling back.
		let t = now + DEAD_AFTER;
		due(&mut a, t);
		assert_eq!(a.state(&B), Some(State::Introducing));
		let answer = b.on_hello(A, A_ID, NO_ECHO, NO_COOKIE, t);
		assert_eq!(answer, answered((B_ID, A_ID)));
		assert_eq!(
			a.on_hello(B, B_ID, A_ID, NO_COOKIE, t),
			outcome(Some((A_ID, B_ID)), HelloEvent::Connected)
		);
	}

	#[test]
	fn a_reset_reconnects_a_fixed_peer() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		// B restarts and forgets A. A, the pinger, finds out at its next PING.
		let mut b = table(&[], now);
		let t = now + PING_AFTER;
		assert_eq!(
			due(&mut a, t),
			[Due::Ping {
				to: B,
				id: B_ID,
				nonce: NONCE
			}]
		);
		assert_eq!(b.on_ping(&A, B_ID, t), Ok(PingReply::Reset));
		assert_eq!(a.on_reset(&B, B_ID, t), Ok(true));
		assert_eq!(a.state(&B), Some(State::Introducing));
		assert_eq!(a.counts(), (0, 0, 1));
		assert!(!a.address_book().get(&B).unwrap().anchor);
		// The timer introduces A again at its next tick, and the three HELLOs
		// reconnect them, with a new cookie from B.
		let t = t + secs(1);
		assert_eq!(due(&mut a, t), [Due::Hello { to: B, id: A_ID }]);
		let cookie = [8; 16];
		assert_eq!(
			b.on_hello(A, A_ID, NO_ECHO, Cookie::Answer(cookie), t),
			answered((cookie, A_ID))
		);
		assert_eq!(
			a.on_hello(B, cookie, A_ID, NO_COOKIE, t),
			outcome(Some((A_ID, cookie)), HelloEvent::Connected)
		);
		assert_eq!(
			b.on_hello(A, A_ID, cookie, Cookie::Echoed(true), t),
			outcome(None, HelloEvent::Connected)
		);
		assert!(a.is_connected(&B) && b.is_connected(&A));
		// Connected out again, and B took it: an anchor again.
		assert!(!a.address_book().get(&B).unwrap().anchor);
		a.settle(&B, t);
		assert!(a.address_book().get(&B).unwrap().anchor);
	}

	#[test]
	fn a_reset_removes_an_inbound_peer() {
		let now = Instant::now();
		let mut b = table(&[], now);
		// A stranger connects from a public address. B's cookie is the
		// smaller challenge, so B is the pinger.
		let a = public(198, 51, 100, 1, 3737);
		let connected = b.on_hello(a, [9; 16], B_ID, Cookie::Echoed(true), now);
		assert_eq!(connected.event, HelloEvent::Connected);
		let t = now + PING_AFTER;
		assert_eq!(
			due(&mut b, t),
			[Due::Ping {
				to: a,
				id: [9; 16],
				nonce: NONCE
			}]
		);
		// Gone, with its place in the limits freed. Reconnecting is up to it.
		assert_eq!(b.on_reset(&a, [9; 16], t), Ok(false));
		assert_eq!(b.state(&a), None);
		assert_eq!(b.counts(), (0, 0, 0));
		assert_eq!(b.inbound_counts.get(*a.ip()), (0, 0));
		assert_eq!(due(&mut b, t + secs(1)), []);
	}

	/// A peer banned is dropped, its place in the limits freed; its HELLOs
	/// are dropped till the ban ends, an introduction or an answer.
	#[test]
	fn a_banned_peer_is_dropped_and_its_hellos_till_the_ban_ends() {
		let now = Instant::now();
		let mut b = table(&[], now);
		let a = public(198, 51, 100, 1, 3737);
		let connected = b.on_hello(a, [9; 16], B_ID, Cookie::Echoed(true), now);
		assert_eq!(connected.event, HelloEvent::Connected);
		assert_eq!(b.ban(a, now), crate::bans::STEPS[0]);
		assert_eq!(b.state(&a), None);
		assert_eq!(b.counts(), (0, 0, 0));
		assert_eq!(due(&mut b, now), [Due::Goodbye { to: a, id: [9; 16] }]);
		assert_eq!(due(&mut b, now), []);
		assert_eq!(b.inbound_counts.get(*a.ip()), (0, 0));
		// Of another port, too: an IP is banned.
		let other = public(198, 51, 100, 1, 3738);
		let t = now + crate::bans::STEPS[0] - secs(1);
		for from in [a, other] {
			let intro = b.on_hello(from, [9; 16], NO_ECHO, Cookie::Answer(B_ID), t);
			assert_eq!(intro, dropped("banned"));
			let last = b.on_hello(from, [9; 16], B_ID, Cookie::Echoed(true), t);
			assert_eq!(last, dropped("banned"));
		}
		assert!(b.is_banned(&a, t) && b.state(&a).is_none());
		let t = now + crate::bans::STEPS[0];
		let intro = b.on_hello(a, [9; 16], NO_ECHO, Cookie::Answer(B_ID), t);
		assert_eq!(intro, answered((B_ID, [9; 16])));
		// Banned again, not connected: no GOODBYE.
		b.ban(a, t);
		assert_eq!(due(&mut b, t), []);
	}

	/// A fixed peer banned is introduced to again only when its ban ends.
	#[test]
	fn a_banned_fixed_peer_waits_for_its_ban_to_end() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		assert_eq!(a.counts(), (0, 1, 0));
		a.ban(B, now);
		assert_eq!(a.state(&B), Some(State::Introducing));
		assert_eq!(a.counts(), (0, 0, 1));
		// Told once, with its challenge.
		assert_eq!(due(&mut a, now), [Due::Goodbye { to: B, id: B_ID }]);
		let ends = now + crate::bans::STEPS[0];
		for t in [now, now + secs(60), ends - secs(1)] {
			assert_eq!(due(&mut a, t), [], "{t:?}");
		}
		assert_eq!(due(&mut a, ends), [Due::Hello { to: B, id: A_ID }]);
	}

	#[test]
	fn a_reset_must_repeat_the_peer_s_challenge() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		// Not repeating B's challenge: forged by someone who doesn't know it.
		assert_eq!(
			a.on_reset(&B, A_ID, now),
			Err("not repeating its challenge")
		);
		assert_eq!(a.on_reset(&C, B_ID, now), Err("not connected"));
		assert_eq!(
			b.on_reset(&A, B_ID, now),
			Err("not repeating its challenge")
		);
		assert!(a.is_connected(&B) && b.is_connected(&A));
		// With no PING waiting (an answer to a TIP, say), a pinger's or a
		// ponger's: B's from A is an inbound peer's, removed.
		assert_eq!(b.on_reset(&A, A_ID, now), Ok(false));
		assert_eq!(b.state(&A), None);
		assert_eq!(a.on_reset(&B, B_ID, now), Ok(true));
		assert_eq!(a.state(&B), Some(State::Introducing));
	}

	#[test]
	fn a_restarted_peer_is_up_to_date_in_the_address_book() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		let before = *a.address_book().get(&B).unwrap();
		// B restarts 90 seconds later; A's introduction carries on, and B's
		// new instance answers it with a new challenge.
		let t = now + secs(90);
		let new_b_id = [8; 16];
		assert_eq!(
			a.on_hello(B, new_b_id, NO_ECHO, NO_COOKIE, t),
			answered((A_ID, new_b_id))
		);
		assert_eq!(
			a.on_hello(B, new_b_id, A_ID, NO_COOKIE, t).event,
			HelloEvent::Restarted { log: true }
		);
		let after = a.address_book().get(&B).unwrap();
		assert_eq!(after.last_success, before.last_success + 90);
		assert_eq!(after.last_seen, before.last_seen + 90);
		// Still a fixed peer we dialed: an anchor.
		assert!(after.anchor);
		// On B's side, A restarting doesn't put A in the book: it's inbound.
		let new_a_id = [7; 16];
		b.on_hello(A, new_a_id, NO_ECHO, NO_COOKIE, t);
		assert_eq!(
			b.on_hello(A, new_a_id, B_ID, NO_COOKIE, t).event,
			HelloEvent::Restarted { log: true }
		);
		assert!(b.address_book().is_empty());
	}

	#[test]
	fn a_restarted_peer_reconnects_with_its_new_challenge() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		// A restarts: same address, new table, new challenge.
		let new_a_id = [7; 16];
		let mut a = table(&[(B, new_a_id)], now);
		due(&mut a, now);
		// B is still connected, so it answers with the challenge it has for
		// A, without changing state.
		assert_eq!(
			b.on_hello(A, new_a_id, NO_ECHO, NO_COOKIE, now),
			answered((B_ID, new_a_id))
		);
		let final_hello = a.on_hello(B, B_ID, new_a_id, NO_COOKIE, now);
		assert_eq!(final_hello.reply, Some((new_a_id, B_ID)));
		assert_eq!(
			b.on_hello(A, new_a_id, B_ID, NO_COOKIE, now).event,
			HelloEvent::Restarted { log: true }
		);
		// B's PINGs now carry A's new challenge. It's bigger than B's, so B
		// is now the side that pings first.
		assert_eq!(
			due(&mut b, now + PING_AFTER),
			[Due::Ping {
				to: A,
				id: new_a_id,
				nonce: NONCE
			}]
		);
	}

	#[test]
	fn restarts_need_an_introduction_first_and_are_logged_once_a_minute() {
		let now = Instant::now();
		let mut a = table(&[(B, A_ID)], now);
		let mut b = table(&[], now);
		handshake(&mut a, &mut b, now);
		let restart = |b: &mut Peers, id: u8, at: Instant| {
			b.on_hello(A, [id; 16], NO_ECHO, NO_COOKIE, at);
			b.on_hello(A, [id; 16], B_ID, NO_COOKIE, at)
		};
		// Without the introduction, it's dropped.
		assert_eq!(
			b.on_hello(A, [7; 16], B_ID, NO_COOKIE, now),
			dropped("not after an introduction")
		);
		let logged = HelloEvent::Restarted { log: true };
		assert_eq!(restart(&mut b, 7, now).event, logged);
		// Another within RESTART_GAP is accepted too (dropping it would leave
		// B with A's old challenge), but not logged.
		let t = now + secs(59);
		assert_eq!(
			restart(&mut b, 8, t).event,
			HelloEvent::Restarted { log: false }
		);
		assert_eq!(b.map[&A].their_id, [8; 16]);
		// RESTART_GAP after the last one logged, logged again.
		assert_eq!(restart(&mut b, 6, now + RESTART_GAP).event, logged);
		// The introduction counts only for HANDSHAKE_TIME.
		let t = now + RESTART_GAP * 3;
		b.on_hello(A, [9; 16], NO_ECHO, NO_COOKIE, t);
		assert_eq!(
			b.on_hello(A, [9; 16], B_ID, NO_COOKIE, t + HANDSHAKE_TIME),
			dropped("not after an introduction")
		);
	}

	#[test]
	fn retry_intervals() {
		let got: Vec<u64> = (1..=9).map(|n| retry_interval(n).as_secs()).collect();
		assert_eq!(got, [1, 2, 4, 8, 16, 32, 60, 60, 60]);
		assert_eq!(retry_interval(u32::MAX), MAX_RETRY_INTERVAL);
	}

	#[test]
	fn limits() {
		let limits = |max_peers, max_outbound| Limits {
			max_peers,
			max_outbound,
			..LIMITS
		};
		assert_eq!(limits(256, 16).max_inbound(), 240);
		assert_eq!(limits(8, 8).max_inbound(), 0);
		assert_eq!(limits(4, 8).max_inbound(), 0);
	}

	#[test]
	fn does_not_allocate() {
		let now = Instant::now();
		// (Challenges from 1: all zeros is `NO_ECHO`.)
		let fixed_peers: Vec<_> = (1..=4u8)
			.map(|n| (SocketAddrV4::new(Ipv4Addr::new(10, 0, 2, n), 3737), [n; 16]))
			.collect();
		let limits = Limits {
			max_peers: 32,
			max_outbound: 4,
			max_inbound_per_ip: 2,
			max_inbound_per_16: 1000,
			enough_peers: 8,
		};
		let mut peers = Peers::new(limits, fixed_peers.iter().copied(), now, &Arc::default());
		// An address to advertise, and the fixed peers connected, so they're
		// told it (inbound ones, the strangers, would be only a day on).
		peers.set_external(SocketAddrV4::new(Ipv4Addr::new(203, 0, 113, 77), 3737));
		let mut out = Vec::with_capacity(peers.max_due());
		let mut nonces = Vec::with_capacity(peers.max_pings());
		peers.due(now, &mut out, &mut nonces);
		for &(addr, our_id) in &fixed_peers {
			peers.on_hello(addr, [99; 16], our_id, NO_COOKIE, now);
			assert!(peers.is_connected(&addr));
		}
		let stranger = |n: u32| SocketAddrV4::new(Ipv4Addr::from_bits(0x0B00_0000 + n), 3737);
		let mut advertised = 0;
		let n = allocations_during(|| {
			// Many rounds of strangers connecting up to the limit, then all
			// being dropped: lots of inserts and removals.
			for round in 0..50u32 {
				let t = now + (DEAD_AFTER + PING_AFTER) * round;
				for i in 0..40 {
					let addr = stranger(round * 40 + i);
					let cookie = [i as u8 + 1; 16];
					peers.on_hello(addr, [7; 16], NO_ECHO, Cookie::Answer(cookie), t);
					peers.on_hello(addr, [7; 16], cookie, Cookie::Echoed(true), t);
					let _ = peers.on_ping(&addr, cookie, t);
					let _ = peers.on_pong(&addr, [7; 16], [7; NONCE_SIZE], t);
					// From a stranger: a RESET.
					let _ = peers.on_ping(&stranger(1_000_000 + i), [7; 16], t);
				}
				out.clear();
				nonces.resize(nonces.capacity(), [7; NONCE_SIZE]);
				peers.due(t + PING_AFTER, &mut out, &mut nonces);
				advertised += out
					.iter()
					.filter(|d| matches!(d, Due::Advertise { .. }))
					.count();
				// Some of those just pinged answer with a RESET, and are
				// removed.
				for i in (0..40).step_by(2) {
					let addr = stranger(round * 40 + i);
					let _ = peers.on_reset(&addr, [7; 16], t + PING_AFTER);
					let _ = peers.on_pong(&addr, [7; 16], [7; NONCE_SIZE], t + PING_AFTER);
				}
				out.clear();
				nonces.resize(nonces.capacity(), [7; NONCE_SIZE]);
				peers.due(t + DEAD_AFTER, &mut out, &mut nonces);
			}
		});
		assert_eq!(n, 0);
		assert!(out.capacity() <= peers.max_due());
		// Each fixed peer was told our address.
		assert_eq!(advertised, fixed_peers.len());
		// Every stranger was dropped in the end, so the counts are back to
		// empty: nothing was counted twice or missed.
		assert_eq!(peers.counts().0, 0);
		assert!(peers.inbound_counts.per_ip.is_empty());
		assert!(peers.inbound_counts.per_16.is_empty());
	}

	/// Two nodes running the peer table, exchanging messages as the reader
	/// and the timer do, through every kind of restart. This is the
	/// guarantee that a restart never leaves a peer with a dead connection
	/// for `DEAD_AFTER`.
	/// Seeds: dialed when we're short of peers, kept out of the address book.
	mod seeding {
		use super::*;

		fn seed(n: u8) -> SocketAddrV4 {
			public(198, 51, 100, n, 3737)
		}

		const IDS: [[u8; 16]; 4] = [[11; 16], [12; 16], [13; 16], [14; 16]];

		#[test]
		fn seeds_leave_out_fixed_peers_and_our_own_and_the_book() {
			let now = Instant::now();
			let mut a = table(&[(seed(1), A_ID)], now);
			a.add_own_address(seed(2));
			a.address_book_mut().connected(seed(3), now);
			a.set_seeds(&[seed(1), seed(2), seed(3), seed(4), seed(4)]);
			assert_eq!(a.seed_count(), 2);
			assert_eq!(a.seeds, [seed(3), seed(4)]);
			// Out of the book, so the dialer never makes them ordinary peers.
			assert!(a.address_book().get(&seed(3)).is_none());
			// At most 16.
			let many: Vec<_> = (1..=30).map(|n| public(203, 0, 113, n, 3737)).collect();
			a.set_seeds(&many);
			assert_eq!(a.seed_count(), MAX_SEED_ADDRESSES);
		}

		/// A banned seed isn't dialed till its ban ends; one being dialed
		/// that's banned is let go.
		#[test]
		fn a_banned_seed_isnt_dialed() {
			let now = Instant::now();
			let mut a = table(&[], now);
			a.set_seeds(&[seed(1), seed(2)]);
			a.ban(seed(1), now);
			assert_eq!(a.dial_seeds(&IDS, now), 1);
			a.ban(seed(2), now);
			assert_eq!(a.state(&seed(2)), None);
			assert_eq!(a.stats.connections().dialing, 0);
			let ends = now + crate::bans::STEPS[0];
			assert_eq!(a.dial_seeds(&IDS, ends), 2);
		}

		#[test]
		fn every_seed_is_dialed_at_once_while_there_is_room() {
			let now = Instant::now();
			let mut a = table(&[], now);
			a.set_seeds(&[seed(1), seed(2), seed(3)]);
			assert_eq!(a.dial_seeds(&IDS, now), 3);
			assert_eq!(a.stats.seeds_active(), 3);
			assert_eq!(a.stats.connections().dialing, 3);
			let mut hellos: Vec<_> = due(&mut a, now)
				.into_iter()
				.filter_map(|d| match d {
					Due::Hello { to, .. } => Some(to),
					_ => None,
				})
				.collect();
			hellos.sort();
			assert_eq!(hellos, [seed(1), seed(2), seed(3)]);
			// Already being dialed: not again.
			assert_eq!(a.dial_seeds(&IDS, now), 0);
			// Only as many as there are outbound slots (4).
			let mut b = table(&[], now);
			b.set_seeds(&(1..=6).map(seed).collect::<Vec<_>>());
			assert_eq!(b.dial_seeds(&[[1; 16]; 6], now), 4);
		}

		#[test]
		fn a_seed_that_answers_is_a_peer_but_stays_out_of_the_book() {
			let now = Instant::now();
			let mut a = table(&[], now);
			let mut b = table(&[], now);
			a.set_seeds(&[B]);
			a.dial_seeds(&[A_ID], now);
			handshake(&mut a, &mut b, now);
			assert_eq!(a.counts(), (0, 1, 0));
			assert_eq!(a.stats.seeds_connected(), 1);
			// Not in the book, so not announced either; asked for addresses.
			assert!(a.address_book().get(&B).is_none());
			assert_eq!(a.stats.queued_announcements(), 0);
			assert_eq!(
				due_all(&mut a, now, NONCE),
				[Due::GetPeers { to: B, id: B_ID }]
			);
			// Its PEERS: its own address is left out.
			let got = a
				.on_peers(&B, B_ID, ELSEWHERE, [B, C].into_iter(), now)
				.map(|t| t.added);
			assert_eq!(got, Ok(1));
			assert!(a.address_book().get(&B).is_none());
			// Silent: dropped, not introduced to again (until the next round).
			let t = now + DEAD_AFTER;
			assert!(due(&mut a, t).contains(&Due::Dropped {
				peer: B,
				fixed: false
			}));
			assert_eq!(a.state(&B), None);
			assert_eq!((a.stats.seeds_active(), a.stats.seeds_connected()), (0, 0));
			assert_eq!(a.counts(), (0, 0, 0));
		}

		#[test]
		fn a_seed_with_no_answer_is_given_up_on_without_a_failure() {
			let now = Instant::now();
			let mut a = table(&[], now);
			a.set_seeds(&[seed(1)]);
			a.dial_seeds(&IDS, now);
			for t in [0, 1, 3] {
				due(&mut a, now + secs(t));
			}
			assert_eq!(due(&mut a, now + secs(7)), [Due::GaveUp { peer: seed(1) }]);
			assert_eq!(a.stats.seeds_active(), 0);
			assert_eq!(a.stats.connections().dialing, 0);
			assert!(a.address_book().is_empty());
			// It can be dialed again.
			assert_eq!(a.dial_seeds(&IDS, now + secs(60)), 1);
		}

		#[test]
		fn seeds_are_let_go_connected_or_not() {
			let now = Instant::now();
			let mut a = table(&[], now);
			let mut b = table(&[], now);
			a.set_seeds(&[B, seed(1)]);
			a.dial_seeds(&[A_ID, [12; 16]], now);
			handshake(&mut a, &mut b, now);
			assert_eq!(a.stats.seeds_active(), 2);
			assert_eq!(a.drop_seeds(false), 2);
			assert_eq!(a.state(&B), None);
			assert_eq!(a.state(&seed(1)), None);
			assert_eq!((a.stats.seeds_active(), a.stats.seeds_connected()), (0, 0));
			let c = a.stats.connections();
			assert_eq!((c.outbound, c.dialing), (0, 0));
			// Nothing left to let go.
			assert_eq!(a.drop_seeds(false), 0);
			// The connected one is told, once, and frees our slot at once.
			let goodbye = due(&mut a, now);
			assert_eq!(goodbye, [Due::Goodbye { to: B, id: B_ID }]);
			assert_eq!(due(&mut a, now), []);
			assert_eq!(b.on_goodbye(&A, B_ID, now), Ok(false));
			assert_eq!(b.state(&A), None);
			assert_eq!(b.counts(), (0, 0, 0));
		}

		/// A `GOODBYE` must come from a connected peer, carrying our
		/// challenge: a forged one changes nothing. From a fixed peer, we
		/// introduce ourselves again.
		#[test]
		fn a_goodbye_must_carry_our_challenge() {
			let now = Instant::now();
			let mut a = table(&[(B, A_ID)], now);
			let mut b = table(&[], now);
			handshake(&mut a, &mut b, now);
			assert_eq!(
				a.on_goodbye(&B, B_ID, now),
				Err("not carrying our challenge")
			);
			assert_eq!(a.on_goodbye(&C, A_ID, now), Err("not connected"));
			assert_eq!(
				b.on_goodbye(&A, A_ID, now),
				Err("not carrying our challenge")
			);
			assert!(a.is_connected(&B) && b.is_connected(&A));
			assert_eq!(a.on_goodbye(&B, A_ID, now), Ok(true));
			assert_eq!(a.state(&B), Some(State::Introducing));
			assert_eq!(a.on_goodbye(&B, A_ID, now), Err("not connected"));
			// It's introduced to again, but not at once: it didn't want us.
			let soon = now + MAX_RETRY_INTERVAL - secs(1);
			assert_eq!(due(&mut a, soon), []);
			let later = now + MAX_RETRY_INTERVAL;
			assert_eq!(due(&mut a, later), [Due::Hello { to: B, id: A_ID }]);
		}

		#[test]
		fn a_connected_seed_waits_to_be_told_our_address() {
			// Unless told to let them all go, or there's nothing it would be
			// told: our address isn't advertised, or is a LAN address and the
			// seed isn't on the LAN. One being dialed is let go.
			let now = Instant::now();
			let public = SocketAddrV4::new(Ipv4Addr::new(203, 0, 113, 5), 3737);
			let seeded = |ours: Option<OurAddress>, to: SocketAddrV4| {
				let mut a = table(&[], now);
				a.set_seeds(&[to, seed(1)]);
				a.dial_seeds(&[A_ID, [12; 16]], now);
				a.on_hello(to, B_ID, A_ID, NO_COOKIE, now);
				a.settle(&to, now);
				assert!(a.is_connected(&to));
				a.our_address = ours;
				a
			};
			let advertised = Some(OurAddress {
				addr: public,
				advertised: true,
			});
			let lan = Some(OurAddress {
				addr: SocketAddrV4::new(Ipv4Addr::new(192, 168, 1, 5), 3737),
				advertised: true,
			});
			let rewritten = Some(OurAddress {
				addr: public,
				advertised: false,
			});
			for (ours, seed, kept) in [
				(None, B, 1),
				(advertised, B, 1),
				(lan, B, 1),
				(lan, seed(2), 0),
				(rewritten, B, 0),
			] {
				let mut a = seeded(ours, seed);
				assert_eq!(a.drop_seeds(true), 2 - kept, "{ours:?} {seed}");
				assert_eq!(a.stats.seeds_active(), kept);
				assert_eq!(a.drop_seeds(false), kept);
			}
			// Told, it's let go (and the one being dialed with it).
			let mut a = seeded(advertised, B);
			let told = due(&mut a, now);
			assert!(
				told.iter()
					.any(|d| matches!(d, Due::Advertise { to, .. } if *to == B))
			);
			assert_eq!(a.drop_seeds(true), 2);
			assert_eq!(a.stats.seeds_active(), 0);
		}

		#[test]
		fn a_reset_ends_a_seed_connection() {
			let now = Instant::now();
			let mut a = table(&[], now);
			let mut b = table(&[], now);
			a.set_seeds(&[B]);
			a.dial_seeds(&[A_ID], now);
			handshake(&mut a, &mut b, now);
			let t = now + PING_AFTER;
			due(&mut a, t);
			assert_eq!(a.on_reset(&B, B_ID, t), Ok(false));
			assert_eq!(a.state(&B), None);
			assert_eq!((a.stats.seeds_active(), a.stats.seeds_connected()), (0, 0));
		}

		#[test]
		fn seed_addresses_never_get_into_the_book() {
			let now = Instant::now();
			let mut a = table(&[(B, A_ID)], now);
			let mut b = table(&[], now);
			handshake(&mut a, &mut b, now);
			a.set_seeds(&[seed(1)]);
			// From a PEERS or an ANNOUNCE.
			due_all(&mut a, now, NONCE);
			assert_eq!(
				a.on_peers(&B, B_ID, ELSEWHERE, [seed(1)].into_iter(), now)
					.map(|t| t.added),
				Ok(0)
			);
			let got = a.on_announce(&B, A_ID, [seed(1)].into_iter(), now);
			assert_eq!(got.map(|g| (g.taken, g.new)), Ok((1, 0)));
			assert!(a.address_book().get(&seed(1)).is_none());
			// From a seed connecting to us.
			let mut c = table(&[], now);
			c.set_seeds(&[A]);
			connect_stranger(&mut c, A, now);
			assert!(c.is_connected(&A));
			assert!(c.address_book().get(&A).is_none());
			assert_eq!(c.stats.queued_announcements(), 0);
		}
	}

	/// The dialer, and asking connected peers for the addresses they know.
	mod dialing_and_peer_exchange {
		use super::*;
		use crate::address_book::REDIAL_AFTER_FAILURE;

		/// Every position in a small address book, in order.
		const EVERY: [u32; 8] = [0, 1, 2, 3, 4, 5, 6, 7];
		/// Our challenge to an address we dial.
		const DIAL_ID: [u8; 16] = [9; 16];

		/// Each in a /16 of its own.
		fn addr(n: u8) -> SocketAddrV4 {
			public(20, n, 113, 1, 3737)
		}

		/// A banned address isn't dialed till its ban ends; one dialed, and
		/// banned before it answers, is given up on.
		#[test]
		fn a_banned_address_isnt_dialed() {
			let now = Instant::now();
			let mut a = table(&[], now);
			a.address_book_mut().learned(addr(1), now);
			assert_eq!(a.ban(addr(1), now), crate::bans::STEPS[0]);
			assert_eq!(a.dial(&EVERY, DIAL_ID, now), None);
			let ended = now + crate::bans::STEPS[0];
			assert_eq!(a.dial(&EVERY, DIAL_ID, ended), Some(addr(1)));
			assert_eq!(a.state(&addr(1)), Some(State::Introducing));
			a.ban(addr(1), ended);
			assert_eq!(a.state(&addr(1)), None);
			assert_eq!(a.stats.connections().dialing, 0);
			assert_eq!(due(&mut a, ended), []);
			assert!(a.room_to_dial());
		}

		#[test]
		fn free_outbound_slots_are_filled_from_the_book() {
			let now = Instant::now();
			// One fixed peer: 3 of the 4 outbound slots are free to dial.
			let mut a = table(&[(B, A_ID)], now);
			for n in 1..=5 {
				a.address_book_mut().learned(addr(n), now);
			}
			let mut dialed = Vec::new();
			while let Some(to) = a.dial(&EVERY, DIAL_ID, now) {
				dialed.push(to);
			}
			assert_eq!(dialed.len(), 3);
			assert_eq!(a.stats.connections().dialing, 3);
			assert!(!a.room_to_dial());
			// Each a different address, introduced to with the rest of what's
			// due, and its attempt recorded.
			let mut hellos: Vec<_> = due(&mut a, now)
				.into_iter()
				.filter_map(|d| match d {
					Due::Hello { to, id: DIAL_ID } => Some(to),
					_ => None,
				})
				.collect();
			hellos.sort();
			dialed.sort();
			hellos.dedup();
			assert_eq!(hellos, dialed);
			for to in &dialed {
				assert_eq!(a.state(to), Some(State::Introducing));
				assert!(a.address_book().get(to).unwrap().last_attempt > 0);
			}
		}

		#[test]
		fn there_is_no_dialing_while_the_fixed_peers_fill_the_outbound_slots() {
			let now = Instant::now();
			let fixed_peers: Vec<_> = (1..=4u8)
				.map(|n| (public(198, 51, 100, n, 3737), [n; 16]))
				.collect();
			let mut a = table(&fixed_peers, now);
			a.address_book_mut().learned(addr(1), now);
			// Not connected, but each has its slot.
			assert!(!a.room_to_dial());
			assert_eq!(a.dial(&EVERY, DIAL_ID, now), None);
		}

		#[test]
		fn a_dial_with_no_answer_is_given_up_on_and_tried_again_later() {
			let now = Instant::now();
			let mut a = table(&[], now);
			a.address_book_mut().learned(addr(1), now);
			assert_eq!(a.dial(&EVERY, DIAL_ID, now), Some(addr(1)));
			// Three introductions, 1 and 2 seconds apart...
			for t in [0, 1, 3] {
				assert_eq!(
					due(&mut a, now + secs(t)),
					[Due::Hello {
						to: addr(1),
						id: DIAL_ID
					}],
					"{t}"
				);
			}
			// ...then 4 seconds after the last, it's given up on.
			assert_eq!(due(&mut a, now + secs(6)), []);
			assert_eq!(due(&mut a, now + secs(7)), [Due::GaveUp { peer: addr(1) }]);
			assert_eq!(a.state(&addr(1)), None);
			assert_eq!(a.stats.connections().dialing, 0);
			assert_eq!(a.address_book().get(&addr(1)).unwrap().attempts, 1);
			// Not tried again for 10 minutes.
			let failed = now + secs(7);
			assert_eq!(a.dial(&EVERY, DIAL_ID, failed + secs(1)), None);
			assert_eq!(
				a.dial(&EVERY, DIAL_ID, failed + REDIAL_AFTER_FAILURE),
				Some(addr(1))
			);
		}

		#[test]
		fn a_dial_that_answers_is_an_outbound_connection_until_it_drops() {
			let now = Instant::now();
			let mut a = table(&[], now);
			let mut b = table(&[], now);
			a.address_book_mut().learned(B, now);
			assert_eq!(a.dial(&EVERY, A_ID, now), Some(B));
			handshake(&mut a, &mut b, now);
			assert_eq!(a.counts(), (0, 1, 0));
			assert_eq!(a.stats.connections().dialing, 0);
			let entry = a.address_book().get(&B).unwrap();
			assert!(entry.tried && entry.anchor);
			// Asked for addresses, like any outbound connection.
			assert_eq!(
				due_all(&mut a, now, NONCE),
				[Due::GetPeers { to: B, id: B_ID }]
			);
			// Silent: dropped, not introduced to again (the dialer picks).
			let t = now + DEAD_AFTER;
			assert!(due(&mut a, t).contains(&Due::Dropped {
				peer: B,
				fixed: false
			}));
			assert_eq!(a.state(&B), None);
			assert_eq!(a.counts(), (0, 0, 0));
			assert!(!a.address_book().get(&B).unwrap().anchor);
		}

		#[test]
		fn a_reset_ends_a_dialed_connection() {
			let now = Instant::now();
			let mut a = table(&[], now);
			let mut b = table(&[], now);
			a.address_book_mut().learned(B, now);
			a.dial(&EVERY, A_ID, now);
			handshake(&mut a, &mut b, now);
			// A pings (its challenge is smaller); B restarted, and resets.
			let t = now + PING_AFTER;
			due(&mut a, t);
			assert_eq!(a.on_reset(&B, B_ID, t), Ok(false));
			assert_eq!(a.state(&B), None);
			assert_eq!(a.counts(), (0, 0, 0));
			assert!(!a.address_book().get(&B).unwrap().anchor);
		}

		#[test]
		fn anchors_are_dialed_first_and_once() {
			let now = Instant::now();
			// Anchors from the peers file: outbound connections when it was
			// written. One is now a fixed peer, so it's left to the fixed peer's entry.
			// addr(1) was connected to, but not then.
			let fixed_peer = addr(3);
			let mut a = table(&[(fixed_peer, A_ID)], now);
			a.address_book_mut().connected(addr(1), now);
			a.address_book_mut().disconnected(&addr(1));
			a.address_book_mut().connected(addr(2), now);
			a.address_book_mut().connected(fixed_peer, now);
			a.queue_anchors();
			assert_eq!(a.dial(&EVERY, DIAL_ID, now), Some(addr(2)));
			assert_eq!(a.dial(&EVERY, DIAL_ID, now), Some(addr(1)));
			assert_eq!(a.dial(&EVERY, DIAL_ID, now), None);
		}

		#[test]
		fn an_address_suggested_is_dialed_next_if_it_can_be_a_peers() {
			let now = Instant::now();
			let mut a = table(&[], now);
			a.address_book_mut().learned(addr(1), now);
			let from = addr(9);
			assert!(a.suggest(&from, addr(2), now));
			// Once; nor our own, nor a local one from the internet.
			assert!(!a.suggest(&from, addr(2), now));
			a.add_own_address(addr(4));
			assert!(!a.suggest(&from, addr(4), now));
			let far: SocketAddrV4 = "8.8.8.8:3737".parse().unwrap();
			assert!(!a.suggest(&far, "127.0.0.1:3737".parse().unwrap(), now));
			assert!(!a.suggest(&from, "8.8.4.4:0".parse().unwrap(), now));
			assert_eq!(a.dial(&EVERY, DIAL_ID, now), Some(addr(2)));
			// Dialed already.
			assert!(!a.suggest(&from, addr(2), now));
			assert_eq!(a.dial(&EVERY, DIAL_ID, now), Some(addr(1)));
			assert_eq!(a.dial(&EVERY, DIAL_ID, now), None);
		}

		#[test]
		fn dialing_ourselves_is_noticed_and_soon_given_up() {
			let now = Instant::now();
			let mut a = table(&[], now);
			a.address_book_mut().learned(addr(1), now);
			assert_eq!(a.dial(&EVERY, DIAL_ID, now), Some(addr(1)));
			due(&mut a, now);
			// Our introduction arrives back, carrying our challenge.
			assert_eq!(
				a.on_hello(addr(1), DIAL_ID, NO_ECHO, Cookie::Answer([7; 16]), now),
				dropped("our own address")
			);
			assert_eq!(a.state(&addr(1)), None);
			assert_eq!(a.stats.connections().dialing, 0);
			// A failed attempt like any other: dialed again only later, and
			// forgotten after the third.
			assert_eq!(a.address_book().get(&addr(1)).unwrap().attempts, 1);
			assert_eq!(a.dial(&EVERY, DIAL_ID, now + secs(60)), None);
			for hours in 1..=2 {
				let later = now + secs(3600 * hours);
				assert_eq!(a.dial(&EVERY, DIAL_ID, later), Some(addr(1)));
				a.on_hello(addr(1), DIAL_ID, NO_ECHO, NO_COOKIE, later);
			}
			assert!(a.address_book().get(&addr(1)).is_none());
			// The other way round: our answer to ourselves arrives first.
			a.address_book_mut().learned(addr(2), now);
			assert_eq!(a.dial(&EVERY, DIAL_ID, now), Some(addr(2)));
			assert_eq!(
				a.on_hello(addr(2), DIAL_ID, DIAL_ID, NO_COOKIE, now),
				dropped("our own address")
			);
			assert_eq!(a.state(&addr(2)), None);
			// A fixed peer is introduced to again, once a minute.
			let mut s = table(&[(A, A_ID)], now);
			assert_eq!(
				s.on_hello(A, A_ID, NO_ECHO, Cookie::Answer([7; 16]), now),
				dropped("our own address")
			);
			assert_eq!(s.counts(), (0, 0, 1));
			let hellos = (0..600).map(|t| due(&mut s, now + secs(t)).len());
			assert_eq!(hellos.sum::<usize>(), 10);
		}

		#[test]
		fn outbound_connections_are_asked_for_addresses() {
			let now = Instant::now();
			let mut a = table(&[(B, A_ID)], now);
			let mut b = table(&[], now);
			handshake(&mut a, &mut b, now);
			assert_eq!(
				due_all(&mut a, now, NONCE),
				[Due::GetPeers { to: B, id: B_ID }]
			);
			// Not again until GET_PEERS_RETRY, without an answer (see below).
			assert_eq!(due_all(&mut a, now + secs(1), NONCE), []);
			// B's side is inbound: B doesn't ask.
			assert_eq!(due_all(&mut b, now, NONCE), []);
		}

		#[test]
		fn get_peers_is_asked_again_until_answered_3_times_at_most() {
			let now = Instant::now();
			let asks = |a: &mut Peers, t: Instant| {
				let due = due_all(a, t, NONCE);
				due.iter()
					.filter(|d| matches!(d, Due::GetPeers { to: B, id: B_ID }))
					.count()
			};
			let mut a = table(&[(B, A_ID)], now);
			let mut b = table(&[], now);
			handshake(&mut a, &mut b, now);
			// No PEERS comes: asked again every GET_PEERS_RETRY, 3 times in
			// all.
			assert_eq!(asks(&mut a, now), 1);
			assert_eq!(asks(&mut a, now + GET_PEERS_RETRY - secs(1)), 0);
			assert_eq!(asks(&mut a, now + GET_PEERS_RETRY), 1);
			assert_eq!(asks(&mut a, now + GET_PEERS_RETRY * 2), 1);
			assert_eq!(asks(&mut a, now + GET_PEERS_RETRY * 3), 0);
			// A late answer is still taken, once.
			let late = now + secs(20);
			let taken = a.on_peers(&B, B_ID, ELSEWHERE, [C].into_iter(), late);
			assert_eq!(taken.map(|t| t.added), Ok(1));
			assert_eq!(
				a.on_peers(&B, B_ID, ELSEWHERE, [C].into_iter(), late)
					.map(|t| t.added),
				Err("no GET_PEERS waiting for it")
			);
			// Answered in time: not asked again.
			let mut a = table(&[(B, A_ID)], now);
			let mut b = table(&[], now);
			handshake(&mut a, &mut b, now);
			assert_eq!(asks(&mut a, now), 1);
			a.on_peers(&B, B_ID, ELSEWHERE, std::iter::empty(), now + secs(1))
				.unwrap();
			assert_eq!(asks(&mut a, now + GET_PEERS_RETRY * 2), 0);
		}

		#[test]
		fn get_peers_is_answered_up_to_3_times_per_connection() {
			let now = Instant::now();
			let mut a = table(&[(B, A_ID)], now);
			let mut b = table(&[], now);
			handshake(&mut a, &mut b, now);
			// B shares the addresses it has connected to: here, C.
			b.address_book_mut().connected(C, now);
			b.refresh_shared(&[], now);
			let mut out = [SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0); MAX_PEERS];
			// It must carry B's challenge to A (its cookie).
			assert_eq!(
				b.on_get_peers(&A, A_ID, &mut out, now),
				Err("not our challenge")
			);
			// Up to 3 times: the asker asks again if our answer is lost.
			for _ in 0..3 {
				assert_eq!(b.on_get_peers(&A, B_ID, &mut out, now), Ok(1));
				assert_eq!(out[0], C);
			}
			assert_eq!(
				b.on_get_peers(&A, B_ID, &mut out, now),
				Err("already answered 3 times")
			);
			assert_eq!(
				b.on_get_peers(&C, B_ID, &mut out, now),
				Err("not connected")
			);
		}

		#[test]
		fn a_peers_answer_adds_untried_addresses_once() {
			let now = Instant::now();
			let mut a = table(&[(B, A_ID)], now);
			let mut b = table(&[], now);
			handshake(&mut a, &mut b, now);
			// Before asking, a PEERS isn't wanted.
			let list = [C, B, addr(1)];
			assert_eq!(
				a.on_peers(&B, B_ID, ELSEWHERE, list.into_iter(), now)
					.map(|t| t.added),
				Err("no GET_PEERS waiting for it")
			);
			due_all(&mut a, now, NONCE);
			assert_eq!(
				a.on_peers(&B, A_ID, ELSEWHERE, list.into_iter(), now)
					.map(|t| t.added),
				Err("not an answer to our GET_PEERS")
			);
			// B is already in the book: two new, counted for the dialer.
			assert_eq!(a.stats.addresses_learned(), 0);
			assert_eq!(
				a.on_peers(&B, B_ID, ELSEWHERE, list.into_iter(), now)
					.map(|t| t.added),
				Ok(2)
			);
			assert_eq!(a.stats.addresses_learned(), 2);
			let c = a.address_book().get(&C).unwrap();
			assert!(!c.tried && !c.anchor && c.last_success == 0);
			// One answer per request.
			assert_eq!(
				a.on_peers(&B, B_ID, ELSEWHERE, list.into_iter(), now)
					.map(|t| t.added),
				Err("no GET_PEERS waiting for it")
			);
			// B never asked A.
			assert_eq!(
				b.on_peers(&A, A_ID, ELSEWHERE, list.into_iter(), now)
					.map(|t| t.added),
				Err("no GET_PEERS waiting for it")
			);
		}

		#[test]
		fn addresses_that_cant_be_a_peers_are_left_out() {
			let now = Instant::now();
			// A peer on the internet.
			let p = public(198, 51, 100, 9, 3737);
			let mut a = table(&[(p, A_ID)], now);
			a.on_hello(p, [3; 16], A_ID, NO_COOKIE, now);
			assert!(a.is_connected(&p));
			due_all(&mut a, now, NONCE);
			a.add_own_address(addr(99));
			let list = [
				addr(1),
				public(203, 0, 113, 2, 0),
				SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 3737),
				SocketAddrV4::new(Ipv4Addr::new(224, 0, 0, 1), 3737),
				SocketAddrV4::new(Ipv4Addr::BROADCAST, 3737),
				// Local, from a peer that isn't.
				SocketAddrV4::new(Ipv4Addr::LOCALHOST, 3737),
				SocketAddrV4::new(Ipv4Addr::new(192, 168, 1, 5), 3737),
				// Ours.
				addr(99),
			];
			assert_eq!(
				a.on_peers(&p, [3; 16], ELSEWHERE, list.into_iter(), now)
					.map(|t| t.added),
				Ok(1)
			);
			assert!(a.address_book().get(&addr(1)).is_some());
			// From a local peer, local addresses are fine.
			assert!(usable(SocketAddrV4::new(Ipv4Addr::LOCALHOST, 3737), true));
			assert!(!usable(SocketAddrV4::new(Ipv4Addr::LOCALHOST, 0), true));
		}

		/// What's queued to be announced, emptied a batch at a time.
		fn queued(t: &mut Peers) -> Vec<(SocketAddrV4, SocketAddrV4)> {
			let (mut all, mut batch, mut to) = (Vec::new(), Vec::new(), Vec::new());
			loop {
				t.take_announcements([0, 0], &mut batch, &mut to);
				if batch.is_empty() {
					return all;
				}
				all.append(&mut batch);
			}
		}

		#[test]
		fn connecting_announces_nothing() {
			// A fixed peer's first connection makes it tried, but it isn't
			// announced: if it can be reached, it advertises itself. Nor is
			// an inbound peer (it isn't in the book).
			let now = Instant::now();
			let mut a = table(&[(B, A_ID)], now);
			let mut b = table(&[], now);
			handshake(&mut a, &mut b, now);
			assert!(a.address_book().get(&B).unwrap().tried);
			assert_eq!(queued(&mut a), []);
			assert_eq!(queued(&mut b), []);
			assert_eq!(a.stats.queued_announcements(), 0);
			// Nor a dial to an untried address that answers: we learned it
			// from the network, which has it.
			let mut c = table(&[], now);
			c.address_book_mut().learned(B, now);
			c.dial(&EVERY, A_ID, now);
			let mut b = table(&[], now);
			handshake(&mut c, &mut b, now);
			assert!(c.address_book().get(&B).unwrap().tried);
			assert_eq!(queued(&mut c), []);
			// Nor a restart of a peer we connected to.
			let t = now + secs(60);
			let new_b_id = [8; 16];
			c.on_hello(B, new_b_id, NO_ECHO, NO_COOKIE, t);
			assert_eq!(
				c.on_hello(B, new_b_id, A_ID, NO_COOKIE, t).event,
				HelloEvent::Restarted { log: true }
			);
			assert_eq!(queued(&mut c), []);
		}

		#[test]
		fn announced_addresses_are_rate_limited_per_peer() {
			let now = Instant::now();
			let mut a = table(&[(B, A_ID)], now);
			let mut b = table(&[], now);
			handshake(&mut a, &mut b, now);
			queued(&mut b);
			let list = |from: u8, n: u8| (from..from + n).map(addr).collect::<Vec<_>>();
			let announce = |b: &mut Peers, addrs: &[SocketAddrV4], t| {
				b.on_announce(&A, B_ID, addrs.iter().copied(), t)
			};
			// Ten at once; then none until 10 seconds on, then one.
			let got = announce(&mut b, &list(1, 10), now).unwrap();
			assert_eq!((got.taken, got.new, got.dropped), (10, 10, 0));
			// (None at all: it's dropped, and isn't hearing from A.)
			for addrs in [list(11, 2), list(11, 0)] {
				assert_eq!(
					announce(&mut b, &addrs, now + secs(9)),
					Err("nothing within its allowance")
				);
			}
			assert_eq!(b.map[&A].last_heard, now);
			let got = announce(&mut b, &list(11, 2), now + secs(10)).unwrap();
			assert_eq!((got.taken, got.new, got.dropped), (1, 1, 1));
			assert_eq!(b.map[&A].last_heard, now + secs(10));
			// After a long quiet, ten again, but no more.
			let got = announce(&mut b, &list(20, 12), now + secs(1000)).unwrap();
			assert_eq!((got.taken, got.dropped), (10, 2));
			// The new ones are queued, to be passed on but never back to A.
			let q = queued(&mut b);
			assert_eq!(q.len(), 21);
			assert!(q.iter().all(|&(_, source)| source == A));
			// Ones it already knows aren't new, or passed on.
			let got = announce(&mut b, &list(1, 1), now + secs(2000)).unwrap();
			assert_eq!((got.taken, got.new), (1, 0));
			assert_eq!(queued(&mut b), []);
			// It must be connected and carry our challenge.
			assert_eq!(
				b.on_announce(&A, A_ID, list(1, 1).into_iter(), now),
				Err("not our challenge")
			);
			assert_eq!(
				b.on_announce(&C, B_ID, list(1, 1).into_iter(), now),
				Err("not connected")
			);
		}

		#[test]
		fn a_batch_goes_only_to_peers_it_has_something_for() {
			let now = Instant::now();
			let mut b = table(&[], now);
			let x = public(198, 51, 100, 1, 3737);
			let y = public(198, 51, 100, 2, 3737);
			let z = public(198, 51, 100, 3, 3737);
			for p in [x, y, z] {
				connect_stranger(&mut b, p, now);
			}
			let (mut batch, mut to) = (Vec::new(), Vec::new());
			let recipients = |to: &[(SocketAddrV4, [u8; 16])]| {
				let mut got: Vec<_> = to.iter().map(|t| t.0).collect();
				got.sort();
				got
			};
			// x's own address, from x: never to x, whatever the picks.
			for first in 0..3 {
				for second in 0..2 {
					queue_announcement(&mut b.announce, &b.stats, x, x);
					b.take_announcements([first, second], &mut batch, &mut to);
					assert_eq!(batch, [(x, x)]);
					assert_eq!(recipients(&to), [y, z], "{first} {second}");
				}
			}
			// z's own, passed on by y: only x is left to tell.
			queue_announcement(&mut b.announce, &b.stats, z, y);
			b.take_announcements([1, 1], &mut batch, &mut to);
			assert_eq!(recipients(&to), [x]);
			// One that's something for everyone: any two.
			queue_announcement(&mut b.announce, &b.stats, addr(1), addr(2));
			b.take_announcements([2, 0], &mut batch, &mut to);
			assert_eq!(recipients(&to).len(), 2);
			// Nobody it's for: taken, and goes nowhere.
			let mut one = table(&[], now);
			connect_stranger(&mut one, x, now);
			queue_announcement(&mut one.announce, &one.stats, x, x);
			one.take_announcements([0, 0], &mut batch, &mut to);
			assert_eq!((batch.len(), to.len()), (1, 0));
			assert_eq!(one.stats.queued_announcements(), 0);
		}

		#[test]
		fn a_batch_goes_to_two_different_connected_peers() {
			let now = Instant::now();
			let mut b = table(&[], now);
			for n in 1..=3 {
				connect_stranger(&mut b, public(198, 51, 100, n, 3737), now);
			}
			// 9 new addresses from one of them, 3 from another.
			let from = public(198, 51, 100, 1, 3737);
			b.on_announce(&from, B_ID, (1..=9).map(addr), now).unwrap();
			let from = public(198, 51, 100, 2, 3737);
			b.on_announce(&from, B_ID, (10..=12).map(addr), now)
				.unwrap();
			assert_eq!(b.stats.queued_announcements(), 12);
			let (mut batch, mut to) = (Vec::new(), Vec::new());
			let mut sizes = Vec::new();
			for picks in [[0, 0], [1, 1], [2, 0], [5, 7]] {
				b.take_announcements(picks, &mut batch, &mut to);
				if batch.is_empty() {
					break;
				}
				sizes.push(batch.len());
				assert_eq!(to.len(), 2);
				assert_ne!(to[0].0, to[1].0);
				for (peer, id) in &to {
					assert!(b.is_connected(peer));
					assert_eq!(Some(*id), b.map.get(peer).map(|p| p.their_id));
				}
			}
			// Ten in the first batch; two in the next.
			assert_eq!(sizes, [10, 2]);
			assert_eq!(b.stats.queued_announcements(), 0);
			// One peer: one to send to. None: the batch goes nowhere.
			let mut one = table(&[], now);
			connect_stranger(&mut one, public(198, 51, 100, 1, 3737), now);
			one.address_book_mut().learned(addr(1), now);
			queue_announcement(&mut one.announce, &one.stats, addr(1), addr(1));
			one.take_announcements([3, 3], &mut batch, &mut to);
			assert_eq!((batch.len(), to.len()), (1, 1));
			let mut none = table(&[], now);
			none.address_book_mut().learned(addr(1), now);
			queue_announcement(&mut none.announce, &none.stats, addr(1), addr(1));
			none.take_announcements([0, 0], &mut batch, &mut to);
			assert_eq!((batch.len(), to.len()), (1, 0));
			assert_eq!(none.stats.queued_announcements(), 0);
		}

		#[test]
		fn a_restarted_peer_exchanges_addresses_again_but_keeps_its_allowance() {
			let now = Instant::now();
			let mut a = table(&[(B, A_ID)], now);
			let mut b = table(&[], now);
			handshake(&mut a, &mut b, now);
			b.address_book_mut().connected(C, now);
			b.refresh_shared(&[], now);
			let mut out = [SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0); MAX_PEERS];
			// The first instance of A asks, is answered (as many times as it
			// may be), and uses up its announcing allowance. A asked B (its
			// outbound peer) too.
			for _ in 0..GET_PEERS_TRIES {
				assert_eq!(b.on_get_peers(&A, B_ID, &mut out, now), Ok(1));
			}
			assert!(b.on_get_peers(&A, B_ID, &mut out, now).is_err());
			let got = b.on_announce(&A, B_ID, (1..=10).map(addr), now).unwrap();
			assert_eq!(got.taken, 10);
			assert_eq!(
				due_all(&mut a, now, NONCE),
				[Due::GetPeers { to: B, id: B_ID }]
			);
			// A restarts a minute later: a new challenge, its introduction
			// answered with B's, and the HELLO with its new challenge.
			let t = now + secs(60);
			let new_a_id = [7; 16];
			b.on_hello(A, new_a_id, NO_ECHO, NO_COOKIE, t);
			assert_eq!(
				b.on_hello(A, new_a_id, B_ID, NO_COOKIE, t).event,
				HelloEvent::Restarted { log: true }
			);
			// Its GET_PEERS is answered again...
			assert_eq!(b.on_get_peers(&A, B_ID, &mut out, t), Ok(1));
			// ...but restarting didn't refill its allowance: only the 6
			// addresses' worth the 60 seconds since brought back.
			let got = b.on_announce(&A, B_ID, (11..=20).map(addr), t).unwrap();
			assert_eq!((got.taken, got.dropped), (6, 4));
			// And from A's side: B restarting means asking B again.
			let new_b_id = [8; 16];
			a.on_hello(B, new_b_id, NO_ECHO, NO_COOKIE, t);
			assert_eq!(
				a.on_hello(B, new_b_id, A_ID, NO_COOKIE, t).event,
				HelloEvent::Restarted { log: true }
			);
			// (A PING is due too: A's schedule carries on.)
			assert!(due_all(&mut a, t, NONCE).contains(&Due::GetPeers {
				to: B,
				id: new_b_id
			}));
		}

		#[test]
		fn the_announce_queue_drops_what_it_has_no_room_for() {
			let now = Instant::now();
			let mut b = table(&[], now);
			for n in 0..ANNOUNCE_QUEUE as u16 + 5 {
				let a = SocketAddrV4::new(Ipv4Addr::new(203, 0, 113, 1), 1000 + n);
				queue_announcement(&mut b.announce, &b.stats, a, a);
			}
			assert_eq!(b.stats.queued_announcements(), ANNOUNCE_QUEUE);
			assert_eq!(queued(&mut b).len(), ANNOUNCE_QUEUE);
		}

		#[test]
		fn shared_addresses_are_picked_afresh_hourly_or_as_more_become_tried() {
			let now = Instant::now();
			let mut a = table(&[], now);
			a.refresh_shared(&[], now);
			assert_eq!(a.shared(), []);
			// An address became tried: picked again at the next look.
			a.address_book_mut().connected(addr(1), now);
			a.refresh_shared(&[], now + secs(60));
			assert_eq!(a.shared(), [addr(1)]);
			// None did (one went, one came untried, which isn't shared): the
			// same list, until it's an hour old.
			a.address_book_mut().forget(&addr(1));
			a.address_book_mut().learned(addr(2), now);
			a.refresh_shared(&[], now + secs(120));
			assert_eq!(a.shared(), [addr(1)]);
			// An untried one becoming tried counts, though the book didn't
			// grow.
			a.address_book_mut().connected(addr(2), now);
			a.refresh_shared(&[], now + secs(180));
			assert_eq!(a.shared(), [addr(2)]);
			a.address_book_mut().forget(&addr(2));
			a.refresh_shared(&[], now + secs(180) + SHARE_REFRESH);
			assert_eq!(a.shared(), []);
		}

		#[test]
		fn a_peer_announcing_its_own_address_vouches_for_it() {
			let now = Instant::now();
			let mut b = table(&[], now);
			let x = public(198, 51, 100, 1, 3737);
			connect_stranger(&mut b, x, now);
			assert!(b.address_book().is_empty());
			// An inbound peer advertises itself, and passes on another.
			let got = b.on_announce(&x, B_ID, [x, addr(1)].into_iter(), now);
			assert_eq!(got.unwrap().new, 2);
			assert_eq!(b.stats.addresses_learned(), 2);
			// Its own address, where it's connected from: tried, but not an
			// anchor (we didn't connect to it). The other: untried.
			let vouched = b.address_book().get(&x).unwrap();
			assert!(vouched.tried && !vouched.anchor);
			assert!(!b.address_book().get(&addr(1)).unwrap().tried);
			// Both passed on, as new; never back to it.
			assert_eq!(b.announce, [(x, x), (addr(1), x)]);
			// It's shared in PEERS from now on; the other isn't.
			b.refresh_shared(&[], now);
			assert_eq!(b.shared(), [x]);
			// Advertising itself again (daily): nothing new to pass on.
			let later = now + secs(60);
			let got = b.on_announce(&x, B_ID, [x].into_iter(), later);
			assert_eq!(got.unwrap().new, 0);
			assert_eq!(b.announce.len(), 2);
			// Another peer can't vouch for it: addr(1) stays untried, though
			// y names it, and y's own address isn't vouched for by x.
			let y = public(198, 51, 100, 2, 3737);
			connect_stranger(&mut b, y, later);
			b.on_announce(&y, B_ID, [addr(1)].into_iter(), later)
				.unwrap();
			b.on_announce(&x, B_ID, [y].into_iter(), later + secs(10))
				.unwrap();
			assert!(!b.address_book().get(&addr(1)).unwrap().tried);
			assert!(!b.address_book().get(&y).unwrap().tried);
		}

		#[test]
		fn an_address_learned_first_is_vouched_for_later() {
			let now = Instant::now();
			let mut b = table(&[], now);
			let (x, y) = (public(198, 51, 100, 1, 3737), public(198, 51, 100, 2, 3737));
			connect_stranger(&mut b, x, now);
			connect_stranger(&mut b, y, now);
			// y passes x on before x advertises itself to us.
			b.on_announce(&y, B_ID, [x].into_iter(), now).unwrap();
			b.refresh_shared(&[], now);
			assert_eq!(b.shared(), []);
			// Then x does: tried, though not new (it isn't passed on again),
			// and shared at the next look.
			let got = b.on_announce(&x, B_ID, [x].into_iter(), now).unwrap();
			assert_eq!(got.new, 0);
			assert_eq!(b.announce, [(x, y)]);
			assert!(b.address_book().get(&x).unwrap().tried);
			b.refresh_shared(&[], now + secs(10));
			assert_eq!(b.shared(), [x]);
		}
	}

	mod restarts {
		use super::*;
		use std::collections::VecDeque;

		/// X introduces itself to Y (Y is X's fixed peer); in the mutual cases, Y
		/// introduces itself to X as well.
		const X: SocketAddrV4 = A;
		const Y: SocketAddrV4 = B;
		const LIMITS: Limits = Limits {
			max_peers: 16,
			max_outbound: 8,
			max_inbound_per_ip: 2,
			max_inbound_per_16: 8,
			enough_peers: 8,
		};
		/// How long a restarting node is down.
		const DOWN: u64 = 5;
		/// Room for a new handshake after a connection is found to be gone.
		const SLACK: Duration = Duration::from_secs(10);

		/// When a node restarts (seconds after a base time), each with the
		/// first byte of its new challenges.
		type Restarts = &'static [(u64, u8)];

		#[derive(Clone, Copy, Debug, PartialEq)]
		enum Msg {
			Hello([u8; 16], [u8; 16]),
			Ping([u8; 16], [u8; NONCE_SIZE]),
			Pong([u8; 16], [u8; NONCE_SIZE]),
			Reset([u8; 16]),
			GetPeers([u8; 16]),
			Peers([u8; 16]),
		}

		/// A packet the network loses: the first of its kind after the
		/// (first) restart.
		#[derive(Clone, Copy, Debug, PartialEq)]
		enum Lose {
			Nothing,
			/// The final HELLO of X's handshake.
			FinalHelloFromX,
			Reset,
		}

		struct Node {
			addr: SocketAddrV4,
			peers: Peers,
			/// The first byte of all its challenges: so the test decides who
			/// pings, since the smaller challenge does.
			order: u8,
		}

		impl Node {
			fn new(addr: SocketAddrV4, mutual: bool, order: u8, now: Instant) -> Self {
				let fixed_peer = if addr == X {
					Some(Y)
				} else if mutual {
					Some(X)
				} else {
					None
				};
				let fixed_peers = fixed_peer.map(|fixed_peer| (fixed_peer, [order; 16]));
				Self {
					addr,
					peers: Peers::new(LIMITS, fixed_peers.into_iter(), now, &Arc::default()),
					order,
				}
			}

			/// Like the real cookie, it changes every 30 seconds and is good
			/// for two windows, but it starts with `order`.
			fn cookie(&self, from: SocketAddrV4, id: [u8; 16], window: u64) -> [u8; 16] {
				let mut cookie = id;
				cookie[0] = self.order;
				cookie[1] ^= from.ip().octets()[3];
				cookie[2..10].copy_from_slice(&window.to_le_bytes());
				cookie
			}

			/// What the reader does with a packet: returns its reply.
			fn receive(
				&mut self,
				from: SocketAddrV4,
				msg: Msg,
				now: Instant,
				secs: u64,
			) -> Option<Msg> {
				match msg {
					Msg::Hello(id, echo) => {
						let window = secs / 30;
						let cookie = if echo == NO_ECHO {
							Cookie::Answer(self.cookie(from, id, window))
						} else {
							let good = |w| echo == self.cookie(from, id, w);
							Cookie::Echoed(good(window) || (window > 0 && good(window - 1)))
						};
						let outcome = self.peers.on_hello(from, id, echo, cookie, now);
						outcome.reply.map(|(id, echo)| Msg::Hello(id, echo))
					}
					Msg::Ping(id, nonce) => match self.peers.on_ping(&from, id, now) {
						Ok(PingReply::Pong) => Some(Msg::Pong(id, nonce)),
						Ok(PingReply::Reset) => Some(Msg::Reset(id)),
						Err(_) => None,
					},
					Msg::Pong(id, nonce) => {
						let _ = self.peers.on_pong(&from, id, nonce, now);
						None
					}
					Msg::Reset(id) => {
						let _ = self.peers.on_reset(&from, id, now);
						None
					}
					Msg::GetPeers(id) => {
						let mut out = [from; MAX_PEERS];
						let got = self.peers.on_get_peers(&from, id, &mut out, now);
						got.ok().map(|_| Msg::Peers(id))
					}
					Msg::Peers(id) => {
						let none = std::iter::empty();
						let _ = self.peers.on_peers(&from, id, ELSEWHERE, none, now);
						None
					}
				}
			}
		}

		/// Delivers packets at once, except one it may lose.
		struct Network {
			/// X and Y; `None` while down.
			nodes: [Option<Node>; 2],
			lose: Lose,
			/// How many nonces were drawn, and those not used yet.
			nonces: u64,
			spare: Vec<[u8; NONCE_SIZE]>,
		}

		impl Network {
			/// One second: each node's timer tick, then every packet and reply.
			fn tick(&mut self, now: Instant, secs: u64) {
				let mut queue = VecDeque::new();
				for node in self.nodes.iter_mut().flatten() {
					// As many as a call can take: topped up, as each is used
					// once.
					while self.spare.len() < node.peers.max_pings() {
						self.nonces += 1;
						self.spare.push(self.nonces.to_le_bytes());
					}
					let mut due = Vec::new();
					node.peers.due(now, &mut due, &mut self.spare);
					for item in due {
						let msg = match item {
							Due::Hello { to, id } => (to, Msg::Hello(id, NO_ECHO)),
							Due::Ping { to, id, nonce } => (to, Msg::Ping(id, nonce)),
							Due::GetPeers { to, id } => (to, Msg::GetPeers(id)),
							// Not part of restarting.
							Due::Dropped { .. }
							| Due::Advertise { .. }
							| Due::Goodbye { .. }
							| Due::NotTaken { .. }
							| Due::GaveUp { .. } => {
								continue;
							}
						};
						queue.push_back((node.addr, msg.0, msg.1));
					}
				}
				while let Some((from, to, msg)) = queue.pop_front() {
					if self.lost(from, msg) {
						continue;
					}
					let node = self.nodes.iter_mut().flatten().find(|n| n.addr == to);
					if let Some(reply) = node.and_then(|n| n.receive(from, msg, now, secs)) {
						queue.push_back((to, from, reply));
					}
				}
			}

			fn lost(&mut self, from: SocketAddrV4, msg: Msg) -> bool {
				let lost = match (self.lose, msg) {
					(Lose::FinalHelloFromX, Msg::Hello(_, echo)) => from == X && echo != NO_ECHO,
					(Lose::Reset, Msg::Reset(_)) => true,
					_ => false,
				};
				if lost {
					self.lose = Lose::Nothing;
				}
				lost
			}

			/// Both connected, each with the other's challenges as the other
			/// has them.
			fn agree(&self) -> bool {
				let [Some(x), Some(y)] = &self.nodes else {
					return false;
				};
				match (x.peers.map.get(&Y), y.peers.map.get(&X)) {
					(Some(to_y), Some(to_x)) => {
						to_y.state == State::Connected
							&& to_x.state == State::Connected
							&& to_y.their_id == to_x.our_id
							&& to_x.their_id == to_y.our_id
					}
					_ => false,
				}
			}
		}

		/// X and Y connect; then `who` restarts at each of `restarts`
		/// (seconds, and its new order byte), and the network loses `lose`
		/// after the first. Returns how long after the last restart the two
		/// agree again, if within an hour.
		fn recovery(
			mutual: bool,
			orders: (u8, u8),
			who: SocketAddrV4,
			restarts: &[(u64, u8)],
			lose: Lose,
		) -> Option<Duration> {
			let start = Instant::now();
			let mut net = Network {
				nodes: [
					Some(Node::new(X, mutual, orders.0, start)),
					Some(Node::new(Y, mutual, orders.1, start)),
				],
				lose: Lose::Nothing,
				nonces: 0,
				spare: Vec::new(),
			};
			let i = usize::from(who == Y);
			let (first, last) = (restarts[0].0, restarts[restarts.len() - 1].0);
			for secs in 0..last + 3600 {
				let now = start + Duration::from_secs(secs);
				for &(at, order) in restarts {
					if secs == at {
						net.nodes[i] = None;
					}
					if secs == at + DOWN {
						net.nodes[i] = Some(Node::new(who, mutual, order, now));
					}
				}
				if secs == first {
					net.lose = lose;
				}
				net.tick(now, secs);
				if secs + 1 == first {
					assert!(net.agree(), "not connected before the restart");
				}
				if secs > last + DOWN && net.agree() {
					return Some(Duration::from_secs(secs - last));
				}
			}
			None
		}

		#[test]
		fn every_restart_recovers_within_minutes() {
			// A restarting node's new order byte makes it the pinger (0x08,
			// smaller than any other) or the ponger (0xF8).
			let cases: [(&str, Restarts, Lose); 10] = [
				("restarts as the pinger", &[(0, 0x08)], Lose::Nothing),
				("restarts as the ponger", &[(0, 0xF8)], Lose::Nothing),
				(
					"restarts twice in 30 s",
					&[(0, 0x08), (30, 0xF8)],
					Lose::Nothing,
				),
				(
					"restarts twice in 30 s (b)",
					&[(0, 0xF8), (30, 0x08)],
					Lose::Nothing,
				),
				(
					"restarts twice in 90 s",
					&[(0, 0x08), (90, 0xF8)],
					Lose::Nothing,
				),
				(
					"restarts twice in 90 s (b)",
					&[(0, 0xF8), (90, 0x08)],
					Lose::Nothing,
				),
				(
					"restarts as the pinger, X's final HELLO lost",
					&[(0, 0x08)],
					Lose::FinalHelloFromX,
				),
				(
					"restarts as the ponger, X's final HELLO lost",
					&[(0, 0xF8)],
					Lose::FinalHelloFromX,
				),
				(
					"restarts as the pinger, the first RESET lost",
					&[(0, 0x08)],
					Lose::Reset,
				),
				(
					"restarts as the ponger, the first RESET lost",
					&[(0, 0xF8)],
					Lose::Reset,
				),
			];
			let mut checked = 0;
			for mutual in [false, true] {
				// X pings first, or Y does.
				for orders in [(0x10, 0xF0), (0xF0, 0x10)] {
					for who in [X, Y] {
						// At two points in the PING schedule.
						for base in [600, 661] {
							for (what, offsets, lose) in cases {
								let restarts: Vec<(u64, u8)> = offsets
									.iter()
									.map(|&(at, order)| (base + at, order))
									.collect();
								let took = recovery(mutual, orders, who, &restarts, lose);
								// Found within one PING or probe, or two if a
								// packet was lost, plus a new handshake.
								let rounds = if lose == Lose::Nothing { 1 } else { 2 };
								let mut limit = PROBE_AFTER * rounds + SLACK;
								// A node with the other as its fixed peer introduces
								// itself again at once, however often it
								// restarts: just a new handshake.
								if lose == Lose::Nothing && (who == X || mutual) {
									limit = SLACK;
								}
								let name = if who == X { "X" } else { "Y" };
								assert!(
									took.is_some_and(|t| t <= limit),
									"{name} {what}, at {base} s, orders {orders:x?}, mutual {mutual}: took {took:?}"
								);
								checked += 1;
							}
						}
					}
				}
			}
			assert_eq!(checked, 160);
		}
	}

	mod our_address {
		use super::*;
		use std::iter;

		const C_ID: [u8; 16] = [3; 16];
		const LISTENER: SocketAddrV4 = SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 3737);
		/// Where our peers see us.
		const SEEN: SocketAddrV4 = SocketAddrV4::new(Ipv4Addr::new(198, 51, 100, 9), 3737);
		/// Where our peers see us, behind a NAT that rewrites ports.
		const REWRITTEN: SocketAddrV4 = SocketAddrV4::new(Ipv4Addr::new(198, 51, 100, 9), 33812);

		/// Peers in a /16 each.
		fn peer(n: u8) -> SocketAddrV4 {
			public(20, n, 113, 1, 3737)
		}

		/// `peer` is connected, and we connected to it.
		fn connect_out(a: &mut Peers, peer: SocketAddrV4, now: Instant) {
			let entry = Peer::new(State::Connected, Kind::Dialed, A_ID, B_ID, now);
			a.map.insert(peer, entry);
		}

		/// A, listening on port 3737, connected out to fixed peers B and C,
		/// and waiting for their `PEERS`.
		fn asking_b_and_c(now: Instant) -> Peers {
			let mut a = table(&[(B, A_ID), (C, A_ID)], now);
			a.set_listener(LISTENER);
			due(&mut a, now);
			a.on_hello(B, B_ID, A_ID, NO_COOKIE, now);
			a.on_hello(C, C_ID, A_ID, NO_COOKIE, now);
			let asked = due_all(&mut a, now, NONCE);
			assert!(asked.contains(&Due::GetPeers { to: B, id: B_ID }));
			assert!(asked.contains(&Due::GetPeers { to: C, id: C_ID }));
			a.announce.clear();
			a
		}

		/// Whom `due` tells our address at `now`, and what it says, in
		/// order. Each carries the peer's challenge.
		fn advertised(a: &mut Peers, now: Instant) -> Vec<(SocketAddrV4, SocketAddrV4)> {
			let due = due_all(a, now, NONCE);
			let mut told: Vec<_> = due
				.into_iter()
				.filter_map(|d| match d {
					Due::Advertise { to, id, addr } => {
						assert_eq!(Some(id), a.map.get(&to).map(|p| p.their_id));
						Some((to, addr))
					}
					_ => None,
				})
				.collect();
			told.sort();
			told
		}

		#[test]
		fn two_peers_agreeing_make_it_ours_and_its_advertised() {
			let now = Instant::now();
			let mut a = asking_b_and_c(now);
			// Learned (say, from a seed), before we knew it was us.
			a.address_book_mut().learned(SEEN, now);
			// One peer's word isn't enough.
			let taken = a.on_peers(&B, B_ID, SEEN, iter::empty(), now).unwrap();
			assert_eq!(taken.our_address, None);
			assert_eq!(a.our_address(), None);
			assert!(a.address_book().get(&SEEN).is_some());
			// A second agrees: it's ours, and no NAT changed its port.
			let taken = a.on_peers(&C, C_ID, SEEN, iter::empty(), now).unwrap();
			let ours = OurAddress {
				addr: SEEN,
				advertised: true,
			};
			assert_eq!(taken.our_address, Some(ours));
			assert_eq!(a.our_address(), Some(ours));
			// Each peer is told it (not gossiped: they pass it on); never
			// dialed, or taken from an ANNOUNCE.
			assert_eq!(advertised(&mut a, now), [(B, SEEN), (C, SEEN)]);
			assert_eq!(a.announce, []);
			let every: Vec<u32> = (0..a.address_book().len() as u32).collect();
			assert_eq!(a.dial(&every, A_ID, now), None);
			let id = a.our_id(&B).unwrap();
			a.address_book_mut().forget(&SEEN);
			a.map.get_mut(&B).unwrap().exchange = Exchange::Asked { at: now, tries: 1 };
			let taken = a.on_peers(&B, B_ID, SEEN, [SEEN].into_iter(), now);
			assert_eq!(taken.unwrap().added, 0);
			let got = a.on_announce(&B, id, [SEEN].into_iter(), now).unwrap();
			assert_eq!((got.taken, got.new), (1, 0));
		}

		#[test]
		fn a_rewritten_port_is_ours_but_not_advertised() {
			let now = Instant::now();
			let mut a = asking_b_and_c(now);
			a.on_peers(&B, B_ID, REWRITTEN, iter::empty(), now).unwrap();
			let taken = a.on_peers(&C, C_ID, REWRITTEN, iter::empty(), now);
			let ours = OurAddress {
				addr: REWRITTEN,
				advertised: false,
			};
			assert_eq!(taken.unwrap().our_address, Some(ours));
			assert_eq!(advertised(&mut a, now), []);
			assert_eq!(a.announce, []);
			// Still ours: it's in no PEERS or ANNOUNCE we take.
			assert!(a.is_ours(&REWRITTEN));
		}

		#[test]
		fn each_peer_counts_once_with_its_latest_report() {
			let now = Instant::now();
			let mut a = table(&[], now);
			a.set_listener(LISTENER);
			for n in 1..=8 {
				connect_out(&mut a, peer(n), now);
			}
			// One peer saying it twice isn't two.
			assert_eq!(a.observed(peer(1), SEEN), None);
			assert_eq!(a.observed(peer(1), SEEN), None);
			// It changes its mind; another says what it used to.
			assert_eq!(a.observed(peer(1), REWRITTEN), None);
			assert_eq!(a.observed(peer(2), SEEN), None);
			// A third agrees with the second: that's ours.
			assert_eq!(a.observed(peer(3), SEEN).unwrap().addr, SEEN);
			// More agreeing: no news.
			assert_eq!(a.observed(peer(4), SEEN), None);
			assert_eq!(a.our_address().unwrap().addr, SEEN);
			// It changes when more agree on another than on it: 2, 3 and 4
			// say SEEN, so three others only equal them.
			let moved = public(198, 51, 100, 10, 3737);
			assert_eq!(a.observed(peer(5), moved), None);
			assert_eq!(a.observed(peer(6), moved), None);
			assert_eq!(a.observed(peer(7), moved), None);
			assert_eq!(a.our_address().unwrap().addr, SEEN);
			assert_eq!(a.observed(peer(3), moved).unwrap().addr, moved);
			// Only the latest is ours.
			assert!(a.is_ours(&moved) && !a.is_ours(&SEEN));
			// Nothing at all isn't an address.
			let nowhere = SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 3737);
			let no_port = SocketAddrV4::new(*SEEN.ip(), 0);
			for bad in [nowhere, no_port] {
				for n in 7..=8 {
					assert_eq!(a.observed(peer(n), bad), None);
				}
				assert!(!a.is_ours(&bad));
			}
		}

		#[test]
		fn the_internets_view_of_us_beats_the_lans() {
			let now = Instant::now();
			let mut a = table(&[], now);
			a.set_listener(LISTENER);
			let lan = public(10, 0, 0, 9, 3737);
			for by in [B, C, A, peer(1), peer(2)] {
				connect_out(&mut a, by, now);
			}
			// Only LAN peers so far: that's our address, for the LAN.
			a.observed(B, lan);
			assert_eq!(a.observed(C, lan).unwrap().addr, lan);
			a.observed(A, lan);
			// Two on the internet outweigh all three; and the LAN's view
			// never comes back.
			a.observed(peer(1), SEEN);
			assert_eq!(a.observed(peer(2), SEEN).unwrap().addr, SEEN);
			assert_eq!(a.observed(B, lan), None);
			assert_eq!(a.our_address().unwrap().addr, SEEN);
		}

		#[test]
		fn only_the_latest_16_peers_reports_are_kept() {
			let now = Instant::now();
			let mut a = table(&[], now);
			a.set_listener(LISTENER);
			for n in 1..=19 {
				connect_out(&mut a, peer(n), now);
			}
			a.observed(peer(1), SEEN);
			// 16 others, each somewhere else: the first report is forgotten.
			for n in 2..=17 {
				a.observed(peer(n), public(198, 51, 101, n, 3737));
			}
			assert_eq!(a.observations.len(), MAX_OBSERVATIONS);
			assert_eq!(a.observed(peer(18), SEEN), None);
			// The latest are kept.
			assert!(
				a.observed(peer(19), public(198, 51, 101, 17, 3737))
					.is_some()
			);
		}

		#[test]
		fn an_external_address_is_ours_and_advertised_whatever_peers_say() {
			let now = Instant::now();
			let mut a = asking_b_and_c(now);
			let external = public(203, 0, 113, 77, 3737);
			a.address_book_mut().learned(external, now);
			a.set_external(external);
			let ours = OurAddress {
				addr: external,
				advertised: true,
			};
			assert_eq!(a.our_address(), Some(ours));
			assert!(a.own.contains(&external));
			assert!(a.address_book().get(&external).is_none());
			// Told to each peer.
			assert_eq!(advertised(&mut a, now), [(B, external), (C, external)]);
			// Peers agreeing on another address changes nothing.
			a.on_peers(&B, B_ID, SEEN, iter::empty(), now).unwrap();
			let taken = a.on_peers(&C, C_ID, SEEN, iter::empty(), now).unwrap();
			assert_eq!(taken.our_address, None);
			assert_eq!(a.our_address(), Some(ours));
			assert!(!a.is_ours(&SEEN));
			assert_eq!(advertised(&mut a, now), []);
		}

		#[test]
		fn each_peer_is_told_our_address_three_times_then_daily() {
			/// Whom `due` tells our address at `t`, every peer having answered
			/// just now (so none is dropped for silence).
			fn told(a: &mut Peers, t: Instant) -> Vec<(SocketAddrV4, SocketAddrV4)> {
				for peer in a.map.values_mut() {
					(peer.last_heard, peer.last_beat) = (t, t);
				}
				advertised(a, t)
			}
			let now = Instant::now();
			let mut a = asking_b_and_c(now);
			// Nothing to tell yet.
			assert_eq!(told(&mut a, now), []);
			a.on_peers(&B, B_ID, SEEN, iter::empty(), now).unwrap();
			a.on_peers(&C, C_ID, SEEN, iter::empty(), now).unwrap();
			// Each outbound peer at once.
			assert_eq!(told(&mut a, now), [(B, SEEN), (C, SEEN)]);
			assert_eq!(told(&mut a, now + secs(1)), []);
			// An inbound one (x, connecting later) dialed our address, so it
			// has it: it's told a day on.
			let x = public(198, 51, 100, 1, 3737);
			connect_stranger(&mut a, x, now + secs(2));
			assert_eq!(told(&mut a, now + secs(2)), []);
			// B restarts: its new instance is told at once, and its repeats
			// start over. x restarting (it introduces itself again) dialed us
			// again: not, and its day starts over.
			let t = now + secs(30);
			let new_b_id = [8; 16];
			a.on_hello(B, new_b_id, NO_ECHO, NO_COOKIE, t);
			assert_eq!(
				a.on_hello(B, new_b_id, A_ID, NO_COOKIE, t).event,
				HelloEvent::Restarted { log: true }
			);
			let new_x_id = [9; 16];
			a.on_hello(x, new_x_id, NO_ECHO, NO_COOKIE, t);
			assert_eq!(
				a.on_hello(x, new_x_id, B_ID, NO_COOKIE, t).event,
				HelloEvent::Restarted { log: true }
			);
			assert_eq!(told(&mut a, t), [(B, SEEN)]);
			// Each outbound peer again 1 minute and 10 minutes after the
			// first time, in case one was lost.
			assert_eq!(told(&mut a, now + secs(60)), [(C, SEEN)]);
			assert_eq!(told(&mut a, t + secs(60)), [(B, SEEN)]);
			assert_eq!(told(&mut a, now + secs(599)), []);
			assert_eq!(told(&mut a, now + secs(600)), [(C, SEEN)]);
			assert_eq!(told(&mut a, t + secs(600)), [(B, SEEN)]);
			// Then daily, x too.
			let day = ADVERTISE_EVERY;
			assert_eq!(told(&mut a, t + day - secs(1)), []);
			assert_eq!(told(&mut a, t + day), [(x, SEEN)]);
			assert_eq!(told(&mut a, now + secs(600) + day), [(C, SEEN)]);
			assert_eq!(told(&mut a, t + secs(600) + day), [(B, SEEN)]);
			// Our address changes: everyone is told the new one at once, and
			// again 1 and 10 minutes on.
			let u = t + secs(601) + day;
			let moved = public(198, 51, 100, 10, 3737);
			a.observed(B, moved);
			assert!(a.observed(C, moved).is_some());
			let all = [(B, moved), (C, moved), (x, moved)];
			assert_eq!(told(&mut a, u), all);
			assert_eq!(told(&mut a, u + secs(60)), all);
			assert_eq!(told(&mut a, u + secs(600)), all);
			assert_eq!(told(&mut a, u + secs(600) + day - secs(1)), []);
			assert_eq!(told(&mut a, u + secs(600) + day), all);
		}

		#[test]
		fn the_listener_gives_our_port_and_any_address() {
			let now = Instant::now();
			let mut a = table(&[], now);
			a.set_listener(LISTENER);
			assert_eq!(a.listen_port, 3737);
			assert!(a.own.is_empty());
			let named = public(203, 0, 113, 50, 4000);
			a.set_listener(named);
			assert_eq!(a.listen_port, 4000);
			assert_eq!(a.own, [named]);
		}
	}

	/// Holes the peer-to-peer security audit found, one test each, saying
	/// what should happen. All are closed.
	mod audit {
		use super::*;

		/// Real defaults, since the attacks are about what they allow.
		const DEFAULTS: Limits = Limits {
			max_peers: 256,
			max_outbound: 16,
			max_inbound_per_ip: 2,
			max_inbound_per_16: 8,
			enough_peers: 8,
		};
		const OUR_ID: [u8; 16] = [2; 16];

		/// The attacker's one IP address, on any port it likes.
		fn evil(port: u16) -> SocketAddrV4 {
			public(203, 0, 113, 66, port)
		}

		/// Honest nodes, each in a /16 of its own.
		fn honest(n: u8) -> SocketAddrV4 {
			public(8, n, 1, 1, 3737)
		}

		/// Many honest nodes, each in a /16 of its own.
		fn spread(n: u16) -> SocketAddrV4 {
			let [high, low] = n.to_be_bytes();
			public(20 + high, low, 1, 1, 3737)
		}

		fn node(fixed_peers: &[(SocketAddrV4, [u8; 16])], now: Instant) -> Peers {
			let stats = Arc::default();
			Peers::new(DEFAULTS, fixed_peers.iter().copied(), now, &stats)
		}

		/// A challenge different for each `n`, and bigger than `OUR_ID`, so
		/// we do the pinging.
		fn challenge(n: u16) -> [u8; 16] {
			let mut id = [0xEE; 16];
			id[1..3].copy_from_slice(&n.to_be_bytes());
			id
		}

		/// `peer` says it restarted, with a new challenge.
		fn restart(a: &mut Peers, peer: SocketAddrV4, id: [u8; 16], now: Instant) {
			let ours = a.our_id(&peer).unwrap();
			a.on_hello(peer, id, NO_ECHO, NO_COOKIE, now);
			a.on_hello(peer, id, ours, NO_COOKIE, now);
		}

		#[test]
		fn one_ip_cannot_take_the_outbound_slots() {
			let now = Instant::now();
			let mut a = node(&[], now);
			// 16 ports of one IP (as from a malicious seed's PEERS), all of
			// which answer.
			for port in 1..=16 {
				a.address_book_mut().learned(evil(port), now);
			}
			let every: Vec<u32> = (0..16).collect();
			let mut dialed = 0;
			while let Some(addr) = a.dial(&every, OUR_ID, now) {
				a.on_hello(addr, challenge(1), OUR_ID, NO_COOKIE, now);
				dialed += 1;
			}
			assert_eq!(dialed, 1, "outbound connections to one IP");
			// Its slot is free again once that connection is gone.
			let later = now + DEAD_AFTER;
			due_all(&mut a, later, NONCE);
			// (It never took us, so its IP is left alone for 10 minutes.)
			assert_eq!(a.dial(&every, OUR_ID, later), None);
			assert!(a.dial(&every, OUR_ID, later + secs(600)).is_some());
		}

		#[test]
		fn a_node_with_no_room_says_so_and_it_is_a_failed_attempt() {
			let now = Instant::now();
			let us = public(198, 51, 100, 1, 3737);
			let mut a = node(&[], now);
			let limits = Limits {
				max_peers: 16,
				..DEFAULTS
			};
			let mut full = Peers::new(limits, [].into_iter(), now, &Arc::default());
			a.address_book_mut().learned(honest(1), now);
			a.dial(&[0], OUR_ID, now).unwrap();
			// It can't tell whether we're real until our final HELLO.
			let cookie = Cookie::Answer(challenge(1));
			let answer = full.on_hello(us, OUR_ID, NO_ECHO, cookie, now);
			let (id, echo) = answer.reply.unwrap();
			let last = a.on_hello(honest(1), id, echo, NO_COOKIE, now);
			assert_eq!(last.event, HelloEvent::Connected);
			let (id, echo) = last.reply.unwrap();
			let refused = full.on_hello(us, id, echo, Cookie::Echoed(true), now);
			assert_eq!(refused, super::refused("too many inbound peers"));
			// The RESET repeats the challenge it gave us; no other counts.
			assert!(a.on_reset(&honest(1), challenge(2), now).is_err());
			assert_eq!(a.on_reset(&honest(1), echo, now), Ok(false));
			assert_eq!(a.state(&honest(1)), None);
			let entry = a.address_book().get(&honest(1)).unwrap();
			assert!(!entry.tried && !entry.anchor);
			assert_eq!((entry.attempts, a.stats.accepted()), (1, 0));
		}

		/// A new node whose seed gives it 20 honest addresses, all of them
		/// full for its first hour: it must find room once there is some.
		#[test]
		fn full_nodes_are_not_given_up_as_dead() {
			let start = Instant::now();
			let seed = public(9, 9, 9, 9, 3737);
			let mut a = node(&[], start);
			a.set_seeds(&[seed]);
			a.dial_seeds(&[OUR_ID], start);
			let every: Vec<u32> = (0..64).collect();
			for s in 0..2 * 3600 {
				let now = start + secs(s);
				while a.dial(&every, OUR_ID, now).is_some() {}
				for due in due_all(&mut a, now, NONCE) {
					match due {
						Due::Hello { to, id } => {
							a.on_hello(to, challenge(1), id, NO_COOKIE, now);
							if to != seed && s < 3600 {
								a.on_reset(&to, challenge(1), now).unwrap();
							}
						}
						Due::Ping { to, id, nonce } => {
							a.on_pong(&to, id, nonce, now).unwrap();
						}
						Due::GetPeers { to, id } => {
							let known = if to == seed { 20 } else { 0 };
							let addrs = (0..known).map(honest);
							a.on_peers(&to, id, ELSEWHERE, addrs, now).unwrap();
						}
						_ => {}
					}
				}
				if s == 3599 {
					assert_eq!((a.stats.accepted(), a.address_book().len()), (0, 20));
				}
			}
			assert_eq!(a.stats.accepted(), DEFAULTS.max_outbound - 1);
		}

		/// Otherwise a node whose address book came to nothing, while its
		/// seed stays connected, would never hear of anyone again.
		#[test]
		fn a_node_short_of_peers_asks_again_every_hour() {
			let now = Instant::now();
			let hour = REASK_GAP;
			// Connected to `n` peers, which all answered `now`. Whether the
			// first is asked again at `t`.
			let asked = |n: u8, t: Instant| {
				let peers: Vec<_> = (0..n).map(|i| (honest(i), OUR_ID)).collect();
				let mut a = node(&peers, now);
				for (addr, _) in &peers {
					a.on_hello(*addr, challenge(1), OUR_ID, NO_COOKIE, now);
				}
				due_all(&mut a, now, NONCE);
				for (addr, _) in &peers {
					let none = std::iter::empty();
					a.on_peers(addr, challenge(1), ELSEWHERE, none, now)
						.unwrap();
				}
				all_answer(&mut a, t);
				let due = due_all(&mut a, t, NONCE);
				due.contains(&Due::GetPeers {
					to: honest(0),
					id: challenge(1),
				})
			};
			assert!(!asked(1, now + hour - secs(1)));
			assert!(asked(1, now + hour));
			let enough = DEFAULTS.enough_peers as u8;
			assert!(asked(enough - 1, now + hour));
			assert!(!asked(enough, now + hour));
		}

		/// The other side: it answers an hourly GET_PEERS too, but no more
		/// than 3 in half an hour.
		#[test]
		fn get_peers_is_answered_again_later() {
			let now = Instant::now();
			let mut b = node(&[], now);
			let peer = honest(1);
			connect_stranger(&mut b, peer, now);
			let id = b.our_id(&peer).unwrap();
			let mut out = [peer; MAX_PEERS];
			let mut answers = |t: Instant| {
				let answers = (0..5).filter(|_| b.on_get_peers(&peer, id, &mut out, t).is_ok());
				answers.count()
			};
			assert_eq!(answers(now), 3);
			assert_eq!(answers(now + REASK_GAP / 2 - secs(1)), 0);
			assert_eq!(answers(now + REASK_GAP), 3);
			assert_eq!(answers(now + REASK_GAP + secs(60)), 0);
		}

		#[test]
		fn an_outage_of_ours_is_not_held_against_anyone() {
			let start = Instant::now();
			// Dials honest(1), which never answers, over and over for a day,
			// with or without another peer to hear from meanwhile.
			let left_after_a_day = |dialed: SocketAddrV4, other: SocketAddrV4, online: bool| {
				let mut a = node(&[], start);
				connect_stranger(&mut a, other, start);
				a.address_book_mut().learned(dialed, start);
				for s in (60..24 * 3600).step_by(10) {
					let now = start + secs(s);
					if online && let Some(peer) = a.map.get_mut(&other) {
						(peer.last_heard, peer.last_beat) = (now, now);
					}
					a.dial(&[0], OUR_ID, now);
					due_all(&mut a, now, NONCE);
				}
				a.address_book().get(&dialed).is_some()
			};
			assert!(!left_after_a_day(honest(1), evil(1), true));
			assert!(left_after_a_day(honest(1), evil(1), false));
			// A peer on our own network doesn't show the internet is there.
			let [near, nearer] = [2, 3].map(|n| public(10, 0, 0, n, 3737));
			assert!(left_after_a_day(honest(1), near, true));
			// But it does show our own network is.
			assert!(!left_after_a_day(nearer, near, true));
		}

		#[test]
		fn a_fixed_peer_with_no_room_is_asked_ever_less_often() {
			let now = Instant::now();
			let mut a = node(&[(honest(1), OUR_ID)], now);
			let mut asked = Vec::new();
			for s in 0..300 {
				let t = now + secs(s);
				let due = due_all(&mut a, t, NONCE);
				if due.iter().any(|d| matches!(d, Due::Hello { .. })) {
					asked.push(s);
					// It answers, and then refuses us.
					a.on_hello(honest(1), challenge(1), OUR_ID, NO_COOKIE, t);
					assert_eq!(a.on_reset(&honest(1), challenge(1), t), Ok(true));
				}
			}
			assert_eq!(asked, [0, 1, 3, 7, 15, 31, 63, 123, 183, 243]);
			// Once it takes us, and later drops us, it starts over.
			a.on_hello(honest(1), challenge(1), OUR_ID, NO_COOKIE, now + secs(300));
			a.settle(&honest(1), now + secs(300));
			let gone = now + secs(300) + DEAD_AFTER;
			due_all(&mut a, gone, NONCE);
			let next = due_all(&mut a, gone + secs(1), NONCE);
			assert!(matches!(next[..], [Due::Hello { .. }]));
		}

		#[test]
		fn a_peer_that_says_nothing_after_its_answer_is_given_up_on() {
			let now = Instant::now();
			let mut a = node(&[(honest(1), OUR_ID)], now);
			a.set_seeds(&[honest(2)]);
			a.dial_seeds(&[OUR_ID], now);
			a.address_book_mut().learned(honest(3), now);
			a.dial(&[0], OUR_ID, now).unwrap();
			for n in 1..=3 {
				a.on_hello(honest(n), challenge(1), OUR_ID, NO_COOKIE, now);
			}
			// Asked for addresses 3 times, 5 seconds apart, and 5 more.
			let gone = |due: Vec<Due>| {
				let gone = |d: &Due| matches!(d, Due::NotTaken { .. });
				due.iter().filter(|d| gone(d)).count()
			};
			for s in 0..15 {
				assert_eq!(gone(due_all(&mut a, now + secs(s), NONCE)), 0, "{s}");
			}
			assert_eq!(gone(due_all(&mut a, now + secs(15), NONCE)), 3);
			let c = a.stats.connections();
			assert_eq!((c.outbound, c.introducing, c.dialing), (0, 1, 0));
			assert_eq!((a.stats.accepted(), a.stats.seeds_active()), (0, 0));
			assert_eq!(a.address_book().get(&honest(3)).unwrap().attempts, 1);
			// The fixed peer is introduced to again.
			let next = due_all(&mut a, now + secs(16), NONCE);
			assert!(matches!(next[..], [Due::Hello { to, .. }] if to == honest(1)));
		}

		#[test]
		fn whatever_shows_a_peer_took_us_counts() {
			let now = Instant::now();
			let connect = || {
				let mut a = node(&[(honest(1), OUR_ID)], now);
				a.on_hello(honest(1), challenge(1), OUR_ID, NO_COOKIE, now);
				due_all(&mut a, now, NONCE);
				assert_eq!(a.stats.accepted(), 0);
				a
			};
			let mut out = [honest(1); MAX_PEERS];
			let p = &honest(1);
			let mut a = connect();
			let none = std::iter::empty();
			a.on_peers(p, challenge(1), ELSEWHERE, none, now).unwrap();
			assert_eq!(a.stats.accepted(), 1);
			let mut a = connect();
			a.on_get_peers(p, OUR_ID, &mut out, now).unwrap();
			assert_eq!(a.stats.accepted(), 1);
			let mut a = connect();
			a.on_announce(p, OUR_ID, [honest(1)].into_iter(), now)
				.unwrap();
			assert_eq!(a.stats.accepted(), 1);
			let mut a = connect();
			// (Its challenge is the bigger, so we ping.)
			due_all(&mut a, now + PING_AFTER - secs(24), NONCE);
			a.map.get_mut(p).unwrap().exchange = Exchange::NotAsked;
			due_all(&mut a, now + PING_AFTER, NONCE);
			a.on_pong(p, challenge(1), NONCE, now + PING_AFTER).unwrap();
			assert_eq!(a.stats.accepted(), 1);
			// Its PING, its challenge being the smaller.
			let mut a = node(&[(honest(1), OUR_ID)], now);
			a.on_hello(honest(1), [1; 16], OUR_ID, NO_COOKIE, now);
			assert_eq!(a.on_ping(p, OUR_ID, now), Ok(PingReply::Pong));
			assert_eq!(a.stats.accepted(), 1);
			assert!(a.address_book().get(p).unwrap().tried);
			// And it no longer does once it's gone.
			due_all(&mut a, now + DEAD_AFTER, NONCE);
			assert_eq!(a.stats.accepted(), 0);
		}

		#[test]
		fn a_restarting_peer_that_answered_is_not_asked_again_for_an_hour() {
			let now = Instant::now();
			let mut a = connected_to(&COLLUDERS[..1], now);
			report(&mut a, &COLLUDERS[..1], 0, ELSEWHERE, now);
			let asked = |a: &mut Peers, n, t| {
				a.map.get_mut(&COLLUDERS[0]).unwrap().last_heard = t;
				restart(a, COLLUDERS[0], challenge(n), t);
				let due = due_all(a, t, NONCE);
				due.iter().any(|d| matches!(d, Due::GetPeers { .. }))
			};
			assert!(!asked(&mut a, 1, now + secs(120)));
			assert!(!asked(&mut a, 2, now + REASK_GAP - secs(1)));
			assert!(asked(&mut a, 3, now + REASK_GAP + RESTART_GAP));
		}

		#[test]
		fn a_new_connection_earns_its_announcing_allowance() {
			let now = Instant::now();
			let mut a = node(&[], now);
			a.on_hello(evil(1), challenge(1), OUR_ID, Cookie::Echoed(true), now);
			let mut taken = |net, t| {
				let list = (0..10).map(|n| public(net, n, 1, 1, 3737));
				a.on_announce(&evil(1), OUR_ID, list, t)
					.map_or(0, |got| got.taken)
			};
			assert_eq!(taken(30, now), 2);
			assert_eq!(taken(31, now), 0);
			assert_eq!(taken(32, now + secs(100)), 10);
		}

		#[test]
		fn inbound_neighbours_do_not_stop_us_dialing_a_node() {
			let now = Instant::now();
			let mut a = node(&[], now);
			let [x, y, ..] = honest(1).ip().octets();
			connect_stranger(&mut a, public(x, y, 9, 9, 3737), now);
			a.address_book_mut().learned(honest(1), now);
			assert_eq!(a.dial(&[0], OUR_ID, now), Some(honest(1)));
		}

		#[test]
		fn local_networks_are_not_limited() {
			let now = Instant::now();
			let mut a = node(&[], now);
			for port in 1..=16 {
				let addr = SocketAddrV4::new(Ipv4Addr::LOCALHOST, port);
				assert!(a.address_book_mut().vouched(addr, now));
				assert!(a.address_book().get(&addr).unwrap().tried);
			}
			let every: Vec<u32> = (0..16).collect();
			let dialed = std::iter::from_fn(|| a.dial(&every, OUR_ID, now)).count();
			assert_eq!(dialed, 16);
		}

		#[test]
		fn one_ip_on_two_ports_is_not_two_peers_agreeing() {
			let now = Instant::now();
			// (Fixed peers, so this doesn't depend on whom the dialer picks.)
			let evils = [evil(1), evil(2)];
			let mut a = node(&evils.map(|e| (e, OUR_ID)), now);
			a.set_listener(SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 3737));
			a.address_book_mut().connected(honest(1), now);
			for e in evils {
				a.on_hello(e, challenge(1), OUR_ID, NO_COOKIE, now);
			}
			due_all(&mut a, now, NONCE);
			// Both say they see us at an honest node's address.
			for e in evils {
				a.on_peers(&e, challenge(1), honest(1), std::iter::empty(), now)
					.unwrap();
			}
			assert_eq!(a.our_address(), None);
			assert!(
				a.address_book().get(&honest(1)).is_some(),
				"the honest node was forgotten"
			);
		}

		#[test]
		fn one_ip_cannot_vouch_for_port_after_port() {
			let mut now = Instant::now();
			let mut a = node(&[], now);
			// Connect, vouch, answer our PING with a RESET (which frees the
			// inbound slot), and again from the next port.
			for port in 1..=20 {
				let addr = evil(port);
				a.on_hello(addr, challenge(1), OUR_ID, Cookie::Echoed(true), now);
				let _ = a.on_announce(&addr, OUR_ID, [addr].into_iter(), now);
				now += PING_AFTER;
				due_all(&mut a, now, NONCE);
				let _ = a.on_reset(&addr, challenge(1), now);
			}
			let tried = (1..=20)
				.filter(|&port| {
					let entry = a.address_book().get(&evil(port));
					entry.is_some_and(|e| e.tried)
				})
				.count();
			let most = DEFAULTS.max_inbound_per_ip;
			assert!(tried <= most, "{tried} tried addresses at one IP");
		}

		#[test]
		fn restarting_does_not_get_peers_after_peers_taken() {
			let start = Instant::now();
			let mut a = node(&[], start);
			a.address_book_mut().learned(evil(1), start);
			a.dial(&[0], OUR_ID, start).unwrap();
			a.on_hello(evil(1), challenge(0), OUR_ID, NO_COOKIE, start);
			// A dialed peer restarts every second for a minute, answering
			// each new GET_PEERS with a full PEERS of new addresses.
			for n in 0..60u16 {
				let now = start + secs(n.into());
				due_all(&mut a, now, NONCE);
				let [_, high] = n.to_be_bytes();
				let list = (0..MAX_PEERS as u8).map(|i| public(9, high, i, 1, 3737));
				let _ = a.on_peers(&evil(1), challenge(n), ELSEWHERE, list, now);
				restart(&mut a, evil(1), challenge(n + 1), now);
			}
			// A few real restarts in a minute may ask again; 60 may not.
			let learned = a.address_book().len() - 1;
			assert!(learned <= 3 * MAX_PEERS, "{learned} addresses in a minute");
		}

		#[test]
		fn a_reflected_introduction_does_not_lose_a_fixed_peer_for_good() {
			let now = Instant::now();
			let mut a = node(&[(honest(1), OUR_ID)], now);
			due_all(&mut a, now, NONCE);
			// Someone on the path sends our introduction back, once.
			a.on_hello(honest(1), OUR_ID, NO_ECHO, NO_COOKIE, now);
			let tried_again = (1..=3600)
				.flat_map(|s| due_all(&mut a, now + secs(s), NONCE))
				.any(|d| matches!(d, Due::Hello { to, .. } if to == honest(1)));
			assert!(tried_again, "not introduced to again within an hour");
		}

		#[test]
		fn a_reflected_introduction_does_not_lose_a_seed_for_good() {
			let now = Instant::now();
			let mut a = node(&[], now);
			a.set_seeds(&[honest(1)]);
			assert_eq!(a.dial_seeds(&[OUR_ID], now), 1);
			a.on_hello(honest(1), OUR_ID, NO_ECHO, NO_COOKIE, now);
			// (Not at once: a seed node really does dial itself.)
			let soon = now + SELF_DIAL_GAP - secs(1);
			assert_eq!(a.dial_seeds(&[OUR_ID], soon), 0);
			assert_eq!(a.dial_seeds(&[OUR_ID], now + SELF_DIAL_GAP), 1);
		}

		#[test]
		fn addresses_no_peer_can_have_are_refused() {
			// "This network", carrier NAT, benchmarking, reserved.
			for ip in ["0.1.2.3", "100.64.0.1", "198.18.0.1", "240.0.0.1"] {
				let addr = SocketAddrV4::new(ip.parse().unwrap(), 3737);
				assert!(!usable(addr, false), "{ip}, from a peer on the internet");
			}
		}

		/// Repeatable pseudo-random numbers (splitmix64), for `picks`.
		fn picks(seed: &mut u64) -> [u32; 16] {
			std::array::from_fn(|_| {
				*seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
				let z = (*seed ^ (*seed >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
				(z >> 32) as u32
			})
		}

		#[test]
		fn the_latest_vouches_do_not_win_most_dials() {
			let start = Instant::now();
			let mut a = node(&[], start);
			// 900 honest nodes, then 100 attackers (each with an IP address
			// of its own), an hour later: a tenth of the book.
			for n in 0..900u16 {
				a.address_book_mut().vouched(spread(n), start);
			}
			let now = start + secs(3600);
			for n in 0..100 {
				let addr = public(9, n, 1, 1, 3737);
				a.address_book_mut().vouched(addr, now);
			}
			let mut seed = 1;
			let attackers = (0..2000)
				.filter_map(|_| {
					let picks = picks(&mut seed);
					a.address_book_mut().pick(&picks, now, |_| false)
				})
				.filter(|addr| addr.ip().octets()[0] == 9)
				.count();
			// Three times their share leaves room for how it's picked.
			let percent = attackers / 20;
			assert!(percent <= 30, "{percent}% of dials to 10% of the book");
		}

		#[test]
		fn a_flood_of_untried_addresses_does_not_hide_the_tried_ones() {
			let now = Instant::now();
			let mut a = node(&[], now);
			let book = a.address_book_mut();
			for n in 0..1000u16 {
				book.vouched(spread(n), now);
			}
			for n in 0..MAX_ADDRESSES as u32 {
				let ip = Ipv4Addr::from_bits(0x0900_0000 + n);
				book.learned(SocketAddrV4::new(ip, 3737), now);
			}
			let mut seed = 1;
			let tried = (0..2000)
				.filter_map(|_| book.pick(&picks(&mut seed), now, |_| false))
				.filter(|addr| addr.ip().octets()[0] >= 20)
				.count();
			let shared_from: Vec<u32> = (0..2 * MAX_PEERS / 16 + 1)
				.flat_map(|_| picks(&mut seed))
				.collect();
			a.refresh_shared(&shared_from, now);
			let (percent, shared) = (tried / 20, a.shared().len());
			assert!(
				percent >= 40 && shared >= MAX_PEERS / 2,
				"{percent}% of dials to tried addresses, {shared} shared"
			);
		}

		#[test]
		fn neighbours_holding_connections_do_not_lock_a_node_out() {
			let now = Instant::now();
			let mut a = node(&[], now);
			// Four attackers in the victim's /16, two connections each.
			for n in 0..8 {
				let addr = public(203, 0, 113, 1 + n / 2, 1000 + u16::from(n));
				assert_eq!(
					connect_stranger(&mut a, addr, now).event,
					HelloEvent::Connected
				);
			}
			let later = now + secs(600);
			all_answer(&mut a, later);
			// One of theirs goes for it; who's from elsewhere, whoever's newest, doesn't.
			connect_stranger(&mut a, honest(1), now + secs(500));
			let victim = public(203, 0, 7, 7, 3737);
			let got = connect_stranger(&mut a, victim, later);
			assert_eq!(got.event, HelloEvent::Connected);
			assert_eq!(got.let_go.map(|gone| slash_16(*gone.ip())), Some([203, 0]));
			assert_eq!(a.inbound_counts.get(*victim.ip()), (1, 8));
			assert!(a.is_connected(&honest(1)) && a.is_connected(&victim));
		}

		#[test]
		fn local_addresses_are_not_told_to_the_internet() {
			let now = Instant::now();
			let mut a = node(&[], now);
			let stranger = public(203, 0, 113, 1, 3737);
			connect_stranger(&mut a, stranger, now);
			// A LAN peer advertises itself.
			connect_stranger(&mut a, B, now);
			a.on_announce(&B, B_ID, [B].into_iter(), now).unwrap();
			a.refresh_shared(&[], now);
			let mut out = [SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0); MAX_PEERS];
			let n = a.on_get_peers(&stranger, B_ID, &mut out, now).unwrap();
			assert!(!out[..n].contains(&B), "in a PEERS");
			let (mut batch, mut to) = (Vec::new(), Vec::new());
			a.take_announcements([0, 0], &mut batch, &mut to);
			let mut sent = [SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 0); MAX_ANNOUNCED];
			for (peer, _) in to {
				let n = addresses_for(peer, &batch, &mut sent);
				assert!(peer != stranger || !sent[..n].contains(&B), "announced");
			}
		}

		#[test]
		fn a_dead_address_is_not_news_again_once_forgotten() {
			let start = Instant::now();
			let mut a = node(&[], start);
			connect_stranger(&mut a, evil(1), start);
			let dead = public(9, 9, 9, 9, 53);
			let mut now = start;
			let announce = |a: &mut Peers, now| {
				let got = a.on_announce(&evil(1), B_ID, [dead].into_iter(), now);
				got.unwrap().new
			};
			assert_eq!(announce(&mut a, now), 1);
			// Nobody answers there: dialed 3 times, and forgotten.
			for _ in 0..3 {
				a.address_book_mut().attempted(&dead, now);
				a.address_book_mut().failed(&dead, now);
				now += secs(3600);
			}
			assert!(a.address_book().get(&dead).is_none());
			// Passed on and dialed all over again?
			assert_eq!(announce(&mut a, now), 0);
		}

		// Variants: other ways to the same holes, so a fix that only stops
		// the test above it doesn't pass for a whole one.

		/// A node connected out to `peers`, having asked each for addresses.
		/// (Fixed peers, so nothing depends on whom the dialer picks.)
		fn connected_to(peers: &[SocketAddrV4], now: Instant) -> Peers {
			let fixed: Vec<_> = peers.iter().map(|&p| (p, OUR_ID)).collect();
			let mut a = node(&fixed, now);
			a.set_listener(SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 3737));
			for &peer in peers {
				a.on_hello(peer, challenge(0), OUR_ID, NO_COOKIE, now);
			}
			due_all(&mut a, now, NONCE);
			a
		}

		/// Each of `peers`, last heard with challenge `id`, says it sees us
		/// at `seen`. Returns how often that changed our address.
		fn report(
			a: &mut Peers,
			peers: &[SocketAddrV4],
			id: u16,
			seen: SocketAddrV4,
			now: Instant,
		) -> usize {
			let mut changes = 0;
			for peer in peers {
				let taken = a.on_peers(peer, challenge(id), seen, std::iter::empty(), now);
				changes += usize::from(taken.is_ok_and(|t| t.our_address.is_some()));
			}
			changes
		}

		/// Two attackers that look unrelated: different /16s.
		const COLLUDERS: [SocketAddrV4; 2] = [
			SocketAddrV4::new(Ipv4Addr::new(11, 1, 1, 1), 3737),
			SocketAddrV4::new(Ipv4Addr::new(12, 1, 1, 1), 3737),
		];

		#[test]
		fn one_network_cannot_take_the_outbound_slots() {
			let now = Instant::now();
			let mut a = node(&[], now);
			// Not one IP address, but 16 in one /16.
			for n in 1..=16 {
				a.address_book_mut()
					.learned(public(203, 0, n, 1, 3737), now);
			}
			let every: Vec<u32> = (0..16).collect();
			let mut dialed = 0;
			while a.dial(&every, OUR_ID, now).is_some() {
				dialed += 1;
			}
			assert!(dialed <= 2, "{dialed} outbound connections to one /16");
		}

		#[test]
		fn one_ip_cannot_take_the_outbound_slots_as_anchors() {
			let now = Instant::now();
			let mut a = node(&[], now);
			// Anchors, from the peers file, skip the dialer's choosing.
			for port in 1..=16 {
				a.address_book_mut().connected(evil(port), now);
			}
			a.queue_anchors();
			let mut dialed = 0;
			while a.dial(&[], OUR_ID, now).is_some() {
				dialed += 1;
			}
			assert_eq!(dialed, 1, "anchors dialed at one IP");
		}

		#[test]
		fn colluding_peers_cannot_erase_an_honest_address() {
			let now = Instant::now();
			let mut a = connected_to(&COLLUDERS, now);
			a.address_book_mut().connected(honest(1), now);
			report(&mut a, &COLLUDERS, 0, honest(1), now);
			assert!(a.address_book().get(&honest(1)).is_some());
		}

		#[test]
		fn colluding_peers_cannot_erase_an_address_despite_external() {
			let now = Instant::now();
			let mut a = connected_to(&COLLUDERS, now);
			a.set_external(public(198, 51, 100, 1, 3737));
			a.address_book_mut().connected(honest(1), now);
			report(&mut a, &COLLUDERS, 0, honest(1), now);
			assert!(a.address_book().get(&honest(1)).is_some());
		}

		#[test]
		fn colluding_peers_cannot_disable_a_seed() {
			let now = Instant::now();
			let mut a = connected_to(&COLLUDERS, now);
			a.set_seeds(&[honest(1)]);
			report(&mut a, &COLLUDERS, 0, honest(1), now);
			assert_eq!(a.dial_seeds(&[OUR_ID], now), 1);
		}

		#[test]
		fn colluding_peers_cannot_keep_changing_our_address() {
			let start = Instant::now();
			let mut a = connected_to(&COLLUDERS, start);
			let mut changes = 0;
			for n in 0..60u16 {
				let now = start + secs(n.into());
				due_all(&mut a, now, NONCE);
				changes += report(&mut a, &COLLUDERS, n, honest(n as u8), now);
				for peer in COLLUDERS {
					restart(&mut a, peer, challenge(n + 1), now);
				}
			}
			// Each is a line in the main log, and an ANNOUNCE to every peer.
			assert!(changes <= 3, "our address changed {changes} times");
		}

		#[test]
		fn a_departed_peers_report_no_longer_counts() {
			let now = Instant::now();
			let mut a = connected_to(&COLLUDERS, now);
			report(&mut a, &COLLUDERS[..1], 0, honest(1), now);
			let later = now + PING_AFTER;
			due_all(&mut a, later, NONCE);
			a.on_reset(&COLLUDERS[0], challenge(0), later).unwrap();
			report(&mut a, &COLLUDERS[1..], 0, honest(1), later);
			assert_eq!(a.our_address(), None);
		}

		#[test]
		fn one_network_cannot_vouch_without_end() {
			let mut now = Instant::now();
			let mut a = node(&[], now);
			// 100 IP addresses of one /16, a few at a time.
			for n in 1..=100 {
				let addr = public(203, 0, n, 1, 3737);
				a.on_hello(addr, challenge(1), OUR_ID, Cookie::Echoed(true), now);
				let _ = a.on_announce(&addr, OUR_ID, [addr].into_iter(), now);
				now += PING_AFTER;
				due_all(&mut a, now, NONCE);
				let _ = a.on_reset(&addr, challenge(1), now);
			}
			let tried = a.address_book().became_tried();
			assert!(tried <= 32, "{tried} tried addresses in one /16");
		}

		#[test]
		fn reconnecting_does_not_refill_the_announcing_allowance() {
			let start = Instant::now();
			let mut now = start;
			let mut a = node(&[], now);
			let mut taken = 0;
			for n in 0..24 {
				let addr = evil(1 + u16::from(n));
				a.on_hello(addr, challenge(1), OUR_ID, Cookie::Echoed(true), now);
				let list = (0..10).map(|i| public(9, n, i, 1, 3737));
				if let Ok(got) = a.on_announce(&addr, OUR_ID, list, now) {
					taken += got.taken;
				}
				now += PING_AFTER;
				due_all(&mut a, now, NONCE);
				let _ = a.on_reset(&addr, challenge(1), now);
			}
			// One connection staying on is allowed 10, then 1 in 10 seconds.
			let allowed = 10 + (now - start).as_secs() as usize / 10;
			assert!(taken <= allowed, "{taken} taken, {allowed} allowed");
		}

		#[test]
		fn a_reflected_answer_does_not_lose_a_fixed_peer_for_good() {
			let now = Instant::now();
			let mut a = node(&[(honest(1), OUR_ID)], now);
			due_all(&mut a, now, NONCE);
			// Shaped like an answer this time: our challenge as its echo too.
			a.on_hello(honest(1), OUR_ID, OUR_ID, NO_COOKIE, now);
			let tried_again = (1..=3600)
				.flat_map(|s| due_all(&mut a, now + secs(s), NONCE))
				.any(|d| matches!(d, Due::Hello { to, .. } if to == honest(1)));
			assert!(tried_again, "not introduced to again within an hour");
		}

		#[test]
		fn a_reflected_introduction_does_not_ban_a_dialed_address() {
			let now = Instant::now();
			let mut a = node(&[], now);
			a.address_book_mut().connected(honest(1), now);
			let now = now + secs(3600);
			assert_eq!(a.dial(&[0], OUR_ID, now), Some(honest(1)));
			a.on_hello(honest(1), OUR_ID, NO_ECHO, NO_COOKIE, now);
			let day = now + secs(24 * 3600);
			a.address_book_mut().learned(honest(1), day);
			assert_eq!(a.dial(&[0], OUR_ID, day), Some(honest(1)));
		}

		#[test]
		fn peers_claiming_to_be_us_leave_room_for_our_real_address() {
			let now = Instant::now();
			let mut a = node(&[], now);
			// Dialed, each sends our introduction back.
			let every: Vec<u32> = (0..16).collect();
			for n in 1..=8 {
				a.address_book_mut().learned(honest(n), now);
				let addr = a.dial(&every, OUR_ID, now).unwrap();
				a.on_hello(addr, OUR_ID, NO_ECHO, NO_COOKIE, now);
			}
			let ours = public(198, 51, 100, 1, 3737);
			a.add_own_address(ours);
			a.address_book_mut().learned(ours, now);
			assert_eq!(a.dial(&every, OUR_ID, now), None, "dialed ourselves");
		}

		#[test]
		fn our_address_cannot_be_one_no_peer_can_have() {
			let now = Instant::now();
			for ip in ["224.0.0.1", "255.255.255.255", "127.0.0.1", "10.0.0.1"] {
				let mut a = connected_to(&COLLUDERS, now);
				let seen = SocketAddrV4::new(ip.parse().unwrap(), 3737);
				report(&mut a, &COLLUDERS, 0, seen, now);
				assert_eq!(a.our_address(), None, "from peers on the internet");
			}
		}

		/// The share of dials, in percent, that go to addresses in 9.0.0.0/8.
		fn attackers_share(a: &mut Peers, now: Instant) -> usize {
			let mut seed = 1;
			let dials = (0..2000)
				.filter_map(|_| {
					let picks = picks(&mut seed);
					a.address_book_mut().pick(&picks, now, |_| false)
				})
				.filter(|addr| addr.ip().octets()[0] == 9);
			dials.count() / 20
		}

		#[test]
		fn the_latest_untried_addresses_do_not_win_most_dials() {
			let start = Instant::now();
			let mut a = node(&[], start);
			let now = start + secs(3600);
			for n in 0..1000u16 {
				let [high, low] = n.to_be_bytes();
				let (net, at) = if n < 900 {
					(20 + high, start)
				} else {
					(9, now)
				};
				let addr = public(net, low, 1, 1, 3737);
				a.address_book_mut().learned(addr, at);
			}
			let percent = attackers_share(&mut a, now);
			assert!(percent <= 30, "{percent}% of dials to 10% of the book");
		}

		#[test]
		fn an_outage_does_not_hand_the_dialer_to_new_addresses() {
			let start = Instant::now();
			let mut a = node(&[], start);
			// Every honest node was unreachable once; the attackers came
			// after.
			for n in 0..1000u16 {
				let [high, low] = n.to_be_bytes();
				let net = if n < 900 { 20 + high } else { 9 };
				let addr = public(net, low, 1, 1, 3737);
				a.address_book_mut().vouched(addr, start);
				if n < 900 {
					a.address_book_mut().failed(&addr, start);
				}
			}
			let percent = attackers_share(&mut a, start + secs(3600));
			assert!(percent <= 30, "{percent}% of dials to 10% of the book");
		}

		#[test]
		fn a_flooded_announcement_queue_does_not_drop_an_honest_node() {
			let now = Instant::now();
			let mut a = node(&[], now);
			// 7 attackers fill the queue of 64 with made-up addresses.
			for n in 0..7 {
				let addr = public(9, n, 1, 1, 3737);
				connect_stranger(&mut a, addr, now);
				let list = (0..10).map(|i| public(9, 100 + n, i, 1, 3737));
				let later = now + secs(100);
				let got = a.on_announce(&addr, B_ID, list, later).unwrap();
				assert_eq!(got.taken, 10);
			}
			assert_eq!(a.announce.len(), ANNOUNCE_QUEUE);
			// An honest node advertises itself.
			connect_stranger(&mut a, honest(1), now);
			a.on_announce(&honest(1), B_ID, [honest(1)].into_iter(), now)
				.unwrap();
			assert!(a.announce.contains(&(honest(1), honest(1))));
		}

		#[test]
		fn an_address_that_never_took_us_as_a_peer_is_not_shared() {
			let now = Instant::now();
			let mut a = node(&[], now);
			a.address_book_mut().learned(honest(1), now);
			a.dial(&[0], OUR_ID, now).unwrap();
			// It answers our introduction, as a full node does, and no more.
			a.on_hello(honest(1), challenge(1), OUR_ID, NO_COOKIE, now);
			a.refresh_shared(&[], now);
			assert_eq!(a.shared(), []);
		}

		#[test]
		fn someone_behind_the_same_nat_does_not_lock_a_node_out() {
			let now = Instant::now();
			let mut a = node(&[], now);
			for port in 1..=2 {
				connect_stranger(&mut a, evil(port), now);
			}
			// The victim shares the attacker's public IP address.
			let later = now + secs(600);
			all_answer(&mut a, later);
			// (Who shares its /16 isn't of its IP.)
			let neighbour = public(203, 0, 7, 7, 3737);
			connect_stranger(&mut a, neighbour, now + secs(500));
			let got = connect_stranger(&mut a, evil(3737), later);
			assert_eq!(got.event, HelloEvent::Connected);
			assert!([1, 2].map(evil).contains(&got.let_go.unwrap()));
			assert_eq!(a.inbound_counts.get(*evil(1).ip()), (2, 3));
		}

		#[test]
		fn full_inbound_slots_do_not_lock_everyone_out() {
			let now = Instant::now();
			let mut a = node(&[], now);
			for n in 0..DEFAULTS.max_inbound() as u8 {
				connect_stranger(&mut a, public(9, n, 1, 1, 3737), now);
			}
			let later = now + secs(600);
			all_answer(&mut a, later);
			let got = connect_stranger(&mut a, honest(1), later);
			assert_eq!(got.event, HelloEvent::Connected);
			// It took the place of one of them, which is told so.
			let gone = got.let_go.unwrap();
			assert!(!a.is_connected(&gone) && a.is_connected(&honest(1)));
			assert_eq!(a.stats.connections().inbound, DEFAULTS.max_inbound());
			let told = due_all(&mut a, later, NONCE);
			assert_eq!(told[0], Due::Goodbye { to: gone, id: A_ID });
			let byes = told.iter().filter(|due| matches!(due, Due::Goodbye { .. }));
			assert_eq!(byes.count(), 1);
		}

		/// Someone with addresses in as many networks as he likes connects from one after
		/// the other, for a day, and all of them stay as long as they may. Who was here
		/// before stays; and so does who came meanwhile and gives us blocks, or payments, or
		/// is nearest.
		#[test]
		fn someone_with_many_addresses_pushes_out_only_himself() {
			let start = Instant::now();
			let mut a = node(&[], start);
			let before: Vec<_> = (1..=100).map(honest).collect();
			for &addr in &before {
				connect_stranger(&mut a, addr, start);
			}
			let (miner, payer, near) = (honest(200), honest(201), honest(202));
			let mut count = 0;
			for minute in 1..=24 * 60 {
				let now = start + secs(60 * minute);
				all_answer(&mut a, now);
				for _ in 0..8 {
					let got = connect_stranger(&mut a, spread(count), now);
					let room = count < 140 || got.let_go.is_some();
					assert!(got.event == HelloEvent::Connected && room, "{minute}");
					count += 1;
				}
				if minute == 600 {
					for addr in [miner, payer, near] {
						assert_eq!(
							connect_stranger(&mut a, addr, now).event,
							HelloEvent::Connected
						);
					}
					// It answers a PING in 5 ms.
					let (nonce, at) = ([7; NONCE_SIZE], now);
					let peer = a.map.get_mut(&near).unwrap();
					peer.waiting_ping = Some(SentPing { at, nonce });
					let id = peer.their_id;
					let rtt = Duration::from_millis(5);
					assert_eq!(a.on_pong(&near, id, nonce, now + rtt), Ok(rtt));
				}
				if minute >= 600 && minute % 5 == 0 {
					a.gave(&miner, Gave::Block, now);
					a.gave(&payer, Gave::Payment, now);
				}
				assert!(a.stats.connections().inbound <= DEFAULTS.max_inbound());
			}
			assert_eq!(a.stats.connections().inbound, DEFAULTS.max_inbound());
			assert!(before.iter().all(|addr| a.is_connected(addr)));
			assert!(a.is_connected(&miner), "who gives blocks");
			assert!(a.is_connected(&payer), "who gives payments");
			assert!(a.is_connected(&near), "who's nearest");
			let gave = |addr| {
				let peer = &a.map[addr];
				(peer.gave_block.is_some(), peer.gave_payment.is_some())
			};
			assert_eq!((gave(&miner), gave(&payer)), ((true, false), (false, true)));
			assert_eq!(gave(&near), (false, false));
		}

		/// Who's been let go may come again at once, from another port; but whoever came
		/// stays a minute at least. So one host can't have us let go and take on peers as
		/// fast as it can connect.
		#[test]
		fn one_host_makes_room_for_itself_once_a_minute() {
			let start = Instant::now();
			let mut a = node(&[], start);
			let mut took = 0;
			for second in 0..600 {
				let now = start + secs(second);
				all_answer(&mut a, now);
				for n in 0..10 {
					let got = connect_stranger(&mut a, evil(1 + 10 * second as u16 + n), now);
					took += u32::from(got.event == HelloEvent::Connected);
				}
			}
			assert!((10..=20).contains(&took), "{took}");
		}

		/// A peer that vanished keeps its place only as long as nobody needs it, if it was
		/// here first, and gave blocks, too.
		#[test]
		fn who_vanished_makes_room_first() {
			let now = Instant::now();
			let mut a = node(&[], now);
			for n in 0..DEFAULTS.max_inbound() as u8 {
				connect_stranger(&mut a, public(9, n, 1, 1, 3737), now + secs(u64::from(n)));
			}
			let vanished = public(9, 0, 1, 1, 3737);
			a.gave(&vanished, Gave::Block, now);
			let later = now + secs(600);
			all_answer(&mut a, later);
			a.map.get_mut(&vanished).unwrap().last_beat = later - secs(90);
			let got = connect_stranger(&mut a, honest(1), later);
			assert_eq!(got.let_go, Some(vanished));
		}

		/// Who pings us, answers our `PING` or restarts is there. Who's only heard of, which
		/// anyone can see to who knows its address, may have vanished.
		#[test]
		fn a_ping_an_answer_and_a_restart_keep_a_place() {
			let now = Instant::now();
			let limits = Limits {
				max_peers: 4,
				max_outbound: 0,
				..DEFAULTS
			};
			let mut a = Peers::new(limits, [].into_iter(), now, &Arc::default());
			let [pings, answers, restarts, vanished] = [1, 2, 3, 4].map(honest);
			for (n, addr) in [pings, answers, restarts, vanished].into_iter().enumerate() {
				connect_stranger(&mut a, addr, now + secs(n as u64));
			}
			let later = now + secs(100);
			assert_eq!(a.on_ping(&pings, B_ID, later), Ok(PingReply::Pong));
			let (at, nonce) = (later, [7; NONCE_SIZE]);
			a.map.get_mut(&answers).unwrap().waiting_ping = Some(SentPing { at, nonce });
			assert!(a.on_pong(&answers, A_ID, nonce, later).is_ok());
			a.on_hello(restarts, [9; 16], NO_ECHO, NO_COOKIE, later);
			let got = a.on_hello(restarts, [9; 16], B_ID, NO_COOKIE, later);
			assert_eq!(got.event, HelloEvent::Restarted { log: true });
			a.map.get_mut(&vanished).unwrap().last_heard = later;
			let got = connect_stranger(&mut a, honest(5), later);
			assert_eq!(got.let_go, Some(vanished));
		}

		/// Of an IP's few places one is safe for blocks, and not as many as of all: or an IP
		/// that gave some would keep them all, and the next node there have none.
		#[test]
		fn few_of_an_ips_places_are_safe() {
			let now = Instant::now();
			let mut a = node(&[], now);
			let most = DEFAULTS.max_inbound_per_ip as u16;
			for port in 1..=most {
				connect_stranger(&mut a, evil(port), now);
				a.gave(&evil(port), Gave::Block, now + secs(u64::from(port)));
			}
			let got = connect_stranger(&mut a, evil(most + 1), now + secs(60));
			assert_eq!(got.event, HelloEvent::Connected);
			assert!(a.is_connected(&evil(most)), "who gave the last");
		}

		/// Peers we dialed, and fixed ones, have places of their own: nobody's let go for a
		/// stranger but another stranger.
		#[test]
		fn only_who_came_by_himself_is_let_go() {
			let now = Instant::now();
			let limits = Limits {
				max_peers: 4,
				max_outbound: 2,
				..DEFAULTS
			};
			let fixed = public(9, 1, 1, 1, 3737);
			let mut a = Peers::new(limits, [(fixed, OUR_ID)].into_iter(), now, &Arc::default());
			a.on_hello(fixed, challenge(1), OUR_ID, NO_COOKIE, now);
			a.address_book_mut().learned(honest(9), now);
			a.dial(&[0], OUR_ID, now).unwrap();
			a.on_hello(honest(9), challenge(1), OUR_ID, NO_COOKIE, now);
			for addr in [honest(9), fixed] {
				a.settle(&addr, now);
				assert!(a.is_connected(&addr));
			}
			for n in 1..=5 {
				let now = now + secs(600 * u64::from(n));
				connect_stranger(&mut a, honest(n), now);
				all_answer(&mut a, now);
				assert!(a.is_connected(&honest(n)));
				assert!(a.is_connected(&fixed) && a.is_connected(&honest(9)));
			}
			assert_eq!(a.stats.connections().inbound, 2);
		}

		/// Who's let go by a node that's full isn't back at once: it dials others first.
		#[test]
		fn who_was_let_go_goes_elsewhere() {
			let now = Instant::now();
			let mut a = node(&[], now);
			a.address_book_mut().learned(honest(1), now);
			a.dial(&[0], OUR_ID, now).unwrap();
			a.on_hello(honest(1), challenge(1), OUR_ID, NO_COOKIE, now);
			a.settle(&honest(1), now);
			let later = now + secs(600);
			assert_eq!(a.on_goodbye(&honest(1), OUR_ID, later), Ok(false));
			assert_eq!(a.stats.accepted(), 0);
			let entry = a.address_book().get(&honest(1)).unwrap();
			assert!(!entry.anchor && entry.tried && entry.attempts == 1);
			let (soon, then) = (later + secs(599), later + secs(600));
			assert_eq!(a.dial(&[0], OUR_ID, soon), None);
			assert_eq!(a.dial(&[0], OUR_ID, then), Some(honest(1)));
		}

		/// If nobody is found who could go, nobody's looked for again for a second: not for
		/// that IP, or network, or anybody if it's all places; but for others.
		#[test]
		fn who_could_go_is_looked_for_once_a_second() {
			let now = Instant::now();
			let (ip, net) = (public(203, 0, 1, 1, 99), public(203, 0, 77, 1, 99));
			let another = public(203, 0, 2, 1, 99);
			// (By chance two of them may be held for one, as there are only 64 places for who
			// was looked for. Then one waits a second more than it has to. Not here.)
			let apart = |a: &Peers| {
				let places = [(ip, Full::Ip), (net, Full::Net), (another, Full::Ip)];
				let [x, y, z] = places.map(|(addr, full)| a.no_room_at(*addr.ip(), full));
				x != y && y != z && z != x
			};
			let mut a = (0..1_000).map(|_| node(&[], now)).find(apart).unwrap();
			let looked = |a: &mut Peers, addr: SocketAddrV4, now: Instant| {
				a.rivals.clear();
				let got = connect_stranger(a, addr, now);
				assert_eq!(got.let_go, None);
				!a.rivals.is_empty()
			};
			for n in 0..8 {
				connect_stranger(&mut a, public(203, 0, n / 2, 1, u16::from(n)), now);
			}
			assert!(looked(&mut a, ip, now) && looked(&mut a, net, now));
			assert!(!looked(&mut a, ip, now + Duration::from_millis(999)));
			assert!(!looked(&mut a, net, now + Duration::from_millis(999)));
			assert!(looked(&mut a, ip, now + secs(1)) && looked(&mut a, net, now + secs(1)));
			assert!(looked(&mut a, another, now + secs(1)));
			// One that came in the place of another is no reason to wait.
			let later = now + secs(70);
			for port in [99, 98] {
				let addr = public(203, 0, 1, 1, port);
				assert!(connect_stranger(&mut a, addr, later).let_go.is_some());
			}
		}

		/// However fast a peer sends what other threads are to do, they get no more of it
		/// than they can take beside all else: 512 at once, and then 20,000 a second.
		#[test]
		fn a_peer_has_so_many_messages_passed_on() {
			let now = Instant::now();
			let mut a = node(&[], now);
			let (flooder, other) = (honest(1), honest(2));
			for addr in [flooder, other] {
				connect_stranger(&mut a, addr, now);
			}
			let ours = Some(a.our_id(&flooder).unwrap());
			let over = Err("over its allowance");
			// Others can't use it up, nor those it didn't prove it sent.
			for _ in 0..1_000 {
				assert!(a.on_message(&flooder, Some([7; 16]), now).is_err());
			}
			for _ in 0..512 {
				assert_eq!(a.on_message(&flooder, ours, now), Ok(()));
			}
			assert_eq!(a.on_message(&flooder, ours, now), over);
			// What answers asks isn't counted; and the others have their own.
			assert_eq!(a.on_message(&flooder, None, now), Ok(()));
			assert_eq!(
				a.on_message(&other, Some(a.our_id(&other).unwrap()), now),
				Ok(())
			);
			// 100,000 a second, for a second.
			let passed = (1..=100_000).filter(|n| {
				let now = now + Duration::from_micros(10) * *n;
				a.on_message(&flooder, ours, now).is_ok()
			});
			assert_eq!(passed.count(), 20_000);
			// After a pause it has all it may have at once again, and no more.
			let later = now + secs(60);
			let passed = (0..1_000).filter(|_| a.on_message(&flooder, ours, later).is_ok());
			assert_eq!(passed.count(), 512);
			assert_eq!(a.on_message(&honest(3), ours, now), Err("not connected"));
		}

		#[test]
		fn letting_go_allocates_nothing() {
			let now = Instant::now();
			let mut a = node(&[], now);
			for n in 0..DEFAULTS.max_inbound() as u8 {
				connect_stranger(&mut a, public(9, n, 1, 1, 3737), now);
			}
			let later = now + secs(600);
			let strangers: Vec<_> = (1..=50).map(honest).collect();
			let allocated = allocations_during(|| {
				for &addr in &strangers {
					let got = connect_stranger(&mut a, addr, later);
					assert!(got.let_go.is_some());
				}
			});
			assert_eq!(allocated, 0);
		}

		#[test]
		fn a_peer_that_never_answers_a_ping_does_not_keep_its_slot() {
			let start = Instant::now();
			let mut a = node(&[], start);
			a.on_hello(evil(1), challenge(1), OUR_ID, Cookie::Echoed(true), start);
			// 3 hours of PINGs, not one PONG; just an ANNOUNCE every 19
			// minutes.
			for minute in 1..=180 {
				let now = start + secs(60 * minute);
				due_all(&mut a, now, NONCE);
				if minute % 19 == 0 {
					let _ = a.on_announce(&evil(1), OUR_ID, [evil(1)].into_iter(), now);
				}
			}
			assert!(!a.is_connected(&evil(1)), "still connected");
		}

		#[test]
		fn local_addresses_are_not_announced_to_the_internet() {
			let now = Instant::now();
			let mut a = node(&[], now);
			let stranger = public(203, 0, 113, 1, 3737);
			connect_stranger(&mut a, stranger, now);
			connect_stranger(&mut a, B, now);
			// A LAN peer passes on another LAN address.
			a.on_announce(&B, B_ID, [C].into_iter(), now).unwrap();
			let (mut batch, mut to) = (Vec::new(), Vec::new());
			a.take_announcements([0, 0], &mut batch, &mut to);
			let mut sent = [C; MAX_ANNOUNCED];
			let told = to
				.iter()
				.any(|&(peer, _)| peer == stranger && addresses_for(peer, &batch, &mut sent) > 0);
			assert!(!told);
		}

		#[test]
		fn our_lan_address_is_not_advertised_to_the_internet() {
			let now = Instant::now();
			let mut a = connected_to(&[B, C, honest(1)], now);
			// Two LAN peers see us at our LAN address, on our own port.
			let lan = SocketAddrV4::new(Ipv4Addr::new(10, 0, 0, 9), 3737);
			report(&mut a, &[B, C], 0, lan, now);
			let told = due_all(&mut a, now, NONCE)
				.iter()
				.any(|d| matches!(d, Due::Advertise { to, .. } if *to == honest(1)));
			assert!(!told);
		}

		#[test]
		fn made_up_ports_do_not_aim_the_dialer_at_one_machine() {
			let start = Instant::now();
			let mut a = node(&[], start);
			// A victim that isn't a node, listed on 1,000 ports.
			for port in 1..=1000 {
				a.address_book_mut().learned(evil(port), start);
			}
			let (mut seed, mut sent) = (1, 0);
			for s in 0..600 {
				let now = start + secs(s);
				while a.dial(&picks(&mut seed), OUR_ID, now).is_some() {}
				let hellos = due_all(&mut a, now, NONCE);
				sent += hellos
					.iter()
					.filter(|d| matches!(d, Due::Hello { .. }))
					.count();
			}
			assert!(sent <= 100, "{sent} packets to one machine in 10 minutes");
		}

		#[test]
		fn restarting_does_not_bring_get_peers_without_end() {
			let start = Instant::now();
			let mut a = connected_to(&COLLUDERS[..1], start);
			let mut asked = 0;
			for n in 1..=60u16 {
				let now = start + secs(n.into());
				restart(&mut a, COLLUDERS[0], challenge(n), now);
				asked += due_all(&mut a, now, NONCE)
					.iter()
					.filter(|d| matches!(d, Due::GetPeers { .. }))
					.count();
			}
			// Two small HELLOs bring a 1,400-byte GET_PEERS each time.
			assert!(asked <= 10, "{asked} GET_PEERS in a minute");
		}
	}

	/// Random peers, honest and not, against the table: every message, valid
	/// and forged, with time jumping ahead, and the timer's jobs. After every
	/// step, everything the table and the book keep count of must agree with
	/// a recount, and every limit must hold.
	mod fuzzing {
		use super::*;
		use crate::packet::{self, Header, MAX_PACKET_SIZE, Type};
		use crate::test_support::{FuzzRng, fuzz};

		/// One of a few dozen addresses, of every sort, so they keep meeting.
		fn any_addr(r: &mut FuzzRng) -> SocketAddrV4 {
			let ip = match r.below(6) {
				0 => [10, 0, 0, 1 + r.below(3) as u8],
				1 => [127, 0, 0, 1],
				2 => [100, 64, 0, 1],
				3 => [20, r.below(12) as u8, 1, 1],
				_ => [
					30 + r.below(12) as u8,
					r.below(3) as u8,
					1,
					r.below(3) as u8,
				],
			};
			SocketAddrV4::new(ip.into(), 1 + r.below(3) as u16)
		}

		fn any_id(r: &mut FuzzRng) -> [u8; 16] {
			let mut id = [1; 16];
			id[..8].copy_from_slice(&r.next().to_le_bytes());
			id
		}

		fn any_picks(r: &mut FuzzRng, most: usize) -> Vec<u32> {
			(0..r.below(most + 1)).map(|_| r.next() as u32).collect()
		}

		fn check(p: &Peers) {
			let count = |f: &dyn Fn(&Peer) -> bool| p.map.values().filter(|&x| f(x)).count();
			let on = |x: &Peer| x.state == State::Connected;
			let c = p.stats.connections();
			assert_eq!(c.inbound, count(&|x| x.kind == Kind::Inbound));
			assert_eq!(c.outbound, count(&|x| on(x) && x.kind.outbound()));
			assert_eq!(c.introducing, count(&|x| !on(x) && x.kind == Kind::Fixed));
			let dials = |x: &Peer| !on(x) && matches!(x.kind, Kind::Dialed | Kind::Seed);
			assert_eq!(c.dialing, count(&dials));
			let ours = |x: &Peer| x.accepted && matches!(x.kind, Kind::Fixed | Kind::Dialed);
			assert_eq!(p.stats.accepted(), count(&ours));
			assert_eq!(p.stats.seeds_active(), count(&|x| x.kind == Kind::Seed));
			let seeds = count(&|x| on(x) && x.kind == Kind::Seed);
			assert_eq!(p.stats.seeds_connected(), seeds);
			assert!(c.inbound <= p.limits.max_inbound());
			assert!(c.outbound <= p.limits.max_outbound);
			assert!(p.map.len() <= p.max_entries);
			// Per network: the inbound counts and limits, and one dial each.
			let (mut per_ip, mut per_16) = (HashMap::new(), HashMap::new());
			let mut dialed = Vec::new();
			for (addr, peer) in p.map.iter().filter(|(a, _)| !is_local(*a.ip())) {
				let net = slash_16(*addr.ip());
				match peer.kind {
					Kind::Inbound => {
						*per_ip.entry(*addr.ip()).or_insert(0) += 1;
						*per_16.entry(net).or_insert(0) += 1;
					}
					Kind::Dialed => {
						assert!(!dialed.contains(&net), "two dialed in {net:?}");
						dialed.push(net);
					}
					_ => {}
				}
			}
			assert_eq!(p.inbound_counts.per_ip, per_ip);
			assert_eq!(p.inbound_counts.per_16, per_16);
			let within = |n: &u32, limit| *n as usize <= limit;
			assert!(
				per_ip
					.values()
					.all(|n| within(n, p.limits.max_inbound_per_ip))
			);
			assert!(
				per_16
					.values()
					.all(|n| within(n, p.limits.max_inbound_per_16))
			);
			// The fixed-size lists.
			assert!(p.announce.len() <= ANNOUNCE_QUEUE);
			assert_eq!(p.stats.queued_announcements(), p.announce.len());
			assert!(p.observations.len() <= MAX_OBSERVATIONS);
			assert!(p.shared.len() <= MAX_PEERS);
			let mut never = p.seeds.iter().chain(&p.own);
			assert!(never.all(|addr| p.book.get(addr).is_none()));
			p.book.check();
		}

		/// A table with random limits, fixed peers and seeds.
		fn any_table(r: &mut FuzzRng, now: Instant) -> Peers {
			let limits = Limits {
				max_peers: 8 + r.below(8),
				max_outbound: 1 + r.below(6),
				max_inbound_per_ip: 2,
				max_inbound_per_16: 3,
				enough_peers: 3,
			};
			let mut fixed: Vec<_> = (0..r.below(4)).map(|_| (any_addr(r), any_id(r))).collect();
			fixed.sort();
			fixed.dedup_by_key(|f| f.0);
			let mut p = Peers::new(limits, fixed.into_iter(), now, &Arc::default());
			p.book = AddressBook::new(4 + r.below(20), now);
			p.set_listener(SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 2));
			let external = any_addr(r);
			if r.one_in(4) && !p.map.contains_key(&external) {
				p.set_external(external);
			}
			let seeds: Vec<_> = (0..r.below(4)).map(|_| any_addr(r)).collect();
			p.set_seeds(&seeds);
			p
		}

		/// How many were let go for a stranger.
		fn round(seed: u64, steps: usize) -> usize {
			let mut let_go = 0;
			let mut r = FuzzRng::new(seed);
			let mut now = Instant::now();
			let mut p = any_table(&mut r, now);
			let mut due = Vec::with_capacity(p.max_due());
			// In half of them peers stay, so the table is full; in the others it's hardly
			// ever, as they're gone again so soon.
			let busy = r.one_in(2);
			for _ in 0..steps {
				now += match r.below(40) {
					0 if busy => secs(r.next() % 100),
					0 => Duration::from_secs(r.next() % 100_000),
					1..=5 => secs(r.next() % 30),
					6..=20 => Duration::from_millis(r.next() % 1500),
					_ => Duration::ZERO,
				};
				let_go += usize::from(step(&mut p, (&mut r, busy), now, &mut due));
				check(&p);
			}
			p.book.check_networks();
			let_go
		}

		/// A HELLO. Whether someone was let go for who sent it: who is makes room for one
		/// stranger, and never is one we dialed, nor who just came.
		fn says_hello(
			p: &mut Peers,
			from: SocketAddrV4,
			(id, echo, cookie): ([u8; 16], [u8; 16], Cookie),
			now: Instant,
		) -> bool {
			let was: Vec<_> = (p.map.iter())
				.map(|(addr, x)| (*addr, x.kind, x.since, x.last_beat))
				.collect();
			let inbound = p.stats.connections().inbound;
			let got = p.on_hello(from, id, echo, cookie, now);
			let Some(gone) = got.let_go else {
				return false;
			};
			let (_, kind, since, beat) = *was.iter().find(|was| was.0 == gone).unwrap();
			assert_eq!((got.event, kind), (HelloEvent::Connected, Kind::Inbound));
			assert!(now - since >= evict::LEAST_STAY || now - beat >= evict::SILENT_AFTER);
			assert!(!p.map.contains_key(&gone) && p.map.contains_key(&from));
			assert_eq!(p.stats.connections().inbound, inbound);
			true
		}

		/// One message, or one of the timer's jobs. Whether someone was let go for a
		/// stranger.
		fn step(
			p: &mut Peers,
			(r, busy): (&mut FuzzRng, bool),
			now: Instant,
			due: &mut Vec<Due>,
		) -> bool {
			let mut let_go = false;
			let mut buf = [0u8; MAX_PACKET_SIZE];
			// Mostly from an address in the table, and mostly with what that
			// peer would know.
			let mut known: Vec<_> = p.map.keys().copied().collect();
			known.sort();
			let from = if known.is_empty() || r.one_in(3) {
				any_addr(r)
			} else {
				known[r.below(known.len())]
			};
			// (Who's not in it comes more often, if it's to be full.)
			if busy && r.one_in(4) {
				let (from, id) = (any_addr(r), any_id(r));
				return says_hello(p, from, (id, [7; 16], Cookie::Echoed(true)), now);
			}
			let entry = p.map.get(&from);
			let (ours, theirs) = entry.map_or(([7; 16], [8; 16]), |x| (x.our_id, x.their_id));
			let nonce = entry
				.and_then(|x| x.waiting_ping)
				.map_or([0; 8], |w| w.nonce);
			let some_id = |r: &mut FuzzRng| match r.below(8) {
				0 => any_id(r),
				1 => NO_ECHO,
				2 | 3 => theirs,
				_ => ours,
			};
			match r.below(20) {
				0..=4 => {
					let id = if r.one_in(3) { some_id(r) } else { any_id(r) };
					let echo = if r.one_in(2) { NO_ECHO } else { some_id(r) };
					let cookie = if echo == NO_ECHO {
						Cookie::Answer([7; 16])
					} else {
						Cookie::Echoed(!r.one_in(4))
					};
					let_go = says_hello(p, from, (id, echo, cookie), now);
				}
				5 if r.one_in(3) => {
					let what = [Gave::Block, Gave::Payment][r.below(2)];
					p.gave(&from, what, now);
				}
				5 => drop(p.on_ping(&from, some_id(r), now)),
				6 => drop(p.on_pong(&from, theirs, nonce, now)),
				7 if busy && !r.one_in(20) => all_answer(p, now),
				7 => drop(p.on_reset(&from, theirs, now)),
				8 => {
					let mut out = [from; MAX_PEERS];
					let _ = p.on_get_peers(&from, ours, &mut out, now);
				}
				9 | 10 => {
					let list: Vec<_> = (0..r.below(12)).map(|_| any_addr(r)).collect();
					let mut len = packet::peers(theirs, any_addr(r), &list, &mut buf);
					if r.one_in(5) {
						buf[r.below(len)] ^= r.next() as u8;
						len = r.below(len + 1);
					}
					if let Ok(header) = Header::parse(&buf[..len])
						&& header.kind == Type::Peers
						&& let Some((seen, addrs)) = packet::peers_payload(&buf[..len])
					{
						let _ = p.on_peers(&from, header.id, seen, addrs, now);
					}
				}
				11..=13 => {
					let own = |r: &mut FuzzRng| if r.one_in(3) { from } else { any_addr(r) };
					let list: Vec<_> = (0..r.below(12)).map(|_| own(r)).collect();
					let len = packet::announce(ours, &list, &mut buf);
					let addrs = packet::announced_addresses(&buf[..len]).unwrap();
					let _ = p.on_announce(&from, ours, addrs, now);
				}
				14 | 15 => {
					due.clear();
					let room = due.capacity();
					let mut nonces: Vec<_> =
						(0..r.below(20)).map(|_| r.next().to_le_bytes()).collect();
					p.due(now, due, &mut nonces);
					assert_eq!(due.capacity(), room, "more than max_due");
				}
				16 => drop(p.dial(&any_picks(r, 16), any_id(r), now)),
				17 => {
					let ids: Vec<_> = (0..p.seed_count()).map(|_| any_id(r)).collect();
					if r.one_in(4) {
						p.drop_seeds(r.one_in(2));
					} else {
						p.dial_seeds(&ids, now);
					}
				}
				18 => {
					let (mut batch, mut to) = (Vec::new(), Vec::new());
					let picks = [r.next() as u32, r.next() as u32];
					p.take_announcements(picks, &mut batch, &mut to);
					let mut out = [from; MAX_ANNOUNCED];
					// Nobody is picked who'd be sent nothing.
					assert!(to.iter().all(|t| addresses_for(t.0, &batch, &mut out) > 0));
					p.refresh_shared(&any_picks(r, 8), now);
				}
				_ => {
					let mut file = Vec::new();
					p.encode_addresses(true, &mut file);
					crate::address_book::seal(&mut file);
					let mut loaded = AddressBook::new(64, now);
					assert_eq!(loaded.decode(&file), Ok(p.book.len()));
					loaded.check();
				}
			}
			let_go
		}

		/// A taste of `fuzz_the_table` in every test run.
		#[test]
		fn the_table_agrees_with_itself_whatever_happens() {
			let let_go: usize = (0..20).map(|seed| round(seed, 250)).sum();
			assert!(let_go > 20, "{let_go} let go");
		}

		#[test]
		#[ignore = "fuzz: slow, has its own CI job"]
		#[cfg(not(coverage))]
		fn fuzz_the_table() {
			fuzz("peer table", |seed| {
				round(seed, 1500);
			});
		}
	}
}
