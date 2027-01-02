//! The packet header. See `docs/protocol.md`, "Packet format".

use crate::aux_file::Part;
use crate::aux_tree;
use crate::blake3;
use crate::block_bytes;
use crate::domain::{Domain, Hash};
use crate::header::{self, Header as BlockHeader};
use crate::state_unit::{self, Tree, Unit};
use std::fmt;
use std::net::{Ipv4Addr, SocketAddrV4};

/// Largest packet the protocol uses. Anything bigger is dropped.
pub const MAX_PACKET_SIZE: usize = 1400;

/// Size of the header at the start of every packet.
pub const HEADER_SIZE: usize = 22;

/// Most payload one packet can carry.
pub const MAX_PAYLOAD_SIZE: usize = MAX_PACKET_SIZE - HEADER_SIZE;

/// Fixed at 1 until release; see `docs/protocol.md`, "Versioning".
pub const VERSION: u8 = 1;

/// A HELLO's payload: the ID of the HELLO it answers.
pub const ECHO_SIZE: usize = 16;

/// Every HELLO is exactly this size, so an answer is never bigger than what
/// it answers.
pub const HELLO_SIZE: usize = HEADER_SIZE + ECHO_SIZE;

/// The echo of an introduction, a HELLO that answers nothing.
pub const NO_ECHO: [u8; ECHO_SIZE] = [0; ECHO_SIZE];

/// A `PING`'s payload: random bytes (a nonce) that its `PONG` must repeat.
/// They don't exist until the `PING` is sent, so a `PONG` can't be sent
/// ahead of its `PING` to fake a short round trip.
pub const NONCE_SIZE: usize = 8;

/// Every `PING` and `PONG` is exactly this size, so a `PONG` is never bigger
/// than the `PING` it answers.
pub const PING_SIZE: usize = HEADER_SIZE + NONCE_SIZE;

/// Every `GET_PEERS` is padded to the largest packet, so the `PEERS`
/// answering it is never bigger: forging one at a victim gains nothing.
pub const GET_PEERS_SIZE: usize = MAX_PACKET_SIZE;

/// An address in a `PEERS`: the IPv4 address, then the port.
pub const PEER_ENTRY_SIZE: usize = 6;

/// A `PEERS`'s count of addresses, before them.
const PEER_COUNT_SIZE: usize = 2;

/// The most addresses one `PEERS` holds, after the address it was sent to
/// and the count: (1,400 - 22 - 6 - 2) / 6 = 228.
pub const MAX_PEERS: usize =
	(MAX_PAYLOAD_SIZE - PEER_ENTRY_SIZE - PEER_COUNT_SIZE) / PEER_ENTRY_SIZE;

/// The most addresses one `ANNOUNCE` holds: a batch, sent when this many are
/// waiting (or every 30 seconds).
pub const MAX_ANNOUNCED: usize = 10;

/// The most fragments of a block: as many full payloads as hold the most a
/// block may be, `block_bytes::MOST`.
pub const MAX_BLOCK_FRAGMENTS: u16 = {
	let count = block_bytes::MOST.div_ceil(MAX_PAYLOAD_SIZE);
	assert!(count <= u16::MAX as usize);
	count as u16
};

/// The parts of a section of a block: what a `TIP` has a hash of. The last
/// section may have fewer.
pub const SECTION_PARTS: u16 = 32;

/// The bytes of a section: every section's but the last, which may be fewer.
pub const SECTION_SIZE: usize = SECTION_PARTS as usize * PART_SIZE;

/// The bytes of a section's hash in a `TIP`: 192 bits, so a section to match
/// another's hash takes about 2^96 tries.
pub const SECTION_HASH: usize = 24;

/// A section's hash, as a `TIP` lists it.
pub type SectionHash = [u8; SECTION_HASH];

/// The most sections a block may be in (46).
pub const MAX_SECTIONS: usize = MAX_BLOCK_FRAGMENTS.div_ceil(SECTION_PARTS) as usize;

/// The least a block is: more than its header.
const BLOCK_LEAST: usize = header::BYTES + 1;

/// A `TIP` before its hashes: the header, the tip's header, its block's
/// length, the position the next output takes after it, and the chain's
/// work, rounded ([`crate::target::Work::rounded`]).
const TIP_HEAD: usize = HEADER_SIZE + header::BYTES + 4 + 8 + 8;

/// The most a `TIP` is: with a hash for each of `MAX_SECTIONS` sections.
pub const TIP_MOST: usize = TIP_HEAD + MAX_SECTIONS * SECTION_HASH;
const _: () = assert!(TIP_MOST <= MAX_PACKET_SIZE);

/// The bytes of a part of a block: every part's but the last, which may be
/// fewer. Part `seq` begins at byte `seq × PART_SIZE` of the block.
pub const PART_SIZE: usize = MAX_PAYLOAD_SIZE;

/// The most runs of parts one `GET_BLOCK` asks for.
pub const MAX_RUNS: usize = 16;

/// The most parts one `GET_BLOCK` asks for, in all its runs (about 350 KB):
/// so one small packet doesn't call up a whole block.
pub const MAX_ASKED: u16 = 256;

/// A `GET_BLOCK` before its runs: the header, the responder's challenge, the
/// block's id and height, the rate and the burst, and the count of runs.
const GET_BLOCK_HEAD: usize = HEADER_SIZE + ECHO_SIZE + 32 + 4 + 4 + 2 + 1;

/// A run of parts in a `GET_BLOCK`: its first part, then how many.
const RUN_SIZE: usize = 4;

/// The most a `GET_BLOCK` is: with `MAX_RUNS` runs.
pub const GET_BLOCK_MOST: usize = GET_BLOCK_HEAD + MAX_RUNS * RUN_SIZE;

/// The headers of a batch, as `GET_HEADERS` asks for them: those of the
/// heights from a multiple of this, up to the next or the tip's.
pub const BATCH: u32 = 2048;

/// Whole headers in a part of a batch: every part's but the last, which may
/// have fewer. So each part can be checked by itself.
pub const HEADERS_A_PART: usize = 5;

/// The bytes of a part of a batch.
pub const HEADERS_PART_SIZE: usize = HEADERS_A_PART * header::BYTES;
const _: () = assert!(HEADERS_PART_SIZE <= MAX_PAYLOAD_SIZE);

/// The most parts a batch is in (410).
pub const BATCH_PARTS: u16 = (BATCH as usize).div_ceil(HEADERS_A_PART) as u16;

/// Every `NO_BLOCK` is the header alone: never bigger than the `GET_BLOCK`
/// it answers.
pub const NO_BLOCK_SIZE: usize = HEADER_SIZE;

/// The most parts a unit of the state is in: the longest's (75).
pub const STATE_PARTS: u16 = state_unit::MOST.div_ceil(PART_SIZE) as u16;
const _: () = assert!(STATE_PARTS <= MAX_ASKED);
/// A `GET_STATE`'s head: a `GET_BLOCK`'s, with the unit's tree (1), height
/// (1) and index (16) in place of the block's height (4).
const GET_STATE_HEAD: usize = GET_BLOCK_HEAD - 4 + UNIT;
/// A unit as a `GET_STATE` names it.
const UNIT: usize = 1 + 1 + 16;
/// The most any of the asks laid out as a `GET_BLOCK` is: a `GET_STATE` with
/// `MAX_RUNS` runs. (A `GET_FILE` names its part in 16 bytes.)
pub const GET_MOST: usize = GET_STATE_HEAD + MAX_RUNS * RUN_SIZE;
const _: () = assert!(NO_BLOCK_SIZE < GET_BLOCK_HEAD + RUN_SIZE);

/// The most parts a transaction is in, as `GET_TX` asks for it and
/// `TX_FRAGMENT` answers: so the most a transaction relayed may be is
/// [`TX_MOST`] bytes.
pub const TX_PARTS: u16 = 96;
pub const TX_MOST: usize = TX_PARTS as usize * PART_SIZE;
const _: () = assert!(TX_MOST >= 128 << 10 && TX_PARTS <= MAX_ASKED);

/// An entry of a `HAVE`: a transaction's id, and its length in bytes.
pub const HAVE_ENTRY: usize = 32 + 4;
/// The most entries in one `HAVE`.
pub const HAVE_MOST: usize = 38;
const _: () = assert!(HEADER_SIZE + HAVE_MOST * HAVE_ENTRY <= MAX_PACKET_SIZE);

/// Message types. The values are part of the wire format.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Type {
	Ping = 1,
	Pong = 2,
	Hello = 3,
	GetPeers = 4,
	Peers = 5,
	BlockFragment = 6,
	TxFragment = 7,
	/// "I don't know you": the answer to a `PING` from an address we have no
	/// entry for, repeating its ID. It tells the sender the connection is
	/// gone at our end (we restarted, say), as TCP's reset does.
	Reset = 8,
	/// Addresses passed on unasked: new to the sender, so likely new to
	/// others. See `docs/protocol.md`, "Address gossip (ANNOUNCE)".
	Announce = 9,
	/// "My chain ends here": the sender's tip's header, its block's length,
	/// and the hashes of the block's sections. See
	/// `docs/protocol.md`, "Blocks between nodes".
	Tip = 10,
	/// Asks for runs of parts of a block, at a pace.
	GetBlock = 11,
	/// "I don't have that block", repeating the `GET_BLOCK`'s ID; or "I'm not
	/// on that chain", repeating the `GET_HEADERS`'.
	NoBlock = 12,
	/// Asks for runs of parts of a batch of headers ([`BATCH`]) of the chain
	/// to a tip, at a pace: laid out as `GET_BLOCK` is.
	GetHeaders = 13,
	/// A part of a batch of headers: [`HEADERS_A_PART`] of them.
	Headers = 14,
	/// Asks for runs of parts of a unit of the state at a sync point (see
	/// `state_unit`), at a pace: laid out as `GET_BLOCK` is, but for the
	/// unit's tree, height and index in place of the block's height.
	/// Answered `NO_BLOCK` if it isn't served.
	GetState = 15,
	/// A part of a unit of the state: as a `BLOCK_FRAGMENT` is of a block.
	State = 16,
	/// "Goodbye": the sender dropped the connection on purpose (it let go
	/// of a seed, say, or banned us), so the slot can be freed at once.
	/// Header only, carrying the receiver's challenge. Never answered.
	Goodbye = 17,
	/// "I have these": transactions' ids, and their lengths, from the
	/// sender's pool. The header's id is the receiver's challenge.
	Have = 18,
	/// Asks for runs of parts of a transaction: laid out as `GET_BLOCK` is,
	/// with the transaction's id, and a height of 0.
	GetTx = 19,
	/// Asks for runs of parts of the answer for a position of a block's aux
	/// tree (see `aux_tree`), at a pace: laid out as `GET_BLOCK` is, but for
	/// the position's depth and index in place of the block's height. See
	/// `docs/aux-leaves.md`. Answered `NO_BLOCK` if it isn't held.
	GetLeaves = 20,
	/// A part of such an answer: as a `BLOCK_FRAGMENT` is of a block.
	Leaves = 21,
	/// The subtrees of blocks' aux trees the sender follows (see
	/// `aux_follow`): sent once connected, and as they change. The
	/// header's id is the receiver's challenge.
	Follows = 23,
	/// "Which nodes do you know that follow this?": a position, padded to
	/// the largest packet, so the answer is never larger.
	GetFollowers = 24,
	/// The answer to a `GET_FOLLOWERS`: its position, then addresses.
	Followers = 25,
	/// "I hold the leaves of this block under this subtree": its block and
	/// position. Never what they are.
	HaveLeaves = 26,
	/// Asks for runs of parts of the answer for a part of a held file (see
	/// `aux_file`), at a pace: laid out as `GET_BLOCK` is, with the file's
	/// hash, and the part's first chunk and count (8 each, little-endian; a
	/// count of 0 for the root, whatever it is) in place of the block's
	/// height. Answered `NO_BLOCK` if it isn't held.
	GetFile = 27,
	/// A part of such an answer: as a `BLOCK_FRAGMENT` is of a block.
	File = 28,
	/// Unit tests only: ends the reader loop. Normal builds don't have this
	/// variant, so they treat 255 as an unknown type.
	#[cfg(test)]
	TestStop = 255,
}

impl Type {
	pub fn from_u8(value: u8) -> Option<Self> {
		Some(match value {
			1 => Type::Ping,
			2 => Type::Pong,
			3 => Type::Hello,
			4 => Type::GetPeers,
			5 => Type::Peers,
			6 => Type::BlockFragment,
			7 => Type::TxFragment,
			8 => Type::Reset,
			9 => Type::Announce,
			10 => Type::Tip,
			11 => Type::GetBlock,
			12 => Type::NoBlock,
			13 => Type::GetHeaders,
			14 => Type::Headers,
			15 => Type::GetState,
			16 => Type::State,
			17 => Type::Goodbye,
			18 => Type::Have,
			19 => Type::GetTx,
			20 => Type::GetLeaves,
			21 => Type::Leaves,
			23 => Type::Follows,
			24 => Type::GetFollowers,
			25 => Type::Followers,
			26 => Type::HaveLeaves,
			27 => Type::GetFile,
			28 => Type::File,
			#[cfg(test)]
			255 => Type::TestStop,
			_ => return None,
		})
	}

	/// The most fragments a message of this type may have: a block's in as
	/// many as hold the most a block may be, a transaction's in
	/// [`TX_PARTS`].
	pub fn max_count(self) -> u16 {
		match self {
			Type::BlockFragment => MAX_BLOCK_FRAGMENTS,
			Type::Headers => BATCH_PARTS,
			Type::State | Type::Leaves | Type::File => STATE_PARTS,
			Type::TxFragment => TX_PARTS,
			_ => 1,
		}
	}
}

impl fmt::Display for Type {
	/// The name used in `docs/protocol.md`, e.g. `GET_PEERS`.
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		f.write_str(match self {
			Type::Ping => "PING",
			Type::Pong => "PONG",
			Type::Hello => "HELLO",
			Type::GetPeers => "GET_PEERS",
			Type::Peers => "PEERS",
			Type::BlockFragment => "BLOCK_FRAGMENT",
			Type::TxFragment => "TX_FRAGMENT",
			Type::Reset => "RESET",
			Type::Announce => "ANNOUNCE",
			Type::Tip => "TIP",
			Type::GetBlock => "GET_BLOCK",
			Type::NoBlock => "NO_BLOCK",
			Type::GetHeaders => "GET_HEADERS",
			Type::Headers => "HEADERS",
			Type::GetState => "GET_STATE",
			Type::State => "STATE",
			Type::Goodbye => "GOODBYE",
			Type::Have => "HAVE",
			Type::GetTx => "GET_TX",
			Type::GetLeaves => "GET_LEAVES",
			Type::Leaves => "LEAVES",
			Type::Follows => "FOLLOWS",
			Type::GetFollowers => "GET_FOLLOWERS",
			Type::Followers => "FOLLOWERS",
			Type::HaveLeaves => "HAVE_LEAVES",
			Type::GetFile => "GET_FILE",
			Type::File => "FILE",
			#[cfg(test)]
			Type::TestStop => "TEST_STOP",
		})
	}
}

/// Why a header was rejected.
///
/// Not a crate `Error`: creating one captures a backtrace, which allocates
/// when backtraces are enabled, and the reader rejects bad headers on its hot
/// path.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeaderError {
	/// Shorter than `HEADER_SIZE`.
	TooShort,
	UnsupportedVersion(u8),
	UnknownType(u8),
	ZeroCount,
	/// `count` is over `Type::max_count` for the packet's type.
	CountTooLarge,
	/// `seq` is not less than `count`.
	SeqOutOfRange,
}

impl fmt::Display for HeaderError {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			HeaderError::TooShort => f.write_str("too short for a header"),
			HeaderError::UnsupportedVersion(v) => write!(f, "unsupported version {v}"),
			HeaderError::UnknownType(t) => write!(f, "unknown type {t}"),
			HeaderError::ZeroCount => f.write_str("count is 0"),
			HeaderError::CountTooLarge => f.write_str("count too large for its type"),
			HeaderError::SeqOutOfRange => f.write_str("seq not less than count"),
		}
	}
}

/// The 22-byte header at the start of every packet. Multi-byte fields are
/// big-endian.
///
/// | Offset | Size | Field     |
/// |-------:|-----:|-----------|
/// |      0 |    1 | `version` |
/// |      1 |    1 | `type`    |
/// |      2 |   16 | `id`      |
/// |     18 |    2 | `seq`     |
/// |     20 |    2 | `count`   |
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
	pub kind: Type,
	/// Random, chosen by the sender for each message.
	pub id: [u8; 16],
	/// This fragment's index, less than `count`.
	pub seq: u16,
	/// Total fragments in the message, at least 1.
	pub count: u16,
}

impl Header {
	/// Reads and checks the header at the start of `packet`: its length, the
	/// version, a known type, `1 <= count <= kind.max_count()` and
	/// `seq < count`. Anything after the header is the payload and isn't looked
	/// at. Doesn't allocate.
	pub fn parse(packet: &[u8]) -> Result<Self, HeaderError> {
		let Some(h) = packet.first_chunk::<HEADER_SIZE>() else {
			return Err(HeaderError::TooShort);
		};
		if h[0] != VERSION {
			return Err(HeaderError::UnsupportedVersion(h[0]));
		}
		let kind = Type::from_u8(h[1]).ok_or(HeaderError::UnknownType(h[1]))?;
		let mut id = [0u8; 16];
		id.copy_from_slice(&h[2..18]);
		let seq = u16::from_be_bytes([h[18], h[19]]);
		let count = u16::from_be_bytes([h[20], h[21]]);
		if count == 0 {
			return Err(HeaderError::ZeroCount);
		}
		if count > kind.max_count() {
			return Err(HeaderError::CountTooLarge);
		}
		if seq >= count {
			return Err(HeaderError::SeqOutOfRange);
		}
		Ok(Self {
			kind,
			id,
			seq,
			count,
		})
	}

	/// The header of a single-packet message (`seq` 0, `count` 1).
	pub fn single(kind: Type, id: [u8; 16]) -> Self {
		Self {
			kind,
			id,
			seq: 0,
			count: 1,
		}
	}

	/// The header's bytes, ready to go at the start of a packet.
	pub fn to_bytes(&self) -> [u8; HEADER_SIZE] {
		let mut h = [0u8; HEADER_SIZE];
		h[0] = VERSION;
		h[1] = self.kind as u8;
		h[2..18].copy_from_slice(&self.id);
		h[18..20].copy_from_slice(&self.seq.to_be_bytes());
		h[20..22].copy_from_slice(&self.count.to_be_bytes());
		h
	}
}

/// A HELLO: the header, then the ID of the HELLO it answers (`NO_ECHO` for an
/// introduction).
pub fn hello(id: [u8; 16], echo: [u8; ECHO_SIZE]) -> [u8; HELLO_SIZE] {
	let mut packet = [0u8; HELLO_SIZE];
	packet[..HEADER_SIZE].copy_from_slice(&Header::single(Type::Hello, id).to_bytes());
	packet[HEADER_SIZE..].copy_from_slice(&echo);
	packet
}

/// A `PING`: the header, carrying the receiver's challenge, then a nonce the
/// `PONG` must repeat.
pub fn ping(id: [u8; 16], nonce: [u8; NONCE_SIZE]) -> [u8; PING_SIZE] {
	with_nonce(Type::Ping, id, nonce)
}

/// A `PONG`: the `PING`'s ID and nonce, repeated.
pub fn pong(id: [u8; 16], nonce: [u8; NONCE_SIZE]) -> [u8; PING_SIZE] {
	with_nonce(Type::Pong, id, nonce)
}

fn with_nonce(kind: Type, id: [u8; 16], nonce: [u8; NONCE_SIZE]) -> [u8; PING_SIZE] {
	let mut packet = [0u8; PING_SIZE];
	packet[..HEADER_SIZE].copy_from_slice(&Header::single(kind, id).to_bytes());
	packet[HEADER_SIZE..].copy_from_slice(&nonce);
	packet
}

/// A `GET_PEERS`: the header, carrying the receiver's challenge, then zeros
/// up to `GET_PEERS_SIZE`.
pub fn get_peers(id: [u8; 16]) -> [u8; GET_PEERS_SIZE] {
	let mut packet = [0u8; GET_PEERS_SIZE];
	packet[..HEADER_SIZE].copy_from_slice(&Header::single(Type::GetPeers, id).to_bytes());
	packet
}

/// A `PEERS` answering a `GET_PEERS`, into `out`: the header repeating its
/// ID; `seen`, the address the `GET_PEERS` came from, as we see it (so the
/// asker learns how others see it); then the count of addresses and each
/// address and port, all big-endian like the header. Only the first
/// `MAX_PEERS` addresses fit. Returns its length.
pub fn peers(
	id: [u8; 16],
	seen: SocketAddrV4,
	addrs: &[SocketAddrV4],
	out: &mut [u8; MAX_PACKET_SIZE],
) -> usize {
	out[..HEADER_SIZE].copy_from_slice(&Header::single(Type::Peers, id).to_bytes());
	write_address(&mut out[HEADER_SIZE..], seen);
	let addrs = &addrs[..addrs.len().min(MAX_PEERS)];
	write_addresses(&mut out[HEADER_SIZE + PEER_ENTRY_SIZE..], addrs)
		+ HEADER_SIZE
		+ PEER_ENTRY_SIZE
}

/// An `ANNOUNCE` to a connected peer, into `out`: the header carrying its
/// challenge, then the addresses as in a `PEERS`. Only the first
/// `MAX_ANNOUNCED` addresses go in. Returns its length.
pub fn announce(id: [u8; 16], addrs: &[SocketAddrV4], out: &mut [u8; MAX_PACKET_SIZE]) -> usize {
	with_addresses(
		Type::Announce,
		id,
		&addrs[..addrs.len().min(MAX_ANNOUNCED)],
		out,
	)
}

fn with_addresses(
	kind: Type,
	id: [u8; 16],
	addrs: &[SocketAddrV4],
	out: &mut [u8; MAX_PACKET_SIZE],
) -> usize {
	out[..HEADER_SIZE].copy_from_slice(&Header::single(kind, id).to_bytes());
	HEADER_SIZE + write_addresses(&mut out[HEADER_SIZE..], addrs)
}

/// The count, then each address, into the start of `out`. Returns how many
/// bytes that took.
fn write_addresses(out: &mut [u8], addrs: &[SocketAddrV4]) -> usize {
	out[..PEER_COUNT_SIZE].copy_from_slice(&(addrs.len() as u16).to_be_bytes());
	let mut at = PEER_COUNT_SIZE;
	for &addr in addrs {
		write_address(&mut out[at..], addr);
		at += PEER_ENTRY_SIZE;
	}
	at
}

fn write_address(out: &mut [u8], addr: SocketAddrV4) {
	out[..4].copy_from_slice(&addr.ip().octets());
	out[4..PEER_ENTRY_SIZE].copy_from_slice(&addr.port().to_be_bytes());
}

fn read_address(entry: &[u8; PEER_ENTRY_SIZE]) -> SocketAddrV4 {
	let ip = Ipv4Addr::new(entry[0], entry[1], entry[2], entry[3]);
	SocketAddrV4::new(ip, u16::from_be_bytes([entry[4], entry[5]]))
}

/// What a `PEERS` holds: the address it was sent to, as its sender saw it,
/// and the addresses. `None` if its length doesn't match its count, or the
/// count is over `MAX_PEERS`. Only looks at the length and the payload;
/// check the header first.
pub fn peers_payload(
	packet: &[u8],
) -> Option<(SocketAddrV4, impl Iterator<Item = SocketAddrV4> + '_)> {
	let payload = packet.get(HEADER_SIZE..)?;
	let (seen, rest) = payload.split_first_chunk::<PEER_ENTRY_SIZE>()?;
	Some((read_address(seen), addresses(rest, MAX_PEERS)?))
}

/// The addresses in an `ANNOUNCE`: `None` if its length doesn't match its
/// count, or the count is over `MAX_ANNOUNCED`.
pub fn announced_addresses(packet: &[u8]) -> Option<impl Iterator<Item = SocketAddrV4> + '_> {
	addresses(packet.get(HEADER_SIZE..)?, MAX_ANNOUNCED)
}

/// A count, then that many addresses, exactly filling `payload`.
fn addresses(payload: &[u8], max: usize) -> Option<impl Iterator<Item = SocketAddrV4> + '_> {
	let (count, entries) = payload.split_first_chunk::<PEER_COUNT_SIZE>()?;
	let count = u16::from_be_bytes(*count) as usize;
	if count > max || entries.len() != count * PEER_ENTRY_SIZE {
		return None;
	}
	let (entries, _) = entries.as_chunks::<PEER_ENTRY_SIZE>();
	Some(entries.iter().map(read_address))
}

/// `bytes`, which are `N` of them, as an array.
fn array<const N: usize>(bytes: &[u8]) -> [u8; N] {
	let mut out = [0; N];
	out.copy_from_slice(bytes);
	out
}

/// How many sections a block of `len` bytes is in: at least one.
pub fn sections_of(len: usize) -> usize {
	usize::from(parts_of(len).div_ceil(SECTION_PARTS))
}

/// The hash of a section of a block, as a `TIP` lists it: BLAKE3 under its
/// own domain, cut to `SECTION_HASH` bytes.
pub fn section_hash(bytes: &[u8]) -> SectionHash {
	let hash = blake3::Hasher::new_keyed(&Domain::Section.key())
		.update(bytes)
		.finalize();
	let mut cut = [0; SECTION_HASH];
	cut.copy_from_slice(&hash[..SECTION_HASH]);
	cut
}

/// The hashes of each section of the block `block`, into `out`: those of
/// its sections, in order.
pub fn section_hashes<'a>(
	block: &[u8],
	out: &'a mut [SectionHash; MAX_SECTIONS],
) -> &'a [SectionHash] {
	let count = sections_of(block.len());
	for (hash, section) in out.iter_mut().zip(block.chunks(SECTION_SIZE)) {
		*hash = section_hash(section);
	}
	&out[..count]
}

/// What a `TIP` says: the tip's header, how many bytes its block is, the
/// position the next output takes after it (so what the header states can
/// be held to the header before, which the chain's proof is of), the
/// chain's work, and the hashes of the block's sections.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tip<'a> {
	pub header: BlockHeader,
	pub len: usize,
	pub next: u64,
	/// Rounded ([`crate::target::Work::rounded`]): what it's held to.
	pub work: u64,
	pub hashes: &'a [SectionHash],
}

/// A `TIP` to a connected peer, with its challenge `id`, into `out`: the
/// header, then our tip's header, its block's length, the next position,
/// the chain's work, and the hashes of the block's sections
/// ([`section_hashes`]). Returns its length. A length a
/// block can't be, or hashes that aren't one a section, are a mistake of
/// the caller's.
pub fn tip(id: [u8; 16], tip: &Tip, out: &mut [u8; MAX_PACKET_SIZE]) -> usize {
	assert!(
		(BLOCK_LEAST..=block_bytes::MOST).contains(&tip.len),
		"a length no block is"
	);
	assert_eq!(tip.hashes.len(), sections_of(tip.len), "a hash a section");
	out[..HEADER_SIZE].copy_from_slice(&Header::single(Type::Tip, id).to_bytes());
	let mut at = HEADER_SIZE;
	for bytes in [
		&tip.header.to_bytes()[..],
		&(tip.len as u32).to_be_bytes(),
		&tip.next.to_be_bytes(),
		&tip.work.to_be_bytes(),
	] {
		out[at..at + bytes.len()].copy_from_slice(bytes);
		at += bytes.len();
	}
	let hashes = tip.hashes.as_flattened();
	out[TIP_HEAD..TIP_HEAD + hashes.len()].copy_from_slice(hashes);
	TIP_HEAD + hashes.len()
}

/// What a `TIP` says, or `None` if it isn't one: its length isn't a
/// block's, or the hashes after it aren't one for each section. Nothing of
/// the header is checked: its work is the receiver's to check. Check the
/// packet's header first.
pub fn read_tip(packet: &[u8]) -> Option<Tip<'_>> {
	let (head, hashes) = packet.split_at_checked(TIP_HEAD)?;
	let mut at = HEADER_SIZE;
	let mut take = |n: usize| {
		at += n;
		&head[at - n..at]
	};
	let header = BlockHeader::from_bytes(&array(take(header::BYTES)));
	let len = u32::from_be_bytes(array(take(4))) as usize;
	let next = u64::from_be_bytes(array(take(8)));
	let work = u64::from_be_bytes(array(take(8)));
	if !(BLOCK_LEAST..=block_bytes::MOST).contains(&len) {
		return None;
	}
	let (hashes, rest) = hashes.as_chunks::<SECTION_HASH>();
	(rest.is_empty() && hashes.len() == sections_of(len)).then_some(Tip {
		header,
		len,
		next,
		work,
		hashes,
	})
}

/// A run of parts of a block: the part `first`, and the `count` after it,
/// it among them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Run {
	pub first: u16,
	pub count: u16,
}

/// What's asked for: parts of a block, or of a batch of headers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Asked {
	/// `GET_BLOCK`: of the block whose id and height are asked.
	Block,
	/// `GET_HEADERS`: of the batch of the headers of the chain to the tip
	/// whose id is asked, from the height asked.
	Headers,
	/// `GET_STATE`: of this unit of the state at the sync point whose
	/// block's id is asked.
	State(Unit),
	/// `GET_TX`: of the transaction whose id is asked, from a pool.
	Tx,
	/// `GET_LEAVES`: of the answer for this position of the aux leaves
	/// ([`aux_tree::Answer`]) of the block whose id is asked.
	Leaves(aux_tree::Position),
	/// `GET_FILE`: of the answer for this part of the file whose hash is
	/// asked ([`crate::aux_file`]).
	File(Part),
}

impl Asked {
	/// The type of the ask.
	pub fn kind(self) -> Type {
		match self {
			Asked::Block => Type::GetBlock,
			Asked::Headers => Type::GetHeaders,
			Asked::State(_) => Type::GetState,
			Asked::Tx => Type::GetTx,
			Asked::Leaves(_) => Type::GetLeaves,
			Asked::File(_) => Type::GetFile,
		}
	}

	/// The type of the parts that answer it.
	pub fn parts(self) -> Type {
		match self {
			Asked::Block => Type::BlockFragment,
			Asked::Headers => Type::Headers,
			Asked::State(_) => Type::State,
			Asked::Tx => Type::TxFragment,
			Asked::Leaves(_) => Type::Leaves,
			Asked::File(_) => Type::File,
		}
	}

	/// How many bytes each part has, but the last.
	pub fn part_size(self) -> usize {
		match self {
			Asked::Headers => HEADERS_PART_SIZE,
			_ => PART_SIZE,
		}
	}
}

/// What a `GET_BLOCK`, `GET_HEADERS` or `GET_STATE` asks for, besides its
/// ID (the request's).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GetBlock {
	pub asked: Asked,
	/// The responder's challenge.
	pub challenge: [u8; ECHO_SIZE],
	/// The block's id, its header's, and its height; or the tip's id, and
	/// the height of the batch's first header (a multiple of [`BATCH`]); or
	/// the sync point's block id, and 0.
	pub block: Hash,
	pub height: u32,
	/// How fast to send: bytes a second, and the most packets back to back.
	pub rate: u32,
	pub burst: u16,
	/// The runs of parts, rising, none touching the next: the first `len`.
	pub runs: [Run; MAX_RUNS],
	pub len: u8,
}

impl GetBlock {
	/// The runs it asks for.
	pub fn runs(&self) -> &[Run] {
		&self.runs[..usize::from(self.len)]
	}

	/// Whether it's one to send: 1 to `MAX_RUNS` runs, each of a part at the
	/// least, rising and none touching the next, of parts a block (or a
	/// batch) may have, no more than `MAX_ASKED` parts in all; a rate, and a
	/// burst of a packet at the least; of headers, from the first of a
	/// batch; and of the state, a unit there is.
	pub fn holds(&self) -> bool {
		if usize::from(self.len) > MAX_RUNS {
			return false;
		}
		let runs = self.runs();
		let mut next = 0u32;
		let mut asked = 0u32;
		for run in runs {
			let (first, count) = (u32::from(run.first), u32::from(run.count));
			if count == 0 || first < next {
				return false;
			}
			next = first + count + 1;
			asked += count;
		}
		let end = runs
			.last()
			.map_or(0, |run| u32::from(run.first) + u32::from(run.count));
		let (most, from) = match self.asked {
			Asked::Block => (MAX_BLOCK_FRAGMENTS, true),
			Asked::Headers => (BATCH_PARTS, self.height.is_multiple_of(BATCH)),
			Asked::State(_) => (STATE_PARTS, self.height == 0),
			Asked::Tx => (TX_PARTS, self.height == 0),
			Asked::Leaves(at) => (STATE_PARTS, self.height == 0 && at.is_asked()),
			Asked::File(_) => (STATE_PARTS, self.height == 0),
		};
		!runs.is_empty()
			&& from
			&& end <= u32::from(most)
			&& asked <= u32::from(MAX_ASKED)
			&& self.rate > 0
			&& self.burst > 0
	}
}

/// A `GET_BLOCK`, `GET_HEADERS` or `GET_STATE`, into `out`, with the
/// request's ID `id`: the header, the responder's challenge, the block's (or
/// tip's) id and height (or the point's id, and the unit's tree, height and
/// index), the rate and the burst, then the runs. Returns its length. A
/// request that isn't one to send ([`GetBlock::holds`]) is a mistake of the
/// caller's.
pub fn get_block(id: [u8; 16], ask: &GetBlock, out: &mut [u8; MAX_PACKET_SIZE]) -> usize {
	assert!(ask.holds(), "a GET_BLOCK that isn't one");
	out[..HEADER_SIZE].copy_from_slice(&Header::single(ask.asked.kind(), id).to_bytes());
	let mut at = HEADER_SIZE;
	let mut put = |bytes: &[u8]| {
		out[at..at + bytes.len()].copy_from_slice(bytes);
		at += bytes.len();
	};
	put(&ask.challenge);
	put(&ask.block);
	match ask.asked {
		Asked::State(unit) => {
			put(&[unit.tree() as u8, unit.height() as u8]);
			put(&unit.index().to_le_bytes());
		}
		Asked::Leaves(at) => {
			put(&[at.depth]);
			put(&at.index.to_le_bytes());
		}
		Asked::File(part) => {
			put(&part.start.to_le_bytes());
			put(&part.count.to_le_bytes());
		}
		_ => put(&ask.height.to_be_bytes()),
	}
	put(&ask.rate.to_be_bytes());
	put(&ask.burst.to_be_bytes());
	put(&[ask.len]);
	for run in ask.runs() {
		put(&run.first.to_be_bytes());
		put(&run.count.to_be_bytes());
	}
	at
}

/// The receiver's challenge in `packet`, whose header is `header`: proof of who sent it.
/// `None` if its kind carries none, as an answer to something asked for, which repeats the
/// ask's ID. Of one too short for it it's all zeros, which is nobody's ([`NO_ECHO`]).
pub fn challenge_in(header: &Header, packet: &[u8]) -> Option<[u8; ECHO_SIZE]> {
	match header.kind {
		Type::Tip
		| Type::Have
		| Type::HaveLeaves
		| Type::Follows
		| Type::GetFollowers
		| Type::Followers => Some(header.id),
		Type::GetBlock
		| Type::GetHeaders
		| Type::GetState
		| Type::GetTx
		| Type::GetLeaves
		| Type::GetFile => {
			let rest = packet.get(HEADER_SIZE..).unwrap_or_default();
			Some(rest.first_chunk().copied().unwrap_or(NO_ECHO))
		}
		_ => None,
	}
}

/// What a `GET_BLOCK`, `GET_HEADERS` or `GET_STATE` asks for, or `None` if
/// it isn't one: its length isn't that of its runs, or they or the pace
/// aren't ones to send ([`GetBlock::holds`]). Check the header first.
pub fn read_get_block(packet: &[u8]) -> Option<GetBlock> {
	let kind = Type::from_u8(*packet.get(1)?)?;
	let size = match kind {
		Type::GetState => GET_STATE_HEAD,
		Type::GetLeaves => GET_BLOCK_HEAD - 4 + 5,
		Type::GetFile => GET_BLOCK_HEAD - 4 + 16,
		_ => GET_BLOCK_HEAD,
	};
	let head = packet.get(..size)?;
	let len = head[size - 1];
	if usize::from(len) > MAX_RUNS || packet.len() != size + usize::from(len) * RUN_SIZE {
		return None;
	}
	let mut at = HEADER_SIZE;
	let mut take = |n: usize| {
		at += n;
		&head[at - n..at]
	};
	let challenge = array(take(ECHO_SIZE));
	let block = array(take(32));
	let asked = match kind {
		Type::GetBlock => Asked::Block,
		Type::GetHeaders => Asked::Headers,
		Type::GetState => {
			let named = take(UNIT);
			let tree = Tree::from_byte(named[0])?;
			let index = u128::from_le_bytes(array(&named[2..]));
			Asked::State(Unit::new(tree, u32::from(named[1]), index)?)
		}
		Type::GetTx => Asked::Tx,
		Type::GetLeaves => Asked::Leaves(read_position(take(5))?.0),
		Type::GetFile => Asked::File(Part {
			start: u64::from_le_bytes(array(take(8))),
			count: u64::from_le_bytes(array(take(8))),
		}),
		_ => return None,
	};
	let height = match asked {
		Asked::State(_) | Asked::Leaves(_) | Asked::File(_) => 0,
		_ => u32::from_be_bytes(array(take(4))),
	};
	let rate = u32::from_be_bytes(array(take(4)));
	let burst = u16::from_be_bytes(array(take(2)));
	let mut runs = [Run::default(); MAX_RUNS];
	let (entries, _) = packet[size..].as_chunks::<RUN_SIZE>();
	for (run, entry) in runs.iter_mut().zip(entries) {
		run.first = u16::from_be_bytes([entry[0], entry[1]]);
		run.count = u16::from_be_bytes([entry[2], entry[3]]);
	}
	let ask = GetBlock {
		asked,
		challenge,
		block,
		height,
		rate,
		burst,
		runs,
		len,
	};
	ask.holds().then_some(ask)
}

/// How many parts a block of `len` bytes is in: at least one.
pub fn parts_of(len: usize) -> u16 {
	assert!(len <= block_bytes::MOST, "more than a block may be");
	len.div_ceil(PART_SIZE).max(1) as u16
}

/// How many headers the batch from `first` of the chain to a tip at
/// `tip` has: [`BATCH`], or fewer, up to the tip's height (the tip itself
/// isn't in one). `first` must be a batch's, below the tip.
pub fn batch_of(tip: u32, first: u32) -> u32 {
	assert!(
		first.is_multiple_of(BATCH) && first < tip,
		"a batch the tip hasn't"
	);
	(tip - first).min(BATCH)
}

/// How many parts a batch of `headers` headers is in: at least one.
pub fn headers_parts_of(headers: usize) -> u16 {
	assert!(headers <= BATCH as usize, "more than a batch");
	headers.div_ceil(HEADERS_A_PART).max(1) as u16
}

/// The part `seq` of the block `block`, as a `BLOCK_FRAGMENT` answering the
/// request `id`, into `out`: the header, with the block's count of parts,
/// then the part's bytes. Returns its length.
pub fn block_fragment(
	id: [u8; 16],
	block: &[u8],
	seq: u16,
	out: &mut [u8; MAX_PACKET_SIZE],
) -> usize {
	let count = parts_of(block.len());
	assert!(seq < count, "a part the block hasn't");
	fragment(Type::BlockFragment, PART_SIZE, (id, seq, count), block, out)
}

/// The part `seq` of the unit of the state `unit` (its bytes, as
/// `state_unit` puts them: never none), as `STATE` answering the request
/// `id`, into `out`: as a block's. Returns its length.
pub fn state_fragment(
	id: [u8; 16],
	unit: &[u8],
	seq: u16,
	out: &mut [u8; MAX_PACKET_SIZE],
) -> usize {
	assert!(
		(1..=state_unit::MOST).contains(&unit.len()),
		"a unit's bytes"
	);
	let count = parts_of(unit.len());
	assert!(seq < count, "a part the unit hasn't");
	fragment(Type::State, PART_SIZE, (id, seq, count), unit, out)
}

/// The part `seq` of `piece`, an answer of leaves or of a file, as `kind`
/// (`LEAVES` or `FILE`) answering the request `id`, into `out`: as a
/// block's. Returns its length.
pub fn piece_fragment(
	(kind, id): (Type, [u8; 16]),
	piece: &[u8],
	seq: u16,
	out: &mut [u8; MAX_PACKET_SIZE],
) -> usize {
	assert!(piece.len() <= state_unit::MOST, "a piece's bytes");
	let count = parts_of(piece.len());
	assert!(seq < count, "a part the piece hasn't");
	fragment(kind, PART_SIZE, (id, seq, count), piece, out)
}

/// The part `seq` of the transaction `tx`, as `TX_FRAGMENT` answering the
/// request `id`, into `out`: as a block's. Returns its length.
pub fn tx_fragment(id: [u8; 16], tx: &[u8], seq: u16, out: &mut [u8; MAX_PACKET_SIZE]) -> usize {
	assert!((1..=TX_MOST).contains(&tx.len()), "a transaction's bytes");
	let count = parts_of(tx.len());
	assert!(seq < count, "a part the transaction hasn't");
	fragment(Type::TxFragment, PART_SIZE, (id, seq, count), tx, out)
}

/// A `HAVE` to the peer whose challenge is `challenge`, of `entries` (1 to
/// [`HAVE_MOST`] of them: each a transaction's id and length), into `out`.
/// Returns its length.
pub fn have(
	challenge: [u8; 16],
	entries: &[(Hash, u32)],
	out: &mut [u8; MAX_PACKET_SIZE],
) -> usize {
	assert!((1..=HAVE_MOST).contains(&entries.len()), "a HAVE's entries");
	out[..HEADER_SIZE].copy_from_slice(&Header::single(Type::Have, challenge).to_bytes());
	let mut at = HEADER_SIZE;
	for (id, len) in entries {
		out[at..at + 32].copy_from_slice(id);
		out[at + 32..at + HAVE_ENTRY].copy_from_slice(&len.to_be_bytes());
		at += HAVE_ENTRY;
	}
	at
}

/// A `HAVE_LEAVES`' body: a block's id, a position of its aux tree, and whether none of
/// the files is still to come.
const HAVE_LEAVES_SIZE: usize = 32 + 1 + 4 + 1;

/// A `HAVE_LEAVES` to the peer whose challenge is `challenge`, of the
/// position `at` of the block `id`, into `out`; `files` if none of the files the leaves
/// there name is still to come. Returns its length.
pub fn have_leaves(
	challenge: [u8; 16],
	(id, at, files): (&Hash, aux_tree::Position, bool),
	out: &mut [u8; MAX_PACKET_SIZE],
) -> usize {
	out[..HEADER_SIZE].copy_from_slice(&Header::single(Type::HaveLeaves, challenge).to_bytes());
	out[HEADER_SIZE..HEADER_SIZE + 32].copy_from_slice(id);
	position_into(&mut out[HEADER_SIZE + 32..], at);
	out[HEADER_SIZE + HAVE_LEAVES_SIZE - 1] = u8::from(files);
	HEADER_SIZE + HAVE_LEAVES_SIZE
}

/// The block and position a `HAVE_LEAVES` is of, and whether no file's still to come:
/// `None` if it isn't one. Check the header first.
pub fn read_have_leaves(packet: &[u8]) -> Option<(Hash, aux_tree::Position, bool)> {
	let (id, rest) = packet.get(HEADER_SIZE..)?.split_first_chunk::<32>()?;
	match read_position(rest)? {
		(at, &[files @ (0 | 1)]) => Some((*id, at, files == 1)),
		_ => None,
	}
}

/// A `FOLLOWS` to the peer whose challenge is `challenge`: `follows`, into
/// `out`. Returns its length.
pub fn follows(
	challenge: [u8; 16],
	follows: &crate::aux_follow::Follows,
	out: &mut [u8; MAX_PACKET_SIZE],
) -> usize {
	out[..HEADER_SIZE].copy_from_slice(&Header::single(Type::Follows, challenge).to_bytes());
	HEADER_SIZE + crate::aux_follow::write_follows(follows, &mut out[HEADER_SIZE..])
}

/// What a `FOLLOWS` says: `None` if it isn't one. Check the header first.
pub fn read_follows(packet: &[u8]) -> Option<crate::aux_follow::Follows> {
	crate::aux_follow::read_follows(packet.get(HEADER_SIZE..)?)
}

/// The most addresses a `FOLLOWERS` has.
pub const MAX_FOLLOWERS: usize = 200;
const FOLLOWERS_HEAD: usize = HEADER_SIZE + 1 + 4;
const _: () =
	assert!(FOLLOWERS_HEAD + PEER_COUNT_SIZE + MAX_FOLLOWERS * PEER_ENTRY_SIZE <= MAX_PACKET_SIZE);

fn position_into(out: &mut [u8], at: aux_tree::Position) {
	out[0] = at.depth;
	out[1..5].copy_from_slice(&at.index.to_le_bytes());
}

fn read_position(body: &[u8]) -> Option<(aux_tree::Position, &[u8])> {
	let (at, rest) = body.split_first_chunk::<5>()?;
	let at = aux_tree::Position::new(at[0], u32::from_le_bytes(array(&at[1..])))?;
	Some((at, rest))
}

/// A `GET_FOLLOWERS` to the peer whose challenge is `challenge`, for `at`,
/// padded to the largest packet, into `out`. Returns its length.
pub fn get_followers(
	challenge: [u8; 16],
	at: aux_tree::Position,
	out: &mut [u8; MAX_PACKET_SIZE],
) -> usize {
	out.fill(0);
	out[..HEADER_SIZE].copy_from_slice(&Header::single(Type::GetFollowers, challenge).to_bytes());
	position_into(&mut out[HEADER_SIZE..], at);
	MAX_PACKET_SIZE
}

/// The position a `GET_FOLLOWERS` asks of: `None` if it isn't one, or isn't
/// padded. Check the header first.
pub fn read_get_followers(packet: &[u8]) -> Option<aux_tree::Position> {
	if packet.len() != MAX_PACKET_SIZE {
		return None;
	}
	Some(read_position(&packet[HEADER_SIZE..])?.0)
}

/// A `FOLLOWERS` to the peer whose challenge is `challenge`, answering a
/// `GET_FOLLOWERS` for `at`: the first [`MAX_FOLLOWERS`] of `addrs`, into
/// `out`. Returns its length.
pub fn followers(
	challenge: [u8; 16],
	at: aux_tree::Position,
	addrs: &[SocketAddrV4],
	out: &mut [u8; MAX_PACKET_SIZE],
) -> usize {
	out[..HEADER_SIZE].copy_from_slice(&Header::single(Type::Followers, challenge).to_bytes());
	position_into(&mut out[HEADER_SIZE..], at);
	let addrs = &addrs[..addrs.len().min(MAX_FOLLOWERS)];
	FOLLOWERS_HEAD + write_addresses(&mut out[FOLLOWERS_HEAD..], addrs)
}

/// What a `FOLLOWERS` holds: its position and addresses. `None` if it
/// isn't one. Check the header first.
pub fn read_followers(
	packet: &[u8],
) -> Option<(aux_tree::Position, impl Iterator<Item = SocketAddrV4> + '_)> {
	let (at, rest) = read_position(packet.get(HEADER_SIZE..)?)?;
	Some((at, addresses(rest, MAX_FOLLOWERS)?))
}

/// What a `HAVE` says the sender has, or `None` if it isn't one: 1 to
/// [`HAVE_MOST`] whole entries. Check the header first.
pub fn read_have(packet: &[u8]) -> Option<impl Iterator<Item = (Hash, u32)> + '_> {
	let entries = packet.get(HEADER_SIZE..)?;
	let (whole, rest) = entries.as_chunks::<HAVE_ENTRY>();
	let holds = rest.is_empty() && (1..=HAVE_MOST).contains(&whole.len());
	holds.then(|| {
		whole.iter().map(|entry| {
			let (id, len) = entry.split_at(32);
			(array(id), u32::from_be_bytes(array(len)))
		})
	})
}

/// The part `seq` of the batch `headers` (its headers' bytes, in order,
/// the lowest first), as `HEADERS` answering the request `id`, into `out`:
/// the header, with the batch's count of parts, then the part's headers.
/// Returns its length.
pub fn headers_fragment(
	id: [u8; 16],
	headers: &[u8],
	seq: u16,
	out: &mut [u8; MAX_PACKET_SIZE],
) -> usize {
	assert!(
		!headers.is_empty() && headers.len().is_multiple_of(header::BYTES),
		"whole headers"
	);
	let count = headers_parts_of(headers.len() / header::BYTES);
	assert!(seq < count, "a part the batch hasn't");
	fragment(
		Type::Headers,
		HEADERS_PART_SIZE,
		(id, seq, count),
		headers,
		out,
	)
}

fn fragment(
	kind: Type,
	size: usize,
	(id, seq, count): ([u8; 16], u16, u16),
	whole: &[u8],
	out: &mut [u8; MAX_PACKET_SIZE],
) -> usize {
	let from = usize::from(seq) * size;
	let bytes = &whole[from..whole.len().min(from + size)];
	let header = Header {
		kind,
		id,
		seq,
		count,
	};
	out[..HEADER_SIZE].copy_from_slice(&header.to_bytes());
	out[HEADER_SIZE..HEADER_SIZE + bytes.len()].copy_from_slice(bytes);
	HEADER_SIZE + bytes.len()
}

/// The bytes of the part a `BLOCK_FRAGMENT`, `HEADERS` or `STATE` with the header
/// `header` holds, or `None` if they aren't a part's: `PART_SIZE` of them
/// (or `HEADERS_PART_SIZE`), but for the last part, which has 1 to that (of
/// whole headers). The header is to be the packet's, checked
/// ([`Header::parse`]), and of one of those types.
pub fn fragment_bytes<'a>(header: &Header, packet: &'a [u8]) -> Option<&'a [u8]> {
	let bytes = packet.get(HEADER_SIZE..)?;
	let (size, whole) = match header.kind {
		Type::Headers => (HEADERS_PART_SIZE, header::BYTES),
		_ => (PART_SIZE, 1),
	};
	let last = header.seq + 1 == header.count;
	let fits = match last {
		true => (1..=size).contains(&bytes.len()) && bytes.len().is_multiple_of(whole),
		false => bytes.len() == size,
	};
	fits.then_some(bytes)
}

/// A `NO_BLOCK` answering the request `id`: the header alone. (It answers
/// a `GET_STATE` too: `NO_STATE`, a point not served.)
pub fn no_block(id: [u8; 16]) -> [u8; NO_BLOCK_SIZE] {
	Header::single(Type::NoBlock, id).to_bytes()
}

/// Whether a `NO_BLOCK` is the header alone, as it is to be. Check the
/// header first.
pub fn is_no_block(packet: &[u8]) -> bool {
	packet.len() == NO_BLOCK_SIZE
}

/// A `PING`'s or `PONG`'s nonce, or `None` if the packet isn't exactly
/// `PING_SIZE` bytes. Only looks at the length and the payload; check the
/// header first.
pub fn nonce(packet: &[u8]) -> Option<[u8; NONCE_SIZE]> {
	let packet: &[u8; PING_SIZE] = packet.try_into().ok()?;
	packet[HEADER_SIZE..].try_into().ok()
}

/// A HELLO's echo, or `None` if the packet isn't exactly `HELLO_SIZE` bytes.
/// Only looks at the length and the payload; check the header first.
pub fn hello_echo(packet: &[u8]) -> Option<[u8; ECHO_SIZE]> {
	let packet: &[u8; HELLO_SIZE] = packet.try_into().ok()?;
	packet[HEADER_SIZE..].try_into().ok()
}

#[cfg(test)]
mod tests {
	use super::*;

	const ID: [u8; 16] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];

	fn header(kind: Type, seq: u16, count: u16) -> Header {
		Header {
			kind,
			id: ID,
			seq,
			count,
		}
	}

	#[test]
	fn sizes() {
		assert_eq!(HEADER_SIZE, 22);
		assert_eq!(MAX_PAYLOAD_SIZE, 1378);
		assert_eq!(PING_SIZE, 30);
	}

	#[test]
	fn wire_layout_is_big_endian() {
		let bytes = header(Type::BlockFragment, 0x0102, 0x0304).to_bytes();
		let mut expected = vec![VERSION, 6];
		expected.extend_from_slice(&ID);
		expected.extend_from_slice(&[0x01, 0x02, 0x03, 0x04]);
		assert_eq!(bytes.to_vec(), expected);
	}

	/// Whatever a peer sends unasked says who sent it, by the challenge only it knows; and
	/// what answers an ask doesn't, but by that ask's ID.
	#[test]
	fn what_isnt_an_answer_carries_a_challenge() {
		const OURS: [u8; 16] = [0xC5; 16];
		let carries = |packet: &[u8]| challenge_in(&Header::parse(packet).unwrap(), packet);
		let mut out = [0; MAX_PACKET_SIZE];
		let root = aux_tree::Position::new(0, 0).unwrap();
		let run = Run { first: 0, count: 1 };
		let asks = [
			Asked::Block,
			Asked::Headers,
			Asked::State(Unit::TOP),
			Asked::Tx,
			Asked::Leaves(root),
			Asked::File(Part { start: 0, count: 1 }),
		];
		for asked in asks {
			let ask = GetBlock {
				asked,
				challenge: OURS,
				block: [7; 32],
				height: 0,
				rate: 1_000,
				burst: 1,
				runs: [run; MAX_RUNS],
				len: 1,
			};
			let len = get_block([1; 16], &ask, &mut out);
			assert_eq!(carries(&out[..len]), Some(OURS), "{asked:?}");
			// Too short for one: nobody's.
			assert_eq!(carries(&out[..HEADER_SIZE + 15]), Some(NO_ECHO));
			assert_eq!(carries(&out[..HEADER_SIZE]), Some(NO_ECHO));
		}
		let len = have(OURS, &[([1; 32], 200)], &mut out);
		assert_eq!(carries(&out[..len]), Some(OURS));
		let len = have_leaves(OURS, (&[1; 32], root, false), &mut out);
		assert_eq!(carries(&out[..len]), Some(OURS));
		let len = get_followers(OURS, root, &mut out);
		assert_eq!(carries(&out[..len]), Some(OURS));
		let len = followers(OURS, root, &[], &mut out);
		assert_eq!(carries(&out[..len]), Some(OURS));
		for kind in [Type::Tip, Type::Follows] {
			let packet = Header::single(kind, OURS).to_bytes();
			assert_eq!(carries(&packet), Some(OURS), "{kind}");
		}
		for kind in [
			Type::BlockFragment,
			Type::Headers,
			Type::State,
			Type::TxFragment,
			Type::Leaves,
			Type::File,
			Type::NoBlock,
		] {
			let packet = Header::single(kind, OURS).to_bytes();
			assert_eq!(carries(&packet), None, "{kind}");
		}
	}

	#[test]
	fn every_type_round_trips() {
		let types = [
			(Type::Ping, 1),
			(Type::Pong, 2),
			(Type::Hello, 3),
			(Type::GetPeers, 4),
			(Type::Peers, 5),
			(Type::BlockFragment, 6),
			(Type::TxFragment, 7),
			(Type::Reset, 8),
			(Type::Announce, 9),
			(Type::Tip, 10),
			(Type::GetBlock, 11),
			(Type::NoBlock, 12),
			(Type::GetHeaders, 13),
			(Type::Headers, 14),
			(Type::GetState, 15),
			(Type::State, 16),
			(Type::Goodbye, 17),
			(Type::Have, 18),
			(Type::GetTx, 19),
			(Type::GetLeaves, 20),
			(Type::Leaves, 21),
			(Type::Follows, 23),
			(Type::GetFollowers, 24),
			(Type::Followers, 25),
			(Type::HaveLeaves, 26),
			(Type::GetFile, 27),
			(Type::File, 28),
			(Type::TestStop, 255),
		];
		for (kind, value) in types {
			assert_eq!(kind as u8, value);
			assert_eq!(Type::from_u8(value), Some(kind));
			let h = header(kind, 0, 1);
			assert_eq!(Header::parse(&h.to_bytes()), Ok(h));
		}
	}

	#[test]
	fn payload_after_the_header_is_ignored() {
		let h = header(Type::TxFragment, 46, 47);
		let mut packet = h.to_bytes().to_vec();
		packet.extend_from_slice(&[0xAA; MAX_PAYLOAD_SIZE]);
		assert_eq!(Header::parse(&packet), Ok(h));
	}

	#[test]
	fn rejects_bad_headers() {
		let good = header(Type::Ping, 0, 1).to_bytes();
		assert_eq!(Header::parse(&good[..21]), Err(HeaderError::TooShort));
		assert_eq!(Header::parse(&[]), Err(HeaderError::TooShort));

		let mut bad = good;
		bad[0] = 2;
		assert_eq!(Header::parse(&bad), Err(HeaderError::UnsupportedVersion(2)));

		for unknown in [0, 30, 200] {
			let mut bad = good;
			bad[1] = unknown;
			assert_eq!(Header::parse(&bad), Err(HeaderError::UnknownType(unknown)));
		}

		let zero_count = header(Type::Ping, 0, 0).to_bytes();
		assert_eq!(Header::parse(&zero_count), Err(HeaderError::ZeroCount));
		for (seq, count) in [(1, 1), (5, 3), (1_463, 1_463)] {
			let bad = header(Type::BlockFragment, seq, count).to_bytes();
			assert_eq!(
				Header::parse(&bad),
				Err(HeaderError::SeqOutOfRange),
				"seq {seq}, count {count}"
			);
		}
	}

	#[test]
	fn single_packet_types_must_have_count_1() {
		for kind in [
			Type::Ping,
			Type::Pong,
			Type::Hello,
			Type::GetPeers,
			Type::Peers,
			Type::Reset,
			Type::Announce,
			Type::Tip,
			Type::GetBlock,
			Type::NoBlock,
			Type::GetHeaders,
			Type::GetState,
			Type::Goodbye,
			Type::Have,
			Type::GetTx,
			Type::GetLeaves,
			Type::Follows,
			Type::GetFollowers,
			Type::Followers,
			Type::HaveLeaves,
			Type::GetFile,
			Type::TestStop,
		] {
			assert_eq!(kind.max_count(), 1);
			let bad = header(kind, 0, 2).to_bytes();
			assert_eq!(
				Header::parse(&bad),
				Err(HeaderError::CountTooLarge),
				"{kind}"
			);
		}
		let h = header(Type::TxFragment, 0, TX_PARTS);
		assert_eq!(Header::parse(&h.to_bytes()), Ok(h));
		let more = header(Type::TxFragment, 0, TX_PARTS + 1).to_bytes();
		assert_eq!(Header::parse(&more), Err(HeaderError::CountTooLarge));
	}

	#[test]
	fn a_get_leaves_and_a_get_file_are_get_blocks_of_a_position_and_a_part() {
		let at = aux_tree::Position::new(4, 9).unwrap();
		let part = Part {
			start: 64,
			count: 1 << 40,
		};
		let mut index = vec![4];
		index.extend(9u32.to_le_bytes());
		let mut place = 64u64.to_le_bytes().to_vec();
		place.extend((1u64 << 40).to_le_bytes());
		let mut blocks = [0; MAX_PACKET_SIZE];
		let block = GetBlock {
			height: 0,
			..asking(&[(0, 3), (5, STATE_PARTS - 5)])
		};
		let block_len = get_block(ID, &block, &mut blocks);
		for (asked, kind, named) in [
			(Asked::Leaves(at), Type::GetLeaves, index),
			(Asked::File(part), Type::GetFile, place),
		] {
			let ask = GetBlock { asked, ..block };
			let mut out = [0; MAX_PACKET_SIZE];
			let len = get_block(ID, &ask, &mut out);
			let header = Header::parse(&out[..len]).unwrap();
			assert_eq!(header, Header::single(kind, ID));
			assert_eq!(read_get_block(&out[..len]), Some(ask));
			assert_eq!(read_get_block(&out[..len - 1]), None);
			// As a GET_BLOCK, but for what's named in the height's place.
			let height = HEADER_SIZE + ECHO_SIZE + 32;
			assert_eq!(out[2..height], blocks[2..height]);
			assert_eq!(out[height..height + named.len()], named[..]);
			assert_eq!(
				out[height + named.len()..len],
				blocks[height + 4..block_len]
			);
			// No height, and no more parts than a piece has.
			assert!(!GetBlock { height: 1, ..ask }.holds());
			let longer = asking(&[(0, STATE_PARTS + 1)]);
			assert!(
				!GetBlock {
					runs: longer.runs,
					len: 1,
					..ask
				}
				.holds()
			);
			// The most a piece is, in its parts.
			let most: Vec<u8> = (0..state_unit::MOST).map(|k| k as u8).collect();
			let len = piece_fragment((asked.parts(), ID), &most, STATE_PARTS - 1, &mut out);
			let header = Header::parse(&out[..len]).unwrap();
			assert_eq!((header.kind, header.count), (asked.parts(), STATE_PARTS));
			let last = usize::from(STATE_PARTS - 1) * PART_SIZE;
			assert_eq!(fragment_bytes(&header, &out[..len]), Some(&most[last..]));
		}
		// A position answers aren't given for isn't asked.
		let at = aux_tree::Position::new(5, 9).unwrap();
		assert!(
			!GetBlock {
				asked: Asked::Leaves(at),
				..block
			}
			.holds()
		);
	}

	#[test]
	fn follows_and_followers_are_told_in_one_packet() {
		use crate::aux_follow::{Follow, MOST};
		use aux_tree::Position;
		let at = Position::new(4, 15).unwrap();
		let mut out = [0; MAX_PACKET_SIZE];
		let mut told = [None; MOST];
		told[0] = Some(Follow { at, files: true });
		let len = follows(ID, &told, &mut out);
		assert_eq!(len, HEADER_SIZE + 7);
		assert_eq!(Header::parse(&out[..len]).unwrap().kind, Type::Follows);
		assert_eq!(read_follows(&out[..len]), Some(told));
		assert_eq!(read_follows(&out[..len - 1]), None);
		out[HEADER_SIZE] = 0;
		assert_eq!(read_follows(&out[..HEADER_SIZE + 1]), Some([None; MOST]));
		// Asked padded; not padded isn't asking.
		let len = get_followers(ID, at, &mut out);
		assert_eq!(len, MAX_PACKET_SIZE);
		assert_eq!(read_get_followers(&out), Some(at));
		assert_eq!(read_get_followers(&out[..HEADER_SIZE + 5]), None);
		// The most addresses: in a packet no larger than the asking.
		let addrs: Vec<SocketAddrV4> = (0..300)
			.map(|k| SocketAddrV4::new(Ipv4Addr::new(10, 0, (k >> 8) as u8, k as u8), 3737))
			.collect();
		let len = followers(ID, at, &addrs, &mut out);
		assert!(len <= MAX_PACKET_SIZE);
		let (back, got) = read_followers(&out[..len]).unwrap();
		assert_eq!(back, at);
		assert!(got.eq(addrs[..MAX_FOLLOWERS].iter().copied()));
		assert!(read_followers(&out[..len - 1]).is_none());
		// Of a block's leaves held.
		for files in [false, true] {
			let len = have_leaves(ID, (&[3; 32], at, files), &mut out);
			assert_eq!(len, HEADER_SIZE + 38);
			assert_eq!(Header::parse(&out[..len]).unwrap().kind, Type::HaveLeaves);
			let read = read_have_leaves(&out[..len]);
			assert_eq!(read, Some(([3; 32], at, files)));
		}
		let len = HEADER_SIZE + 38;
		out[len - 1] = 2;
		assert_eq!(read_have_leaves(&out[..len]), None);
		out[len - 1] = 1;
		assert_eq!(read_have_leaves(&out[..len - 1]), None);
		assert_eq!(read_have_leaves(&out[..len + 1]), None);
		out[HEADER_SIZE + 32] = 33;
		assert_eq!(read_have_leaves(&out[..len]), None);
	}

	#[test]
	fn a_block_in_no_more_fragments_than_the_most_it_may_be() {
		// The most a block may be fills 1,462 payloads and part of one more.
		assert_eq!(MAX_BLOCK_FRAGMENTS, 1_463);
		let most = block_bytes::MOST;
		assert!((1_462 * MAX_PAYLOAD_SIZE..1_463 * MAX_PAYLOAD_SIZE).contains(&most));
		let h = header(Type::BlockFragment, 1_462, 1_463);
		assert_eq!(Header::parse(&h.to_bytes()), Ok(h));
		let more = header(Type::BlockFragment, 0, 1_464).to_bytes();
		assert_eq!(Header::parse(&more), Err(HeaderError::CountTooLarge));
	}

	#[test]
	fn names_and_errors_display_for_logs() {
		assert_eq!(Type::GetPeers.to_string(), "GET_PEERS");
		assert_eq!(Type::BlockFragment.to_string(), "BLOCK_FRAGMENT");
		let names = [
			Type::Ping,
			Type::Pong,
			Type::Hello,
			Type::Peers,
			Type::TxFragment,
			Type::Reset,
			Type::Announce,
			Type::Tip,
			Type::GetBlock,
			Type::NoBlock,
			Type::GetHeaders,
			Type::Headers,
			Type::GetState,
			Type::State,
			Type::Goodbye,
			Type::Have,
			Type::GetTx,
			Type::GetLeaves,
			Type::Leaves,
			Type::Follows,
			Type::GetFollowers,
			Type::Followers,
			Type::HaveLeaves,
			Type::GetFile,
			Type::File,
			Type::TestStop,
		]
		.map(|t| t.to_string());
		assert_eq!(
			names,
			[
				"PING",
				"PONG",
				"HELLO",
				"PEERS",
				"TX_FRAGMENT",
				"RESET",
				"ANNOUNCE",
				"TIP",
				"GET_BLOCK",
				"NO_BLOCK",
				"GET_HEADERS",
				"HEADERS",
				"GET_STATE",
				"STATE",
				"GOODBYE",
				"HAVE",
				"GET_TX",
				"GET_LEAVES",
				"LEAVES",
				"FOLLOWS",
				"GET_FOLLOWERS",
				"FOLLOWERS",
				"HAVE_LEAVES",
				"GET_FILE",
				"FILE",
				"TEST_STOP"
			]
		);
		let errors = [
			HeaderError::TooShort,
			HeaderError::UnsupportedVersion(2),
			HeaderError::UnknownType(10),
			HeaderError::ZeroCount,
			HeaderError::CountTooLarge,
			HeaderError::SeqOutOfRange,
		]
		.map(|e| e.to_string());
		assert_eq!(
			errors,
			[
				"too short for a header",
				"unsupported version 2",
				"unknown type 10",
				"count is 0",
				"count too large for its type",
				"seq not less than count",
			]
		);
	}

	#[test]
	fn hello_is_the_header_then_the_echo() {
		let echo = [0xEE; ECHO_SIZE];
		let packet = hello(ID, echo);
		assert_eq!(packet.len(), 38);
		assert_eq!(
			Header::parse(&packet).unwrap(),
			Header::single(Type::Hello, ID)
		);
		assert_eq!(hello_echo(&packet), Some(echo));
		assert_eq!(hello_echo(&hello(ID, NO_ECHO)), Some(NO_ECHO));
	}

	#[test]
	fn get_peers_is_padded_and_peers_lists_addresses() {
		let request = get_peers(ID);
		assert_eq!(request.len(), 1400);
		assert_eq!(
			Header::parse(&request).unwrap(),
			Header::single(Type::GetPeers, ID)
		);
		assert!(request[HEADER_SIZE..].iter().all(|&b| b == 0));
		let seen: SocketAddrV4 = "192.0.2.1:33812".parse().unwrap();
		let addrs: [SocketAddrV4; 2] = [
			"203.0.113.5:3737".parse().unwrap(),
			"198.51.100.7:258".parse().unwrap(),
		];
		let mut out = [0u8; MAX_PACKET_SIZE];
		let len = peers(ID, seen, &addrs, &mut out);
		assert_eq!(len, HEADER_SIZE + 6 + 2 + 2 * 6);
		let packet = &out[..len];
		assert_eq!(
			Header::parse(packet).unwrap(),
			Header::single(Type::Peers, ID)
		);
		// Where the GET_PEERS came from, then the count and addresses.
		assert_eq!(
			packet[HEADER_SIZE..],
			[
				192, 0, 2, 1, 0x84, 0x14, 0, 2, 203, 0, 113, 5, 0x0e, 0x99, 198, 51, 100, 7, 1, 2
			]
		);
		let (got_seen, got) = peers_payload(packet).unwrap();
		assert_eq!(got_seen, seen);
		assert_eq!(got.collect::<Vec<_>>(), addrs);
		// None at all.
		let len = peers(ID, seen, &[], &mut out);
		assert_eq!(len, HEADER_SIZE + 6 + 2);
		assert_eq!(peers_payload(&out[..len]).unwrap().1.count(), 0);
	}

	#[test]
	fn announce_carries_up_to_10_addresses() {
		let addrs: Vec<_> = (1..=12u8)
			.map(|n| SocketAddrV4::new(Ipv4Addr::new(203, 0, 113, n), 3737))
			.collect();
		let mut out = [0u8; MAX_PACKET_SIZE];
		let len = announce(ID, &addrs, &mut out);
		assert_eq!(len, HEADER_SIZE + 2 + 10 * 6);
		let packet = &out[..len];
		assert_eq!(
			Header::parse(packet).unwrap(),
			Header::single(Type::Announce, ID)
		);
		let got: Vec<_> = announced_addresses(packet).unwrap().collect();
		assert_eq!(got, addrs[..10]);
		// More than 10: not an ANNOUNCE.
		let mut over = out[..len].to_vec();
		over[HEADER_SIZE..HEADER_SIZE + 2].copy_from_slice(&11u16.to_be_bytes());
		over.extend_from_slice(&[1; 6]);
		assert!(announced_addresses(&over).is_none());
	}

	#[test]
	fn a_full_peers_fits_and_bad_ones_are_rejected() {
		assert_eq!(MAX_PEERS, 228);
		let seen = SocketAddrV4::new(Ipv4Addr::new(192, 0, 2, 1), 1);
		let many = vec![SocketAddrV4::new(Ipv4Addr::new(10, 0, 0, 1), 1); 300];
		let mut out = [0u8; MAX_PACKET_SIZE];
		// Only the first 228 go in, and the packet fits.
		let len = peers(ID, seen, &many, &mut out);
		assert_eq!(len, HEADER_SIZE + 6 + 2 + 228 * 6);
		assert!(len <= GET_PEERS_SIZE);
		assert_eq!(peers_payload(&out[..len]).unwrap().1.count(), 228);
		// The length must match the count exactly.
		assert!(peers_payload(&out[..len - 1]).is_none());
		let mut longer = out[..len].to_vec();
		longer.push(0);
		assert!(peers_payload(&longer).is_none());
		// No room for the address and a count, or a count over the most.
		assert!(peers_payload(&out[..HEADER_SIZE + 7]).is_none());
		let mut over = out[..len].to_vec();
		over[HEADER_SIZE + 6..HEADER_SIZE + 8].copy_from_slice(&229u16.to_be_bytes());
		over.extend_from_slice(&[0; 6]);
		assert!(peers_payload(&over).is_none());
	}

	#[test]
	fn ping_and_pong_are_the_header_then_the_nonce() {
		let nonce = [0x4E; NONCE_SIZE];
		for (packet, kind) in [(ping(ID, nonce), Type::Ping), (pong(ID, nonce), Type::Pong)] {
			assert_eq!(packet.len(), 30);
			assert_eq!(Header::parse(&packet).unwrap(), Header::single(kind, ID));
			assert_eq!(super::nonce(&packet), Some(nonce));
			// Exactly 30 bytes, no more or less.
			assert_eq!(super::nonce(&packet[..29]), None);
			assert_eq!(super::nonce(&packet[..HEADER_SIZE]), None);
			let mut longer = packet.to_vec();
			longer.push(0);
			assert_eq!(super::nonce(&longer), None);
		}
	}

	#[test]
	fn a_tip_is_the_header_then_the_block_s_length_next_work_and_sections() {
		let header = BlockHeader {
			height: 7,
			time: 1_700_000_000,
			before: [3; 32],
			nonce: [9; 32],
			..BlockHeader::default()
		};
		// 2 sections and a bit: the last of 5 bytes.
		let block: Vec<u8> = (0..2 * SECTION_SIZE + 5)
			.map(|at| (at % 251) as u8)
			.collect();
		let mut list = [[0; SECTION_HASH]; MAX_SECTIONS];
		let hashes = section_hashes(&block, &mut list);
		assert_eq!(hashes.len(), 3);
		assert_eq!(hashes[2], section_hash(&block[2 * SECTION_SIZE..]));
		assert_eq!(hashes[0], section_hash(&block[..SECTION_SIZE]));
		let full = blake3::keyed_hash(
			&Domain::Section.key(),
			&block[SECTION_SIZE..2 * SECTION_SIZE],
		);
		assert_eq!(hashes[1], full[..24]);
		let said = Tip {
			header,
			len: block.len(),
			next: 0x0102_0304_0506_0708,
			work: 0x1112_1314_1516_1718,
			hashes,
		};
		let mut out = [0u8; MAX_PACKET_SIZE];
		let len = tip(ID, &said, &mut out);
		assert_eq!(len, 22 + 236 + 4 + 8 + 8 + 3 * 24);
		let packet = &out[..len];
		assert_eq!(
			Header::parse(packet).unwrap(),
			Header::single(Type::Tip, ID)
		);
		assert_eq!(packet[HEADER_SIZE..HEADER_SIZE + 236], header.to_bytes());
		assert_eq!(packet[258..262], (block.len() as u32).to_be_bytes());
		assert_eq!(packet[262..270], [1, 2, 3, 4, 5, 6, 7, 8]);
		assert_eq!(
			packet[270..278],
			[0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18]
		);
		assert_eq!(packet[278..], *hashes.as_flattened());
		assert_eq!(read_tip(packet), Some(said));
		// A hash short, or one too many, or a byte over.
		assert_eq!(read_tip(&packet[..len - 24]), None);
		assert_eq!(read_tip(&packet[..len - 1]), None);
		assert_eq!(read_tip(&packet[..TIP_HEAD - 1]), None);
		let mut longer = packet.to_vec();
		longer.extend([0; 24]);
		assert_eq!(read_tip(&longer), None);
		longer.truncate(len + 1);
		assert_eq!(read_tip(&longer), None);
		// A length a block can't be: its header alone, or more than a block
		// may be.
		for bad in [header::BYTES, block_bytes::MOST + 1, 0] {
			let mut wrong = packet.to_vec();
			wrong[258..262].copy_from_slice(&(bad as u32).to_be_bytes());
			wrong.truncate(TIP_HEAD + 24);
			assert_eq!(read_tip(&wrong), None, "{bad}");
		}
		// The least a block may be, in one section; the most, in 46, fits.
		let least = Tip {
			header,
			len: header::BYTES + 1,
			hashes: &list[..1],
			next: 0x0102_0304_0506_0708,
			work: 0x1112_1314_1516_1718,
		};
		let len = tip(ID, &least, &mut out);
		assert_eq!(read_tip(&out[..len]), Some(least));
		let most = Tip {
			header,
			len: block_bytes::MOST,
			hashes: &list,
			next: 0x0102_0304_0506_0708,
			work: 0x1112_1314_1516_1718,
		};
		let len = tip(ID, &most, &mut out);
		assert_eq!((len, TIP_MOST, MAX_SECTIONS), (1_382, 1_382, 46));
		assert_eq!(read_tip(&out[..len]), Some(most));
	}

	#[test]
	fn sections_and_their_parts() {
		assert_eq!((SECTION_SIZE, sections_of(1)), (44_096, 1));
		assert_eq!(sections_of(SECTION_SIZE), 1);
		assert_eq!(sections_of(SECTION_SIZE + 1), 2);
		// About 420 KB early on: 305 parts, 10 sections.
		assert_eq!((parts_of(420_000), sections_of(420_000)), (305, 10));
		assert_eq!(sections_of(block_bytes::MOST), MAX_SECTIONS);
		// The hashes are only those of the block's sections.
		let block = vec![1; 2 * SECTION_SIZE + 5];
		let mut list = [[0; SECTION_HASH]; MAX_SECTIONS];
		assert_ne!(section_hashes(&block, &mut list)[0], [0; 24]);
		assert_eq!(list[3], [0; 24]);
	}

	#[test]
	#[should_panic(expected = "a hash a section")]
	fn a_tip_has_a_hash_for_each_section() {
		let tip_of = Tip {
			header: BlockHeader::default(),
			len: SECTION_SIZE + 1,
			next: 0,
			work: 0,
			hashes: &[[0; SECTION_HASH]],
		};
		tip(ID, &tip_of, &mut [0; MAX_PACKET_SIZE]);
	}

	#[test]
	#[should_panic(expected = "a length no block is")]
	fn a_tip_is_of_a_block() {
		let tip_of = Tip {
			header: BlockHeader::default(),
			len: header::BYTES,
			next: 0,
			work: 0,
			hashes: &[[0; SECTION_HASH]],
		};
		tip(ID, &tip_of, &mut [0; MAX_PACKET_SIZE]);
	}

	fn asking(runs: &[(u16, u16)]) -> GetBlock {
		let mut ask = GetBlock {
			asked: Asked::Block,
			challenge: [0xC1; ECHO_SIZE],
			block: [0xB1; 32],
			height: 0x0102_0304,
			rate: 0x0A0B_0C0D,
			burst: 0x0506,
			runs: [Run::default(); MAX_RUNS],
			len: runs.len() as u8,
		};
		for (run, &(first, count)) in ask.runs.iter_mut().zip(runs) {
			*run = Run { first, count };
		}
		ask
	}

	#[test]
	fn a_get_block_and_its_layout() {
		let ask = asking(&[(0, 2), (0x0304, 0x0001)]);
		let mut out = [0u8; MAX_PACKET_SIZE];
		let len = get_block(ID, &ask, &mut out);
		assert_eq!(len, 81 + 2 * 4);
		let packet = &out[..len];
		assert_eq!(
			Header::parse(packet).unwrap(),
			Header::single(Type::GetBlock, ID)
		);
		let mut expected = vec![0xC1; 16];
		expected.extend([0xB1; 32]);
		expected.extend([1, 2, 3, 4, 0x0A, 0x0B, 0x0C, 0x0D, 5, 6, 2]);
		expected.extend([0, 0, 0, 2, 3, 4, 0, 1]);
		assert_eq!(packet[HEADER_SIZE..], expected);
		let read = read_get_block(packet).unwrap();
		assert_eq!(read, ask);
		assert_eq!(
			read.runs(),
			[
				Run { first: 0, count: 2 },
				Run {
					first: 0x0304,
					count: 1
				}
			]
		);
		// The most it may be: 16 runs, 145 bytes.
		let runs: Vec<(u16, u16)> = (0..16).map(|n| (n * 20, 16)).collect();
		let len = get_block(ID, &asking(&runs), &mut out);
		assert_eq!((len, GET_BLOCK_MOST), (145, 145));
		assert_eq!(read_get_block(&out[..len]).unwrap().runs().len(), 16);
	}

	#[test]
	fn a_get_block_that_isnt_one() {
		let mut out = [0u8; MAX_PACKET_SIZE];
		let len = get_block(ID, &asking(&[(5, 3)]), &mut out);
		let good = out[..len].to_vec();
		assert!(read_get_block(&good).is_some());
		// Its length isn't its runs'.
		assert!(read_get_block(&good[..len - 1]).is_none());
		let mut longer = good.clone();
		longer.push(0);
		assert!(read_get_block(&longer).is_none());
		assert!(read_get_block(&good[..GET_BLOCK_HEAD - 1]).is_none());
		let mut more = good.clone();
		more[GET_BLOCK_HEAD - 1] = 17;
		more.extend([0; 16 * 4]);
		assert!(read_get_block(&more).is_none());
		let mut no_rate = asking(&[(5, 3)]);
		no_rate.rate = 0;
		let mut no_burst = asking(&[(5, 3)]);
		no_burst.burst = 0;
		// Runs of nothing, falling, touching or overlapping, beyond a block,
		// or of more than MAX_ASKED parts.
		let mut too_many = asking(&[(5, 3)]);
		too_many.len = 17;
		assert!(!too_many.holds());
		let bad = [
			asking(&[]),
			no_rate,
			no_burst,
			asking(&[(5, 0)]),
			asking(&[(9, 1), (2, 1)]),
			asking(&[(2, 3), (5, 1)]),
			asking(&[(2, 3), (4, 1)]),
			asking(&[(MAX_BLOCK_FRAGMENTS - 1, 2)]),
			asking(&[(0, 200), (300, 57)]),
		];
		for ask in bad {
			assert!(!ask.holds(), "{ask:?}");
			let mut packet = good[..GET_BLOCK_HEAD].to_vec();
			packet[74..78].copy_from_slice(&ask.rate.to_be_bytes());
			packet[78..80].copy_from_slice(&ask.burst.to_be_bytes());
			packet[GET_BLOCK_HEAD - 1] = ask.len;
			for run in ask.runs() {
				packet.extend(run.first.to_be_bytes());
				packet.extend(run.count.to_be_bytes());
			}
			assert!(read_get_block(&packet).is_none(), "{ask:?}");
		}
		// But a run that ends at the last part a block may have, one apart
		// from the next, and MAX_ASKED parts in all, are.
		for ask in [
			asking(&[(MAX_BLOCK_FRAGMENTS - 2, 2)]),
			asking(&[(2, 3), (6, 1)]),
			asking(&[(0, 200), (300, 56)]),
		] {
			assert!(ask.holds(), "{ask:?}");
			let len = get_block(ID, &ask, &mut out);
			assert_eq!(read_get_block(&out[..len]), Some(ask));
		}
	}

	/// A `GET_STATE`: a `GET_BLOCK` but for the unit's tree, height and
	/// index in place of the height, so fourteen bytes longer.
	#[test]
	fn a_get_state_and_its_layout() {
		let unit = Unit::new(Tree::Names, 13, 0x0102_0304_0506_0708_090A_0B0C_0D0E).unwrap();
		let ask = GetBlock {
			asked: Asked::State(unit),
			height: 0,
			..asking(&[(0, 2), (40, 1)])
		};
		let mut out = [0u8; MAX_PACKET_SIZE];
		let len = get_block(ID, &ask, &mut out);
		assert_eq!(len, 95 + 2 * 4);
		let packet = &out[..len];
		assert_eq!(
			Header::parse(packet).unwrap(),
			Header::single(Type::GetState, ID)
		);
		let mut expected = vec![0xC1; 16];
		expected.extend([0xB1; 32]);
		expected.extend([1, 13]);
		expected.extend(unit.index().to_le_bytes());
		expected.extend([0x0A, 0x0B, 0x0C, 0x0D, 5, 6, 2]);
		expected.extend([0, 0, 0, 2, 0, 40, 0, 1]);
		assert_eq!(packet[HEADER_SIZE..], expected);
		assert_eq!(read_get_block(packet), Some(ask));
		// Its length is its runs'.
		assert!(read_get_block(&packet[..len - 1]).is_none());
		assert!(read_get_block(&packet[..GET_STATE_HEAD - 1]).is_none());
		let mut longer = packet.to_vec();
		longer.push(0);
		assert!(read_get_block(&longer).is_none());
		// No more parts than a unit may have.
		assert_eq!(STATE_PARTS, 93);
		assert_eq!(Type::State.max_count(), 93);
		let asked = Asked::State(Unit::TOP);
		assert_eq!((asked.kind(), asked.parts()), (Type::GetState, Type::State));
		assert_eq!(asked.part_size(), PART_SIZE);
		let state = |tree: Tree, height: u32, index: u128, runs: &[(u16, u16)]| GetBlock {
			asked: Asked::State(Unit::new(tree, height, index).unwrap()),
			height: 0,
			..asking(runs)
		};
		let good = [
			state(Tree::Outputs, 41, 0, &[(0, 3)]),
			state(Tree::Outputs, 35, 63, &[(0, 93)]),
			state(Tree::Outputs, 11, (1 << 30) - 1, &[(0, 44)]),
			state(Tree::Names, 127, 0, &[(92, 1)]),
			state(Tree::Names, 7, (1 << 120) - 1, &[(0, 1)]),
			state(Tree::Slots, 16, 0, &[(0, 59)]),
			state(Tree::Slots, 10, 63, &[(0, 59)]),
		];
		for ask in good {
			assert!(ask.holds(), "{ask:?}");
			let len = get_block(ID, &ask, &mut out);
			assert_eq!(read_get_block(&out[..len]), Some(ask));
		}
		// Not with a height besides, nor more parts than a unit may have.
		let bad = [
			GetBlock {
				height: 1,
				..good[0]
			},
			state(Tree::Outputs, 35, 0, &[(92, 2)]),
			state(Tree::Outputs, 35, 0, &[(0, 94)]),
		];
		for ask in bad {
			assert!(!ask.holds(), "{ask:?}");
		}
		// Every unit there is, and only those, as they'd be sent.
		let mut packet = [0u8; MAX_PACKET_SIZE];
		let len = get_block(ID, &good[1], &mut packet);
		assert_eq!(len, GET_STATE_HEAD + 4);
		let sent = |tree: u8, height: u8, index: u128| {
			let mut sent = packet[..len].to_vec();
			sent[70] = tree;
			sent[71] = height;
			sent[72..88].copy_from_slice(&index.to_le_bytes());
			read_get_block(&sent)
		};
		assert!(sent(0, 35, 63).is_some());
		assert!(sent(1, 13, 5).is_some());
		for (tree, height, index) in [
			(0, 41, 1),
			(0, 35, 64),
			(0, 11, 1 << 30),
			(0, 34, 0),
			(0, 10, 0),
			(0, 0, 0),
			(1, 7, 1 << 120),
			(1, 1, 0),
			(1, 128, 0),
			(2, 9, 1),
			(2, 3, 0),
			(3, 41, 0),
			(255, 41, 0),
		] {
			assert!(
				sent(tree, height, index).is_none(),
				"{tree} {height} {index}"
			);
		}
	}

	/// A unit is sent in parts as a block is, under its own type; and every
	/// part is read back as one.
	#[test]
	fn a_unit_in_parts() {
		let unit: Vec<u8> = (0..state_unit::MOST).map(|i| i as u8).collect();
		let mut out = [0u8; MAX_PACKET_SIZE];
		let mut whole: Vec<u8> = Vec::new();
		for seq in 0..93 {
			let len = state_fragment(ID, &unit, seq, &mut out);
			let header = Header::parse(&out[..len]).unwrap();
			assert_eq!(
				(header.kind, header.seq, header.count),
				(Type::State, seq, 93)
			);
			whole.extend(fragment_bytes(&header, &out[..len]).unwrap());
		}
		assert_eq!(whole, unit);
		// A piece with no outputs: what it is and its count alone.
		let len = state_fragment(ID, &[0, 0, 0], 0, &mut out);
		assert_eq!(out[HEADER_SIZE..len], [0, 0, 0]);
		assert_eq!(Header::parse(&out[..len]).unwrap().count, 1);
	}

	#[test]
	#[should_panic(expected = "a unit's bytes")]
	fn a_unit_has_bytes() {
		state_fragment(ID, &[], 0, &mut [0; MAX_PACKET_SIZE]);
	}

	#[test]
	#[should_panic(expected = "a part the unit hasn't")]
	fn only_parts_a_unit_has() {
		state_fragment(ID, &[1; 2000], 2, &mut [0; MAX_PACKET_SIZE]);
	}

	#[test]
	fn a_get_tx_is_a_get_block_of_a_transaction() {
		let ask = GetBlock {
			asked: Asked::Tx,
			height: 0,
			..asking(&[(0, TX_PARTS)])
		};
		let mut out = [0u8; MAX_PACKET_SIZE];
		let len = get_block(ID, &ask, &mut out);
		let packet = &out[..len];
		assert_eq!(
			Header::parse(packet).unwrap(),
			Header::single(Type::GetTx, ID)
		);
		let mut blocks = [0; MAX_PACKET_SIZE];
		let block = GetBlock {
			asked: Asked::Block,
			..ask
		};
		let block_len = get_block(ID, &block, &mut blocks);
		assert_eq!(packet[2..], blocks[2..block_len]);
		assert_eq!(read_get_block(packet), Some(ask));
		// Of a height of 0, and of a transaction's parts.
		let higher = GetBlock { height: 1, ..ask };
		let longer = GetBlock {
			runs: asking(&[(0, TX_PARTS + 1)]).runs,
			..ask
		};
		for bad in [higher, longer] {
			assert!(!bad.holds(), "{bad:?}");
		}
		let mut packet = packet.to_vec();
		packet[70..74].copy_from_slice(&1u32.to_be_bytes());
		assert_eq!(read_get_block(&packet), None);
	}

	#[test]
	fn a_transaction_in_parts() {
		// As a block is: whole parts, then the rest.
		let tx: Vec<u8> = (0..PART_SIZE + 5).map(|n| n as u8).collect();
		let mut out = [0u8; MAX_PACKET_SIZE];
		let len = tx_fragment(ID, &tx, 1, &mut out);
		let header = Header::parse(&out[..len]).unwrap();
		assert_eq!(
			(header.kind, header.id, header.seq, header.count),
			(Type::TxFragment, ID, 1, 2)
		);
		assert_eq!(fragment_bytes(&header, &out[..len]), Some(&tx[PART_SIZE..]));
		let len = tx_fragment(ID, &tx, 0, &mut out);
		let header = Header::parse(&out[..len]).unwrap();
		assert_eq!(fragment_bytes(&header, &out[..len]), Some(&tx[..PART_SIZE]));
		// The most a transaction relayed may be is its most parts.
		let most = vec![7; TX_MOST];
		let len = tx_fragment(ID, &most, TX_PARTS - 1, &mut out);
		assert_eq!(Header::parse(&out[..len]).unwrap().count, TX_PARTS);
	}

	#[test]
	fn a_have_and_its_layout() {
		let entries: Vec<(Hash, u32)> = (0..HAVE_MOST)
			.map(|n| ([n as u8; 32], 6_314 + n as u32))
			.collect();
		let mut out = [0u8; MAX_PACKET_SIZE];
		let len = have(ID, &entries, &mut out);
		assert_eq!(len, HEADER_SIZE + HAVE_MOST * HAVE_ENTRY);
		let packet = &out[..len];
		assert_eq!(
			Header::parse(packet).unwrap(),
			Header::single(Type::Have, ID)
		);
		assert_eq!(packet[HEADER_SIZE..HEADER_SIZE + 32], [0; 32]);
		assert_eq!(
			packet[HEADER_SIZE + 32..HEADER_SIZE + 36],
			6_314u32.to_be_bytes()
		);
		let read: Vec<(Hash, u32)> = read_have(packet).unwrap().collect();
		assert_eq!(read, entries);
		let len = have(ID, &entries[..1], &mut out);
		assert_eq!(read_have(&out[..len]).unwrap().count(), 1);
		// Not of whole entries; of none; of more than the most.
		assert!(read_have(&out[..len - 1]).is_none());
		assert!(read_have(&out[..HEADER_SIZE]).is_none());
		let mut more = vec![0; HEADER_SIZE + (HAVE_MOST + 1) * HAVE_ENTRY];
		more[..HEADER_SIZE].copy_from_slice(&out[..HEADER_SIZE]);
		assert!(read_have(&more).is_none());
	}

	#[test]
	fn a_get_headers_is_a_get_block_of_a_batch() {
		let ask = GetBlock {
			asked: Asked::Headers,
			height: 3 * BATCH,
			..asking(&[(0, 2), (300, 1)])
		};
		let mut out = [0u8; MAX_PACKET_SIZE];
		let len = get_block(ID, &ask, &mut out);
		let packet = &out[..len];
		assert_eq!(
			Header::parse(packet).unwrap(),
			Header::single(Type::GetHeaders, ID)
		);
		let mut blocks = [0; MAX_PACKET_SIZE];
		let block_len = get_block(
			ID,
			&GetBlock {
				asked: Asked::Block,
				..ask
			},
			&mut blocks,
		);
		// Laid out as a GET_BLOCK is, but for its type.
		assert_eq!(packet[2..], blocks[2..block_len]);
		assert_eq!(read_get_block(packet), Some(ask));
		// Of a batch's first height; of a batch's parts.
		for bad in [
			GetBlock {
				height: 3 * BATCH + 1,
				..ask
			},
			GetBlock {
				runs: asking(&[(BATCH_PARTS - 1, 2)]).runs,
				len: 1,
				..ask
			},
		] {
			assert!(!bad.holds(), "{bad:?}");
			let mut packet = packet[..GET_BLOCK_HEAD].to_vec();
			packet[70..74].copy_from_slice(&bad.height.to_be_bytes());
			packet[GET_BLOCK_HEAD - 1] = bad.len;
			for run in bad.runs() {
				packet.extend(run.first.to_be_bytes());
				packet.extend(run.count.to_be_bytes());
			}
			assert_eq!(read_get_block(&packet), None, "{bad:?}");
		}
		let last = GetBlock {
			runs: asking(&[(BATCH_PARTS - 2, 2)]).runs,
			len: 1,
			height: 0,
			..ask
		};
		assert!(last.holds());
		// A packet of another type isn't one.
		let mut other = packet.to_vec();
		other[1] = Type::Tip as u8;
		assert_eq!(read_get_block(&other), None);
		other[1] = 99;
		assert_eq!(read_get_block(&other), None);
	}

	#[test]
	fn a_batch_in_parts_of_whole_headers() {
		assert_eq!((BATCH, HEADERS_A_PART, HEADERS_PART_SIZE), (2048, 5, 1_180));
		assert_eq!((BATCH_PARTS, Type::Headers.max_count()), (410, 410));
		assert_eq!(batch_of(10, 0), 10);
		assert_eq!(batch_of(BATCH, 0), BATCH);
		assert_eq!(batch_of(5 * BATCH + 7, 5 * BATCH), 7);
		assert_eq!(batch_of(9 * BATCH, 2 * BATCH), BATCH);
		assert_eq!((headers_parts_of(1), headers_parts_of(5)), (1, 1));
		assert_eq!((headers_parts_of(6), headers_parts_of(2048)), (2, 410));
		// 12 headers: two parts of five, and one of two.
		let headers: Vec<u8> = (0..12 * header::BYTES).map(|at| at as u8).collect();
		let mut out = [0u8; MAX_PACKET_SIZE];
		let mut whole = Vec::new();
		for seq in 0..3 {
			let len = headers_fragment(ID, &headers, seq, &mut out);
			let packet = &out[..len];
			let header = Header::parse(packet).unwrap();
			assert_eq!(
				(header.kind, header.id, header.seq, header.count),
				(Type::Headers, ID, seq, 3)
			);
			let bytes = fragment_bytes(&header, packet).unwrap();
			let n = if seq == 2 { 2 } else { 5 };
			assert_eq!(bytes.len(), n * header::BYTES);
			whole.extend_from_slice(bytes);
		}
		assert_eq!(whole, headers);
		// A part not of whole headers, or short, isn't one.
		let len = headers_fragment(ID, &headers, 2, &mut out);
		let last = Header::parse(&out[..len]).unwrap();
		assert_eq!(fragment_bytes(&last, &out[..len - 1]), None);
		assert!(fragment_bytes(&last, &out[..HEADER_SIZE + header::BYTES]).is_some());
		assert_eq!(fragment_bytes(&last, &out[..HEADER_SIZE + 1]), None);
		assert_eq!(fragment_bytes(&last, &out[..HEADER_SIZE]), None);
		let len = headers_fragment(ID, &headers, 0, &mut out);
		let first = Header::parse(&out[..len]).unwrap();
		assert_eq!(fragment_bytes(&first, &out[..len - header::BYTES]), None);
		let mut six = out[..len].to_vec();
		six.extend([0; header::BYTES]);
		assert_eq!(fragment_bytes(&first, &six), None);
		// A whole batch's last part is a part of three.
		let batch = vec![1; BATCH as usize * header::BYTES];
		let len = headers_fragment(ID, &batch, BATCH_PARTS - 1, &mut out);
		assert_eq!(len - HEADER_SIZE, 3 * header::BYTES);
	}

	#[test]
	#[should_panic(expected = "a batch the tip hasn't")]
	fn a_batch_begins_at_a_batch() {
		batch_of(BATCH + 5, 1);
	}

	#[test]
	#[should_panic(expected = "a batch the tip hasn't")]
	fn a_batch_is_below_the_tip() {
		batch_of(BATCH, BATCH);
	}

	#[test]
	#[should_panic(expected = "whole headers")]
	fn a_batch_is_of_whole_headers() {
		headers_fragment(ID, &[0; 300], 0, &mut [0; MAX_PACKET_SIZE]);
	}

	#[test]
	#[should_panic(expected = "a part the batch hasn't")]
	fn only_a_part_the_batch_has() {
		headers_fragment(ID, &[0; 6 * header::BYTES], 2, &mut [0; MAX_PACKET_SIZE]);
	}

	#[test]
	#[should_panic(expected = "more than a batch")]
	fn no_more_than_a_batch() {
		headers_parts_of(BATCH as usize + 1);
	}

	#[test]
	#[should_panic(expected = "a GET_BLOCK that isn't one")]
	fn only_a_get_block_that_is_one_is_sent() {
		get_block(ID, &asking(&[]), &mut [0; MAX_PACKET_SIZE]);
	}

	#[test]
	fn a_block_in_parts() {
		// Each part where its seq says, the last what's left; any part read
		// back is the block's bytes there.
		let block: Vec<u8> = (0..3 * PART_SIZE + 5).map(|at| at as u8).collect();
		assert_eq!(parts_of(block.len()), 4);
		assert_eq!((parts_of(0), parts_of(1), parts_of(PART_SIZE)), (1, 1, 1));
		assert_eq!(parts_of(PART_SIZE + 1), 2);
		assert_eq!(parts_of(block_bytes::MOST), MAX_BLOCK_FRAGMENTS);
		let mut out = [0u8; MAX_PACKET_SIZE];
		let mut whole = Vec::new();
		for seq in 0..4 {
			let len = block_fragment(ID, &block, seq, &mut out);
			let packet = &out[..len];
			let header = Header::parse(packet).unwrap();
			assert_eq!(
				(header.kind, header.id, header.seq, header.count),
				(Type::BlockFragment, ID, seq, 4)
			);
			let bytes = fragment_bytes(&header, packet).unwrap();
			assert_eq!(bytes.len(), if seq == 3 { 5 } else { PART_SIZE });
			whole.extend_from_slice(bytes);
		}
		assert_eq!(whole, block);
		// A part that's short, long, or empty, isn't one.
		let len = block_fragment(ID, &block, 1, &mut out);
		let header = Header::parse(&out[..len]).unwrap();
		assert_eq!(fragment_bytes(&header, &out[..len - 1]), None);
		assert_eq!(fragment_bytes(&header, &out[..HEADER_SIZE]), None);
		let mut longer = out[..len].to_vec();
		longer.push(0);
		assert_eq!(fragment_bytes(&header, &longer), None);
		let last = Header { seq: 3, ..header };
		assert_eq!(fragment_bytes(&last, &out[..HEADER_SIZE]), None);
		assert!(fragment_bytes(&last, &out[..HEADER_SIZE + 1]).is_some());
		assert!(fragment_bytes(&last, &out[..len]).is_some());
		assert_eq!(fragment_bytes(&last, &longer), None);
		assert_eq!(fragment_bytes(&last, &out[..HEADER_SIZE - 1]), None);
		// The most a block may be fills the last packet but for what's left.
		let most = vec![7; block_bytes::MOST];
		let len = block_fragment(ID, &most, MAX_BLOCK_FRAGMENTS - 1, &mut out);
		assert_eq!(len - HEADER_SIZE, block_bytes::MOST - 1_462 * PART_SIZE);
		assert!(len <= MAX_PACKET_SIZE);
	}

	#[test]
	#[should_panic(expected = "a part the block hasn't")]
	fn only_a_part_the_block_has() {
		block_fragment(ID, &[1; 10], 1, &mut [0; MAX_PACKET_SIZE]);
	}

	#[test]
	fn no_block_is_the_header_alone() {
		let packet = no_block(ID);
		assert_eq!(packet.len(), 22);
		assert_eq!(
			Header::parse(&packet).unwrap(),
			Header::single(Type::NoBlock, ID)
		);
		assert!(is_no_block(&packet));
		let mut longer = packet.to_vec();
		longer.push(0);
		assert!(!is_no_block(&longer));
	}

	#[test]
	fn a_hello_must_be_exactly_38_bytes() {
		let packet = hello(ID, [1; ECHO_SIZE]);
		assert_eq!(hello_echo(&packet[..37]), None);
		let mut longer = packet.to_vec();
		longer.push(0);
		assert_eq!(hello_echo(&longer), None);
		assert_eq!(hello_echo(&packet[..HEADER_SIZE]), None);
	}
}
