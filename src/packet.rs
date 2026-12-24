//! The packet header. See `docs/protocol.md`, "Packet format".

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
	let count = crate::block_bytes::MOST.div_ceil(MAX_PAYLOAD_SIZE);
	assert!(count <= u16::MAX as usize);
	count as u16
};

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
			#[cfg(test)]
			255 => Type::TestStop,
			_ => return None,
		})
	}

	/// The most fragments a message of this type may have: a block's in as
	/// many as hold the most a block may be. A transaction's is only limited
	/// by the 16-bit field until its maximum size is decided.
	pub fn max_count(self) -> u16 {
		match self {
			Type::BlockFragment => MAX_BLOCK_FRAGMENTS,
			Type::TxFragment => u16::MAX,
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
		let h = header(Type::TxFragment, 65_534, 65_535);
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

		for unknown in [0, 10, 200] {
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
		let h = header(Type::TxFragment, 0, u16::MAX);
		assert_eq!(Header::parse(&h.to_bytes()), Ok(h));
	}

	#[test]
	fn a_block_in_no_more_fragments_than_the_most_it_may_be() {
		// The most a block may be fills 1,462 payloads and part of one more.
		assert_eq!(MAX_BLOCK_FRAGMENTS, 1_463);
		let most = crate::block_bytes::MOST;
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
	fn a_hello_must_be_exactly_38_bytes() {
		let packet = hello(ID, [1; ECHO_SIZE]);
		assert_eq!(hello_echo(&packet[..37]), None);
		let mut longer = packet.to_vec();
		longer.push(0);
		assert_eq!(hello_echo(&longer), None);
		assert_eq!(hello_echo(&packet[..HEADER_SIZE]), None);
	}
}
