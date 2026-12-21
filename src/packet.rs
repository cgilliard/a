//! The packet header. See `docs/protocol.md`, "Packet format".

/// Largest packet the protocol uses. Anything bigger is dropped.
pub const MAX_PACKET_SIZE: usize = 1400;

/// Size of the header at the start of every packet.
pub const HEADER_SIZE: usize = 22;

/// Most payload one packet can carry.
pub const MAX_PAYLOAD_SIZE: usize = MAX_PACKET_SIZE - HEADER_SIZE;

/// Fixed at 1 until release; see `docs/protocol.md`, "Versioning".
pub const VERSION: u8 = 1;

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
			#[cfg(test)]
			255 => Type::TestStop,
			_ => return None,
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
	/// `seq` is not less than `count`.
	SeqOutOfRange,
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
	/// version, a known type, `count >= 1` and `seq < count`. Anything after
	/// the header is the payload and isn't looked at. Doesn't allocate.
	///
	/// Per-type limits on `count` aren't checked yet; they depend on the
	/// maximum block and transaction sizes.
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

		for unknown in [0, 8, 200] {
			let mut bad = good;
			bad[1] = unknown;
			assert_eq!(Header::parse(&bad), Err(HeaderError::UnknownType(unknown)));
		}

		let zero_count = header(Type::Ping, 0, 0).to_bytes();
		assert_eq!(Header::parse(&zero_count), Err(HeaderError::ZeroCount));
		for (seq, count) in [(1, 1), (5, 3), (65_535, 65_535)] {
			let bad = header(Type::BlockFragment, seq, count).to_bytes();
			assert_eq!(
				Header::parse(&bad),
				Err(HeaderError::SeqOutOfRange),
				"seq {seq}, count {count}"
			);
		}
	}
}
