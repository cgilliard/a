//! A packet the reader is handling. The handling itself is in `server.rs`.

use crate::packet::{Header, HeaderError, Type};
use crate::request_log::Entry;
use std::net::SocketAddrV4;
use std::time::Instant;

/// One packet the reader is handling, once its header has been checked:
/// what arrived, and what the reader did about it.
///
/// It borrows the reader's receive buffer, which the next packet overwrites,
/// so it lives only while its packet is handled. What the request log needs
/// is copied out with `log_entry`, into a much smaller `Entry` that can go
/// to another thread.
pub struct Request<'a> {
	pub packet: &'a [u8],
	pub from: SocketAddrV4,
	pub header: Header,
	/// When the reader woke up with the packet: the start of the request
	/// log's latency, and the time used for the peer table.
	pub start: Instant,
	/// What the reader sent back, if anything (set by `Server::reply`).
	pub response: Option<Type>,
}

impl<'a> Request<'a> {
	/// The request for a packet from `from` that arrived at `start`, if its
	/// header is valid.
	pub fn parse(
		packet: &'a [u8],
		from: SocketAddrV4,
		start: Instant,
	) -> Result<Self, HeaderError> {
		Ok(Self {
			packet,
			from,
			header: Header::parse(packet)?,
			start,
			response: None,
		})
	}

	/// The request log's entry for this request. Its latency runs from when
	/// the reader woke up with the packet to now, so this is called right
	/// before the entry is handed over.
	pub fn log_entry(&self) -> Entry {
		Entry {
			from: self.from,
			kind: self.header.kind,
			response: self.response,
			latency: self.start.elapsed(),
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use std::net::Ipv4Addr;
	use std::time::Duration;

	const FROM: SocketAddrV4 = SocketAddrV4::new(Ipv4Addr::new(10, 0, 0, 1), 3737);

	#[test]
	fn only_a_valid_header_makes_a_request() {
		let ping = Header::single(Type::Ping, [7; 16]).to_bytes();
		let request = Request::parse(&ping, FROM, Instant::now()).unwrap();
		assert_eq!(request.header, Header::single(Type::Ping, [7; 16]));
		assert_eq!((request.from, request.response), (FROM, None));
		assert_eq!(request.packet, &ping[..]);
		let too_short = Request::parse(&ping[..21], FROM, Instant::now());
		assert_eq!(too_short.err(), Some(HeaderError::TooShort));
	}

	#[test]
	fn log_entry_copies_what_the_log_needs() {
		let ping = Header::single(Type::Ping, [7; 16]).to_bytes();
		let start = Instant::now() - Duration::from_millis(5);
		let mut request = Request::parse(&ping, FROM, start).unwrap();
		request.response = Some(Type::Pong);
		let entry = request.log_entry();
		assert_eq!(
			(entry.from, entry.kind, entry.response),
			(FROM, Type::Ping, Some(Type::Pong))
		);
		// The latency runs from the start time to the call.
		assert!(
			entry.latency >= Duration::from_millis(5),
			"{:?}",
			entry.latency
		);
		assert!(
			entry.latency < Duration::from_secs(5),
			"{:?}",
			entry.latency
		);
	}
}
