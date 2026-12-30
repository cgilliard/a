//! For the tests: logs made of packets, and blocks to be in them.

use crate::log::{Line, Log, Way};
use crate::traffic::Id;
use tabminer::domain::Hash;
use tabminer::header::Header as BlockHeader;
use tabminer::packet::{self, Asked, GetBlock, MAX_PACKET_SIZE, MAX_RUNS, Run, Tip};

/// A log, a line at a time: each at a millisecond, with the host at a port.
#[derive(Default)]
pub struct Made(pub Log);

impl Made {
	fn line(&mut self, at: u64, port: u16, way: Way, packet: &[u8]) {
		let host = format!("10.0.0.1:{port}").parse().unwrap();
		let bytes = packet.to_vec();
		self.0.lines.push(Line {
			at,
			host,
			way,
			bytes,
		});
	}

	pub fn came(&mut self, at: u64, port: u16, packet: &[u8]) {
		self.line(at, port, Way::Came, packet);
	}

	pub fn dropped(&mut self, at: u64, port: u16, packet: &[u8]) {
		self.line(at, port, Way::Dropped, packet);
	}

	pub fn sent(&mut self, at: u64, port: u16, packet: &[u8]) {
		self.line(at, port, Way::Sent, packet);
	}

	/// The host at `port` connects: its number is `ours`, the node's `node`.
	pub fn shakes(&mut self, at: u64, port: u16, ours: u8, node: u8) {
		self.came(at, port, &packet::hello([ours; 16], packet::NO_ECHO));
		self.sent(at, port, &packet::hello([node; 16], [ours; 16]));
		self.came(at, port, &packet::hello([ours; 16], [node; 16]));
	}
}

/// The header all chains begin with. It has no block.
pub fn genesis() -> BlockHeader {
	BlockHeader {
		nonce: [99; 32],
		..BlockHeader::default()
	}
}

/// A block, whole: its header, then bytes that are nothing.
pub struct Block {
	pub header: BlockHeader,
	pub bytes: Vec<u8>,
}

impl Block {
	/// The one after `before`, or after the first there is, of three parts:
	/// `seed` makes it another.
	pub fn after(before: Option<&Block>, seed: u8) -> Self {
		let header = BlockHeader {
			before: before.map_or(genesis().id(), |block| block.id()),
			height: before.map_or(1, |block| block.header.height + 1),
			nonce: [seed; 32],
			..BlockHeader::default()
		};
		let mut bytes = header.to_bytes().to_vec();
		bytes.resize(3 * packet::PART_SIZE - 9, seed);
		Self { header, bytes }
	}

	pub fn id(&self) -> Hash {
		self.header.id()
	}

	/// The `TIP` that tells of it, to whoever has the number `to`.
	pub fn tip(&self, to: Id) -> Vec<u8> {
		let tip = Tip {
			header: self.header,
			len: self.bytes.len(),
			next: 1,
			work: self.header.height.into(),
			hashes: &[[0; 24]],
		};
		let mut out = [0; MAX_PACKET_SIZE];
		let len = packet::tip(to, &tip, &mut out);
		out[..len].to_vec()
	}

	/// The ask `id` for all of it, of whoever has the number `to`.
	pub fn ask(&self, id: Id, to: Id) -> Vec<u8> {
		ask(id, to, Asked::Block, (self.id(), self.header.height))
	}

	/// Its part `seq`, answering `id`.
	pub fn part(&self, id: Id, seq: u16) -> Vec<u8> {
		let mut out = [0; MAX_PACKET_SIZE];
		let len = packet::block_fragment(id, &self.bytes, seq, &mut out);
		out[..len].to_vec()
	}
}

/// An ask for the first 96 parts of anything.
pub fn ask(id: Id, to: Id, asked: Asked, (block, height): (Hash, u32)) -> Vec<u8> {
	let mut runs = [Run::default(); MAX_RUNS];
	runs[0] = Run {
		first: 0,
		count: 96,
	};
	let ask = GetBlock {
		asked,
		challenge: to,
		block,
		height,
		rate: 100 << 20,
		burst: 2,
		runs,
		len: 1,
	};
	let mut out = [0; MAX_PACKET_SIZE];
	let len = packet::get_block(id, &ask, &mut out);
	out[..len].to_vec()
}
