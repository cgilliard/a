//! What the node's network begins from: the same in every node of it, and
//! so no setting of any node's. As the reference has it.
//!
//! A chain is of one network, and a network is its first header and the
//! rules the headers after it are held to: when it began, how hard the
//! first blocks are to mine, the bytes its first header holds, and the
//! work. A node started with any of these otherwise would be of another
//! network, whose first header is another, and would take nothing of this
//! one's. So they're here, and are changed only by building the node again:
//! which every node of the network is to do, and start again from an empty
//! data directory.
//!
//! The first header commits to [`NONCE`], which is to be what nobody could
//! have known before the network began: the hash of a block of Bitcoin's
//! chain that is new then, as Bitcoin's own first block has the words of
//! that day's newspaper. That's what shows that no block of this chain was
//! made before then. It's also in everything that's signed
//! ([`crate::network::MAIN`]), so nothing signed for another network is
//! good on this one.

use crate::block_body::Changes;
use crate::block_bytes::body_of;
use crate::block_check::Rules;
use crate::domain::Hash;
use crate::header::Header;
use crate::reach::Reach;
use crate::state_tree::empty_hash;
use crate::target::{Schedule, Target};
use crate::work::{self, Params};

/// When the network began, in seconds since the start of 1970: the time of
/// its first header. How hard a block is to mine goes by how far the chain
/// is ahead of a block every ten minutes since then, or behind.
pub const TIMESTAMP: u64 = 1_798_070_400;

/// How many of its highest bits are nothing in the target of the first
/// block: where the difficulty starts. From there it goes by the schedule,
/// harder or easier, down to the floor.
pub const INITIAL_DIFFICULTY_ZEROS: u32 = 7;

/// How many of its highest bits are nothing in the easiest target there may
/// be, however far the chain falls behind: the floor. A value of its own,
/// not the initial one's (here one bit easier, to show they're apart); 0
/// would be no floor at all.
pub const FLOOR_DIFFICULTY_ZEROS: u32 = 6;

// The floor is no harder than where the difficulty starts: else the start
// would be the floor's.
const _: () = assert!(FLOOR_DIFFICULTY_ZEROS <= INITIAL_DIFFICULTY_ZEROS);

/// What the first header holds for its miner's bytes: which tells one
/// network from another that began at the same time.
pub const NAMED: Hash = *b"tabminer: a network for trying..";

/// What the first header commits to as its nonce: the hash of a Bitcoin
/// block that is new when the network begins, as a block explorer writes
/// it. (It's no nonce that meets a target: the first header is asked to
/// meet none.) Nothing yet: the network there is is for trying the node out.
pub const NONCE: Hash = hex("0000000000000000000000000000000000000000000000000000000000000000");

/// The network's work: the chain's.
pub const WORK: Params = Params::MAIN;

/// What the network is known by ([`Genesis::identity`]), and what the work
/// of its first header comes to: its mix ([`Genesis::first`]).
///
/// A node is to know the first header before it does anything, but its
/// work takes the making of the cache all work is done with. It's the same
/// for every node of the network, so it's here, and no node does it. It's
/// used only for the network it's of: were anything above changed and this
/// not, the network would be known by another hash, this would be of no
/// network there is, and the work would be done. (A test does the work and
/// holds this to it, and says what this is to be where it isn't.)
pub const FIRST_WORKED: (Hash, Hash) = (
	hex("e63837b91f54ef8a7ead13ad6cbf7f1f951a940c56bc18bcf7d5a15ef0a4e685"),
	hex("b2c30af2dbce49166ed46c2c95a61cff6117174290575c2a23f170f33f5ddf72"),
);

/// A network's beginning, and the rules of its chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Genesis {
	/// The time of the first header.
	pub began: u64,
	/// The first header's miner's bytes.
	pub named: Hash,
	/// The first header's nonce.
	pub nonce: Hash,
	pub schedule: Schedule,
	pub work: Params,
	/// What the chain begins with: the position the first new output takes,
	/// and the state's hash. Nothing, on the main network; a dev network
	/// may begin with many outputs (see `dev`).
	pub next: u64,
	pub state: Hash,
}

/// The network, from all of the above: a block every ten minutes, the
/// difficulty starting at the first target and free to go either way, down
/// to the floor.
pub fn genesis() -> Genesis {
	let first = Target::of_zeros(INITIAL_DIFFICULTY_ZEROS);
	let floor = Target::of_zeros(FLOOR_DIFFICULTY_ZEROS);
	Genesis {
		began: TIMESTAMP,
		named: NAMED,
		nonce: NONCE,
		schedule: Schedule::main(first, floor),
		work: WORK,
		next: 0,
		state: crate::state::of_outputs(&empty_hash()),
	}
}

impl Genesis {
	/// How far the chain has come at its first header: what it begins with
	/// (on the main network, nothing), and no header before. Where every
	/// chain's proof begins.
	pub fn reach(&self) -> Reach {
		Reach {
			height: 0,
			next: self.next,
			state: self.state,
			tip: [0; 32],
		}
	}

	/// The first header, but for its mix.
	fn unworked(&self) -> Header {
		Header {
			before: [0; 32],
			height: 0,
			time: self.began,
			body: body_of(&Changes::default()),
			state: self.state,
			statement: self.reach().hash(),
			aux: self.named,
			mix: [0; 32],
			nonce: self.nonce,
		}
	}

	/// What the network is known by: a hash of all its first header's work
	/// is done on, and of what kind the work is.
	pub fn identity(&self) -> Hash {
		let header = self.unworked();
		let work = &self.work;
		let params = [
			work.steps,
			work.reads,
			work.log_items,
			work.log_most,
			work.epoch,
			work.log_cache,
		];
		let mut key = [0; 32 + 32 + 6 * 4];
		key[..32].copy_from_slice(&header.work());
		key[32..64].copy_from_slice(&header.nonce);
		for (four, param) in key[64..].as_chunks_mut::<4>().0.iter_mut().zip(params) {
			four.copy_from_slice(&param.to_le_bytes());
		}
		crate::blake3::hash(&key)
	}

	/// The first header. Its mix is what its work comes to, with its nonce,
	/// so the proof of the block after it shows its work as any other
	/// header's. It meets no target, and is asked to meet none. Its work is
	/// done only for a network whose mix isn't known ([`FIRST_WORKED`]).
	pub fn first(&self) -> Header {
		let header = self.unworked();
		let mix = match self.identity() == FIRST_WORKED.0 {
			true => FIRST_WORKED.1,
			false => work::work(&self.work, 0, &header.work(), &header.nonce).mix,
		};
		Header { mix, ..header }
	}

	/// What the network's blocks are held to ([`crate::block_check`]).
	pub fn rules(&self) -> Rules {
		Rules {
			begin: self.reach().hash(),
			began: self.began,
			schedule: self.schedule,
			work: self.work,
		}
	}
}

/// The 32 bytes the 64 digits of base sixteen `digits` are, the first two
/// digits the first byte. Anything else isn't built.
const fn hex(digits: &str) -> Hash {
	let digits = digits.as_bytes();
	assert!(digits.len() == 64, "a hash is 64 digits");
	let mut bytes = [0; 32];
	let mut at = 0;
	while at < 32 {
		bytes[at] = (digit(digits[2 * at]) << 4) | digit(digits[2 * at + 1]);
		at += 1;
	}
	bytes
}

/// What the digit of base sixteen `byte` is worth.
const fn digit(byte: u8) -> u8 {
	match byte {
		b'0'..=b'9' => byte - b'0',
		b'a'..=b'f' => byte - b'a' + 10,
		b'A'..=b'F' => byte - b'A' + 10,
		_ => panic!("a digit of base sixteen"),
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	fn hex_of(bytes: &Hash) -> String {
		bytes.iter().map(|b| format!("{b:02x}")).collect()
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_what_the_first_header_comes_to() {
		// What's here for the first header's work is what it comes to, of
		// the network as nodes have it, and of that network alone.
		let genesis = genesis();
		let header = genesis.unworked();
		let worked = work::work(&genesis.work, 0, &header.work(), &header.nonce);
		assert_eq!(
			(hex_of(&FIRST_WORKED.0), hex_of(&FIRST_WORKED.1)),
			(hex_of(&genesis.identity()), hex_of(&worked.mix)),
			"FIRST_WORKED is to be the second of these"
		);
		assert_eq!(genesis.first().mix, worked.mix);
		assert_eq!(genesis.first().worked(&genesis.work), Some(worked.result));
	}

	#[test]
	fn the_difficulty_starts_at_the_first_target_and_goes_either_way() {
		let schedule = genesis().schedule;
		let first = Target::of_zeros(INITIAL_DIFFICULTY_ZEROS);
		let day = 24 * 3600;
		// On time: the first target. Ahead: harder. Behind: easier than the
		// first, until the floor, and no easier.
		assert_eq!(schedule.after(TIMESTAMP, 144, TIMESTAMP + day), first);
		assert!(schedule.after(TIMESTAMP, 144, TIMESTAMP + day / 2) < first);
		let behind = schedule.after(TIMESTAMP, 0, TIMESTAMP + 2 * day);
		assert!(
			behind > first,
			"a chain behind gets easier than the first target"
		);
		let floor = Target::of_zeros(FLOOR_DIFFICULTY_ZEROS);
		assert_eq!(schedule.after(TIMESTAMP, 0, TIMESTAMP + 400 * day), floor);
		assert_eq!(schedule.most, floor);
	}

	#[test]
	fn the_network() {
		// The network is what's here, and its first header commits to all
		// of it: another of any is another first header, and so another
		// network.
		let genesis = genesis();
		let header = genesis.first();
		assert_eq!(
			(header.time, header.aux, header.nonce, header.height),
			(TIMESTAMP, NAMED, NONCE, 0)
		);
		let empty = crate::state::of_outputs(&empty_hash());
		assert_eq!((header.before, header.state), ([0; 32], empty));
		assert_eq!(header.statement, genesis.reach().hash());
		assert_eq!(genesis.reach().next, 0);
		let first = Target::of_zeros(INITIAL_DIFFICULTY_ZEROS);
		assert_eq!(genesis.schedule.after(TIMESTAMP, 0, TIMESTAMP), first);
		let rules = genesis.rules();
		assert_eq!(rules.begin, header.statement);
		assert_eq!((rules.began, rules.work), (TIMESTAMP, WORK));
		// Each changed: another identity. (Its first header's work isn't
		// done: only what it's done on is held to.)
		let mut others = [genesis; 6];
		others[0].began += 1;
		others[1].named[0] ^= 1;
		others[2].nonce[31] ^= 1;
		others[3].work.steps += 1;
		others[4].next += 1;
		others[5].state[0] ^= 1;
		for other in others {
			assert_ne!(other.identity(), genesis.identity());
		}
		for other in others.iter().filter(|o| o.work == genesis.work) {
			assert_ne!(other.unworked().id(), genesis.unworked().id());
		}
		// What it begins with is in the first header, and where proofs begin.
		let (header, reach) = (others[5].unworked(), others[5].reach());
		assert_eq!(
			(header.state, reach.state),
			(others[5].state, others[5].state)
		);
		assert_eq!(others[4].reach().next, 1);
		for other in &others[4..] {
			assert_ne!(other.rules().begin, genesis.rules().begin);
		}
		// But not the first target: that's a rule of the nodes, and in no
		// header and no proof.
		let twelve = Target::of_zeros(12);
		let harder = Genesis {
			schedule: Schedule::main(twelve, twelve),
			..genesis
		};
		assert_eq!(harder.identity(), genesis.identity());
		// A hash, as it's written: the first two digits the first byte.
		let bitcoin = "000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f";
		let bytes = hex(bitcoin);
		assert_eq!((bytes[0], bytes[8], bytes[31]), (0, 0x9c, 0x6f));
		assert_eq!(hex_of(&bytes), bitcoin);
		assert_eq!(hex(&"AB".repeat(32)), [0xab; 32]);
	}

	#[test]
	#[should_panic(expected = "a digit of base sixteen")]
	fn no_digit() {
		hex(&"g".repeat(64));
	}
}
