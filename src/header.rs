//! A block's header: what a node keeps of every block, and what the work is
//! done on. The reference's, 236 bytes.
//!
//! A header names the header before it, says what its block does and what
//! the state is after it, and has what the work was done with. It's hashed
//! in three:
//!
//! - **The rest:** what the proofs hold to but don't read: the height, the
//!   time, what the block spends and makes, the state after, and the
//!   miner's own bytes.
//! - **What the work is done on:** the id of the header before, what the
//!   chain's proof states with this block in, and the rest. It's all of the
//!   header but the nonce and the mix, and what a miner hashes with one
//!   nonce after another ([`crate::work`]).
//! - **The id:** that, the nonce and the mix. It's what the next header
//!   names.
//!
//! A block's proof shows the work of the header before it: the id is made
//! there from what the work was done on, the nonce and the mix the work came
//! to, so a header of that id is one whose mix is the work's. Whether the
//! result meets a target is for a node to see, from the header and two
//! hashes ([`Header::claimed`]).

use crate::domain::{self, Domain, Hash};
use crate::target::Target;
use crate::work::{self, Params};

/// How many seconds after now a header's time may be.
pub const AHEAD: u64 = 2 * 3600;

/// Of how many headers before it a header's time must be after the middle
/// one.
pub const MEDIAN: usize = 11;

/// Why a header doesn't follow the one before.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Invalid {
	/// It names another header before it.
	Orphan,
	/// It isn't one more in height.
	Height,
	/// Its time isn't after the middle one of those before.
	Early,
	/// Its time is too far after now.
	Late,
	/// What it claims its work comes to doesn't meet its target.
	Target,
	/// Its mix isn't what its work comes to.
	Work,
}

/// A header.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Header {
	/// The id of the header before: zeros, for the first.
	pub before: Hash,
	pub height: u32,
	/// When it was made, in seconds.
	pub time: u64,
	/// What the block spends and makes, hashed.
	pub body: Hash,
	/// The state after the block.
	pub state: Hash,
	/// What the chain's proof states with this block in.
	pub statement: Hash,
	/// The miner's own bytes: anything.
	pub aux: Hash,
	/// What the work mixed, hashed, and the nonce it was done with.
	pub mix: Hash,
	pub nonce: Hash,
}

/// How many bytes a header is.
pub const BYTES: usize = 236;

impl Header {
	/// The hash of what the proofs hold to and don't read.
	pub fn rest(&self) -> Hash {
		let (height, time) = (self.height.to_le_bytes(), self.time.to_le_bytes());
		domain::hash(
			Domain::HeaderRest,
			&[&height, &time, &self.body, &self.state, &self.aux],
		)
	}

	/// What the work is done on: all but the nonce and the mix.
	pub fn work(&self) -> Hash {
		domain::hash(
			Domain::HeaderWork,
			&[&self.before, &self.statement, &self.rest()],
		)
	}

	/// The id.
	pub fn id(&self) -> Hash {
		domain::hash(Domain::Header, &[&self.work(), &self.nonce, &self.mix])
	}

	/// The result the header's work comes to if its mix is what the work
	/// does: two hashes, and no work. To be held against its target before
	/// the work is done again.
	pub fn claimed(&self) -> Hash {
		work::claimed(&self.work(), &self.nonce, &self.mix)
	}

	/// The result of the header's work, if its mix is what the work comes
	/// to: with no table, from the text. It's then to be held against the
	/// header's target.
	pub fn worked(&self, params: &Params) -> Option<Hash> {
		work::checked(params, self.height, &self.work(), &self.nonce, &self.mix)
	}

	/// Whether the header follows `before`, at the time `now`, for two
	/// hashes and no work: it names it and is one higher; its time is after
	/// the middle one of `times` (those of `before` and of up to ten headers
	/// before that, in any order) and no more than [`AHEAD`] after now; and
	/// what it claims its work comes to meets `target`, the target after
	/// `before`. The work itself is done by [`Header::checked`].
	pub fn follows(
		&self,
		before: &Header,
		times: &[u64],
		now: u64,
		target: &Target,
	) -> Result<(), Invalid> {
		assert!(!times.is_empty() && times.len() <= MEDIAN, "1 to 11 times");
		if self.before != before.id() {
			return Err(Invalid::Orphan);
		}
		if before.height.checked_add(1) != Some(self.height) {
			return Err(Invalid::Height);
		}
		let mut sorted = [0; MEDIAN];
		let sorted = &mut sorted[..times.len()];
		sorted.copy_from_slice(times);
		sorted.sort_unstable();
		if self.time <= sorted[sorted.len() / 2] {
			return Err(Invalid::Early);
		}
		if self.time > now.saturating_add(AHEAD) {
			return Err(Invalid::Late);
		}
		if !target.met(&self.claimed()) {
			return Err(Invalid::Target);
		}
		Ok(())
	}

	/// Whether the header follows `before` as [`Header::follows`] has it,
	/// and its work was done: its mix is what the work comes to, so the
	/// result it claims is the work's.
	pub fn checked(
		&self,
		(before, times): (&Header, &[u64]),
		now: u64,
		target: &Target,
		params: &Params,
	) -> Result<(), Invalid> {
		self.follows(before, times, now, target)?;
		match self.worked(params) {
			Some(_) => Ok(()),
			None => Err(Invalid::Work),
		}
	}

	/// The header as it's sent and kept.
	pub fn to_bytes(&self) -> [u8; BYTES] {
		let mut bytes = [0; BYTES];
		bytes[..32].copy_from_slice(&self.before);
		bytes[32..36].copy_from_slice(&self.height.to_le_bytes());
		bytes[36..44].copy_from_slice(&self.time.to_le_bytes());
		let hashes = [
			&self.body,
			&self.state,
			&self.statement,
			&self.aux,
			&self.mix,
			&self.nonce,
		];
		let (thirty_twos, _) = bytes[44..].as_chunks_mut::<32>();
		for (to, hash) in thirty_twos.iter_mut().zip(hashes) {
			*to = *hash;
		}
		bytes
	}

	/// The header `bytes` are: any bytes of that length are one.
	pub fn from_bytes(bytes: &[u8; BYTES]) -> Self {
		let hash = |from: usize| -> Hash { bytes[from..from + 32].try_into().expect("32 bytes") };
		Self {
			before: hash(0),
			height: u32::from_le_bytes(bytes[32..36].try_into().expect("four bytes")),
			time: u64::from_le_bytes(bytes[36..44].try_into().expect("eight bytes")),
			body: hash(44),
			state: hash(76),
			statement: hash(108),
			aux: hash(140),
			mix: hash(172),
			nonce: hash(204),
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::domain::hash as hash_in;
	use crate::work::work;

	/// Work that is quick.
	const SMALL: Params = Params {
		steps: 4,
		reads: 2,
		log_items: 6,
		log_most: 8,
		epoch: 10,
		log_cache: 6,
	};

	fn header() -> Header {
		Header {
			before: [1; 32],
			height: 0x0102_0304,
			time: 0x1112_1314_1516_1718,
			body: [2; 32],
			state: [3; 32],
			statement: [4; 32],
			aux: [5; 32],
			mix: [6; 32],
			nonce: [7; 32],
		}
	}

	#[test]
	fn header_bytes() {
		// Each thing at its place, numbers the lowest byte first: and
		// back again.
		let header = header();
		let bytes = header.to_bytes();
		assert_eq!(bytes.len(), BYTES);
		assert_eq!(bytes[..32], [1; 32]);
		assert_eq!(bytes[32..36], [4, 3, 2, 1]);
		assert_eq!(
			bytes[36..44],
			[0x18, 0x17, 0x16, 0x15, 0x14, 0x13, 0x12, 0x11]
		);
		for (at, of) in [(44, 2), (76, 3), (108, 4), (140, 5), (172, 6), (204, 7)] {
			assert_eq!(bytes[at..at + 32], [of; 32]);
		}
		assert_eq!(Header::from_bytes(&bytes), header);
	}

	#[test]
	fn header_hashes() {
		let header = header();
		let (height, time) = (header.height.to_le_bytes(), header.time.to_le_bytes());
		let rest = hash_in(
			Domain::HeaderRest,
			&[&height, &time, &[2; 32], &[3; 32], &[5; 32]],
		);
		assert_eq!(header.rest(), rest);
		let work = hash_in(Domain::HeaderWork, &[&[1; 32], &[4; 32], &rest]);
		assert_eq!(header.work(), work);
		assert_eq!(
			header.id(),
			hash_in(Domain::Header, &[&work, &[7; 32], &[6; 32]])
		);
		// Every part of a header is in its id: and the nonce and the
		// mix are not in what the work is done on.
		let others = [
			Header {
				before: [9; 32],
				..header
			},
			Header {
				height: 9,
				..header
			},
			Header { time: 9, ..header },
			Header {
				body: [9; 32],
				..header
			},
			Header {
				state: [9; 32],
				..header
			},
			Header {
				statement: [9; 32],
				..header
			},
			Header {
				aux: [9; 32],
				..header
			},
		];
		for other in others {
			assert_ne!(other.work(), header.work());
			assert_ne!(other.id(), header.id());
		}
		for other in [
			Header {
				mix: [9; 32],
				..header
			},
			Header {
				nonce: [9; 32],
				..header
			},
		] {
			assert_eq!(other.work(), header.work());
			assert_ne!(other.id(), header.id());
		}
	}

	#[test]
	fn header_worked() {
		// A header whose mix is the work's has a result: and one with
		// any other mix has none.
		let mut header = Header {
			height: 3,
			..header()
		};
		assert_eq!(header.worked(&SMALL), None);
		let worked = work(&SMALL, 3, &header.work(), &header.nonce);
		header.mix = worked.mix;
		assert_eq!(header.worked(&SMALL), Some(worked.result));
		assert_eq!(header.claimed(), worked.result);
		// The work is of the table of the header's height.
		header.height = 25;
		assert_eq!(header.worked(&SMALL), None);
	}

	/// A header after `before` at the time `time`, its work done.
	fn after(before: &Header, time: u64) -> Header {
		let mut header = Header {
			before: before.id(),
			height: before.height + 1,
			time,
			..header()
		};
		header.mix = work(&SMALL, header.height, &header.work(), &header.nonce).mix;
		header
	}

	#[test]
	fn header_follows() {
		let before = Header {
			height: 7,
			time: 1000,
			..header()
		};
		let (now, easy) = (1000, Target::MOST);
		let header = after(&before, 1001);
		// The times of the header before and those before it, in any order,
		// as few as there are: the middle one is the sixth of eleven.
		let times = [1000, 400, 900, 300, 800, 200, 700, 100, 600, 0, 500];
		let check = |header: &Header, times: &[u64], now, target: &Target| {
			header.checked((&before, times), now, target, &SMALL)
		};
		assert_eq!(check(&header, &times, now, &easy), Ok(()));
		assert_eq!(check(&after(&before, 501), &times, now, &easy), Ok(()));
		assert_eq!(
			check(&after(&before, 500), &times, now, &easy),
			Err(Invalid::Early)
		);
		assert_eq!(
			check(&after(&before, 1000), &[1000], now, &easy),
			Err(Invalid::Early)
		);
		assert_eq!(
			check(&after(&before, 600), &[1000, 0], now, &easy),
			Err(Invalid::Early)
		);
		assert_eq!(check(&after(&before, 1001), &[1000, 0], now, &easy), Ok(()));
		// No more than two hours ahead of now.
		let ahead = 1000 + AHEAD;
		assert_eq!(check(&after(&before, ahead), &times, now, &easy), Ok(()));
		assert_eq!(
			check(&after(&before, ahead + 1), &times, now, &easy),
			Err(Invalid::Late)
		);
		assert_eq!(
			check(&after(&before, u64::MAX), &times, u64::MAX, &easy),
			Ok(())
		);
		// Of the header before, one higher.
		let orphan = Header {
			before: [9; 32],
			..header
		};
		assert_eq!(check(&orphan, &times, now, &easy), Err(Invalid::Orphan));
		let mut higher = Header {
			height: 9,
			..header
		};
		higher.mix = work(&SMALL, 9, &higher.work(), &higher.nonce).mix;
		assert_eq!(check(&higher, &times, now, &easy), Err(Invalid::Height));
		let last = Header {
			height: u32::MAX,
			..before
		};
		let top = Header {
			before: last.id(),
			height: 0,
			..header
		};
		assert_eq!(top.follows(&last, &times, now, &easy), Err(Invalid::Height));
		// Its claim held to the target, for no work; then the work done.
		let hard = Target::of_zeros(256);
		assert_eq!(
			header.follows(&before, &times, now, &hard),
			Err(Invalid::Target)
		);
		let unworked = Header {
			mix: [0; 32],
			..header
		};
		let claimed = Target::from_bytes(&unworked.claimed());
		assert_eq!(unworked.follows(&before, &times, now, &claimed), Ok(()));
		assert_eq!(check(&unworked, &times, now, &claimed), Err(Invalid::Work));
	}

	#[test]
	#[should_panic(expected = "1 to 11 times")]
	fn no_times() {
		header().follows(&header(), &[], 0, &Target::MOST).ok();
	}

	#[test]
	#[should_panic(expected = "1 to 11 times")]
	fn too_many_times() {
		header().follows(&header(), &[0; 12], 0, &Target::MOST).ok();
	}

	#[test]
	fn nothing_allocates() {
		let before = header();
		let header = after(&before, before.time + 1);
		let n = crate::test_support::allocations_during(|| {
			let checked = header.checked(
				(&before, &[before.time]),
				before.time,
				&Target::MOST,
				&SMALL,
			);
			assert!(checked.is_ok());
			assert_eq!(Header::from_bytes(&header.to_bytes()), header);
		});
		assert_eq!(n, 0);
	}
}
