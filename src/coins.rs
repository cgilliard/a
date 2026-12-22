//! The coins each block creates, and where the chain ends.
//!
//! 1,500 a block for three and a half years, 500 for as long again, then 7 for
//! a thousand years. After that there are no more blocks. (Those are years of
//! a block every ten minutes.)

/// A coin, in the units that values are in.
pub const COIN: u64 = 10_000_000_000;

/// The blocks of each of the first two periods, and of the third.
const EARLY: u32 = 183_960;
const LATE: u32 = 52_560_000;
/// The last block of the second.
const EARLY_END: u32 = 2 * EARLY;

/// The height of the last block there can be.
pub const LAST_BLOCK: u32 = EARLY_END + LATE;

/// How many units the block at `height` creates. The first block, at height 0,
/// creates none. `None` past the last.
pub fn new_coins(height: u32) -> Option<u64> {
	let coins = match height {
		0 => 0,
		1..=EARLY => 1500,
		_ if height <= EARLY_END => 500,
		_ if height <= LAST_BLOCK => 7,
		_ => return None,
	};
	Some(coins * COIN)
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn the_schedule() {
		for (height, coins) in [
			(0, Some(0)),
			(1, Some(1500)),
			(183_960, Some(1500)),
			(183_961, Some(500)),
			(367_920, Some(500)),
			(367_921, Some(7)),
			(52_927_920, Some(7)),
			(52_927_921, None),
			(u32::MAX, None),
		] {
			assert_eq!(new_coins(height), coins.map(|c| c * COIN), "{height}");
		}
	}

	/// 735.84 million coins, which fit in 64 bits, and so does any sum of
	/// outputs that exist.
	#[test]
	fn all_there_will_ever_be() {
		let periods = [(EARLY, 1), (EARLY, EARLY + 1), (LATE, LAST_BLOCK)];
		let all: u64 = periods
			.iter()
			.map(|(blocks, height)| u64::from(*blocks) * new_coins(*height).unwrap())
			.sum();
		assert_eq!(all, 735_840_000 * COIN);
	}
}
