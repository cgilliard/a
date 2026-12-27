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

/// The schedule as runs of heights: the first and the last of each, and the
/// units each of its blocks creates. Every block after the first is in one.
pub const ERAS: [(u32, u32, u64); 3] = [
	(1, EARLY, 1500 * COIN),
	(EARLY + 1, EARLY_END, 500 * COIN),
	(EARLY_END + 1, LAST_BLOCK, 7 * COIN),
];

/// All the units there will ever be: what all outputs that exist at once
/// can come to.
pub const ALL: u64 = {
	let mut all = 0;
	let mut era = 0;
	while era < ERAS.len() {
		let (first, last, each) = ERAS[era];
		all += (last - first + 1) as u64 * each;
		era += 1;
	}
	all
};

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn the_eras_are_the_schedule() {
		for (first, last, units) in ERAS {
			for height in [first, first + 1, last - 1, last] {
				assert_eq!(new_coins(height), Some(units), "{height}");
			}
		}
		assert_eq!(ERAS[0].0, 1);
		assert_eq!(ERAS[2].1, LAST_BLOCK);
		for pair in ERAS.windows(2) {
			assert_eq!(pair[0].1 + 1, pair[1].0);
		}
	}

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
		assert_eq!(ALL, all);
	}
}
