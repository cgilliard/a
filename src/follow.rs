//! How a thread goes along with the chain by itself, as the mempool's and the
//! wallet's do ([`crate::mempool`], [`crate::wallet_thread`]). It looks at which block
//! the state is after ([`tip_of`]), and finds its way there from the last block it went
//! through ([`Way`]): down to where the two chains part, if they do, and up from there.
//! The blocks are kept for a week, those undone too.
//!
//! So it needs nobody to tell it what became of the chain. Whoever moved the chain never
//! waits for it, and one that was slow, or has just started, catches up in the same way.

use crate::blocks;
use crate::domain::Hash;
use crate::error::Error;
use crate::page_file::Disk;
use crate::state::{self, MAX_REORG, StateView};
use crate::touch;

/// A block of the chain: its height and id. Before the first, the id is zeros,
/// as the state has it.
pub type At = (u32, Hash);

/// The way from one block to another.
pub struct Way {
	/// The blocks that aren't on the other's chain, the highest first.
	pub behind: Vec<At>,
	/// Where the two part: the last block that's on both.
	pub parted: At,
	/// The blocks from there on, the next one last.
	pub ahead: Vec<At>,
}

impl Way {
	/// None, with room for the longest. Allocates: made once.
	#[allow(clippy::new_without_default)]
	pub fn new() -> Self {
		let room = || {
			let mut room = Vec::with_capacity(MAX_REORG + 1);
			touch::vec(&mut room, (0, [0; 32]));
			room
		};
		Self {
			behind: room(),
			parted: (0, [0; 32]),
			ahead: room(),
		}
	}

	/// Finds the one from `from` to `to`, by the headers of `blocks`. False if there's
	/// none: a block between isn't kept, as when the state was taken from others, and
	/// not come to block by block.
	pub fn find<D: Disk>(
		&mut self,
		from: At,
		to: At,
		blocks: &mut blocks::Reader<D>,
	) -> Result<bool, Error> {
		let mut view = blocks.view()?;
		let mut before = |(height, id): At| -> Result<Option<At>, Error> {
			let kept = match height {
				0 => None,
				_ => view.get(height, &id)?,
			};
			Ok(kept.map(|kept| match height {
				1 => (0, [0; 32]),
				_ => (height - 1, kept.header.before),
			}))
		};
		self.behind.clear();
		self.ahead.clear();
		let (mut ours, mut its) = (from, to);
		while ours != its {
			// The higher goes down, or both if they're as high.
			let (down, up) = (ours.0 >= its.0, its.0 >= ours.0);
			for (go, at, list) in [
				(up, &mut its, &mut self.ahead),
				(down, &mut ours, &mut self.behind),
			] {
				if !go {
					continue;
				}
				let Some(next) = before(*at)?.filter(|_| list.len() < list.capacity()) else {
					return Ok(false);
				};
				list.push(*at);
				*at = next;
			}
		}
		self.parted = ours;
		Ok(true)
	}
}

/// The block that the state is after, by `state`, and the next position there.
pub fn tip_of<D: Disk>(state: &mut state::Reader<D>) -> Result<(At, u64), Error> {
	Ok(tip_in(&state.view()?))
}

/// The same, as `view` has it.
pub fn tip_in<D: Disk>(view: &StateView<'_, D>) -> (At, u64) {
	let state = view.reading();
	let height = u32::try_from(state.blocks()).unwrap_or(u32::MAX);
	((height, state.tip()), state.next_position())
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::temp_dir;
	use crate::transaction::output;
	use crate::wallet_thread::tests::Chain;

	#[test]
	fn the_way_goes_down_to_where_two_chains_part_and_up_the_other() {
		let dir = temp_dir("follow-way");
		let mut chain = Chain::new(&dir, &[]);
		let (mut state, mut blocks) = chain.store.followed_by().unwrap();
		let mut way = Way::new();
		let made = |value| [output(&[1; 32], value, &[0; 16])];
		// From before the first block to the last, and back.
		let begun = (0, [0; 32]);
		let (parts, next) = tip_of(&mut state).unwrap();
		assert_eq!(parts, (chain.store.tip().height, chain.store.tip().id()));
		assert_eq!(next, 0);
		assert!(way.find(begun, parts, &mut blocks).unwrap());
		assert_eq!((way.behind.len(), way.parted), (0, begun));
		let heights: Vec<u32> = way.ahead.iter().map(|at| at.0).collect();
		assert_eq!(heights, (1..=parts.0).rev().collect::<Vec<_>>());
		assert!(way.find(parts, begun, &mut blocks).unwrap());
		assert_eq!((way.ahead.len(), way.parted), (0, begun));
		assert_eq!(way.behind.len() as u32, parts.0);
		// From one branch to another, which is longer, and back.
		let mut tips = Vec::new();
		for (branch, len) in [(1, 1), (2, 3)] {
			for _ in 0..len {
				chain.block(&[], &made(1_000_000 * branch), &[]);
				tips.push((chain.store.tip().height, chain.store.tip().id()));
			}
			if branch == 1 {
				chain.undo(1);
			}
		}
		assert_eq!(tip_of(&mut state).unwrap(), (tips[3], 3));
		assert!(way.find(tips[0], tips[3], &mut blocks).unwrap());
		assert_eq!((&way.behind[..], way.parted), (&tips[..1], parts));
		assert_eq!(way.ahead, [tips[3], tips[2], tips[1]]);
		assert!(way.find(tips[3], tips[0], &mut blocks).unwrap());
		assert_eq!(way.behind, [tips[3], tips[2], tips[1]]);
		assert_eq!((&way.ahead[..], way.parted), (&tips[..1], parts));
		// There's none to go from where it is, and none from a block that isn't kept.
		assert!(way.find(tips[3], tips[3], &mut blocks).unwrap());
		assert_eq!((way.behind.len(), way.ahead.len()), (0, 0));
		assert!(!way.find((3, [9; 32]), tips[3], &mut blocks).unwrap());
		drop((state, blocks, chain));
		std::fs::remove_dir_all(&dir).unwrap();
	}
}
