//! What a block's transactions do to the state together, and the rules they
//! have to keep (see `docs/transactions.md`).
//!
//! A block doesn't hold its transactions, only the positions they spend and
//! the outputs they make. That they kept the rules is for its proof to show;
//! this is for whoever makes the block, and says what the proof has to prove.
//!
//! All memory is taken by `BlockBody::new`, for the largest block.

use crate::coins::new_coins;
use crate::error::{Code, Error};
use crate::state::{MAX_BODY, MAX_CHANGES};
use crate::state_tree::{OUTPUT, Output};
use crate::touch;
use crate::transaction::{Signed, value};

/// The bytes a block has for each output it spends: its position.
const SPEND: usize = 6;

pub struct BlockBody {
	spent: Vec<u64>,
	outputs: Vec<Output>,
	/// What all that it spends is worth, and all that it makes.
	value_in: u128,
	value_out: u128,
}

/// What a whole block does: see `StateChange`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Changes<'a> {
	/// By position.
	pub spent: &'a [u64],
	pub outputs: &'a [Output],
}

impl BlockBody {
	#[allow(clippy::new_without_default)]
	pub fn new() -> Self {
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		touch::vec(&mut spent, 1);
		let mut outputs = Vec::with_capacity(MAX_BODY / OUTPUT);
		touch::vec(&mut outputs, [1; OUTPUT]);
		Self {
			spent,
			outputs,
			value_in: 0,
			value_out: 0,
		}
	}

	/// Starts another block.
	pub fn clear(&mut self) {
		self.spent.clear();
		self.outputs.clear();
		(self.value_in, self.value_out) = (0, 0);
	}

	/// Adds a transaction. `unspent` gives the output at a position in the
	/// state before the block, if there's one that isn't spent: so a block
	/// can't spend what it makes itself. If this fails, the block is as it
	/// was.
	pub fn add(
		&mut self,
		transaction: &Signed,
		mut unspent: impl FnMut(u64) -> Result<Option<Output>, Error>,
	) -> Result<(), Error> {
		let transaction = transaction.transaction();
		let (spends, outputs) = (transaction.positions(), transaction.outputs());
		let length = (self.spent.len() + spends.len()) * SPEND
			+ (self.outputs.len() + outputs.len()) * OUTPUT;
		if length > MAX_BODY {
			return Err(Error::new(Code::BlockTooLong));
		}
		let mut value_in = 0;
		for (position, output) in transaction.spends() {
			match unspent(position)? {
				None => return Err(Error::new(Code::OutputMissing(position))),
				Some(there) if there != output => {
					return Err(Error::new(Code::OutputDiffers(position)));
				}
				Some(_) => value_in += u128::from(value(&output)),
			}
		}
		self.spent.extend(spends);
		self.outputs.extend_from_slice(outputs);
		self.value_in += value_in;
		self.value_out += outputs.iter().map(|o| u128::from(value(o))).sum::<u128>();
		Ok(())
	}

	/// What the block at `height` still has to pay out: fees and new coins,
	/// for whoever makes it. Fails if its outputs are worth too much already.
	pub fn left_over(&self, height: u32) -> Result<u64, Error> {
		let Some(new) = new_coins(height) else {
			return Err(Error::new(Code::PastLastBlock(height)));
		};
		(self.value_in + u128::from(new))
			.checked_sub(self.value_out)
			.and_then(|left| left.try_into().ok())
			.ok_or_else(|| Error::new(Code::BlockUnbalanced))
	}

	/// What the block does, as [`BlockBody::finish`] last gave it: not
	/// checked again.
	pub fn changes(&self) -> Changes<'_> {
		Changes {
			spent: &self.spent,
			outputs: &self.outputs,
		}
	}

	/// What the block at `height` does, if it keeps the rules.
	pub fn finish(&mut self, height: u32) -> Result<Changes<'_>, Error> {
		if self.left_over(height)? != 0 {
			return Err(Error::new(Code::BlockUnbalanced));
		}
		self.spent.sort_unstable();
		if let Some(twice) = self.spent.windows(2).find(|pair| pair[0] == pair[1]) {
			return Err(Error::new(Code::SpentTwice(twice[0])));
		}
		Ok(Changes {
			spent: &self.spent,
			outputs: &self.outputs,
		})
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::coins::{COIN, LAST_BLOCK};
	use crate::page_file::tests::SimDisk;
	use crate::state::tests::load;
	use crate::state::{StateChange, Verified};
	use crate::state_tree::tests::hash_of;
	use crate::test_support::{FuzzRng, allocations_during};
	use crate::transaction::{Address, Draft, Input, Transaction, address, output};
	use std::collections::BTreeMap;

	const A: Address = [1; 32];
	const B: Address = [2; 32];

	type Unspent = BTreeMap<u64, Output>;

	fn paid(address: &Address, value: u64) -> Output {
		output(address, value, &[9; 16])
	}

	/// Three outputs there are to spend.
	fn unspent() -> Unspent {
		[(3, paid(&A, 100)), (5, paid(&A, 200)), (8, paid(&B, 300))].into()
	}

	/// Spends the outputs at `positions` as `key`.
	fn spend(unspent: &Unspent, key: Address, positions: &[u64], outputs: &[Output]) -> Draft {
		let inputs = positions.iter().map(|p| (key, Input::of(*p, &unspent[p])));
		Draft::new(&inputs.collect::<Vec<_>>(), outputs).unwrap()
	}

	fn add(body: &mut BlockBody, unspent: &Unspent, draft: &Draft) -> Result<(), Error> {
		let transaction = Transaction::read(draft.as_bytes()).unwrap();
		body.add(&Signed::without_checking(transaction), |position| {
			Ok(unspent.get(&position).copied())
		})
	}

	fn error<T>(result: Result<T, Error>) -> Code {
		let Err(e) = result else {
			panic!("no error");
		};
		e.code().clone()
	}

	#[test]
	fn a_block_balances_as_a_whole() {
		let unspent = unspent();
		let mut body = BlockBody::new();
		let new = 1500 * COIN;
		// A fee of 10, and one that takes 5 more than it has.
		let first = spend(&unspent, B, &[8], &[paid(&A, 290)]);
		let second = spend(&unspent, A, &[5], &[paid(&B, 205)]);
		add(&mut body, &unspent, &first).unwrap();
		assert_eq!(body.left_over(1).unwrap(), new + 10);
		add(&mut body, &unspent, &second).unwrap();
		assert_eq!(body.left_over(1).unwrap(), new + 5);
		assert_eq!(error(body.finish(1)), Code::BlockUnbalanced);
		let rest = Draft::new(&[], &[paid(&A, new + 5)]).unwrap();
		add(&mut body, &unspent, &rest).unwrap();
		assert_eq!(
			body.finish(1).unwrap(),
			Changes {
				spent: &[5, 8],
				outputs: &[paid(&A, 290), paid(&B, 205), paid(&A, new + 5)],
			}
		);
		// Too much for a block with fewer new coins.
		assert_eq!(error(body.finish(200_000)), Code::BlockUnbalanced);
		assert_eq!(error(body.left_over(200_000)), Code::BlockUnbalanced);
	}

	/// A block with nothing but its new coins, up to the last there is.
	#[test]
	fn blocks_without_payments() {
		let mut body = BlockBody::new();
		for (height, coins) in [(1, 1500), (LAST_BLOCK, 7)] {
			body.clear();
			let all = [paid(&A, coins * COIN)];
			add(&mut body, &Unspent::new(), &Draft::new(&[], &all).unwrap()).unwrap();
			let changes = body.finish(height).unwrap();
			assert_eq!((changes.spent, changes.outputs), (&[][..], &all[..]));
			// One unit more or less is wrong.
			for value in [coins * COIN - 1, coins * COIN + 1] {
				body.clear();
				let draft = Draft::new(&[], &[paid(&A, value)]).unwrap();
				add(&mut body, &Unspent::new(), &draft).unwrap();
				assert_eq!(error(body.finish(height)), Code::BlockUnbalanced);
			}
		}
		assert_eq!(
			error(body.finish(LAST_BLOCK + 1)),
			Code::PastLastBlock(LAST_BLOCK + 1)
		);
	}

	#[test]
	fn values_that_overflow_make_nothing() {
		let mut body = BlockBody::new();
		// Together 2^64 + the new coins.
		let outputs = [paid(&A, u64::MAX), paid(&A, 1500 * COIN + 1)];
		let draft = Draft::new(&[], &outputs).unwrap();
		add(&mut body, &Unspent::new(), &draft).unwrap();
		assert_eq!(error(body.finish(1)), Code::BlockUnbalanced);
	}

	#[test]
	fn inputs_have_to_be_what_is_there() {
		let there = unspent();
		let mut body = BlockBody::new();
		add(&mut body, &there, &spend(&there, B, &[8], &[])).unwrap();
		let with = |position, output| {
			let mut other = there.clone();
			other.insert(position, output);
			other
		};
		// The second input is wrong each time, so there's something to take
		// back.
		for (other, key, code) in [
			(with(9, paid(&A, 1)), A, Code::OutputMissing(9)),
			// Someone else's.
			(there.clone(), A, Code::OutputDiffers(8)),
			(with(5, paid(&A, 201)), A, Code::OutputDiffers(5)),
			(
				with(5, output(&A, 200, &[8; 16])),
				A,
				Code::OutputDiffers(5),
			),
		] {
			let (Code::OutputMissing(at) | Code::OutputDiffers(at)) = code else {
				unreachable!();
			};
			let draft = spend(&other, key, &[3, at], &[paid(&B, 50)]);
			assert_eq!(error(add(&mut body, &there, &draft)), code);
			assert_eq!((body.spent.len(), body.outputs.len()), (1, 0));
			assert_eq!(body.left_over(0).unwrap(), 300);
		}
		// Reading the state can fail too.
		let draft = spend(&there, A, &[3], &[]);
		let transaction = Transaction::read(draft.as_bytes()).unwrap();
		let failing = |_| Err(Error::new(Code::StateHashWrong));
		let e = body.add(&Signed::without_checking(transaction), failing);
		assert_eq!(error(e), Code::StateHashWrong);
	}

	#[test]
	fn nothing_is_spent_twice() {
		let unspent = unspent();
		let mut body = BlockBody::new();
		for value in [40, 60] {
			let draft = spend(&unspent, A, &[3, 5], &[paid(&B, 300 - value)]);
			add(&mut body, &unspent, &draft).unwrap();
		}
		let rest = Draft::new(&[], &[paid(&A, 100)]).unwrap();
		add(&mut body, &unspent, &rest).unwrap();
		assert_eq!(error(body.finish(0)), Code::SpentTwice(3));
	}

	/// The most a block has room for, and it allocates nothing.
	#[test]
	fn a_full_block() {
		let mut body = BlockBody::new();
		let there: Unspent = (0..100).map(|p| (p, paid(&A, 1))).collect();
		let spends = spend(&there, A, &(0..100).collect::<Vec<_>>(), &[]);
		let makes = Draft::new(&[], &[paid(&A, 1); 1000]).unwrap();
		let allocations = allocations_during(|| {
			for _ in 0..28 {
				add(&mut body, &there, &makes).unwrap();
			}
			// 7,000 bytes are left: 11 times 600, and 400.
			for _ in 0..11 {
				add(&mut body, &there, &spends).unwrap();
			}
		});
		assert_eq!(allocations, 0);
		// Outside what's counted: an error allocates for its backtrace, with
		// RUST_BACKTRACE set.
		assert_eq!(error(add(&mut body, &there, &spends)), Code::BlockTooLong);
		assert_eq!((body.spent.len(), body.outputs.len()), (1100, 28_000));
		// Nearly all spends: these are there already.
		body.clear();
		assert_eq!(body.left_over(0).unwrap(), 0);
		body.spent.resize(MAX_CHANGES - 133, 0);
		let allocations = allocations_during(|| add(&mut body, &there, &spends).unwrap());
		assert_eq!(allocations, 0);
		assert_eq!(body.spent.len(), MAX_CHANGES - 33);
		assert_eq!(error(add(&mut body, &there, &spends)), Code::BlockTooLong);
		// Exactly as many bytes as a block's inputs and outputs may be.
		body.clear();
		body.spent.resize(MAX_CHANGES - 100, 0);
		add(&mut body, &there, &spends).unwrap();
		assert_eq!(body.spent.len() * SPEND, MAX_BODY);
		let one = spend(&there, A, &[0], &[]);
		assert_eq!(error(add(&mut body, &there, &one)), Code::BlockTooLong);
	}

	/// Blocks of random payments on the real state, some undone again. The
	/// unspent outputs are always worth all the coins there have been.
	#[test]
	fn a_chain_of_payments() {
		let mut rng = FuzzRng::new(5);
		let mut state = load(SimDisk::new(), 10);
		let mut body = BlockBody::new();
		let mut history = vec![Unspent::new()];
		for _ in 0..60 {
			if rng.one_in(4) && state.undoable() > 0 {
				state.undo().unwrap();
				history.pop();
				assert_eq!(state.hash(), hash_of(history.last().unwrap()));
				continue;
			}
			let height = history.len() as u32;
			let mut unspent = history.last().unwrap().clone();
			body.clear();
			for key in [A, B] {
				let mine = unspent.iter().filter(|(_, o)| *address(o) == key);
				let mine: Vec<u64> = mine.map(|(p, _)| *p).filter(|_| rng.one_in(3)).collect();
				let total: u64 = mine.iter().map(|p| value(&unspent[p])).sum();
				if mine.is_empty() {
					continue;
				}
				let part = 1 + rng.below(total as usize / 2) as u64;
				let outputs = [paid(&A, part), paid(&B, total - part - total / 100)];
				let draft = spend(&unspent, key, &mine, &outputs);
				let transaction = Transaction::read(draft.as_bytes()).unwrap();
				assert_eq!(transaction.fee(), Some(total / 100));
				body.add(&Signed::without_checking(transaction), |p| state.get(p))
					.unwrap();
			}
			let left = body.left_over(height).unwrap();
			let rest = Draft::new(&[], &[paid(&[A, B][rng.below(2)], left)]).unwrap();
			add(&mut body, &unspent, &rest).unwrap();
			let changes = body.finish(height).unwrap();
			unspent.retain(|position, _| !changes.spent.contains(position));
			unspent.extend((state.next_position()..).zip(changes.outputs.iter().copied()));
			let change = StateChange {
				spent: changes.spent,
				outputs: changes.outputs,
				hash: hash_of(&unspent),
				tip: [0; 32],
			};
			state.apply(Verified::without_checking(change)).unwrap();
			let all: u64 = unspent.values().map(value).sum();
			assert_eq!(all, u64::from(height) * 1500 * COIN);
			history.push(unspent);
		}
		assert!(history.len() > 15);
	}
}
