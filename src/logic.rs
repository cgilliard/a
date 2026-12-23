//! The logic of a block: what its transactions are held to, one item after
//! another, as it is outside any proof (see `docs/proof.md`).
//!
//! # The registers
//!
//! A block's items are gone through in its own order: a transaction's head,
//! its signers each with their inputs, its outputs, and then the next. What
//! one item leaves for the next is the [`Registers`]. Each kind of item is a
//! step from registers to registers, refused where the rules don't allow it,
//! and then nothing is changed. In a proof each kind is a table, and a step is
//! a row.
//!
//! # The rules
//!
//! - A head says what the transaction's ID is to be, and comes only when the
//!   one before is whole: what its parts were hashed to is the ID its head
//!   said. So is the block's end. Before the first head there's nothing, and
//!   that is whole.
//! - The parts are hashed as the commitment (`transaction`) hashes them, from
//!   the network's nonce: so a transaction's parts are the ones its signers
//!   signed.
//! - A signer comes after the head or the signer before, with their inputs:
//!   not after an output. Each asks that its key signed the ID, once for all
//!   its inputs ([`Registers::signer`]).
//! - An input comes after a signer, or another input of theirs: its output's
//!   owner is that signer's key. It spends an output made in an earlier block:
//!   one at a position below the block's first.
//! - An output has a value, and takes the next position.
//! - At the end, the block's outputs are worth exactly its inputs and its new
//!   coins.
//!
//! An output before any head is allowed, but nothing then comes to be whole.
//!
//! # What isn't here
//!
//! That a key signed: a signer step says what is to be signed, and whoever
//! runs the steps looks for it, as a proof asks the signature table. Nor is
//! the state at hand. Each input and output says what it changes in it: a
//! [`Change`], an output's hash taken away from its position or put at one.
//! Whoever keeps the tree makes those changes, and in a proof each is a row of
//! the state's table: one that takes a leaf away finds it there, and one that
//! puts one finds the place empty. So an output that isn't there can't be
//! spent, and none can be spent twice.
//!
//! Positions stay below 2^41, the places of the state's tree, by the size of
//! blocks.

use crate::coins::new_coins;
use crate::domain::{self, Domain, Hash};
use crate::network::Network;
use crate::state_tree::Output;
use crate::transaction::{self, Address, Input, Signed};

/// A place in the state with nothing there, or nothing put.
pub const EMPTY: Hash = [0; 32];

/// What the item before was.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Last {
	Head,
	/// A signer or one of their inputs.
	Signer,
	Output,
}

/// A rule that an item breaks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Broken {
	/// The transaction before hasn't come to the ID its head said.
	NotWhole,
	/// A signer after an output, or an input after neither a signer nor an
	/// input.
	OutOfPlace,
	/// An input of an output that wasn't made in an earlier block.
	NotEarlier,
	/// An output worth nothing.
	NoValue,
	/// The block's outputs aren't worth its inputs and new coins.
	Unbalanced,
	/// There's no block at this height.
	PastLast,
}

/// What an input or output does to the state: at `position`, the leaf
/// `before` becomes `after`, either being [`EMPTY`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Change {
	pub position: u64,
	pub before: Hash,
	pub after: Hash,
}

/// What each item leaves for the next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Registers {
	/// The ID the transaction in hand is said to have, and what its parts
	/// have been hashed to so far.
	pub id: Hash,
	pub body: Hash,
	/// The signer in hand.
	pub key: Address,
	pub last: Last,
	/// The block's first position, and the one the next output takes.
	pub first: u64,
	pub next: u64,
	/// What has been spent, with the new coins; and what made.
	pub spent: u128,
	pub made: u128,
}

impl Registers {
	/// Those the block at `height` begins with, whose first output takes
	/// `first`.
	pub fn begin(height: u32, first: u64) -> Result<Self, Broken> {
		let new = new_coins(height).ok_or(Broken::PastLast)?;
		Ok(Self {
			id: EMPTY,
			body: EMPTY,
			key: [0; 32],
			last: Last::Output,
			first,
			next: first,
			spent: new.into(),
			made: 0,
		})
	}

	/// A transaction's head, which says that its ID is `id`.
	pub fn head(&mut self, network: &Network, id: &Hash) -> Result<(), Broken> {
		if self.body != self.id {
			return Err(Broken::NotWhole);
		}
		self.id = *id;
		self.body = domain::hash(Domain::Transaction, &[&network.nonce]);
		self.last = Last::Head;
		Ok(())
	}

	/// A signer, with `key`. What has to be signed for it: the key, and the ID.
	pub fn signer(&mut self, key: &Address) -> Result<(Address, Hash), Broken> {
		if self.last == Last::Output {
			return Err(Broken::OutOfPlace);
		}
		Ok(self.signed_by(key))
	}

	/// A signer where one may come.
	fn signed_by(&mut self, key: &Address) -> (Address, Hash) {
		self.body = domain::hash(Domain::Signer, &[&self.body, key]);
		self.key = *key;
		self.last = Last::Signer;
		(*key, self.id)
	}

	/// An input of the signer in hand.
	pub fn input(&mut self, input: &Input) -> Result<Change, Broken> {
		if self.last != Last::Signer {
			return Err(Broken::OutOfPlace);
		}
		if input.position >= self.first {
			return Err(Broken::NotEarlier);
		}
		self.body = domain::hash(Domain::Input, &[&self.body, &input.to_bytes()]);
		self.spent += u128::from(input.value);
		let output = transaction::output(&self.key, input.value, &input.memo);
		Ok(Change {
			position: input.position,
			before: domain::hash(Domain::Output, &[&output]),
			after: EMPTY,
		})
	}

	/// An output.
	pub fn output(&mut self, output: &Output) -> Result<Change, Broken> {
		if transaction::value(output) == 0 {
			return Err(Broken::NoValue);
		}
		Ok(self.put(output))
	}

	/// An output that has a value.
	fn put(&mut self, output: &Output) -> Change {
		let value = transaction::value(output);
		let hash = domain::hash(Domain::Output, &[output]);
		self.body = domain::hash(Domain::NewOutput, &[&self.body, &hash]);
		self.made += u128::from(value);
		let position = self.next;
		self.next += 1;
		self.last = Last::Output;
		Change {
			position,
			before: EMPTY,
			after: hash,
		}
	}

	/// The block's end. The position after its last output.
	pub fn end(&self) -> Result<u64, Broken> {
		if self.body != self.id {
			return Err(Broken::NotWhole);
		}
		if self.spent != self.made {
			return Err(Broken::Unbalanced);
		}
		Ok(self.next)
	}

	/// All of `transaction`'s items, each change given to `change`. Its
	/// signatures are checked, so what its signers ask for is signed; and as
	/// it was read, its signers come where they may and its outputs have
	/// values. So only its head and its inputs can be refused.
	pub fn transaction(
		&mut self,
		network: &Network,
		transaction: &Signed,
		mut change: impl FnMut(Change),
	) -> Result<(), Broken> {
		let transaction = transaction.transaction();
		self.head(network, &transaction.commitment(network))?;
		for (key, inputs) in transaction.signers() {
			self.signed_by(key);
			for input in inputs {
				change(self.input(&Input::from_bytes(input))?);
			}
		}
		for output in transaction.outputs() {
			change(self.put(output));
		}
		Ok(())
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::block_body::BlockBody;
	use crate::coins::{COIN, LAST_BLOCK};
	use crate::network::DEV;
	use crate::test_support::{FuzzRng, allocations_during};
	use crate::transaction::{Draft, Transaction, output};
	use std::collections::BTreeMap;

	const A: Address = [1; 32];
	const B: Address = [2; 32];

	type Unspent = BTreeMap<u64, Output>;

	fn paid(address: &Address, value: u64) -> Output {
		output(address, value, &[9; 16])
	}

	fn signed(draft: &Draft) -> Signed<'_> {
		Signed::without_checking(Transaction::read(draft.as_bytes()).unwrap())
	}

	/// Spends what's at `positions` of `unspent`, each as its owner.
	fn spend(unspent: &Unspent, positions: &[u64], outputs: &[Output]) -> Draft {
		let inputs: Vec<_> = positions
			.iter()
			.map(|p| {
				(
					*transaction::address(&unspent[p]),
					Input::of(*p, &unspent[p]),
				)
			})
			.collect();
		Draft::new(&inputs, outputs).unwrap()
	}

	fn leaf(output: &Output) -> Hash {
		domain::hash(Domain::Output, &[output])
	}

	/// Those after a head, a signer and an input: what each kind may follow.
	fn after(last: Last) -> Registers {
		let mut registers = Registers::begin(1, 10).unwrap();
		registers.head(&DEV, &[7; 32]).unwrap();
		match last {
			Last::Head => {}
			Last::Signer => {
				registers.signer(&A).unwrap();
			}
			Last::Output => {
				registers.output(&paid(&A, 1)).unwrap();
			}
		}
		registers
	}

	fn refused<T: std::fmt::Debug>(
		registers: &mut Registers,
		step: impl FnOnce(&mut Registers) -> Result<T, Broken>,
	) -> Broken {
		let before = *registers;
		let broken = step(registers).unwrap_err();
		assert_eq!(*registers, before, "a refused step changes nothing");
		broken
	}

	#[test]
	fn a_block_does_what_its_body_says() {
		// Two payments and the reward, run as the block's body runs them: the
		// same spends and outputs, and the inputs' leaves those of what's
		// there.
		let unspent: Unspent = [(3, paid(&A, 100)), (5, paid(&A, 200)), (8, paid(&B, 300))].into();
		let first = spend(&unspent, &[3, 8], &[paid(&B, 50), paid(&A, 240)]);
		let second = spend(&unspent, &[5], &[paid(&B, 195)]);
		let mut body = BlockBody::new();
		let there = |position| Ok(unspent.get(&position).copied());
		for draft in [&first, &second] {
			body.add(&signed(draft), there).unwrap();
		}
		let reward = Draft::new(&[], &[paid(&A, body.left_over(1).unwrap())]).unwrap();
		body.add(&signed(&reward), there).unwrap();
		let changes = body.finish(1).unwrap();

		let mut registers = Registers::begin(1, 20).unwrap();
		let mut made = Vec::new();
		for draft in [&first, &second, &reward] {
			registers
				.transaction(&DEV, &signed(draft), |change| made.push(change))
				.unwrap();
			let id = signed(draft).transaction().commitment(&DEV);
			assert_eq!((registers.id, registers.body), (id, id));
		}
		assert_eq!(registers.end(), Ok(20 + changes.outputs.len() as u64));
		let (spent, put): (Vec<&Change>, Vec<&Change>) =
			made.iter().partition(|change| change.after == EMPTY);
		let mut positions: Vec<u64> = spent.iter().map(|change| change.position).collect();
		positions.sort_unstable();
		assert_eq!(positions, changes.spent);
		for change in spent {
			assert_eq!(change.before, leaf(&unspent[&change.position]));
		}
		for (at, (change, output)) in put.iter().zip(changes.outputs).enumerate() {
			let position = 20 + at as u64;
			assert_eq!(
				**change,
				Change {
					position,
					before: EMPTY,
					after: leaf(output)
				}
			);
		}
		assert_eq!(put.len(), changes.outputs.len());
	}

	#[test]
	fn a_signer_asks_for_its_key_to_have_signed_the_id() {
		let mut registers = after(Last::Head);
		assert_eq!(registers.signer(&B), Ok((B, [7; 32])));
		assert_eq!(registers.signer(&A), Ok((A, [7; 32])));
		assert_eq!(registers.key, A);
	}

	#[test]
	fn a_head_comes_when_the_one_before_is_whole() {
		// One that's said to have another ID than its parts are hashed to:
		// neither the next head nor the end can come.
		let unspent: Unspent = [(3, paid(&A, 100))].into();
		let draft = spend(&unspent, &[3], &[paid(&B, 100)]);
		let mut registers = Registers::begin(0, 10).unwrap();
		assert_eq!(registers.end(), Ok(10), "nothing is whole");
		let mut wrong = registers;
		wrong.transaction(&DEV, &signed(&draft), |_| ()).unwrap();
		wrong.id[0] ^= 1;
		assert_eq!(
			refused(&mut wrong, |r| r.head(&DEV, &[0; 32])),
			Broken::NotWhole
		);
		let again = |r: &mut Registers| r.transaction(&DEV, &signed(&draft), |_| ());
		assert_eq!(refused(&mut wrong, again), Broken::NotWhole);
		assert_eq!(wrong.end(), Err(Broken::NotWhole));
		// And one cut short.
		let mut short = registers;
		short
			.head(&DEV, &signed(&draft).transaction().commitment(&DEV))
			.unwrap();
		short.signer(&A).unwrap();
		assert_eq!(
			refused(&mut short, |r| r.head(&DEV, &[0; 32])),
			Broken::NotWhole
		);
		assert_eq!(short.end(), Err(Broken::NotWhole));
		// On another network, it's another transaction.
		let other = Network { nonce: [3; 32] };
		let mut elsewhere = registers;
		elsewhere
			.transaction(&other, &signed(&draft), |_| ())
			.unwrap();
		elsewhere.id = signed(&draft).transaction().commitment(&DEV);
		assert_eq!(elsewhere.end(), Err(Broken::NotWhole));
		// An output before any head is never whole.
		registers.output(&paid(&A, 1)).unwrap();
		assert_eq!(registers.end(), Err(Broken::NotWhole));
		assert_eq!(
			refused(&mut registers, |r| r.head(&DEV, &[0; 32])),
			Broken::NotWhole
		);
	}

	#[test]
	fn items_come_in_their_order() {
		let input = Input {
			position: 3,
			value: 1,
			memo: [9; 16],
		};
		let output = paid(&A, 1);
		for (last, signer, input_ok, output_ok) in [
			(Last::Head, true, false, true),
			(Last::Signer, true, true, true),
			(Last::Output, false, false, true),
		] {
			assert_eq!(after(last).signer(&B).is_ok(), signer, "{last:?}");
			if !signer {
				assert_eq!(
					refused(&mut after(last), |r| r.signer(&B)),
					Broken::OutOfPlace
				);
			}
			assert_eq!(after(last).input(&input).is_ok(), input_ok, "{last:?}");
			if !input_ok {
				assert_eq!(
					refused(&mut after(last), |r| r.input(&input)),
					Broken::OutOfPlace
				);
			}
			assert_eq!(after(last).output(&output).is_ok(), output_ok, "{last:?}");
		}
		// An input after an input; a signer after it.
		let mut registers = after(Last::Signer);
		registers.input(&input).unwrap();
		registers.input(&input).unwrap();
		assert_eq!(registers.last, Last::Signer);
		registers.signer(&B).unwrap();
		// Not before any head.
		let mut start = Registers::begin(1, 10).unwrap();
		assert_eq!(refused(&mut start, |r| r.input(&input)), Broken::OutOfPlace);
		assert_eq!(refused(&mut start, |r| r.signer(&A)), Broken::OutOfPlace);
	}

	#[test]
	fn an_input_spends_an_output_of_an_earlier_block() {
		let mut registers = after(Last::Signer);
		let at = |position| Input {
			position,
			value: 5,
			memo: [4; 16],
		};
		let change = registers.input(&at(9)).unwrap();
		let owned = output(&A, 5, &[4; 16]);
		assert_eq!(
			change,
			Change {
				position: 9,
				before: leaf(&owned),
				after: EMPTY
			}
		);
		assert_eq!(registers.spent, u128::from(1500 * COIN) + 5);
		for position in [10, 11, 1 << 40] {
			assert_eq!(
				refused(&mut registers, |r| r.input(&at(position))),
				Broken::NotEarlier
			);
		}
		// So a transaction that spends one isn't run.
		let unspent: Unspent = [(3, paid(&A, 100)), (10, paid(&B, 100))].into();
		let draft = spend(&unspent, &[3, 10], &[paid(&B, 200)]);
		let mut block = Registers::begin(1, 10).unwrap();
		let mut changes = 0;
		let broken = block.transaction(&DEV, &signed(&draft), |_| changes += 1);
		assert_eq!((broken, changes), (Err(Broken::NotEarlier), 1));
		// Nor one this block makes: it's at the first position or after.
		let made = registers.output(&paid(&A, 5)).unwrap();
		registers.signer(&A).unwrap_err();
		assert!(made.position >= registers.first);
	}

	#[test]
	fn an_output_has_a_value_and_the_next_position() {
		let mut registers = after(Last::Head);
		assert_eq!(
			refused(&mut registers, |r| r.output(&paid(&A, 0))),
			Broken::NoValue
		);
		for at in 0..3 {
			let output = paid(&B, u64::MAX - at);
			let change = registers.output(&output).unwrap();
			assert_eq!(
				change,
				Change {
					position: 10 + at,
					before: EMPTY,
					after: leaf(&output)
				}
			);
		}
		assert_eq!(registers.next, 13);
		assert_eq!(registers.made, 3 * u128::from(u64::MAX) - 3);
	}

	#[test]
	fn a_block_balances_exactly() {
		for (height, new) in [(0, 0), (1, 1500 * COIN), (LAST_BLOCK, 7 * COIN)] {
			for made in [new.saturating_sub(1), new, new + 1] {
				let mut registers = Registers::begin(height, 0).unwrap();
				if made > 0 {
					let reward = Draft::new(&[], &[paid(&A, made)]).unwrap();
					registers
						.transaction(&DEV, &signed(&reward), |_| ())
						.unwrap();
				}
				let expected = match made == new {
					true => Ok(u64::from(made > 0)),
					false => Err(Broken::Unbalanced),
				};
				assert_eq!(registers.end(), expected, "{height} {made}");
			}
		}
		assert_eq!(Registers::begin(LAST_BLOCK + 1, 0), Err(Broken::PastLast));
	}

	#[test]
	fn random_blocks_as_their_body_has_them() {
		// Random payments of random outputs: what the logic spends and makes
		// is what the block's body does, and it balances when the body does.
		for seed in 0..200 {
			let rng = &mut FuzzRng::new(seed);
			let keys = [A, B, [3; 32]];
			let unspent: Unspent = (0..12)
				.map(|p| (p * 3, paid(&keys[rng.below(3)], 1 + rng.below(1000) as u64)))
				.collect();
			let mut positions: Vec<u64> = unspent.keys().copied().collect();
			let mut drafts = Vec::new();
			while !positions.is_empty() && drafts.len() < 4 {
				let take = 1 + rng.below(positions.len().min(4));
				let spent: Vec<u64> = (0..take)
					.map(|_| positions.remove(rng.below(positions.len())))
					.collect();
				let outputs: Vec<Output> = (0..rng.below(4))
					.map(|_| paid(&keys[rng.below(3)], 1 + rng.below(300) as u64))
					.collect();
				drafts.push(spend(&unspent, &spent, &outputs));
			}
			let mut body = BlockBody::new();
			let mut registers = Registers::begin(0, 100).unwrap();
			let mut changes = Vec::new();
			let there = |position| Ok(unspent.get(&position).copied());
			for draft in &drafts {
				body.add(&signed(draft), there).unwrap();
				registers
					.transaction(&DEV, &signed(draft), |c| changes.push(c))
					.unwrap();
			}
			// Mostly with whoever makes the block taking what's left.
			if let Ok(left @ 1..) = body.left_over(0)
				&& rng.below(4) > 0
			{
				let reward = Draft::new(&[], &[paid(&A, left)]).unwrap();
				body.add(&signed(&reward), there).unwrap();
				registers
					.transaction(&DEV, &signed(&reward), |c| changes.push(c))
					.unwrap();
				drafts.push(reward);
			}
			let left = body.left_over(0);
			let ended = registers.end();
			assert_eq!(left.as_ref().is_ok_and(|left| *left == 0), ended.is_ok());
			match left {
				Ok(left) => assert_eq!(registers.spent - registers.made, u128::from(left)),
				Err(_) => assert!(registers.made > registers.spent),
			}
			let made: Vec<Hash> = changes
				.iter()
				.filter(|c| c.before == EMPTY)
				.map(|c| c.after)
				.collect();
			let finished = body.finish(0);
			if let Ok(finished) = finished {
				let theirs: Vec<Hash> = finished.outputs.iter().map(leaf).collect();
				assert_eq!(made, theirs);
			}
			for change in changes.iter().filter(|c| c.after == EMPTY) {
				assert_eq!(change.before, leaf(&unspent[&change.position]));
			}
		}
	}

	#[test]
	fn nothing_allocates() {
		let unspent: Unspent = [(3, paid(&A, 100)), (8, paid(&B, 300))].into();
		let draft = spend(&unspent, &[3, 8], &[paid(&B, 50)]);
		let signed = signed(&draft);
		let n = allocations_during(|| {
			let mut registers = Registers::begin(1, 20).unwrap();
			let mut count = 0;
			registers
				.transaction(&DEV, &signed, |_| count += 1)
				.unwrap();
			assert_eq!(count, 3);
			assert_eq!(registers.end(), Err(Broken::Unbalanced));
		});
		assert_eq!(n, 0);
	}
}
