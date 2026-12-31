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
//! - A policy comes where a signer may ([`Registers::policy`]), with its
//!   first input. What it shows comes to the address its outputs are paid
//!   to, and all that its way asks holds: the block's height, the secret, the
//!   number of a channel's state, and as many keys to have signed as it
//!   needs. Its inputs were made as many blocks before as the way says: below
//!   the first position of a block so far back. Then it's as a signer is, with
//!   its address for a key.
//! - One whose way binds the outputs has no input but that one, and the
//!   outputs it binds come next ([`Registers::covered`]), before anything
//!   else: until the last of them nothing is whole.
//! - An output has a value, and takes the next position.
//! - An update of a name comes after a signer, or an input or update of
//!   theirs: the name's record was that signer's. So the owner signed it.
//! - A commit and a reveal come where an output may, and then are as an
//!   output for what may follow. A block has one commit at the most, and
//!   five reveals; a reveal is of a commitment of its window
//!   ([`name::in_time`]), which its block's slot keeps.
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
//! The names are the same: an operation says what it changes in the tree
//! of names ([`Named`]), and whoever keeps it makes it. A reveal puts its
//! record where no name is; an update takes the record that was there out,
//! and puts its own.
//!
//! And so are the blocks' slots ([`crate::slots`]). The block writes its own
//! as it begins ([`Registers::begun`]; whoever begins it: in a proof, the
//! root), with its first position and height. A commit puts its commitment
//! in it, and a secret shown is taken into its hash of them. A reveal takes
//! its commitment out of its block's slot, and a policy that asks how old its
//! outputs are reads one, which it leaves as it was ([`Slotted`]).
//!
//! Positions stay below 2^41, the places of the state's tree, by the size of
//! blocks.

use crate::coins::new_coins;
use crate::domain::{self, Domain, Hash};
use crate::name::{self, Op, Record};
use crate::network::Network;
use crate::policy::{self, Outputs, Shown};
use crate::slots::{self, During, Slot};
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
	/// A policy that binds outputs, or one of those: with more to come.
	Covered,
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
	/// A second commit in the block, or a sixth reveal.
	TooMany,
	/// A reveal of a commitment of a height out of its window.
	OutOfTime,
	/// A reveal of a commitment that its block's slot doesn't keep.
	NotCommitted,
	/// An update of a name that isn't registered, or that isn't the
	/// signer's.
	NotOwned,
	/// A policy's way that can't be used before a later block.
	TooEarly,
	/// An input of a policy whose way asks for an older output.
	TooYoung,
	/// A policy that doesn't show the secret its way is locked with.
	Locked,
	/// A state of a channel that isn't above the one its way says.
	OldState,
	/// A policy with other keys to sign than its way needs, or whose way
	/// isn't one ([`policy::Way::is_sound`]).
	Unsigned,
	/// An output that isn't the next of those a policy binds, or a policy
	/// that binds others than its way says.
	NotCovered,
}

/// Which of the names' trees a change is of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Of {
	Names,
	Slots,
}

/// What an item does to the names or the slots: in the tree `of`, at
/// `place`, the leaf `before` becomes `after`, either being [`EMPTY`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Named {
	pub of: Of,
	pub place: u128,
	pub before: Hash,
	pub after: Hash,
}

/// What an item does to the slot of a block: it was as `before`, and is as
/// `after`, of the same height.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slotted {
	pub before: Slot,
	pub after: Slot,
}

impl Slotted {
	/// The change of the tree of slots.
	pub fn named(&self) -> Named {
		Named {
			of: Of::Slots,
			place: slots::of(self.before.height).into(),
			before: self.before.leaf(),
			after: self.after.leaf(),
		}
	}
}

/// What a policy does, with its first input ([`Registers::policy`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Spending {
	/// What the keys that sign for it have to have signed.
	pub message: Hash,
	/// What the input changes.
	pub change: Change,
	/// The slot of the block that what it spends was made before, if its way
	/// asks how old that is: read, and left as it was.
	pub aged: Option<Slotted>,
	/// The block's own slot, if it shows a secret.
	pub shows: Option<Slotted>,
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
	/// The signer in hand, or the policy, by its address: and while there are
	/// outputs to come that it binds, their hash.
	pub key: Address,
	/// The position that what the signer in hand spends is below: the
	/// block's first, or for a policy that of an earlier block.
	pub below: u64,
	pub last: Last,
	/// The block's first position, and the one the next output takes.
	pub first: u64,
	pub next: u64,
	/// What has been spent, with the new coins; and what made.
	pub spent: u128,
	pub made: u128,
	/// The block's height, and how many reveals it has had. (That it has no
	/// second commit is seen from its slot.) Of transactions proven ahead of
	/// their block, how many blocks the list of what they do has
	/// ([`crate::list`]).
	pub height: u32,
	pub count: u32,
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
			below: first,
			last: Last::Output,
			first,
			next: first,
			spent: new.into(),
			made: 0,
			height,
			count: 0,
		})
	}

	/// Those that transactions begin with that are proven ahead of their
	/// block, as if in one at `height` whose first output takes `first`: with
	/// no transaction in hand, and nothing on their list. What they spend and
	/// make is counted for each alone ([`Registers::settled`]), and what they
	/// make takes no position: that's for when the block is known.
	pub fn ahead(height: u32, first: u64) -> Self {
		Self {
			id: EMPTY,
			body: EMPTY,
			key: [0; 32],
			below: 0,
			last: Last::Output,
			first,
			next: 0,
			spent: 0,
			made: 0,
			height,
			count: 0,
		}
	}

	/// Those between two transactions proven ahead, `count` blocks on their
	/// list: the one before let go.
	pub fn between(&self, count: u32) -> Self {
		Self {
			count,
			..Self::ahead(self.height, self.first)
		}
	}

	/// What the transaction before spent and made in all, which the next's
	/// aren't added to: for a list, where each has its own
	/// ([`crate::list::Entry::End`]).
	pub fn settled(&mut self) -> (u128, u128) {
		let settled = (self.spent, self.made);
		(self.spent, self.made) = (0, 0);
		settled
	}

	/// What the block's beginning does to its own slot, whose leaf is
	/// `kept`, of a block long before: it's written anew.
	pub fn begun(&self, kept: &Hash) -> Named {
		Named {
			of: Of::Slots,
			place: slots::of(self.height).into(),
			before: *kept,
			after: Slot::begun(self.first, self.height).leaf(),
		}
	}

	/// The block's own slot, `own`, as `after` says: of its first position
	/// and height, whatever `own` has.
	fn own(&self, own: &Slot, after: impl FnOnce(Slot) -> Slot) -> Slotted {
		let before = Slot {
			first: self.first,
			height: self.height,
			..*own
		};
		Slotted {
			before,
			after: after(before),
		}
	}

	/// A commit of `commitment`: put in the block's slot, which is `own`.
	pub fn commit(&mut self, commitment: &Hash, own: &Slot) -> Result<Slotted, Broken> {
		if self.last != Last::Covered && own.commitment != slots::NOTHING {
			return Err(Broken::TooMany);
		}
		self.committing(commitment)?;
		Ok(self.own(own, |own| own.committed(commitment)))
	}

	/// A commit of `commitment`, but for the block's slot: whether it has one
	/// is for when the block is known.
	pub fn committing(&mut self, commitment: &Hash) -> Result<(), Broken> {
		if self.last == Last::Covered {
			return Err(Broken::OutOfPlace);
		}
		self.body = transaction::signed_op(
			&self.body,
			Op::Commit {
				commitment: *commitment,
			},
		);
		self.last = Last::Output;
		Ok(())
	}

	/// A reveal of `record` with `salt`, of the commitment of the block whose
	/// slot is `slot`: out of it, and the record put where no name is.
	pub fn reveal(
		&mut self,
		record: &Record,
		salt: &Hash,
		slot: &Slot,
	) -> Result<(Slotted, Named), Broken> {
		if self.last == Last::Covered {
			return Err(Broken::OutOfPlace);
		}
		if !name::in_time(slot.height, self.height) {
			return Err(Broken::OutOfTime);
		}
		if self.count as usize >= name::REVEALS {
			return Err(Broken::TooMany);
		}
		if slot.commitment != record.commit(salt) {
			return Err(Broken::NotCommitted);
		}
		let named = self.revealing(record, salt, slot.height)?;
		self.count += 1;
		let slotted = Slotted {
			before: *slot,
			after: slot.revealed(),
		};
		Ok((slotted, named))
	}

	/// A reveal of `record` with `salt`, of the commitment of the block at
	/// `height`, but for that block's slot: that it keeps the commitment, that
	/// it's of the reveal's window, and how many a block has, are for when the
	/// block is known.
	pub fn revealing(
		&mut self,
		record: &Record,
		salt: &Hash,
		height: u32,
	) -> Result<Named, Broken> {
		if self.last == Last::Covered {
			return Err(Broken::OutOfPlace);
		}
		let op = Op::Reveal {
			record: *record,
			salt: *salt,
			height,
		};
		self.body = transaction::signed_op(&self.body, op);
		self.last = Last::Output;
		Ok(Named {
			of: Of::Names,
			place: record.name.place(),
			before: EMPTY,
			after: record.hash(),
		})
	}

	/// An update of `record`'s name to it, of the signer in hand, whose the
	/// name's record `was` is: of the same name.
	pub fn update(&mut self, record: &Record, was: &Record) -> Result<Named, Broken> {
		if self.last != Last::Signer {
			return Err(Broken::OutOfPlace);
		}
		if was.owner != self.key {
			return Err(Broken::NotOwned);
		}
		let was = Record {
			name: record.name,
			..*was
		};
		self.body = transaction::signed_op(&self.body, Op::Update { record: *record });
		Ok(Named {
			of: Of::Names,
			place: record.name.place(),
			before: was.hash(),
			after: record.hash(),
		})
	}

	/// A transaction's head, which says that its ID is `id`.
	pub fn head(&mut self, network: &Network, id: &Hash) -> Result<(), Broken> {
		if !self.is_whole() {
			return Err(Broken::NotWhole);
		}
		self.id = *id;
		self.body = domain::hash(Domain::Transaction, &[&network.nonce]);
		self.last = Last::Head;
		Ok(())
	}

	/// Whether all of the transaction in hand has come: what its parts were
	/// hashed to is its ID, and there's no output to come that a policy
	/// binds. (Its ID is as whoever makes the block says, so it could be that
	/// of the parts without those outputs.)
	pub fn is_whole(&self) -> bool {
		self.body == self.id && self.last != Last::Covered
	}

	/// A signer, with `key`. What has to be signed for it: the key, and the ID.
	pub fn signer(&mut self, key: &Address) -> Result<(Address, Hash), Broken> {
		if !matches!(self.last, Last::Head | Last::Signer) {
			return Err(Broken::OutOfPlace);
		}
		Ok(self.signed_by(key))
	}

	/// A signer where one may come.
	fn signed_by(&mut self, key: &Address) -> (Address, Hash) {
		self.body = domain::hash(Domain::Signer, &[&self.body, key]);
		self.key = *key;
		self.below = self.first;
		self.last = Last::Signer;
		(*key, self.id)
	}

	/// A policy that shows `shown`, with its first `input`. `slots` gives the
	/// slot of the block at a height, if it's kept: this block's own, or one
	/// before.
	pub fn policy(
		&mut self,
		network: &Network,
		shown: &Shown,
		input: &Input,
		mut slots: impl FnMut(u32) -> Option<Slot>,
	) -> Result<Spending, Broken> {
		if !matches!(self.last, Last::Head | Last::Signer) {
			return Err(Broken::OutOfPlace);
		}
		let way = &shown.way;
		if !way.is_sound() || !shown.signs_enough() {
			return Err(Broken::Unsigned);
		}
		if self.height < way.after {
			return Err(Broken::TooEarly);
		}
		if way.lock != shown.secret.as_ref().map(policy::lock) {
			return Err(Broken::Locked);
		}
		let (above, bound) = match way.outputs {
			Outputs::Any => (None, policy::NOTHING),
			Outputs::These(these) => (None, these),
			Outputs::Channel { above, .. } => (Some(above), shown.cover),
		};
		// One that's no channel's has no state to be a number of.
		if above.map_or(shown.state != 0, |above| shown.state <= above) {
			return Err(Broken::OldState);
		}
		if shown.cover != bound {
			return Err(Broken::NotCovered);
		}
		if input.position >= self.first {
			return Err(Broken::NotEarlier);
		}
		let aged = match way.aged(self.height) {
			_ if way.older <= 1 => None,
			Some(height) => Some(slots(height).ok_or(Broken::TooYoung)?),
			None => return Err(Broken::TooYoung),
		};
		let below = aged.map_or(self.first, |slot| slot.first);
		if input.position >= below {
			return Err(Broken::TooYoung);
		}
		let shows = shown.secret.map(|secret| {
			let own = slots(self.height).expect("the block's own");
			self.own(&own, |own| own.showing(&secret))
		});
		self.key = shown.address();
		self.body = shown.signed_after(&self.body, &self.key);
		self.below = below;
		let change = self.spend(input);
		self.last = Last::Signer;
		if way.binds() {
			self.key = bound;
			self.last = Last::Covered;
		}
		Ok(Spending {
			message: shown.message(network, &self.id),
			change,
			aged: aged.map(|slot| Slotted {
				before: slot,
				after: slot,
			}),
			shows,
		})
	}

	/// An input of the signer in hand.
	pub fn input(&mut self, input: &Input) -> Result<Change, Broken> {
		if self.last != Last::Signer {
			return Err(Broken::OutOfPlace);
		}
		if input.position >= self.first {
			return Err(Broken::NotEarlier);
		}
		if input.position >= self.below {
			return Err(Broken::TooYoung);
		}
		Ok(self.spend(input))
	}

	/// An input that the signer in hand may spend.
	fn spend(&mut self, input: &Input) -> Change {
		self.body = domain::hash(Domain::Input, &[&self.body, &input.to_bytes()]);
		self.spent += u128::from(input.value);
		let output = transaction::output(&self.key, input.value, &input.memo);
		Change {
			position: input.position,
			before: domain::hash(Domain::Output, &[&output]),
			after: EMPTY,
		}
	}

	/// An output that no policy binds.
	pub fn output(&mut self, output: &Output) -> Result<Change, Broken> {
		if self.last == Last::Covered {
			return Err(Broken::OutOfPlace);
		}
		if transaction::value(output) == 0 {
			return Err(Broken::NoValue);
		}
		Ok(self.put(output))
	}

	/// The next output of those that the policy in hand binds, `rest` being
	/// the hash of those after it ([`policy::cover`]).
	pub fn covered(&mut self, output: &Output, rest: &Hash) -> Result<Change, Broken> {
		if self.last != Last::Covered {
			return Err(Broken::OutOfPlace);
		}
		if transaction::value(output) == 0 {
			return Err(Broken::NoValue);
		}
		if policy::covered(&domain::hash(Domain::Output, &[output]), rest) != self.key {
			return Err(Broken::NotCovered);
		}
		let change = self.put(output);
		self.key = *rest;
		if *rest != policy::NOTHING {
			self.last = Last::Covered;
		}
		Ok(change)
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
		if !self.is_whole() {
			return Err(Broken::NotWhole);
		}
		if self.spent != self.made {
			return Err(Broken::Unbalanced);
		}
		Ok(self.next)
	}

	/// All of `transaction`'s items, which has no operations on names, each
	/// change given to `change`: for tests.
	#[cfg(test)]
	pub fn paying(
		&mut self,
		network: &Network,
		transaction: &Signed,
		change: impl FnMut(Change),
	) -> Result<(), Broken> {
		let none = |_| unreachable!("no operations on names");
		let mut during = During::begin(self.first, self.height);
		let slots = (&mut during, |_| None);
		self.transaction(network, transaction, change, none, |_| None, slots)
	}

	/// All of `transaction`'s items, each change given to `change` and each
	/// of the names and the slots to `named`; `record` gives the record of the
	/// name at a place, as the names are then. The slots are as `during` has
	/// them, which is left as they are after it, and `kept` gives what one
	/// kept before the block. Its signatures are checked, so what its signers
	/// ask for is signed; and as it was read, its signers come where they may
	/// and its outputs have values, those that a policy binds first. So only
	/// its head, its policies, its inputs and its operations on names can be
	/// refused.
	pub fn transaction(
		&mut self,
		network: &Network,
		transaction: &Signed,
		mut change: impl FnMut(Change),
		mut named: impl FnMut(Named),
		mut record: impl FnMut(u128) -> Option<Record>,
		(during, mut kept): (&mut During, impl FnMut(u32) -> Option<Slot>),
	) -> Result<(), Broken> {
		let transaction = transaction.transaction();
		self.head(network, &transaction.commitment(network))?;
		let mut updates = transaction.updates().peekable();
		for (key, inputs) in transaction.signers() {
			self.signed_by(key);
			for input in inputs {
				change(self.input(&Input::from_bytes(input))?);
			}
			while let Some((_, op)) = updates.next_if(|(owner, _)| owner == key) {
				named(self.updated(op, &mut record)?);
			}
		}
		for (shown, inputs) in transaction.policies() {
			let mut inputs = inputs.iter().map(Input::from_bytes);
			let first = inputs.next().expect("a policy has an input");
			let slots = |height| during.at(height, &mut kept);
			let spends = self.policy(network, &shown, &first, slots)?;
			change(spends.change);
			if let Some(aged) = spends.aged {
				named(aged.named());
			}
			if let Some(shows) = spends.shows {
				during.put(&shows.after);
				named(shows.named());
			}
			for input in inputs {
				change(self.input(&input)?);
			}
			// (One that binds the outputs has none, and no key in hand.)
			let address = self.key;
			while let Some((_, op)) = updates.next_if(|(owner, _)| *owner == address) {
				named(self.updated(op, &mut record)?);
			}
		}
		let (covered, rest) = transaction.outputs().split_at(transaction.covered().len());
		for (at, output) in covered.iter().enumerate() {
			change(self.covered(output, &policy::cover(&covered[at + 1..]))?);
		}
		for output in rest {
			change(self.put(output));
		}
		for op in transaction.named().iter() {
			match op {
				Op::Commit { commitment } => {
					let slotted = self.commit(&commitment, during.own())?;
					during.put(&slotted.after);
					named(slotted.named());
				}
				Op::Reveal {
					record,
					salt,
					height,
				} => {
					let slot = during.at(height, &mut kept).ok_or(Broken::NotCommitted)?;
					let (slotted, registered) = self.reveal(&record, &salt, &slot)?;
					during.put(&slotted.after);
					named(slotted.named());
					named(registered);
				}
				Op::Update { .. } => unreachable!("the updates are the signers'"),
			}
		}
		Ok(())
	}

	/// The update `op` of the signer in hand's, `record` giving what was
	/// there.
	fn updated(
		&mut self,
		op: Op,
		record: &mut impl FnMut(u128) -> Option<Record>,
	) -> Result<Named, Broken> {
		let Op::Update { record: new } = op else {
			unreachable!("an update")
		};
		let was = record(new.name.place()).ok_or(Broken::NotOwned)?;
		self.update(&new, &was)
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::block_body::BlockBody;
	use crate::coins::{COIN, LAST_BLOCK};
	use crate::network::DEV;
	use crate::policy::Way;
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
			Last::Covered => registers.last = Last::Covered,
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
				.paying(&DEV, &signed(draft), |change| made.push(change))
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

	fn record(name: &str, owner: Address) -> Record {
		Record {
			name: name::Name::new(name).unwrap(),
			owner,
			value: [5; 32],
			data: [6; 32],
		}
	}

	/// A transaction's operations on names: taken into its parts as its
	/// signers signed them, so it comes to be whole; and each says what it
	/// changes in the names' trees.
	#[test]
	fn operations_on_names() {
		let unspent: Unspent = [(3, paid(&A, 100)), (5, paid(&B, 100))].into();
		let commitment = [7; 32];
		let reveal = Op::Reveal {
			record: record("alice", A),
			salt: [8; 32],
			height: 10,
		};
		let ops = [Op::Commit { commitment }, reveal];
		let inputs = [
			(A, Input::of(3, &unspent[&3])),
			(B, Input::of(5, &unspent[&5])),
		];
		let change = [paid(&A, 150)];
		// B hands bob, which is theirs, to A.
		let bob = record("bob", A);
		let draft = Draft::with_names(&inputs, &change, &ops, &[(B, bob)]).unwrap();
		let mut registers = Registers::begin(20, 30).unwrap();
		let (mut changes, mut named) = (Vec::new(), Vec::new());
		let theirs = |place| (place == bob.name.place()).then_some(record("bob", B));
		let alice = record("alice", A);
		let slot = Slot::begun(4, 10)
			.showing(&[1; 32])
			.committed(&alice.commit(&[8; 32]));
		let kept = |at| (at == 10).then_some(slot);
		let mut during = During::begin(30, 20);
		registers
			.transaction(
				&DEV,
				&signed(&draft),
				|change| changes.push(change),
				|change| named.push(change),
				theirs,
				(&mut during, kept),
			)
			.unwrap();
		let id = signed(&draft).transaction().commitment(&DEV);
		assert_eq!((registers.id, registers.body), (id, id));
		assert_eq!((changes.len(), registers.count), (3, 1));
		let own = Slot::begun(30, 20);
		assert_eq!(*during.own(), own.committed(&commitment));
		assert_eq!(during.at(10, kept), Some(slot.revealed()));
		assert_eq!(
			named,
			[
				Named {
					of: Of::Names,
					place: bob.name.place(),
					before: record("bob", B).hash(),
					after: bob.hash(),
				},
				Named {
					of: Of::Slots,
					place: 20,
					before: own.leaf(),
					after: own.committed(&commitment).leaf(),
				},
				Named {
					of: Of::Slots,
					place: 10,
					before: slot.leaf(),
					after: slot.revealed().leaf(),
				},
				Named {
					of: Of::Names,
					place: alice.name.place(),
					before: EMPTY,
					after: alice.hash(),
				},
			]
		);
		// A name that isn't the signer's, or isn't registered.
		for was in [Some(record("bob", A)), None] {
			let mut block = Registers::begin(20, 30).unwrap();
			let slots = (&mut During::begin(30, 20), kept);
			let draft = signed(&draft);
			let broken = block.transaction(&DEV, &draft, |_| (), |_| (), |_| was, slots);
			assert_eq!(broken, Err(Broken::NotOwned));
		}
		// A commitment of a block whose slot has another's by now, or that
		// was never made there.
		let old = Slot {
			height: 10 + slots::SLOTS,
			..slot
		};
		for (kept, broken) in [
			(None, Broken::NotCommitted),
			(Some(old), Broken::NotCommitted),
			(Some(slot.revealed()), Broken::NotCommitted),
		] {
			let mut block = Registers::begin(20, 30).unwrap();
			let slots = (&mut During::begin(30, 20), |_| kept);
			let draft = signed(&draft);
			let got = block.transaction(&DEV, &draft, |_| (), |_| (), theirs, slots);
			assert_eq!(got, Err(broken));
		}
		// The block begins by writing its own slot, over what's there.
		assert_eq!(
			registers.begun(&[4; 32]),
			Named {
				of: Of::Slots,
				place: 20,
				before: [4; 32],
				after: own.leaf(),
			}
		);
		let past = Registers::begin(slots::SLOTS + 20, 30).unwrap();
		assert_eq!(past.begun(&EMPTY).place, 20);
	}

	/// What a block's operations on names are held to: one commit, five
	/// reveals, each in its window; an update of the signer in hand's.
	#[test]
	fn each_rule_of_the_names() {
		let mut registers = after(Last::Signer);
		registers.height = 300;
		let carol = record("carol", A);
		let kept = |at: u32| Slot::begun(2, at).committed(&carol.commit(&[1; 32]));
		let reveal =
			|registers: &mut Registers, at: u32| registers.reveal(&carol, &[1; 32], &kept(at));
		// Its window: from six blocks before, to 288.
		for at in [295, 299, 300, 301, 11] {
			assert_eq!(
				refused(&mut registers, |r| reveal(r, at)),
				Broken::OutOfTime,
				"{at}"
			);
		}
		for at in [294, 290, 12, 13, 100] {
			reveal(&mut registers, at).unwrap();
		}
		assert_eq!(refused(&mut registers, |r| reveal(r, 200)), Broken::TooMany);
		// Of another name, another salt, or a slot whose commitment is gone.
		registers.count = 0;
		for (record, salt, slot) in [
			(record("carol", B), [1; 32], kept(100)),
			(carol, [2; 32], kept(100)),
			(carol, [1; 32], kept(100).revealed()),
		] {
			let broken = refused(&mut registers, |r| r.reveal(&record, &salt, &slot));
			assert_eq!(broken, Broken::NotCommitted);
		}
		let own = Slot::begun(registers.first, 300);
		let slotted = registers.commit(&[1; 32], &own).unwrap();
		assert_eq!(
			refused(&mut registers, |r| r.commit(&[2; 32], &slotted.after)),
			Broken::TooMany
		);
		// An update after a signer, of theirs: not after an output.
		let mut registers = after(Last::Signer);
		let mine = record("dave", A);
		registers.update(&record("dave", B), &mine).unwrap();
		registers.input(&Input::of(1, &paid(&A, 5))).unwrap();
		registers
			.update(&record("erin", B), &record("erin", A))
			.unwrap();
		let theirs = record("dave", B);
		let broken = refused(&mut registers, |r| r.update(&mine, &theirs));
		assert_eq!(broken, Broken::NotOwned);
		let mut later = after(Last::Output);
		let broken = refused(&mut later, |r| r.update(&theirs, &mine));
		assert_eq!(broken, Broken::OutOfPlace);
		let mut later = after(Last::Signer);
		later.commit(&[3; 32], &Slot::begun(10, 1)).unwrap();
		let broken = refused(&mut later, |r| r.update(&theirs, &mine));
		assert_eq!(broken, Broken::OutOfPlace);
		// An update's old leaf is of its own name, whatever the record says.
		let mut registers = after(Last::Signer);
		let named = registers.update(&theirs, &record("frank", A)).unwrap();
		assert_eq!(named.before, record("dave", A).hash());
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
		wrong.paying(&DEV, &signed(&draft), |_| ()).unwrap();
		wrong.id[0] ^= 1;
		assert_eq!(
			refused(&mut wrong, |r| r.head(&DEV, &[0; 32])),
			Broken::NotWhole
		);
		let again = |r: &mut Registers| r.paying(&DEV, &signed(&draft), |_| ());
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
		elsewhere.paying(&other, &signed(&draft), |_| ()).unwrap();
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
			(Last::Covered, false, false, false),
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
			if !output_ok {
				let broken = refused(&mut after(last), |r| r.output(&output));
				assert_eq!(broken, Broken::OutOfPlace);
			}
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
		let broken = block.paying(&DEV, &signed(&draft), |_| changes += 1);
		assert_eq!((broken, changes), (Err(Broken::NotEarlier), 1));
		// Nor one this block makes: it's at the first position or after.
		let made = registers.output(&paid(&A, 5)).unwrap();
		registers.signer(&A).unwrap_err();
		assert!(made.position >= registers.first);
	}

	/// What's shown of a policy of the one way `way`, all its keys signing,
	/// or as many as it needs.
	fn show<'a>(way: Way<'a>, beside: &'a [Hash; policy::LEVELS]) -> Shown<'a> {
		Shown {
			way,
			index: 0,
			beside,
			signing: ((1u64 << way.need) - 1) as u32,
			secret: None,
			state: 0,
			cover: policy::NOTHING,
		}
	}

	const AT: Input = Input {
		position: 5,
		value: 7,
		memo: [4; 16],
	};

	/// What a policy is held to, a condition at a time: one more or less, and
	/// it's refused.
	#[test]
	fn a_policy_is_held_to_what_its_way_asks() {
		let begun = || {
			let mut registers = after(Last::Head);
			registers.height = 300;
			registers
		};
		let beside = [[6; 32]; policy::LEVELS];
		let run = |registers: &mut Registers, shown: &Shown| {
			registers.policy(&DEV, shown, &AT, |_| unreachable!("no slot asked"))
		};
		let no = |shown: &Shown| refused(&mut begun(), |r| run(r, shown));
		let yes = |shown: &Shown| run(&mut begun(), shown).unwrap();
		// What it changes, and what's to be signed: the ID.
		let plain = show(Way::signed(1, &[A, B]), &beside);
		let mut registers = begun();
		let body = registers.body;
		let spending = run(&mut registers, &plain).unwrap();
		let change = spending.change;
		assert_eq!(spending.message, [7; 32]);
		assert_eq!((spending.aged, spending.shows), (None, None));
		let owned = output(&plain.address(), 7, &[4; 16]);
		assert_eq!((change.position, change.before), (5, leaf(&owned)));
		assert_eq!(change.after, EMPTY);
		assert_eq!(registers.spent, u128::from(1500 * COIN) + 7);
		assert_eq!(
			(registers.key, registers.last),
			(plain.address(), Last::Signer)
		);
		let hashed = plain.signed_after(&body, &plain.address());
		let hashed = domain::hash(Domain::Input, &[&hashed, &AT.to_bytes()]);
		assert_eq!(registers.body, hashed);
		// Its keys: as many as it needs, and a way that's one.
		for signing in [0, 0b11, 0b100] {
			let shown = Shown { signing, ..plain };
			assert_eq!(no(&shown), Broken::Unsigned, "{signing:b}");
		}
		yes(&Shown {
			signing: 0b10,
			..plain
		});
		let many = [A; policy::KEYS + 1];
		assert_eq!(no(&show(Way::signed(1, &many), &beside)), Broken::Unsigned);
		yes(&show(Way::signed(1, &many[1..]), &beside));
		assert_eq!(no(&show(Way::signed(0, &[A]), &beside)), Broken::Unsigned);
		// The block's height.
		let from = |after| show(Way { after, ..Way::OPEN }, &beside);
		assert_eq!(no(&from(301)), Broken::TooEarly);
		yes(&from(300));
		// The secret: the lock's, and none where there's no lock.
		let way = Way {
			lock: Some(policy::lock(&[8; 32])),
			..Way::OPEN
		};
		let secret = |way, secret| Shown {
			secret,
			..show(way, &beside)
		};
		assert_eq!(no(&secret(way, None)), Broken::Locked);
		assert_eq!(no(&secret(way, Some([9; 32]))), Broken::Locked);
		assert_eq!(no(&secret(Way::OPEN, Some([8; 32]))), Broken::Locked);
		// It's shown in the block's own slot, after those shown before it.
		let own = Slot::begun(10, 300).showing(&[1; 32]).committed(&[2; 32]);
		let step = |r: &mut Registers| {
			r.policy(&DEV, &secret(way, Some([8; 32])), &AT, |height| {
				assert_eq!(height, 300);
				Some(own)
			})
		};
		let shows = step(&mut begun()).unwrap().shows.unwrap();
		assert_eq!((shows.before, shows.after), (own, own.showing(&[8; 32])));
		// A channel's state: above the way's; and none where there's none.
		let way = Way {
			outputs: Outputs::Channel {
				channel: [2; 32],
				above: 9,
			},
			..Way::signed(1, &[A])
		};
		let state = |way, state, cover| Shown {
			state,
			cover,
			..show(way, &beside)
		};
		for old in [0, 8, 9] {
			assert_eq!(no(&state(way, old, [3; 32])), Broken::OldState, "{old}");
		}
		assert_eq!(no(&state(Way::OPEN, 1, EMPTY)), Broken::OldState);
		let message = yes(&state(way, 10, [3; 32])).message;
		let signed = policy::state_signed(&DEV, &[2; 32], 10, &[3; 32]);
		assert_eq!(message, signed);
		// The outputs it binds: those its way says, and none if it doesn't.
		let these = Way {
			outputs: Outputs::These([3; 32]),
			..Way::OPEN
		};
		assert_eq!(no(&state(these, 0, [4; 32])), Broken::NotCovered);
		assert_eq!(no(&state(these, 0, EMPTY)), Broken::NotCovered);
		assert_eq!(no(&state(Way::OPEN, 0, [3; 32])), Broken::NotCovered);
		let mut registers = begun();
		let message = run(&mut registers, &state(these, 0, [3; 32]))
			.unwrap()
			.message;
		assert_eq!(message, [7; 32]);
		assert_eq!((registers.key, registers.last), ([3; 32], Last::Covered));
		// Its place, and an output of this block.
		for last in [Last::Output, Last::Covered] {
			let broken = refused(&mut after(last), |r| run(r, &plain));
			assert_eq!(broken, Broken::OutOfPlace);
		}
		run(&mut after(Last::Signer), &plain).unwrap();
		let own = Input { position: 10, ..AT };
		let broken = refused(&mut begun(), |r| r.policy(&DEV, &plain, &own, |_| None));
		assert_eq!(broken, Broken::NotEarlier);
	}

	/// How old what a policy spends has to be: its inputs are all below the
	/// first position of a block so far back, and the signer's after it only
	/// below this block's.
	#[test]
	fn a_policys_inputs_are_as_old_as_its_way_asks() {
		let beside = [EMPTY; policy::LEVELS];
		let shown = |older| show(Way { older, ..Way::OPEN }, &beside);
		let begun = || {
			let mut registers = after(Last::Head);
			registers.height = 300;
			registers
		};
		// Which block it's asked of, and where that begins: at 6, 5 is old.
		for (older, begins, done) in [
			(2, Some((299, 6)), Ok(())),
			(300, Some((1, 6)), Ok(())),
			(300, Some((1, 5)), Err(Broken::TooYoung)),
			(300, None, Err(Broken::TooYoung)),
		] {
			let slot = begins.map(|(height, first)| Slot {
				commitment: [1; 32],
				..Slot::begun(first, height)
			});
			let asked = |height| {
				slot.inspect(|slot| {
					assert_eq!(height, slot.height);
				})
			};
			let step = |r: &mut Registers| r.policy(&DEV, &shown(older), &AT, asked);
			let got = match done {
				// The slot it reads is left as it is.
				Ok(()) => step(&mut begun()).map(|spending| {
					let aged = spending.aged.unwrap();
					assert_eq!((Some(aged.before), Some(aged.after)), (slot, slot));
				}),
				Err(_) => Err(refused(&mut begun(), step)),
			};
			assert_eq!(got, done, "{older} {begins:?}");
		}
		// Older than the chain: no block to ask about.
		let step =
			|r: &mut Registers| r.policy(&DEV, &shown(301), &AT, |_| unreachable!("no such block"));
		assert_eq!(refused(&mut begun(), step), Broken::TooYoung);
		// Its other inputs, and then a signer's.
		let mut registers = begun();
		let from = |first| move |height| Some(Slot::begun(first, height));
		(registers.policy(&DEV, &shown(2), &AT, from(7))).unwrap();
		let at = |position| Input { position, ..AT };
		registers.input(&at(6)).unwrap();
		for (position, broken) in [(7, Broken::TooYoung), (10, Broken::NotEarlier)] {
			assert_eq!(refused(&mut registers, |r| r.input(&at(position))), broken);
		}
		registers.signer(&A).unwrap();
		registers.input(&at(9)).unwrap();
		// And a policy's that asks for no age, after one that does.
		let mut registers = begun();
		(registers.policy(&DEV, &shown(2), &AT, from(6))).unwrap();
		let open = show(Way::OPEN, &beside);
		(registers.policy(&DEV, &open, &at(8), |_| None)).unwrap();
		registers.input(&at(9)).unwrap();
	}

	/// The outputs a policy binds come right after it, each in its turn, and
	/// nothing else comes till they all have: whatever the ID is said to be.
	#[test]
	fn the_outputs_a_policy_binds_come_next() {
		let outputs = [paid(&A, 3), paid(&B, 4)];
		let rest = policy::cover(&outputs[1..]);
		let cover = policy::cover(&outputs);
		let way = Way {
			outputs: Outputs::These(cover),
			..Way::OPEN
		};
		let beside = [EMPTY; policy::LEVELS];
		let shown = Shown {
			cover,
			..show(way, &beside)
		};
		let mut registers = after(Last::Head);
		(registers.policy(&DEV, &shown, &AT, |_| None)).unwrap();
		type Step<'a> = &'a dyn Fn(&mut Registers) -> Result<(), Broken>;
		let nothing_else = |registers: &mut Registers| {
			// Its parts so far are of the ID it's said to have.
			registers.id = registers.body;
			registers.spent = registers.made;
			let steps: [(Step, Broken); 9] = [
				(&|r| r.head(&DEV, &[1; 32]), Broken::NotWhole),
				(&|r| r.end().map(|_| ()), Broken::NotWhole),
				(&|r| r.signer(&A).map(|_| ()), Broken::OutOfPlace),
				(&|r| r.input(&AT).map(|_| ()), Broken::OutOfPlace),
				(&|r| r.output(&paid(&A, 3)).map(|_| ()), Broken::OutOfPlace),
				(
					&|r| r.commit(&[1; 32], &Slot::begun(10, 1)).map(|_| ()),
					Broken::OutOfPlace,
				),
				(
					&|r| {
						let slot = Slot::begun(0, 0).committed(&record("a", A).commit(&[1; 32]));
						r.reveal(&record("a", A), &[1; 32], &slot).map(|_| ())
					},
					Broken::OutOfPlace,
				),
				(
					&|r| r.update(&record("a", A), &record("a", r.key)).map(|_| ()),
					Broken::OutOfPlace,
				),
				(
					&|r| r.policy(&DEV, &shown, &AT, |_| None).map(|_| ()),
					Broken::OutOfPlace,
				),
			];
			for (at, (step, broken)) in steps.into_iter().enumerate() {
				assert_eq!(refused(registers, step), broken, "{at}");
			}
		};
		nothing_else(&mut registers);
		// The next of them, and what's after it, or it's not of them.
		for (output, rest) in [
			(outputs[1], rest),
			(outputs[0], EMPTY),
			(outputs[0], cover),
			(paid(&A, 4), rest),
			(paid(&B, 3), rest),
		] {
			let broken = refused(&mut registers, |r| r.covered(&output, &rest));
			assert_eq!(broken, Broken::NotCovered);
		}
		let change = registers.covered(&outputs[0], &rest).unwrap();
		assert_eq!((change.position, change.after), (10, leaf(&outputs[0])));
		assert_eq!(registers.made, 3);
		nothing_else(&mut registers);
		registers.covered(&outputs[1], &EMPTY).unwrap();
		assert_eq!(registers.last, Last::Output);
		let more = |r: &mut Registers| r.covered(&outputs[1], &EMPTY);
		assert_eq!(refused(&mut registers, more), Broken::OutOfPlace);
		registers.output(&paid(&A, 9)).unwrap();
		registers.id = registers.body;
		registers.head(&DEV, &[1; 32]).unwrap();
		// One that's worth nothing is no output, bound or not.
		let free = [paid(&A, 0)];
		let mut registers = after(Last::Covered);
		registers.key = policy::cover(&free);
		let broken = refused(&mut registers, |r| r.covered(&free[0], &EMPTY));
		assert_eq!(broken, Broken::NoValue);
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
					registers.paying(&DEV, &signed(&reward), |_| ()).unwrap();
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
					.paying(&DEV, &signed(draft), |c| changes.push(c))
					.unwrap();
			}
			// Mostly with whoever makes the block taking what's left.
			if let Ok(left @ 1..) = body.left_over(0)
				&& rng.below(4) > 0
			{
				let reward = Draft::new(&[], &[paid(&A, left)]).unwrap();
				body.add(&signed(&reward), there).unwrap();
				registers
					.paying(&DEV, &signed(&reward), |c| changes.push(c))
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
			registers.paying(&DEV, &signed, |_| count += 1).unwrap();
			assert_eq!(count, 3);
			assert_eq!(registers.end(), Err(Broken::Unbalanced));
			let beside = [EMPTY; policy::LEVELS];
			let shown = show(Way::OPEN, &beside);
			registers.head(&DEV, &[1; 32]).unwrap();
			(registers.policy(&DEV, &shown, &AT, |_| None)).unwrap();
		});
		assert_eq!(n, 0);
	}
}
