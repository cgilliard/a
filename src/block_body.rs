//! What a block's transactions do to the state together, and the rules they
//! have to keep (see `docs/transactions.md`).
//!
//! A block doesn't hold its transactions, only the positions they spend,
//! the outputs they make, their operations on names and the secrets they
//! show. That they kept the rules is for its proof to show; this is for
//! whoever makes the block, and says what the proof has to prove.
//!
//! All memory is taken by `BlockBody::new`, for the largest block.

use crate::coins::new_coins;
use crate::domain::Hash;
use crate::error::{Code, Error};
use crate::name::{self, Op, Ops};
use crate::policy::Shown;
use crate::slots::{self, Slot};
use crate::state::{MAX_BODY, MAX_CHANGES};
use crate::state_tree::{OUTPUT, Output};
use crate::table::Table;
use crate::touch;
use crate::transaction::{self, Address, INPUT, Input, Signed, Transaction, value};

/// The bytes a block has for each output it spends: its position.
pub const SPEND: usize = 6;

/// The bytes it has for each secret shown in it.
pub const SECRET: usize = size_of::<Hash>();

/// The most secrets that may be shown in a block.
pub const MAX_SECRETS: usize = MAX_BODY / SECRET;

/// The most operations on names a block may have: a commit, and the rest
/// of 129 bytes or more.
pub const MAX_OPS: usize = 1 + MAX_BODY / name::UPDATE_BYTES;

/// The state a block is held to: as it is before it, for the block at
/// `height`.
pub trait View {
	/// The output at `position`, if it's unspent.
	fn unspent(&mut self, position: u64) -> Result<Option<Output>, Error>;

	/// The owner of the name at `place`, if it's registered.
	fn owner(&mut self, _place: u128) -> Result<Option<Address>, Error> {
		Ok(None)
	}

	/// What the slot `slot` keeps ([`crate::slots`]).
	fn slot(&mut self, _slot: u32) -> Result<Option<Slot>, Error> {
		Ok(None)
	}

	/// The slot of the block at `height`, if it's kept still.
	fn slot_of(&mut self, height: u32) -> Result<Option<Slot>, Error> {
		let kept = self.slot(slots::of(height))?;
		Ok(kept.filter(|slot| slot.height == height))
	}

	/// The height of the block.
	fn height(&self) -> u32 {
		0
	}

	/// The position its first output takes: none before it is still to come.
	fn next_position(&self) -> u64 {
		0
	}
}

/// Outputs alone, with no names: for what only pays.
impl<F: FnMut(u64) -> Result<Option<Output>, Error>> View for F {
	fn unspent(&mut self, position: u64) -> Result<Option<Output>, Error> {
		self(position)
	}
}

/// Something a transaction asks of the state, but for the outputs it spends.
pub enum Need<'a> {
	/// A commit, or a reveal: its commitment is kept, in its time, and the name's free.
	Op(Op),
	/// An update: the name is registered to the signer it's under.
	Update(Address, Op),
	/// A spend from a policy: of the block's height, and of how old the outputs are. (The
	/// rest is seen from the transaction alone: that all it shows comes to the address
	/// those outputs are paid to is for [`View::unspent`].)
	Policy(Shown<'a>, &'a [[u8; INPUT]]),
}

impl Need<'_> {
	/// Whether it holds for the state `view` has. Why not, if not; an `Err` only if the
	/// state can't be read.
	pub fn holds(&self, view: &mut (impl View + ?Sized)) -> Result<Result<(), Code>, Error> {
		let height = view.height();
		match self {
			Self::Op(Op::Reveal {
				record,
				salt,
				height: at,
			}) => {
				let kept = view.slot_of(*at)?.map(|slot| slot.commitment);
				if kept != Some(record.commit(salt)) || !name::in_time(*at, height) {
					return Ok(Err(Code::CommitmentMissing));
				}
				if view.owner(record.name.place())?.is_some() {
					return Ok(Err(Code::NameTaken));
				}
			}
			Self::Op(_) => {}
			Self::Update(signer, op) => {
				let Some(place) = changes(op) else {
					unreachable!("an update")
				};
				match view.owner(place)? {
					None => return Ok(Err(Code::NameNotRegistered)),
					Some(owner) if owner == *signer => {}
					Some(_) => return Ok(Err(Code::NameNotOwned)),
				}
			}
			Self::Policy(shown, inputs) => {
				let way = shown.way;
				if height < way.after {
					return Ok(Err(Code::PolicyTooEarly(way.after)));
				}
				if way.older <= 1 {
					return Ok(Ok(()));
				}
				let below = match way.aged(height) {
					Some(before) => view.slot_of(before)?.map_or(0, |slot| slot.first),
					None => 0,
				};
				let mut positions = inputs.iter().map(|input| Input::from_bytes(input).position);
				if let Some(young) = positions.find(|position| *position >= below) {
					return Ok(Err(Code::OutputTooYoung(young)));
				}
			}
		}
		Ok(Ok(()))
	}
}

fn of_names<'a>(transaction: &Transaction<'a>) -> impl Iterator<Item = Need<'a>> + use<'a> {
	let named = transaction.named().iter().map(Need::Op);
	named.chain((transaction.updates()).map(|(signer, op)| Need::Update(signer, op)))
}

fn of_policies<'a>(transaction: &Transaction<'a>) -> impl Iterator<Item = Need<'a>> + use<'a> {
	(transaction.policies()).map(|(shown, inputs)| Need::Policy(shown, inputs))
}

/// All that `transaction` asks of the state, but for the outputs it spends: of names first.
pub fn needs<'a>(transaction: &Transaction<'a>) -> impl Iterator<Item = Need<'a>> + use<'a> {
	of_names(transaction).chain(of_policies(transaction))
}

fn all_hold<'a>(
	mut needs: impl Iterator<Item = Need<'a>>,
	view: &mut (impl View + ?Sized),
) -> Result<Result<(), Code>, Error> {
	needs
		.find_map(|need| match need.holds(view) {
			Ok(Ok(())) => None,
			against => Some(against),
		})
		.unwrap_or(Ok(Ok(())))
}

/// Whether `transaction`'s operations on names hold against the state
/// `view` has: each reveal is of a commitment kept, in its time, of a name
/// free; and each name updated is registered to the signer it's under. Why
/// not, if not; an `Err` only if the state can't be read.
pub fn names_hold(
	transaction: &Transaction,
	view: &mut (impl View + ?Sized),
) -> Result<Result<(), Code>, Error> {
	all_hold(of_names(transaction), view)
}

/// Whether what `transaction`'s policies ask of the block holds, for the
/// state `view` has: its height, and how old the outputs are that they spend.
/// Why not, if not; an `Err` only if the state can't be read.
pub fn policies_hold(
	transaction: &Transaction,
	view: &mut (impl View + ?Sized),
) -> Result<Result<(), Code>, Error> {
	all_hold(of_policies(transaction), view)
}

/// The secrets `transaction` shows, in the order of its policies.
pub fn secrets<'a>(transaction: &Transaction<'a>) -> impl Iterator<Item = Hash> + use<'a> {
	(transaction.policies()).filter_map(|(shown, _)| shown.secret)
}

/// The bytes of a block's body `transaction` takes: what it spends, what it
/// makes, what it does to names and the secrets it shows.
pub fn body_bytes(transaction: &Transaction) -> usize {
	transaction.positions().len() * SPEND
		+ transaction.outputs().len() * OUTPUT
		+ transaction.ops().bytes().len()
		+ secrets(transaction).count() * SECRET
}

/// The name an operation reveals or updates, by place: none for a commit.
pub fn changes(op: &Op) -> Option<u128> {
	match op {
		Op::Commit { .. } => None,
		Op::Reveal { record, .. } | Op::Update { record } => Some(record.name.place()),
	}
}

pub struct BlockBody {
	spent: Vec<u64>,
	outputs: Vec<Output>,
	/// The operations on names, as the transactions have them; and then in
	/// their order, with where each is in the first and how long.
	ops: Vec<u8>,
	sorted: Vec<u8>,
	order: Vec<((u8, u128), u32, u32)>,
	/// The names they change, and how many commits and reveals.
	named: Table<u128, ()>,
	commits: usize,
	reveals: usize,
	/// The secrets shown, in the order they are.
	secrets: Vec<Hash>,
	/// What all that it spends is worth, and all that it makes.
	value_in: u128,
	value_out: u128,
}

/// What a whole block does: see `StateChange`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Changes<'a> {
	/// By position.
	pub spent: &'a [u64],
	pub outputs: &'a [Output],
	/// In their order.
	pub ops: Ops<'a>,
	/// In the order they were shown.
	pub secrets: &'a [Hash],
}

impl Changes<'_> {
	/// The bytes a block has for it: at most `MAX_BODY`.
	pub fn bytes(&self) -> usize {
		SPEND * self.spent.len()
			+ OUTPUT * self.outputs.len()
			+ self.ops.bytes().len()
			+ SECRET * self.secrets.len()
	}
}

impl BlockBody {
	#[allow(clippy::new_without_default)]
	pub fn new() -> Self {
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		touch::vec(&mut spent, 1);
		let mut outputs = Vec::with_capacity(MAX_BODY / OUTPUT);
		touch::vec(&mut outputs, [1; OUTPUT]);
		let bytes = || {
			let mut bytes = Vec::with_capacity(MAX_BODY);
			touch::vec(&mut bytes, 1);
			bytes
		};
		let mut order = Vec::with_capacity(MAX_OPS);
		touch::vec(&mut order, ((1, 1), 1, 1));
		let mut secrets = Vec::with_capacity(MAX_SECRETS);
		touch::vec(&mut secrets, [1; SECRET]);
		Self {
			spent,
			outputs,
			ops: bytes(),
			sorted: bytes(),
			order,
			named: Table::new(MAX_OPS, (0, ())),
			commits: 0,
			reveals: 0,
			secrets,
			value_in: 0,
			value_out: 0,
		}
	}

	/// Starts another block.
	pub fn clear(&mut self) {
		self.spent.clear();
		self.outputs.clear();
		self.ops.clear();
		self.sorted.clear();
		self.order.clear();
		self.named.clear();
		(self.commits, self.reveals) = (0, 0);
		self.secrets.clear();
		(self.value_in, self.value_out) = (0, 0);
	}

	/// Adds a transaction. `unspent` gives the output at a position in the
	/// state before the block, if there's one that isn't spent: so a block
	/// can't spend what it makes itself. If this fails, the block is as it
	/// was.
	pub fn add(&mut self, transaction: &Signed, mut view: impl View) -> Result<(), Error> {
		let transaction = transaction.transaction();
		let (spends, outputs) = (transaction.positions(), transaction.outputs());
		let ops = transaction.ops();
		let length = self.spent.len() * SPEND
			+ self.outputs.len() * OUTPUT
			+ self.ops.len()
			+ self.secrets.len() * SECRET
			+ body_bytes(&transaction);
		if length > MAX_BODY {
			return Err(Error::new(Code::BlockTooLong));
		}
		// Its operations with the block's: no more commits or reveals than
		// a block may have, and no name changed twice.
		let is = |kind: fn(&Op) -> bool| ops.iter().filter(kind).count();
		let commits = self.commits + is(|op| matches!(op, Op::Commit { .. }));
		let reveals = self.reveals + is(|op| matches!(op, Op::Reveal { .. }));
		if commits > name::COMMITS || reveals > name::REVEALS {
			return Err(Error::new(Code::NameOpsTooMany));
		}
		if ops
			.iter()
			.filter_map(|op| changes(&op))
			.any(|place| self.named.contains(&place))
		{
			return Err(Error::new(Code::NameTwice));
		}
		if let Err(code) = names_hold(&transaction, &mut view)? {
			return Err(Error::new(code));
		}
		if let Err(code) = policies_hold(&transaction, &mut view)? {
			return Err(Error::new(code));
		}
		let mut value_in = 0;
		for (position, output) in transaction.spends() {
			match view.unspent(position)? {
				None => return Err(Error::new(Code::OutputMissing(position))),
				Some(there) if there != output => {
					return Err(Error::new(Code::OutputDiffers(position)));
				}
				Some(_) => value_in += u128::from(value(&output)),
			}
		}
		self.spent.extend(spends);
		self.outputs.extend_from_slice(outputs);
		for (op, bytes) in ops.iter().zip(ops.each_bytes()) {
			if let Some(place) = changes(&op) {
				self.named.insert(place, ());
			}
			let at = self.ops.len() as u32;
			self.order
				.push((transaction::op_order(&op), at, bytes.len() as u32));
			self.ops.extend_from_slice(bytes);
		}
		(self.commits, self.reveals) = (commits, reveals);
		self.secrets.extend(secrets(&transaction));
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
			ops: Ops::read(&self.sorted, self.order.len() as u64)
				.expect("sorted")
				.0,
			secrets: &self.secrets,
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
		// The operations in their order: each name is there once, so
		// there's one.
		self.order.sort_unstable_by_key(|(order, _, _)| *order);
		self.sorted.clear();
		for &(_, at, len) in &self.order {
			let (at, len) = (at as usize, len as usize);
			self.sorted.extend_from_slice(&self.ops[at..at + len]);
		}
		Ok(self.changes())
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::coins::{COIN, LAST_BLOCK};
	use crate::page_file::tests::SimDisk;
	use crate::state::tests::load;
	use crate::state::{StateChange, Verified};
	use crate::state_tree::tests::state_after;
	use crate::test_support::{FuzzRng, allocations_during};
	use crate::transaction::{Draft, Input, address, output};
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

	/// The state before a block at height 25: "bob" is A's; slot 10 keeps
	/// the commitment to A's "alice" with the salt [9; 32], and slot 11 one
	/// to A's "bob"; slots 12 to 16 to A's "n12" to "n16".
	struct Named(Unspent);

	impl View for &Named {
		fn unspent(&mut self, position: u64) -> Result<Option<Output>, Error> {
			Ok(self.0.get(&position).copied())
		}

		fn owner(&mut self, place: u128) -> Result<Option<Address>, Error> {
			Ok((place == name::Name::new("bob").unwrap().place()).then_some(A))
		}

		fn slot(&mut self, slot: u32) -> Result<Option<Slot>, Error> {
			let of = |record: name::Record, height| {
				Some(Slot::begun(7, height).committed(&record.commit(&[9; 32])))
			};
			Ok(match slot {
				10 => of(alice(), 10),
				11 => of(record("bob", A), 11),
				12..=16 => of(record(&format!("n{slot}"), A), slot),
				_ => None,
			})
		}

		fn height(&self) -> u32 {
			25
		}
	}

	fn record(name: &str, owner: Address) -> name::Record {
		name::Record {
			name: name::Name::new(name).unwrap(),
			owner,
			value: [1; 32],
			data: [2; 32],
		}
	}

	fn alice() -> name::Record {
		record("alice", A)
	}

	/// Spends the output at `position` as `key`, paying 10, for `ops`.
	fn naming(unspent: &Unspent, key: Address, position: u64, ops: &[Op]) -> Draft {
		let input = [(key, Input::of(position, &unspent[&position]))];
		let change = [paid(&key, value(&unspent[&position]) - 10)];
		Draft::owned(&input, &change, ops, key).unwrap()
	}

	/// A block's operations on names: what the transactions do, put in
	/// their order; no more commits or reveals than a block may have, a
	/// name changed once, each held to the state; one that fails leaves the
	/// block as it was.
	#[test]
	fn operations_on_names_in_a_block() {
		let unspent: Unspent = (0..8).map(|p| (p, paid(&A, 100))).collect();
		let state = Named(unspent.clone());
		let mut body = BlockBody::new();
		let add = |body: &mut BlockBody, draft: &Draft| {
			let transaction = Transaction::read(draft.as_bytes()).unwrap();
			body.add(&Signed::without_checking(transaction), &state)
		};
		let commit = |k: u8| Op::Commit {
			commitment: [k; 32],
		};
		let reveal = Op::Reveal {
			record: alice(),
			salt: [9; 32],
			height: 10,
		};
		let update = Op::Update {
			record: record("bob", B),
		};
		add(&mut body, &naming(&unspent, A, 0, &[update])).unwrap();
		add(&mut body, &naming(&unspent, A, 1, &[commit(1)])).unwrap();
		add(&mut body, &naming(&unspent, A, 2, &[reveal])).unwrap();
		// What the operations take of the body counts with the rest.
		let revealing = naming(&unspent, A, 2, &[reveal]);
		let revealing = Transaction::read(revealing.as_bytes()).unwrap();
		let made = revealing.outputs().len() * OUTPUT;
		assert_eq!(body_bytes(&revealing), SPEND + made + name::REVEAL_BYTES);
		let before = (body.spent.len(), body.ops.len(), body.order.len());
		for (ops, code) in [
			(&[commit(2)][..], Code::NameOpsTooMany),
			(&[update], Code::NameTwice),
			(&[reveal], Code::NameTwice),
		] {
			let draft = naming(&unspent, A, 3, ops);
			assert_eq!(error(add(&mut body, &draft)), code, "{ops:?}");
			assert_eq!((body.spent.len(), body.ops.len(), body.order.len()), before);
		}
		// Five reveals in all, and no more.
		let reveal_of = |slot: u32| Op::Reveal {
			record: record(&format!("n{slot}"), A),
			salt: [9; 32],
			height: slot,
		};
		let draft = naming(&unspent, A, 3, &[12, 13, 14, 15].map(reveal_of));
		add(&mut body, &draft).unwrap();
		let draft = naming(&unspent, A, 5, &[reveal_of(16)]);
		assert_eq!(error(add(&mut body, &draft)), Code::NameOpsTooMany);
		let rest = Draft::new(&[], &[paid(&A, body.left_over(25).unwrap())]).unwrap();
		add(&mut body, &rest).unwrap();
		let ops: Vec<Op> = body.finish(25).unwrap().ops.iter().collect();
		let mut reveals: Vec<Op> = [12, 13, 14, 15].map(reveal_of).to_vec();
		reveals.push(reveal);
		reveals.sort_by_key(transaction::op_order);
		let expected: Vec<Op> = [commit(1)]
			.into_iter()
			.chain(reveals)
			.chain([update])
			.collect();
		assert_eq!(ops, expected);
		assert!(body.changes().ops.iter().eq(ops));
		// Against the state: of each alone.
		let other = record("carol", A);
		for (ops, code) in [
			(
				Op::Reveal {
					record: alice(),
					salt: [8; 32],
					height: 10,
				},
				Code::CommitmentMissing,
			),
			(Op::Update { record: other }, Code::NameNotRegistered),
			(
				Op::Reveal {
					record: record("bob", A),
					salt: [9; 32],
					height: 11,
				},
				Code::NameTaken,
			),
			(
				Op::Reveal {
					record: alice(),
					salt: [9; 32],
					height: 11,
				},
				Code::CommitmentMissing,
			),
		] {
			body.clear();
			let draft = naming(&unspent, A, 4, &[ops]);
			assert_eq!(error(add(&mut body, &draft)), code, "{ops:?}");
		}
		// The owner has to sign.
		body.clear();
		let theirs: Unspent = [(9, paid(&B, 100))].into();
		let draft = naming(&theirs, B, 9, &[update]);
		let state = Named(theirs);
		let transaction = Transaction::read(draft.as_bytes()).unwrap();
		let added = body.add(&Signed::without_checking(transaction), &state);
		assert_eq!(error(added), Code::NameNotOwned);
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
				ops: Ops::default(),
				secrets: &[],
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

	/// The secrets shown are listed as they came, one shown twice twice, and
	/// each takes its bytes of the most a block may have.
	#[test]
	fn secrets_in_a_block() {
		use crate::policy::{Policy, Way, lock};
		use crate::transaction::Using;
		// Three outputs, each anyone's who shows its secret.
		let secrets = [[7; 32], [6; 32], [7; 32]];
		let ways = secrets.map(|secret| {
			let lock = Some(lock(&secret));
			[Way { lock, ..Way::OPEN }]
		});
		let there: Unspent = (0..)
			.zip(&ways)
			.map(|(at, ways)| (at, paid(&Policy(ways).address(), 100)))
			.collect();
		let showing = |which: &[usize]| {
			let inputs = [0, 1, 2].map(|at| [Input::of(at, &there[&at])]);
			let using = which.iter().map(|&at| Using {
				policy: Policy(&ways[at]),
				way: 0,
				inputs: &inputs[at],
				updates: &[],
				signing: 0,
				secret: Some(secrets[at]),
				state: 0,
				covered: 0,
			});
			Draft::with_policies(&[], &using.collect::<Vec<_>>(), &[paid(&A, 1)]).unwrap()
		};
		let mut body = BlockBody::new();
		let (two, one) = (showing(&[0, 1]), showing(&[2]));
		add(&mut body, &there, &two).unwrap();
		let read = Transaction::read(two.as_bytes()).unwrap();
		let shown: Vec<Hash> = super::secrets(&read).collect();
		assert_eq!(body_bytes(&read), 2 * SPEND + OUTPUT + 2 * SECRET);
		assert!(shown == secrets[..2] || shown == [secrets[1], secrets[0]]);
		add(&mut body, &there, &one).unwrap();
		let changes = body.changes();
		assert_eq!(changes.secrets, [shown[0], shown[1], secrets[2]]);
		assert_eq!(changes.bytes(), 3 * SPEND + 2 * OUTPUT + 3 * SECRET);
		// As many as there's room for.
		body.clear();
		assert_eq!(body.changes(), Changes::default());
		let before = (MAX_BODY - (SPEND + OUTPUT + SECRET)) / SECRET;
		body.secrets.resize(before, [1; 32]);
		add(&mut body, &there, &one).unwrap();
		assert_eq!(body.secrets.len(), before + 1);
		assert!(MAX_BODY - body.changes().bytes() < SECRET);
		body.clear();
		body.secrets.resize(before + 1, [1; 32]);
		assert_eq!(error(add(&mut body, &there, &one)), Code::BlockTooLong);
		assert_eq!(body.secrets.len(), before + 1);
	}

	/// Blocks of random payments on the real state, some undone again. The
	/// unspent outputs are always worth all the coins there have been.
	#[test]
	fn a_chain_of_payments() {
		let mut rng = FuzzRng::new(5);
		let mut state = load(SimDisk::new(), 10);
		let mut body = BlockBody::new();
		let mut history = vec![Unspent::new()];
		let mut firsts = Vec::new();
		for _ in 0..60 {
			if rng.one_in(4) && state.undoable() > 0 {
				state.undo().unwrap();
				history.pop();
				firsts.pop();
				assert_eq!(state.hash(), state_after(history.last().unwrap(), &firsts));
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
			firsts.push(state.next_position());
			let change = StateChange {
				spent: changes.spent,
				outputs: changes.outputs,
				hash: state_after(&unspent, &firsts),
				tip: [0; 32],
				ops: Ops::default(),
				secrets: &[],
			};
			state.apply(Verified::without_checking(change)).unwrap();
			let all: u64 = unspent.values().map(value).sum();
			assert_eq!(all, u64::from(height) * 1500 * COIN);
			history.push(unspent);
		}
		assert!(history.len() > 15);
	}
}
