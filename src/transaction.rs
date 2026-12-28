//! Outputs, and the transactions that spend and make them (see
//! `docs/transactions.md`).
//!
//! # Bytes
//!
//! Numbers are little-endian.
//!
//! ```text
//! output (44):
//!    0..32  address: the owner's public key
//!   32..40  value
//!   40..44  memo
//! transaction:
//!   how many signers (4) | how many outputs (4) | how many operations on
//!   names (4)
//!   for each signer, by key:   public key (32) | how many inputs (4) |
//!                              how many names it updates (2)
//!   for each input, by signer and then position:
//!                              position (6) | value (8) | memo (4)
//!   for each output:           the output (44)
//!   for each operation:        as `name` has it: the commit, then the
//!                              reveals by the name's place, and then the
//!                              updates, by signer and then the name's
//!                              place
//!   for each signer:           signature (6,208)
//!   if it has a stamp:         the stamp (32) | its salt (16)
//! ```
//!
//! Signers, inputs and operations have one order they can be in, so none is
//! there twice. A transaction with operations spends an input, so it can't
//! be put in a block again: its fee comes from it. A signer has inputs, or
//! names it updates as their owner, or both. (Two bytes for how many: a
//! block has room for fewer than 2^16 updates, so it's no limit.)
//!
//! # Stamps
//!
//! A stamp is 32 bytes its sender asks whoever makes the block to put in the
//! block's aux tree (see `docs/stamps.md`): the hash of a document, to prove
//! later that it was there by then. It isn't of the chain's rules, nor of
//! what's signed, and the transaction's ID is the same with it, without it
//! or with another. But the first signature vouches for it: its randomizer
//! is the hash of the stamp and its salt ([`randomizer`]), and nobody but
//! the signer can make another signature.
//!
//! So a transaction's length isn't settled by its ID.
//!
//! # What's signed
//!
//! The commitment: a hash that takes in one thing after another, starting from
//! the network's nonce. For each signer it takes in the key, their inputs and
//! the names they update; after all of them, the outputs, and then the
//! commit and the reveals. So a proof has a name's owner's key at hand as it
//! takes in the update, as the signer's whose it is. A payment's is as it
//! was before there were names: the counts aren't taken in.
//! Each kind of thing is hashed for a use of its own (see `domain`), so
//! what's what is never in doubt, and no counts are needed. Each takes one
//! compression of BLAKE3, as that's what a proof pays for (and an output, or
//! an operation, more, for its own hash first).

use crate::domain::{self, Domain, Hash};
use crate::error::{Code, Error};
use crate::name::{self, Op, Ops};
use crate::network::Network;
use crate::sphincs::{self, PUBLIC_KEY_SIZE, PublicKey, SIGNATURE_SIZE, SecretKey};
use crate::state_tree::{OUTPUT, Output};

/// What an output is paid to: a public key's bytes.
pub type Address = [u8; PUBLIC_KEY_SIZE];

pub const MEMO: usize = 4;
/// Set by whoever makes an output: the number the recipient asked for, to
/// tell their payments apart, or zeros. The chain doesn't look at it.
pub type Memo = [u8; MEMO];

pub(crate) const COUNTS: usize = 12;
pub(crate) const SIGNER: usize = PUBLIC_KEY_SIZE + 4 + 2;
pub(crate) const POSITION: usize = 6;
pub(crate) const INPUT: usize = POSITION + 8 + MEMO;

/// A stamp and its salt.
pub const STAMP: usize = 32 + SALT;
const SALT: usize = 16;

/// What a signature is for: `sphincs`'s context.
pub(crate) const CONTEXT: &[u8] = b"tabminer transaction";

/// How the first signature begins of a transaction with the stamp `stamp`,
/// whose salt is `salt`.
fn randomizer(stamp: &Hash, salt: &[u8; SALT]) -> [u8; SALT] {
	let hash = domain::hash(Domain::Stamped, &[stamp, salt]);
	*hash.first_chunk().unwrap()
}

/// The output that pays `value` to `address`.
pub fn output(address: &Address, value: u64, memo: &Memo) -> Output {
	let mut output = [0; OUTPUT];
	output[..32].copy_from_slice(address);
	output[32..40].copy_from_slice(&value.to_le_bytes());
	output[40..].copy_from_slice(memo);
	output
}

/// Whose key can spend `output`. This is how a wallet finds its outputs.
pub fn address(output: &Output) -> &Address {
	output.first_chunk().unwrap()
}

pub fn value(output: &Output) -> u64 {
	u64::from_le_bytes(output[32..40].try_into().unwrap())
}

pub fn memo(output: &Output) -> Memo {
	output[40..].try_into().unwrap()
}

/// What an input says of the output it spends. The address is left
/// out: it's the signer's key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Input {
	pub position: u64,
	pub value: u64,
	pub memo: Memo,
}

impl Input {
	/// Spends `output`, which is at `position`.
	pub fn of(position: u64, output: &Output) -> Self {
		Self {
			position,
			value: value(output),
			memo: memo(output),
		}
	}

	/// As a transaction has it, and its commitment takes it in.
	pub(crate) fn to_bytes(self) -> [u8; INPUT] {
		let mut bytes = [0; INPUT];
		bytes[..POSITION].copy_from_slice(&self.position.to_le_bytes()[..POSITION]);
		bytes[POSITION..POSITION + 8].copy_from_slice(&self.value.to_le_bytes());
		bytes[POSITION + 8..].copy_from_slice(&self.memo);
		bytes
	}

	pub(crate) fn from_bytes(bytes: &[u8; INPUT]) -> Self {
		Self {
			position: position(bytes),
			value: u64::from_le_bytes(bytes[POSITION..POSITION + 8].try_into().unwrap()),
			memo: bytes[POSITION + 8..].try_into().unwrap(),
		}
	}
}

fn position(input: &[u8; INPUT]) -> u64 {
	let mut position = [0; 8];
	position[..POSITION].copy_from_slice(&input[..POSITION]);
	u64::from_le_bytes(position)
}

/// A transaction in its bytes. All that can be seen from those alone is known
/// to be right, except its signatures: see `verify`.
#[derive(Clone, Copy, Debug)]
pub struct Transaction<'a> {
	signers: &'a [[u8; SIGNER]],
	inputs: &'a [[u8; INPUT]],
	outputs: &'a [Output],
	/// The operations on names: all of them, and then the commit and
	/// reveals, and the updates.
	ops: Ops<'a>,
	named: Ops<'a>,
	updated: Ops<'a>,
	signatures: &'a [[u8; SIGNATURE_SIZE]],
	/// Its stamp and the salt, if it has one.
	stamp: Option<(&'a Hash, &'a [u8; SALT])>,
}

/// A transaction whose signers have all signed it.
#[derive(Clone, Copy, Debug)]
pub struct Signed<'a>(Transaction<'a>);

/// Splits `count` records of `N` bytes off the front of `bytes`.
fn records<'a, const N: usize>(bytes: &mut &'a [u8], count: u64) -> Result<&'a [[u8; N]], Error> {
	// Compared before multiplying, which could overflow.
	if count > (bytes.len() / N) as u64 {
		return Err(Error::new(Code::TransactionLength));
	}
	let (records, rest) = bytes.split_at(count as usize * N);
	*bytes = rest;
	Ok(records.as_chunks().0)
}

/// Where an operation goes among a transaction's, or a block's: the commit
/// first, then the reveals and then the updates, each by the name's place.
pub(crate) fn op_order(op: &Op) -> (u8, u128) {
	match op {
		Op::Commit { .. } => (0, 0),
		Op::Reveal { record, .. } => (1, record.name.place()),
		Op::Update { record } => (2, record.name.place()),
	}
}

/// That `ops` are in their order, no name twice among them, and no more
/// commits or reveals than a block may have: as a transaction's, or a
/// block's, have to be.
pub(crate) fn check_ops(ops: impl Iterator<Item = Op>) -> Result<(), Error> {
	let (mut commits, mut reveals) = (0, [0; name::REVEALS]);
	let mut revealed = 0;
	let mut last: Option<(u8, u128)> = None;
	for op in ops {
		let at = op_order(&op);
		match op {
			Op::Commit { .. } => commits += 1,
			Op::Reveal { .. } if revealed < name::REVEALS => {
				reveals[revealed] = at.1;
				revealed += 1;
			}
			Op::Reveal { .. } => return Err(Error::new(Code::NameOpsTooMany)),
			// Reveals and updates are each by place, so neither has a name
			// twice; one revealed and updated has.
			Op::Update { .. } if reveals[..revealed].contains(&at.1) => {
				return Err(Error::new(Code::NameTwice));
			}
			Op::Update { .. } => {}
		}
		if commits > name::COMMITS {
			return Err(Error::new(Code::NameOpsTooMany));
		}
		if let Some(last) = last {
			if at == last && at.0 > 0 {
				return Err(Error::new(Code::NameTwice));
			}
			if at <= last {
				return Err(Error::new(Code::NameOpsOutOfOrder));
			}
		}
		last = Some(at);
	}
	Ok(())
}

fn count(bytes: &[u8]) -> u64 {
	u64::from(u32::from_le_bytes(bytes.try_into().unwrap()))
}

fn key_of(signer: &[u8; SIGNER]) -> &Address {
	signer.first_chunk().unwrap()
}

fn inputs_of(signer: &[u8; SIGNER]) -> u64 {
	count(&signer[PUBLIC_KEY_SIZE..PUBLIC_KEY_SIZE + 4])
}

/// How many names a signer updates.
fn updates_of(signer: &[u8; SIGNER]) -> usize {
	usize::from(u16::from_le_bytes(
		signer[PUBLIC_KEY_SIZE + 4..].try_into().unwrap(),
	))
}

/// What's signed after `hash` of `op`: the commitment, of a commit; the
/// commitment and its block's height, of a reveal; the record's hash, of
/// an update. Each word for word as it's hashed, so a proof takes it in as
/// one compression, or two for a reveal ([`crate::logic`]).
pub(crate) fn signed_op(hash: &Hash, op: Op) -> Hash {
	match op {
		Op::Commit { commitment } => domain::hash(Domain::Committed, &[hash, &commitment]),
		Op::Reveal {
			record,
			salt,
			height,
		} => {
			let commitment = record.commit(&salt);
			let height = height.to_le_bytes();
			domain::hash(Domain::Revealed, &[hash, &commitment, &height])
		}
		Op::Update { record } => domain::hash(Domain::Updated, &[hash, &record.hash()]),
	}
}

impl<'a> Transaction<'a> {
	/// The transaction that `bytes` are, all of them.
	pub fn read(bytes: &'a [u8]) -> Result<Self, Error> {
		let Some((counts, mut rest)) = bytes.split_at_checked(COUNTS) else {
			return Err(Error::new(Code::TransactionLength));
		};
		let (signer_count, output_count) = (count(&counts[..4]), count(&counts[4..8]));
		let op_count = count(&counts[8..]);
		let signers: &[[u8; SIGNER]] = records(&mut rest, signer_count)?;
		let input_count = signers.iter().map(inputs_of).sum();
		let inputs = records(&mut rest, input_count)?;
		let outputs = records(&mut rest, output_count)?;
		let Some((ops, after)) = Ops::read(rest, op_count) else {
			return Err(Error::new(Code::TransactionLength));
		};
		rest = after;
		// The updates are the last, as many as the signers say.
		let updates: u64 = signers.iter().map(|s| updates_of(s) as u64).sum();
		let Some(first) = op_count.checked_sub(updates) else {
			return Err(Error::new(Code::NameOpsOutOfOrder));
		};
		let (named, tail) = Ops::read(ops.bytes(), first).expect("read");
		let (updated, _) = Ops::read(tail, updates).expect("read");
		if updated.iter().any(|op| !matches!(op, Op::Update { .. })) {
			return Err(Error::new(Code::NameOpsOutOfOrder));
		}
		let signatures = records(&mut rest, signer_count)?;
		let stamp = match rest.split_first_chunk() {
			None if rest.is_empty() => None,
			// (With no signature there's nothing to vouch for it.)
			Some((stamp, salt)) if signer_count > 0 => {
				let salt = salt.try_into();
				Some((
					stamp,
					salt.map_err(|_| Error::new(Code::TransactionLength))?,
				))
			}
			_ => return Err(Error::new(Code::TransactionLength)),
		};
		let transaction = Self {
			signers,
			inputs,
			outputs,
			ops,
			named,
			updated,
			signatures,
			stamp,
		};
		transaction.check()?;
		Ok(transaction)
	}

	fn check(&self) -> Result<(), Error> {
		if self.signers.is_empty() && self.outputs.is_empty() {
			return Err(Error::new(Code::TransactionEmpty));
		}
		if !self.signers.is_sorted_by(|a, b| key_of(a) < key_of(b)) {
			return Err(Error::new(Code::SignersOutOfOrder));
		}
		self.check_ops()?;
		if !self.ops.is_empty() && self.inputs.is_empty() {
			return Err(Error::new(Code::NamesWithoutInput));
		}
		for (signer, (_, inputs)) in self.signers.iter().zip(self.signers()) {
			// A name's owner may have none: it's the name that's its.
			if inputs.is_empty() && updates_of(signer) == 0 {
				return Err(Error::new(Code::SignerWithoutInputs));
			}
			if !inputs.is_sorted_by(|a, b| position(a) < position(b)) {
				return Err(Error::new(Code::InputsOutOfOrder));
			}
		}
		if self.outputs.iter().any(|output| value(output) == 0) {
			return Err(Error::new(Code::OutputWithoutValue));
		}
		Ok(())
	}

	/// Its operations: the commit and the reveals, in their order, and
	/// none an update; then each signer's updates, by place.
	fn check_ops(&self) -> Result<(), Error> {
		check_ops(self.named.iter())?;
		if self.named.iter().any(|op| matches!(op, Op::Update { .. })) {
			return Err(Error::new(Code::NameOpsOutOfOrder));
		}
		let mut last: Option<(&Address, u128)> = None;
		for (key, op) in self.updates() {
			let Op::Update { record } = op else {
				unreachable!("updates, as read")
			};
			let place = record.name.place();
			match last {
				Some((was, at)) if was == key && at == place => {
					return Err(Error::new(Code::NameTwice));
				}
				Some((was, at)) if was == key && at > place => {
					return Err(Error::new(Code::NameOpsOutOfOrder));
				}
				_ => {}
			}
			last = Some((key, place));
		}
		Ok(())
	}

	/// Its commit and reveals, in their order.
	pub fn named(&self) -> Ops<'a> {
		self.named
	}

	/// Each name it updates, with its signer's key, which is to be the
	/// owner's: by signer, and then by place.
	pub fn updates(&self) -> impl Iterator<Item = (&'a Address, Op)> + use<'a> {
		let mut signers = self.signers.iter();
		let mut ops = self.updated.iter();
		let (mut key, mut left) = (None, 0);
		std::iter::from_fn(move || {
			while left == 0 {
				let signer = signers.next()?;
				(key, left) = (Some(key_of(signer)), updates_of(signer));
			}
			left -= 1;
			Some((key.expect("a signer"), ops.next()?))
		})
	}

	/// Each signer's key and inputs.
	pub(crate) fn signers(&self) -> impl Iterator<Item = (&'a Address, &'a [[u8; INPUT]])> {
		let mut rest = self.inputs;
		self.signers.iter().map(move |signer| {
			let (inputs, after) = rest.split_at(inputs_of(signer) as usize);
			rest = after;
			(key_of(signer), inputs)
		})
	}

	/// What it spends: where, and the output that has to be there.
	pub fn spends(&self) -> impl Iterator<Item = (u64, Output)> {
		self.signers().flat_map(|(key, inputs)| {
			inputs.iter().map(move |input| {
				let input = Input::from_bytes(input);
				(input.position, output(key, input.value, &input.memo))
			})
		})
	}

	/// Where the outputs it spends are.
	pub fn positions(&self) -> impl ExactSizeIterator<Item = u64> {
		self.inputs.iter().map(position)
	}

	pub fn outputs(&self) -> &'a [Output] {
		self.outputs
	}

	/// Its operations on names, in order.
	pub fn ops(&self) -> Ops<'a> {
		self.ops
	}

	/// The stamp that comes with it, if there's one. Whether it's the
	/// signer's is checked with the signatures.
	pub fn stamp(&self) -> Option<&'a Hash> {
		self.stamp.map(|(stamp, _)| stamp)
	}

	/// Its signatures, a signer's each, in its signers' order.
	pub(crate) fn signatures(&self) -> &'a [[u8; SIGNATURE_SIZE]] {
		self.signatures
	}

	/// What its inputs have over its outputs, for whoever makes the block.
	/// `None` if they don't have enough, or there are none: nodes don't pass
	/// those on. They can still be in a block, which only has to balance as a
	/// whole.
	pub fn fee(&self) -> Option<u64> {
		let inputs = self.inputs.iter().map(|i| Input::from_bytes(i).value);
		let inputs: u128 = inputs.map(u128::from).sum();
		let outputs: u128 = self.outputs.iter().map(|o| u128::from(value(o))).sum();
		inputs.checked_sub(outputs)?.try_into().ok()
	}

	/// What its signers sign: all of it but the signatures. Also its ID.
	pub fn commitment(&self, network: &Network) -> Hash {
		let mut hash = domain::hash(Domain::Transaction, &[&network.nonce]);
		let mut updates = self.updated.iter();
		for (signer, (key, inputs)) in self.signers.iter().zip(self.signers()) {
			hash = domain::hash(Domain::Signer, &[&hash, key]);
			for input in inputs {
				hash = domain::hash(Domain::Input, &[&hash, input]);
			}
			for op in updates.by_ref().take(updates_of(signer)) {
				hash = signed_op(&hash, op);
			}
		}
		for output in self.outputs {
			let output = domain::hash(Domain::Output, &[output]);
			hash = domain::hash(Domain::NewOutput, &[&hash, &output]);
		}
		for op in self.named.iter() {
			hash = signed_op(&hash, op);
		}
		hash
	}

	/// Checks the signatures, and that the first vouches for its stamp.
	pub fn verify(self, network: &Network) -> Result<Signed<'a>, Error> {
		self.verify_with::<sphincs::Blake3>(network)
	}

	pub(crate) fn verify_with<H: sphincs::Params<Signature = [u8; SIGNATURE_SIZE]>>(
		self,
		network: &Network,
	) -> Result<Signed<'a>, Error> {
		if let Some((stamp, salt)) = self.stamp
			&& !self.signatures[0].starts_with(&randomizer(stamp, salt))
		{
			return Err(Error::new(Code::SignatureInvalid(0)));
		}
		let commitment = self.commitment(network);
		for (i, (signer, signature)) in (0..).zip(self.signers.iter().zip(self.signatures)) {
			let key = PublicKey::<H>::from_bytes(key_of(signer));
			if !key.verify(&commitment, CONTEXT, signature) {
				return Err(Error::new(Code::SignatureInvalid(i)));
			}
		}
		Ok(Signed(self))
	}
}

impl<'a> Signed<'a> {
	pub fn transaction(&self) -> Transaction<'a> {
		self.0
	}

	/// One whose signatures were checked already: as the pool's were, for
	/// a block mined here, and in tests.
	pub(crate) fn without_checking(transaction: Transaction<'a>) -> Self {
		Self(transaction)
	}
}

/// A transaction being made. Everyone who signs it has to agree on the rest
/// first; then they can sign in any order.
#[derive(Clone, Debug)]
pub struct Draft {
	bytes: Vec<u8>,
}

impl Draft {
	/// Spends `inputs`, each owned by the key it comes with, and makes
	/// `outputs`. The inputs can be in any order.
	pub fn new(inputs: &[(Address, Input)], outputs: &[Output]) -> Result<Self, Error> {
		Self::with_names(inputs, outputs, &[], &[])
	}

	/// The same, and does `ops` to names, in any order: commits and
	/// reveals; and `updates`, each the name's owner's key and the record
	/// it's to have, in any order. Each owner signs.
	pub fn with_names(
		inputs: &[(Address, Input)],
		outputs: &[Output],
		ops: &[Op],
		updates: &[(Address, name::Record)],
	) -> Result<Self, Error> {
		let mut inputs = inputs.to_vec();
		inputs.sort_by_key(|(key, input)| (*key, input.position));
		let mut updates = updates.to_vec();
		updates.sort_by_key(|(key, record)| (*key, record.name.place()));
		let mut keys: Vec<Address> = inputs.iter().map(|(key, _)| *key).collect();
		keys.extend(updates.iter().map(|(key, _)| *key));
		keys.sort();
		keys.dedup();
		let mut ops = ops.to_vec();
		ops.sort_by_key(op_order);
		let count = |n: usize| (n as u32).to_le_bytes();
		let mut bytes = Vec::new();
		bytes.extend(count(keys.len()));
		bytes.extend(count(outputs.len()));
		bytes.extend(count(ops.len() + updates.len()));
		for key in &keys {
			bytes.extend(key);
			bytes.extend(count(inputs.iter().filter(|(k, _)| k == key).count()));
			let theirs = updates.iter().filter(|(k, _)| k == key).count();
			bytes.extend(&count(theirs)[..2]);
		}
		for (_, input) in &inputs {
			bytes.extend(input.to_bytes());
		}
		bytes.extend(outputs.as_flattened());
		for op in &ops {
			op.write(&mut bytes);
		}
		for (_, record) in &updates {
			Op::Update { record: *record }.write(&mut bytes);
		}
		bytes.resize(bytes.len() + keys.len() * SIGNATURE_SIZE, 0);
		Transaction::read(&bytes)?;
		Ok(Self { bytes })
	}

	/// The same, with `ops`' updates `owner`'s: for tests.
	#[cfg(test)]
	pub(crate) fn owned(
		inputs: &[(Address, Input)],
		outputs: &[Output],
		ops: &[Op],
		owner: Address,
	) -> Result<Self, Error> {
		let (mut named, mut updates) = (Vec::new(), Vec::new());
		for op in ops {
			match op {
				Op::Update { record } => updates.push((owner, *record)),
				_ => named.push(*op),
			}
		}
		Self::with_names(inputs, outputs, &named, &updates)
	}

	/// The same, with the stamp `stamp`: to be signed after, as the first
	/// signature vouches for it.
	pub fn stamped(mut self, stamp: &Hash) -> Self {
		let transaction = Transaction::read(&self.bytes).expect("read when made");
		assert!(
			transaction.stamp.is_none() && !transaction.signers.is_empty(),
			"a stamp for one with a signer, and none yet"
		);
		self.bytes.extend(stamp);
		self.bytes.extend([0; SALT]);
		self
	}

	/// Signs it with `key`. Whether that's one of its signers.
	pub fn sign<H: sphincs::Params<Signature = [u8; SIGNATURE_SIZE]>>(
		&mut self,
		network: &Network,
		key: &SecretKey<H>,
	) -> bool {
		let transaction = Transaction::read(&self.bytes).expect("read when made");
		let address = key.public_key().to_bytes();
		let signers = transaction.signers;
		let Some(at) = signers.iter().position(|signer| *key_of(signer) == address) else {
			return false;
		};
		let stamp = transaction.stamp().copied();
		let end = self.bytes.len() - stamp.map_or(0, |_| STAMP);
		let start = end - (signers.len() - at) * SIGNATURE_SIZE;
		let commitment = transaction.commitment(network);
		let signature = match stamp {
			Some(stamp) if at == 0 => {
				let made = key.sign_to(&commitment, CONTEXT, &stamp, |salt| {
					randomizer(&stamp, salt)
				});
				let (signature, salt) = made.expect("the context isn't too long");
				self.bytes[end + stamp.len()..].copy_from_slice(&salt);
				signature
			}
			_ => key
				.sign(&commitment, CONTEXT, None)
				.expect("the context isn't too long"),
		};
		self.bytes[start..start + SIGNATURE_SIZE].copy_from_slice(&signature);
		true
	}

	/// The transaction, with zeros where it isn't signed.
	pub fn as_bytes(&self) -> &[u8] {
		&self.bytes
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::network::{DEV, MAIN};
	use crate::rand::Rng;
	use crate::sphincs::tests::Quick;
	use crate::test_support::{FuzzRng, allocations_during, fuzz};

	const A: Address = [1; 32];
	const B: Address = [2; 32];

	fn input(position: u64, value: u64, memo: u8) -> Input {
		Input {
			position,
			value,
			memo: [memo; MEMO],
		}
	}

	/// A spends two outputs and B one, for two new ones and a fee of 100.
	fn example() -> Draft {
		let inputs = [
			(B, input(4, 3000, 5)),
			(A, input((1 << 40) + 9, 2000, 4)),
			(A, input(3, 1000, 3)),
		];
		let outputs = [output(&A, 500, &[6; MEMO]), output(&B, 5400, &[7; MEMO])];
		Draft::new(&inputs, &outputs).unwrap()
	}

	fn error<T>(result: Result<T, Error>) -> Code {
		let Err(e) = result else {
			panic!("no error");
		};
		e.code().clone()
	}

	fn hex(bytes: &[u8]) -> String {
		bytes.iter().map(|b| format!("{b:02x}")).collect()
	}

	/// This is part of the protocol, so it mustn't change. It comes from
	/// a separate implementation.
	#[test]
	fn the_commitment_is_as_defined() {
		let draft = example();
		let transaction = Transaction::read(draft.as_bytes()).unwrap();
		assert_eq!(
			hex(&transaction.commitment(&DEV)),
			"d1dbab016b4f5b1094449c1692396da3ddccd1530629e420578871e4219fec71"
		);
		assert_ne!(transaction.commitment(&DEV), transaction.commitment(&MAIN));
	}

	#[test]
	fn the_parts_of_an_output() {
		let output = output(&A, 5, &[7; MEMO]);
		let expected = [&[1; 32][..], &[5, 0, 0, 0, 0, 0, 0, 0], &[7; 4]].concat();
		assert_eq!(output[..], expected);
		assert_eq!(address(&output), &A);
		assert_eq!((value(&output), memo(&output)), (5, [7; MEMO]));
	}

	#[test]
	fn reading_gives_what_was_written() {
		let draft = example();
		let bytes = draft.as_bytes();
		assert_eq!(bytes.len(), 12 + 2 * 38 + 3 * 18 + 2 * 44 + 2 * 6208);
		let transaction = Transaction::read(bytes).unwrap();
		let spends: Vec<_> = transaction.spends().collect();
		assert_eq!(
			spends,
			[
				(3, output(&A, 1000, &[3; MEMO])),
				((1 << 40) + 9, output(&A, 2000, &[4; MEMO])),
				(4, output(&B, 3000, &[5; MEMO])),
			]
		);
		assert!(transaction.positions().eq([3, (1 << 40) + 9, 4]));
		assert_eq!(
			transaction.outputs(),
			[output(&A, 500, &[6; MEMO]), output(&B, 5400, &[7; MEMO])]
		);
		assert_eq!(transaction.fee(), Some(100));
		assert_eq!(Input::of(3, &spends[0].1), input(3, 1000, 3));
	}

	#[test]
	fn fees() {
		let fee = |inputs: &[(Address, Input)], values: &[u64]| {
			let outputs: Vec<_> = values.iter().map(|v| output(&B, *v, &[0; MEMO])).collect();
			let draft = Draft::new(inputs, &outputs).unwrap();
			Transaction::read(draft.as_bytes()).unwrap().fee()
		};
		let one = [(A, input(1, 10, 0))];
		assert_eq!(fee(&one, &[10]), Some(0));
		assert_eq!(fee(&one, &[11]), None);
		// All of it can go to whoever makes the block.
		assert_eq!(fee(&one, &[]), Some(10));
		// The new coins of a block with nothing else.
		assert_eq!(fee(&[], &[10]), None);
		// Sums of more than 64 bits.
		assert_eq!(fee(&one, &[u64::MAX, 11]), None);
		let much = [(A, input(1, u64::MAX, 0)), (A, input(2, u64::MAX, 0))];
		assert_eq!(fee(&much, &[u64::MAX, u64::MAX]), Some(0));
		assert_eq!(fee(&much, &[1]), None);
	}

	/// The bytes of a transaction, unchecked, with zeros for signatures.
	fn raw(signers: &[(Address, &[Input])], outputs: &[Output]) -> Vec<u8> {
		named(signers, outputs, &[])
	}

	/// The same, with `ops`, in the order given: its updates the last
	/// signer's, as many as there are.
	fn named(signers: &[(Address, &[Input])], outputs: &[Output], ops: &[Op]) -> Vec<u8> {
		let updates = ops
			.iter()
			.filter(|op| matches!(op, Op::Update { .. }))
			.count();
		let mut bytes = Vec::new();
		bytes.extend((signers.len() as u32).to_le_bytes());
		bytes.extend((outputs.len() as u32).to_le_bytes());
		bytes.extend((ops.len() as u32).to_le_bytes());
		for (at, (key, inputs)) in signers.iter().enumerate() {
			bytes.extend(key);
			bytes.extend((inputs.len() as u32).to_le_bytes());
			let theirs = if at + 1 == signers.len() { updates } else { 0 };
			bytes.extend((theirs as u16).to_le_bytes());
		}
		for input in signers.iter().flat_map(|s| s.1) {
			bytes.extend(input.to_bytes());
		}
		bytes.extend(outputs.as_flattened());
		for op in ops {
			op.write(&mut bytes);
		}
		bytes.resize(bytes.len() + signers.len() * SIGNATURE_SIZE, 0);
		bytes
	}

	#[test]
	fn each_rule_of_the_format() {
		let (one, two) = (input(1, 10, 0), input(2, 10, 0));
		let out = output(&A, 5, &[0; MEMO]);
		let free = output(&A, 0, &[0; MEMO]);
		assert!(Transaction::read(&raw(&[(A, &[one, two]), (B, &[one])], &[out])).is_ok());
		for (bytes, code) in [
			(raw(&[], &[]), Code::TransactionEmpty),
			(
				raw(&[(B, &[one]), (A, &[two])], &[out]),
				Code::SignersOutOfOrder,
			),
			(
				raw(&[(A, &[one]), (A, &[two])], &[out]),
				Code::SignersOutOfOrder,
			),
			(
				raw(&[(A, &[one]), (B, &[])], &[out]),
				Code::SignerWithoutInputs,
			),
			(raw(&[(A, &[two, one])], &[out]), Code::InputsOutOfOrder),
			(raw(&[(A, &[one, one])], &[out]), Code::InputsOutOfOrder),
			(raw(&[(A, &[one])], &[out, free]), Code::OutputWithoutValue),
		] {
			assert_eq!(error(Transaction::read(&bytes)), code);
		}
		assert_eq!(error(Draft::new(&[], &[])), Code::TransactionEmpty);
	}

	#[test]
	fn the_length_has_to_be_right() {
		let draft = example();
		let bytes = draft.as_bytes();
		// Cut in each of its parts, and just before each.
		for len in (0..300).chain([bytes.len() - SIGNATURE_SIZE, bytes.len() - 1]) {
			let e = error(Transaction::read(&bytes[..len]));
			assert_eq!(e, Code::TransactionLength, "{len}");
		}
		let longer = [bytes, &[0]].concat();
		assert_eq!(error(Transaction::read(&longer)), Code::TransactionLength);
		// Counts as high as they go: how many signers, outputs, operations,
		// inputs; and how many updates, which are more than the operations.
		for at in [0, 4, 8, 44] {
			let mut bytes = bytes.to_vec();
			bytes[at..at + 4].fill(0xFF);
			assert_eq!(error(Transaction::read(&bytes)), Code::TransactionLength);
		}
		let mut many = bytes.to_vec();
		many[48..50].fill(0xFF);
		assert_eq!(error(Transaction::read(&many)), Code::NameOpsOutOfOrder);
	}

	/// Every byte that isn't a signature is signed.
	#[test]
	fn the_commitment_covers_everything() {
		let draft = example();
		let bytes = draft.as_bytes();
		let commitment = Transaction::read(bytes).unwrap().commitment(&DEV);
		let signed = bytes.len() - 2 * SIGNATURE_SIZE;
		let mut read = 0;
		for at in 0..signed {
			let mut bytes = bytes.to_vec();
			bytes[at] ^= 1;
			if let Ok(transaction) = Transaction::read(&bytes) {
				assert_ne!(transaction.commitment(&DEV), commitment, "byte {at}");
				read += 1;
			}
		}
		// All but the counts and the first bytes of what's in order.
		assert!(read > signed - 30, "{read} of {signed}");
		for at in signed..bytes.len() {
			let mut bytes = bytes.to_vec();
			bytes[at] ^= 1;
			let transaction = Transaction::read(&bytes).unwrap();
			if at % 97 == 0 {
				assert_eq!(transaction.commitment(&DEV), commitment);
			}
		}
	}

	/// A record of `name`, owned by `owner`.
	fn record(name: &str, owner: Address) -> name::Record {
		name::Record {
			name: name::Name::new(name).unwrap(),
			owner,
			value: [5; 32],
			data: [6; 32],
		}
	}

	fn commit(k: u8) -> Op {
		Op::Commit {
			commitment: [k; 32],
		}
	}

	fn reveal(name: &str) -> Op {
		Op::Reveal {
			record: record(name, A),
			salt: [8; 32],
			height: 9,
		}
	}

	fn update(name: &str) -> Op {
		Op::Update {
			record: record(name, B),
		}
	}

	/// A transaction's operations on names come after its outputs, in their
	/// order whatever order they're given in; are read as written; and are
	/// signed.
	#[test]
	fn operations_on_names() {
		let ops = [reveal("alice"), commit(1), reveal("carol")];
		let bob = record("bob", B);
		let inputs = [(A, input(4, 3000, 5))];
		let change = [output(&A, 2000, &[6; MEMO])];
		let draft = Draft::with_names(&inputs, &change, &ops, &[(A, bob)]).unwrap();
		let bytes = draft.as_bytes();
		let all = name::COMMIT_BYTES + 2 * name::REVEAL_BYTES + name::UPDATE_BYTES;
		assert_eq!(bytes.len(), 12 + 38 + 18 + 44 + all + 6208);
		let transaction = Transaction::read(bytes).unwrap();
		let mut sorted = ops.to_vec();
		sorted.sort_by_key(op_order);
		assert!(transaction.named().iter().eq(sorted.iter().copied()));
		sorted.push(Op::Update { record: bob });
		assert!(transaction.ops().iter().eq(sorted.iter().copied()));
		assert!(transaction.updates().eq([(&A, Op::Update { record: bob })]));
		assert_eq!(sorted[0], commit(1));
		assert_eq!(transaction.ops().bytes().len(), all);
		assert_eq!(transaction.fee(), Some(1000));
		// Each operation's bytes are signed.
		let commitment = transaction.commitment(&DEV);
		let start = 12 + 38 + 18 + 44;
		for at in start..start + all {
			let mut bytes = bytes.to_vec();
			bytes[at] ^= 1;
			if let Ok(other) = Transaction::read(&bytes) {
				assert_ne!(other.commitment(&DEV), commitment, "byte {at}");
			}
		}
		// None, and the commitment is as it was without them: so a payment's
		// is as before.
		let plain = Draft::with_names(&inputs, &change, &[], &[]).unwrap();
		let plain = Transaction::read(plain.as_bytes()).unwrap();
		let paid = Draft::new(&inputs, &change).unwrap();
		let paid = Transaction::read(paid.as_bytes()).unwrap();
		assert_eq!(plain.commitment(&DEV), paid.commitment(&DEV));
		assert_ne!(plain.commitment(&DEV), commitment);
		// An owner signs, with no inputs of its own; its updates are
		// signed under it, so another's are another transaction's.
		let owned = Draft::with_names(&inputs, &change, &[], &[(B, bob)]).unwrap();
		let owned = Transaction::read(owned.as_bytes()).unwrap();
		let signers: Vec<_> = owned
			.signers()
			.map(|(key, inputs)| (*key, inputs.len()))
			.collect();
		assert_eq!(signers, [(A, 1), (B, 0)]);
		assert!(owned.updates().eq([(&B, Op::Update { record: bob })]));
		let with_b = [(A, input(4, 3000, 5)), (B, input(5, 1, 0))];
		let ours = Draft::with_names(&with_b, &change, &[], &[(A, bob)]).unwrap();
		let ours = Transaction::read(ours.as_bytes()).unwrap();
		let theirs = Draft::with_names(&with_b, &change, &[], &[(B, bob)]).unwrap();
		let theirs = Transaction::read(theirs.as_bytes()).unwrap();
		assert_eq!(ours.ops(), theirs.ops());
		assert_ne!(ours.commitment(&DEV), theirs.commitment(&DEV));
	}

	fn two_input() -> Input {
		input(2, 10, 0)
	}

	/// What a transaction's operations may be: in their order, no name
	/// twice, no more commits or reveals than a block may have, and with an
	/// input to spend.
	#[test]
	fn each_rule_of_the_operations() {
		let one = input(1, 10, 0);
		let out = output(&A, 5, &[0; MEMO]);
		let read = |signers: &[(Address, &[Input])], ops: &[Op]| {
			Transaction::read(&named(signers, &[out], ops)).map(|_| ())
		};
		let paid: &[(Address, &[Input])] = &[(A, &[one])];
		// Names by place: whichever is lower.
		let (low, high) = {
			let (a, b) = (reveal("alice"), reveal("bob"));
			match op_order(&a) < op_order(&b) {
				true => ("alice", "bob"),
				false => ("bob", "alice"),
			}
		};
		let five = ["a", "b", "c", "d", "e"].map(reveal);
		let mut five = five.to_vec();
		five.sort_by_key(op_order);
		let mut six = five.clone();
		six.push(reveal("f"));
		six.sort_by_key(op_order);
		let good: [&[Op]; 5] = [
			&[commit(1)],
			&[commit(1), reveal(low), reveal(high)],
			&five,
			&[reveal(low), update(high)],
			&[update(low), update(high)],
		];
		for ops in good {
			assert!(read(paid, ops).is_ok(), "{ops:?}");
		}
		// A name revealed and updated is refused for the state: it's free,
		// or registered.
		assert!(read(paid, &[reveal(low), reveal(high), update(low)]).is_ok());
		let bad: [(&[Op], Code); 8] = [
			(&[commit(1), commit(2)], Code::NameOpsTooMany),
			(&six, Code::NameOpsTooMany),
			(&[reveal(low), commit(1)], Code::NameOpsOutOfOrder),
			(&[update(low), reveal(high)], Code::NameOpsOutOfOrder),
			(&[reveal(high), reveal(low)], Code::NameOpsOutOfOrder),
			(&[update(high), update(low)], Code::NameOpsOutOfOrder),
			(&[reveal(low), reveal(low)], Code::NameTwice),
			(&[update(low), update(low)], Code::NameTwice),
		];
		for (ops, code) in bad {
			assert_eq!(error(read(paid, ops)), code, "{ops:?}");
		}
		// Nothing spent: it could be put in a block again.
		let free: &[(Address, &[Input])] = &[];
		assert_eq!(error(read(free, &[commit(1)])), Code::NamesWithoutInput);
		// A signer with no inputs only as a name's owner.
		let owner: &[(Address, &[Input])] = &[(A, &[one]), (B, &[])];
		assert!(read(owner, &[update(low)]).is_ok());
		assert_eq!(error(read(owner, &[commit(1)])), Code::SignerWithoutInputs);
		let alone: &[(Address, &[Input])] = &[(B, &[])];
		assert_eq!(error(read(alone, &[update(low)])), Code::NamesWithoutInput);
		// More updates than operations.
		let mut bytes = named(paid, &[out], &[commit(1)]);
		bytes[12 + 36] = 2;
		assert_eq!(error(Transaction::read(&bytes)), Code::NameOpsOutOfOrder);
		// Each signer's by place, each beginning again.
		let two: &[(Address, &[Input])] = &[(A, &[one]), (B, &[two_input()])];
		let mut bytes = named(two, &[out], &[update(high), update(low)]);
		bytes[12 + 36] = 1;
		bytes[12 + 38 + 36] = 1;
		assert!(Transaction::read(&bytes).is_ok());
		let both = Transaction::read(&bytes).unwrap();
		let owners: Vec<_> = both.updates().map(|(key, _)| *key).collect();
		assert_eq!(owners, [A, B]);
		// An operation cut short, or of no kind, is no transaction.
		let mut bytes = named(paid, &[out], &[commit(1)]);
		let at = 12 + 38 + 18 + 44;
		bytes[at] = 9;
		assert_eq!(error(Transaction::read(&bytes)), Code::TransactionLength);
		let bytes = named(paid, &[out], &[commit(1)]);
		let cut = [&bytes[..at + 10], &bytes[bytes.len() - SIGNATURE_SIZE..]].concat();
		assert_eq!(error(Transaction::read(&cut)), Code::TransactionLength);
	}

	/// The same inputs shared out among the signers otherwise, or a signer or
	/// input moved to where another kind of thing is.
	#[test]
	fn no_two_transactions_share_a_commitment() {
		let (one, two, three) = (input(1, 10, 0), input(2, 10, 0), input(3, 10, 0));
		let out = output(&A, 5, &[0; MEMO]);
		let mut seen = Vec::new();
		for (signers, outputs) in [
			(&[(A, &[one, two][..]), (B, &[three])][..], &[out][..]),
			(&[(A, &[one]), (B, &[two, three])], &[out]),
			(&[(A, &[one, two, three])], &[out]),
			(&[(B, &[one, two, three])], &[out]),
			(&[(A, &[one, two])], &[out]),
			(&[(A, &[one, two])], &[out, out]),
			(&[(A, &[one, two])], &[]),
			(&[], &[out]),
			(&[], &[out, out]),
		] {
			let bytes = raw(signers, outputs);
			let commitment = Transaction::read(&bytes).unwrap().commitment(&MAIN);
			assert!(!seen.contains(&commitment));
			seen.push(commitment);
		}
	}

	#[test]
	fn everyone_has_to_sign() {
		let mut rng = Rng::new().unwrap();
		let keys: [SecretKey<Quick>; 2] = [(); 2].map(|_| SecretKey::generate(&mut rng));
		let [a, b] = keys.each_ref().map(|key| key.public_key().to_bytes());
		let inputs = [
			(a, input(1, 10, 0)),
			(b, input(2, 10, 0)),
			(a, input(3, 10, 0)),
		];
		let mut draft = Draft::new(&inputs, &[output(&a, 30, &[0; MEMO])]).unwrap();
		let check = |bytes: &[u8], network| {
			let transaction = Transaction::read(bytes).unwrap();
			transaction.verify_with::<Quick>(network).map(|_| ())
		};
		let bad = Code::SignatureInvalid;
		assert_eq!(error(check(draft.as_bytes(), &DEV)), bad(0));
		// In either order.
		for key in keys.iter().rev() {
			assert!(draft.sign(&DEV, key));
		}
		let good = draft.as_bytes();
		check(good, &DEV).unwrap();
		// Without any one of them it's no good.
		for (i, start) in [
			(1, good.len() - SIGNATURE_SIZE),
			(0, good.len() - 2 * SIGNATURE_SIZE),
		] {
			let mut missing = good.to_vec();
			missing[start..start + SIGNATURE_SIZE].fill(0);
			assert_eq!(error(check(&missing, &DEV)), bad(i));
		}
		assert_eq!(error(check(good, &MAIN)), bad(0));
		// With the real hash function they're worth nothing.
		let transaction = Transaction::read(good).unwrap();
		assert_eq!(error(transaction.verify(&DEV)), bad(0));

		// Each other's signatures.
		let mut swapped = good.to_vec();
		let start = good.len() - 2 * SIGNATURE_SIZE;
		swapped[start..].rotate_left(SIGNATURE_SIZE);
		assert_eq!(error(check(&swapped, &DEV)), bad(0));
		// Another transaction's: this one pays a bit more.
		let mut other = good.to_vec();
		other[start - 24] += 1;
		assert_eq!(error(check(&other, &DEV)), bad(0));

		let stranger = SecretKey::<Quick>::from_bytes(&[1; 64]);
		assert!(!draft.clone().sign(&DEV, &stranger));

		let allocations = allocations_during(|| check(draft.as_bytes(), &DEV).unwrap());
		assert_eq!(allocations, 0);
	}

	/// Two signers, and a stamp: signed in either order.
	#[test]
	fn a_stamp_is_the_first_signers_and_nobody_elses() {
		let mut rng = Rng::new().unwrap();
		let mut keys: [SecretKey<Quick>; 2] = [(); 2].map(|_| SecretKey::generate(&mut rng));
		keys.sort_by_key(|key| key.public_key().to_bytes());
		let [a, b] = keys.each_ref().map(|key| key.public_key().to_bytes());
		let inputs = [(a, input(1, 10, 0)), (b, input(2, 10, 0))];
		let plain = Draft::new(&inputs, &[output(&a, 15, &[0; MEMO])]).unwrap();
		let check = |bytes: &[u8]| {
			let transaction = Transaction::read(bytes).unwrap();
			transaction.verify_with::<Quick>(&DEV).map(|_| ())
		};
		let bad = |i| Code::SignatureInvalid(i);
		let mut signed = [
			plain.clone().stamped(&[7; 32]),
			plain.clone().stamped(&[7; 32]),
		];
		assert!(signed[0].sign(&DEV, &keys[0]) && signed[0].sign(&DEV, &keys[1]));
		assert!(signed[1].sign(&DEV, &keys[1]) && signed[1].sign(&DEV, &keys[0]));
		assert_eq!(signed[0].as_bytes(), signed[1].as_bytes());
		let good = signed[0].as_bytes();
		check(good).unwrap();
		assert_eq!(good.len(), plain.as_bytes().len() + STAMP);
		let transaction = Transaction::read(good).unwrap();
		assert_eq!(transaction.stamp(), Some(&[7; 32]));
		// It's the same transaction.
		let without = Transaction::read(plain.as_bytes()).unwrap();
		assert_eq!(without.stamp(), None);
		assert_eq!(transaction.commitment(&DEV), without.commitment(&DEV));
		// Left out, it's one that holds still, with no stamp.
		check(&good[..good.len() - STAMP]).unwrap();
		// Another's stamp, or a bit of the salt changed.
		for at in good.len() - STAMP..good.len() {
			let mut other = good.to_vec();
			other[at] ^= 1;
			assert_eq!(error(check(&other)), bad(0), "byte {at}");
		}
		// One put on a transaction signed without: and with the signature
		// begun as it would have to be, that's no signature.
		let mut theirs = plain.clone();
		assert!(theirs.sign(&DEV, &keys[0]) && theirs.sign(&DEV, &keys[1]));
		let mut theirs = theirs.stamped(&[8; 32]).as_bytes().to_vec();
		assert_eq!(error(check(&theirs)), bad(0));
		let first = theirs.len() - STAMP - 2 * SIGNATURE_SIZE;
		theirs[first..first + SALT].copy_from_slice(&randomizer(&[8; 32], &[0; SALT]));
		assert_eq!(error(check(&theirs)), bad(0));
		// The second signer's is as ever.
		let mut second = good.to_vec();
		second[first + SIGNATURE_SIZE] ^= 1;
		assert_eq!(error(check(&second)), bad(1));
		// Two stamps have salts of their own, and so has another payment's.
		let salt = |draft: Draft| {
			let mut draft = draft;
			assert!(draft.sign(&DEV, &keys[0]));
			draft.as_bytes()[draft.as_bytes().len() - SALT..].to_vec()
		};
		let more = Draft::new(&inputs, &[output(&a, 16, &[0; MEMO])]).unwrap();
		let salts = [
			salt(plain.clone().stamped(&[7; 32])),
			salt(plain.clone().stamped(&[8; 32])),
			salt(more.stamped(&[7; 32])),
		];
		assert_eq!(salts[0], good[good.len() - SALT..]);
		assert!(salts[0] != salts[1] && salts[0] != salts[2]);
		// No other length is one: nor one with no signature to vouch for it.
		for len in good.len() - STAMP + 1..good.len() {
			let e = error(Transaction::read(&good[..len]));
			assert_eq!(e, Code::TransactionLength, "{len} bytes");
		}
		let longer = [good, &[0]].concat();
		assert_eq!(error(Transaction::read(&longer)), Code::TransactionLength);
		let reward = Draft::new(&[], &[output(&a, 15, &[0; MEMO])]).unwrap();
		let stamped = [reward.as_bytes(), &[7; STAMP]].concat();
		assert_eq!(error(Transaction::read(&stamped)), Code::TransactionLength);
		assert_eq!(allocations_during(|| check(good).unwrap()), 0);
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_real_signatures() {
		let mut rng = Rng::new().unwrap();
		let key: SecretKey = SecretKey::generate(&mut rng);
		let address = key.public_key().to_bytes();
		let inputs = [(address, input(1, 10, 0)), (address, input(2, 10, 0))];
		let mut draft = Draft::new(&inputs, &[output(&A, 15, &[0; MEMO])]).unwrap();
		assert!(draft.sign(&MAIN, &key));
		let transaction = Transaction::read(draft.as_bytes()).unwrap();
		transaction.verify(&MAIN).unwrap();
		assert_eq!(error(transaction.verify(&DEV)), Code::SignatureInvalid(0));
	}

	/// Any bytes: what can be read can be written again, and gives the same.
	fn round(seed: u64) {
		let mut rng = FuzzRng::new(seed);
		let inputs: Vec<_> = (0..rng.below(6))
			.map(|_| {
				let key = [rng.below(3) as u8; 32];
				(key, input(rng.next() >> 16, rng.next(), rng.next() as u8))
			})
			.collect();
		let outputs: Vec<_> = (0..1 + rng.below(4))
			.map(|_| output(&A, rng.next() | 1, &[rng.next() as u8; MEMO]))
			.collect();
		let mut bytes = Draft::new(&inputs, &outputs).unwrap().as_bytes().to_vec();
		for _ in 0..rng.below(4) {
			// Mostly not in the signatures, where it makes no difference.
			let end = if rng.one_in(4) {
				bytes.len()
			} else {
				bytes.len().min(400)
			};
			let at = rng.below(end);
			bytes[at] = rng.next() as u8;
			if rng.one_in(8) {
				bytes.truncate(rng.below(bytes.len()) + 1);
			}
		}
		let Ok(transaction) = Transaction::read(&bytes) else {
			return;
		};
		let inputs: Vec<_> = transaction
			.signers()
			.flat_map(|(key, inputs)| inputs.iter().map(|i| (*key, Input::from_bytes(i))))
			.collect();
		let again = Draft::new(&inputs, transaction.outputs()).unwrap();
		let signatures = bytes.len() - transaction.signers.len() * SIGNATURE_SIZE;
		assert_eq!(again.as_bytes()[..signatures], bytes[..signatures]);
		assert_eq!(again.as_bytes().len(), bytes.len());
		assert!(
			transaction
				.spends()
				.map(|s| s.0)
				.eq(transaction.positions())
		);
		let _ = transaction.fee();
	}

	#[test]
	fn any_bytes_are_read_or_refused() {
		for seed in 0..2000 {
			round(seed);
		}
	}

	#[test]
	#[ignore = "fuzz: slow, has its own CI job"]
	#[cfg(not(coverage))]
	fn fuzz_transactions() {
		fuzz("transactions", round);
	}
}
