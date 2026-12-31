//! Outputs, and the transactions that spend and make them (see
//! `docs/transactions.md`).
//!
//! # Bytes
//!
//! Numbers are little-endian.
//!
//! ```text
//! output (56):
//!    0..32  address: the owner's public key
//!   32..40  value
//!   40..56  memo
//! transaction:
//!   how many signers (4) | how many outputs (4) | how many operations on
//!   names (2) | how many policies (2)
//!   for each signer, by key:   public key (32) | how many inputs (4) |
//!                              how many names it updates (2)
//!   for each policy, by address, but one that binds the outputs last:
//!                              what's shown of it, as below
//!   for each input, by signer, then policy, and then position:
//!                              position (6) | value (8) | memo (16)
//!   for each output:           the output (56)
//!   for each operation:        as `name` has it: the commit, then the
//!                              reveals by the name's place, and then the
//!                              updates, by signer or policy and then the
//!                              name's place
//!   for each signer:           signature (6,208)
//!   for each policy, for each of its keys that signs:
//!                              signature (6,208)
//!   if it has a stamp:         the stamp (32) | its salt (16)
//! policy:
//!   what its way has (1): 1 these outputs, or 2 a channel, and 4 a secret
//!   which way it is (1) | how many keys have to sign (1) | how many it
//!   lists (1) | after (4) | older (2) | how many names it updates (2) |
//!   how many inputs (4) | which of the keys sign, a bit each (4)
//!   the hashes beside the way's path (4 × 32)
//!   for each key it lists:     public key (32)
//!   if it has a secret:        the secret (32)
//!   if it has a channel:       the channel (32) | above (4) | the state's
//!                              number (4)
//!   if it has either of the two that bind the outputs:
//!                              how many of them, from the first (2)
//! ```
//!
//! Signers, inputs and operations have one order they can be in, so none is
//! there twice. A transaction with operations spends an input, so it can't
//! be put in a block again: its fee comes from it. A signer has inputs, or
//! names it updates as their owner, or both. (Two bytes for how many: a
//! block has room for fewer than 2^16 updates, so it's no limit.)
//!
//! # Policies
//!
//! A policy spends as a signer does ([`crate::policy`]): it shows one of its
//! ways, and all that way asks. Its address isn't said, but is what's shown
//! hashed: so if the outputs it spends are paid to that, what a secret, some
//! outputs or a channel's number have to be, they are. A policy has an input
//! at the least, and can own the names it updates, as a signer can. One that
//! binds the transaction's outputs has just one input and no names, and is
//! the last.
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
//! the names they update; for each policy its address, its way with the number
//! of a channel's state, and then likewise; after all of them, the outputs, and
//! then the
//! commit and the reveals. So a proof has a name's owner's key at hand as it
//! takes in the update, as the signer's whose it is. A payment's is as it
//! was before there were names: the counts aren't taken in.
//! Each kind of thing is hashed for a use of its own (see `domain`), so
//! what's what is never in doubt, and no counts are needed. Each takes one
//! compression of BLAKE3, as that's what a proof pays for (and an output, or
//! an operation, more, for its own hash first).
//!
//! The keys of a policy's way sign the same, but a channel's, which sign its
//! state ([`crate::policy::state_signed`]). So those signatures can be made
//! long before there's a transaction ([`sign_state`]), and put in it
//! ([`Draft::put`]).

use crate::domain::{self, Domain, Hash};
use crate::error::{Code, Error};
use crate::name::{self, Op, Ops};
use crate::network::Network;
use crate::policy::{self, CHANNEL, LEVELS, LOCKED, Outputs, Policy, Shown, THESE, Way};
use crate::sphincs::{self, PUBLIC_KEY_SIZE, PublicKey, SIGNATURE_SIZE, SecretKey};
use crate::state_tree::{OUTPUT, Output};

/// What an output is paid to: a public key's bytes.
pub type Address = [u8; PUBLIC_KEY_SIZE];

pub const MEMO: usize = 16;
/// Set by whoever makes an output: the number the recipient asked for, to
/// tell their payments apart, or zeros. The chain doesn't look at it.
pub type Memo = [u8; MEMO];

pub(crate) const COUNTS: usize = 12;
pub(crate) const SIGNER: usize = PUBLIC_KEY_SIZE + 4 + 2;
pub(crate) const POSITION: usize = 6;
pub(crate) const INPUT: usize = POSITION + 8 + MEMO;
/// A policy's bytes before the hashes beside its way's path: its numbers.
const NUMBERS: usize = 20;
/// The fewest bytes a policy is shown in.
pub(crate) const POLICY: usize = NUMBERS + LEVELS * size_of::<Hash>();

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
	/// The policies, as many as they are, one after another: each of them
	/// read, once the transaction is.
	policies: &'a [u8],
	/// The hash of the outputs that the last of them binds, if it does, and
	/// how many they are.
	cover: Hash,
	covered: usize,
	inputs: &'a [[u8; INPUT]],
	outputs: &'a [Output],
	/// The operations on names: all of them, and then the commit and
	/// reveals, and the updates.
	ops: Ops<'a>,
	named: Ops<'a>,
	updated: Ops<'a>,
	/// The signers', and then the policies' keys'.
	signatures: &'a [[u8; SIGNATURE_SIZE]],
	/// Its stamp and the salt, if it has one.
	stamp: Option<(&'a Hash, &'a [u8; SALT])>,
}

/// A policy in a transaction's bytes: what's shown of it, but for the hash of
/// the outputs it binds; how many those are, how many inputs it has and how
/// many names it updates.
#[derive(Clone, Copy)]
struct Entry<'a> {
	shown: Shown<'a>,
	covered: usize,
	inputs: u64,
	updates: usize,
}

impl<'a> Entry<'a> {
	/// The first of `bytes`, and the rest.
	fn read(bytes: &'a [u8]) -> Result<(Self, &'a [u8]), Error> {
		let malformed = || Error::new(Code::PolicyMalformed);
		let mut rest = bytes;
		let numbers: &[u8; NUMBERS] = &records(&mut rest, 1)?[0];
		let beside = records(&mut rest, LEVELS as u64)?.first_chunk();
		let beside: &[Hash; LEVELS] = beside.expect("as many as were asked for");
		let [kind, index, need, listed, ..] = *numbers;
		let word = |at: usize| u32::from_le_bytes(numbers[at..at + 4].try_into().unwrap());
		let half = |at: usize| u16::from_le_bytes(numbers[at..at + 2].try_into().unwrap());
		let keys = records(&mut rest, listed.into())?;
		let mut take = |has: u8| match kind & has {
			0 => Ok(None),
			_ => Ok(Some(&records::<32>(&mut rest, 1)?[0])),
		};
		let secret = take(LOCKED)?;
		let channel = take(CHANNEL)?;
		let mut number = || Ok(u32::from_le_bytes(records(&mut rest, 1)?[0]));
		let (above, state) = match channel {
			Some(_) => (number()?, number()?),
			None => (0, 0),
		};
		let covered = match kind & (THESE | CHANNEL) {
			0 => 0,
			_ => u16::from_le_bytes(records(&mut rest, 1)?[0]).into(),
		};
		let outputs = match (kind & THESE > 0, channel) {
			(false, None) => Outputs::Any,
			(true, None) => Outputs::These(policy::NOTHING),
			(false, Some(channel)) => Outputs::Channel {
				channel: *channel,
				above,
			},
			(true, Some(_)) => return Err(malformed()),
		};
		let way = Way {
			need,
			keys,
			lock: secret.map(policy::lock),
			after: word(4),
			older: half(8),
			outputs,
		};
		let entry = Self {
			shown: Shown {
				way,
				index,
				beside,
				signing: word(16),
				secret: secret.copied(),
				state,
				cover: policy::NOTHING,
			},
			covered,
			inputs: word(12).into(),
			updates: half(10).into(),
		};
		match entry.is_sound(kind) {
			true => Ok((entry, rest)),
			false => Err(malformed()),
		}
	}

	/// Whether a policy may be shown so, as far as its own bytes say.
	fn is_sound(&self, kind: u8) -> bool {
		let Shown {
			way, index, state, ..
		} = self.shown;
		let numbered = match way.outputs {
			Outputs::Channel { above, .. } => state > above,
			_ => true,
		};
		let inputs = match way.binds() {
			true => self.inputs == 1 && self.updates == 0 && self.covered > 0,
			false => self.inputs > 0,
		};
		kind <= (THESE | CHANNEL | LOCKED)
			&& usize::from(index) < policy::WAYS
			&& way.is_sound()
			&& self.shown.signs_enough()
			&& numbered
			&& inputs
	}

	/// What's shown, the outputs it binds being those of the hash `cover`.
	fn shown(&self, cover: &Hash) -> Shown<'a> {
		let mut shown = self.shown;
		if shown.way.binds() {
			shown.cover = *cover;
		}
		if let Outputs::These(these) = &mut shown.way.outputs {
			*these = *cover;
		}
		shown
	}
}

/// The policies that `bytes` are, each read as it's come to.
fn entries(mut bytes: &[u8]) -> impl Iterator<Item = Entry<'_>> + Clone {
	std::iter::from_fn(move || {
		if bytes.is_empty() {
			return None;
		}
		let (entry, rest) = Entry::read(bytes).expect("read before");
		bytes = rest;
		Some(entry)
	})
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
		let half = |at: usize| u16::from_le_bytes([counts[at], counts[at + 1]]);
		let (op_count, policy_count) = (u64::from(half(8)), half(10));
		let signers: &[[u8; SIGNER]] = records(&mut rest, signer_count)?;
		let mut input_count: u64 = signers.iter().map(inputs_of).sum();
		let mut updates: u64 = signers.iter().map(|s| updates_of(s) as u64).sum();
		let mut signature_count = signer_count;
		let mut covered = 0;
		let from = rest;
		for _ in 0..policy_count {
			let (entry, after) = Entry::read(rest)?;
			rest = after;
			input_count += entry.inputs;
			updates += entry.updates as u64;
			signature_count += u64::from(entry.shown.way.need);
			covered = entry.covered;
		}
		let policies = &from[..from.len() - rest.len()];
		let inputs = records(&mut rest, input_count)?;
		let outputs: &[Output] = records(&mut rest, output_count)?;
		let Some(bound) = outputs.get(..covered) else {
			return Err(Error::new(Code::PolicyMalformed));
		};
		let cover = policy::cover(bound);
		let Some((ops, after)) = Ops::read(rest, op_count) else {
			return Err(Error::new(Code::TransactionLength));
		};
		rest = after;
		// The updates are the last, as many as the signers and policies say.
		let Some(first) = op_count.checked_sub(updates) else {
			return Err(Error::new(Code::NameOpsOutOfOrder));
		};
		let (named, tail) = Ops::read(ops.bytes(), first).expect("read");
		let (updated, _) = Ops::read(tail, updates).expect("read");
		if updated.iter().any(|op| !matches!(op, Op::Update { .. })) {
			return Err(Error::new(Code::NameOpsOutOfOrder));
		}
		let signatures = records(&mut rest, signature_count)?;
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
			policies,
			cover,
			covered,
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
		if self.signers.is_empty() && !self.has_policies() && self.outputs.is_empty() {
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
		self.check_policies()?;
		if self.outputs.iter().any(|output| value(output) == 0) {
			return Err(Error::new(Code::OutputWithoutValue));
		}
		Ok(())
	}

	/// Its policies: by address, none there twice, but one that binds the
	/// outputs after the rest; and each one's inputs by position.
	fn check_policies(&self) -> Result<(), Error> {
		let mut last: Option<Address> = None;
		let mut bound = false;
		for (shown, inputs) in self.policies() {
			let address = shown.address();
			let after = last.is_none_or(|last| last < address);
			if bound || !after && !shown.way.binds() {
				return Err(Error::new(Code::PoliciesOutOfOrder));
			}
			bound = shown.way.binds();
			last = Some(address);
			if !inputs.is_sorted_by(|a, b| position(a) < position(b)) {
				return Err(Error::new(Code::InputsOutOfOrder));
			}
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
		let mut last: Option<(Address, u128)> = None;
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

	/// Each name it updates, with its signer's key or its policy's address,
	/// which is to be the owner's: by signer, then policy, and then by place.
	pub fn updates(&self) -> impl Iterator<Item = (Address, Op)> + use<'a> {
		let signers = self.signers.iter();
		let signers = signers.map(|signer| (*key_of(signer), updates_of(signer)));
		// (Of those that update none, the address isn't worked out.)
		let policies = entries(self.policies).filter(|entry| entry.updates > 0);
		let policies = policies.map(|entry| (entry.shown.address(), entry.updates));
		let mut owners = signers.chain(policies);
		let mut ops = self.updated.iter();
		let (mut key, mut left) = (None, 0);
		std::iter::from_fn(move || {
			while left == 0 {
				let owner = owners.next()?;
				(key, left) = (Some(owner.0), owner.1);
			}
			left -= 1;
			Some((key.expect("an owner"), ops.next()?))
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

	/// Whether it spends from a policy.
	pub fn has_policies(&self) -> bool {
		!self.policies.is_empty()
	}

	/// What's shown of each policy it spends from, and the policy's inputs.
	pub fn policies(&self) -> impl Iterator<Item = (Shown<'a>, &'a [[u8; INPUT]])> + use<'a> {
		let mine = self.signers.iter().map(inputs_of).sum::<u64>();
		let mut rest = &self.inputs[mine as usize..];
		let cover = self.cover;
		entries(self.policies).map(move |entry| {
			let (inputs, after) = rest.split_at(entry.inputs as usize);
			rest = after;
			(entry.shown(&cover), inputs)
		})
	}

	/// The outputs, from the first, that a policy binds it to: none, if none
	/// does.
	pub fn covered(&self) -> &'a [Output] {
		&self.outputs[..self.covered]
	}

	/// What it spends: where, and the output that has to be there.
	pub fn spends(&self) -> impl Iterator<Item = (u64, Output)> {
		let signers = self.signers().map(|(key, inputs)| (*key, inputs));
		let policies = self
			.policies()
			.map(|(shown, inputs)| (shown.address(), inputs));
		signers.chain(policies).flat_map(|(owner, inputs)| {
			inputs.iter().map(move |input| {
				let input = Input::from_bytes(input);
				(input.position, output(&owner, input.value, &input.memo))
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
		&self.signatures[..self.signers.len()]
	}

	/// Its policies' signatures: whose each is, and of what, if its ID is
	/// `id`.
	pub(crate) fn policies_signatures(
		&self,
		network: &Network,
		id: Hash,
	) -> impl Iterator<Item = (&'a Address, Hash, &'a [u8; SIGNATURE_SIZE])> {
		let signed = self.policies().flat_map(move |(shown, _)| {
			let message = shown.message(network, &id);
			shown.signers().map(move |key| (key, message))
		});
		let signatures = &self.signatures[self.signers.len()..];
		signed
			.zip(signatures)
			.map(|((key, message), signature)| (key, message, signature))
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
		for (entry, (shown, inputs)) in entries(self.policies).zip(self.policies()) {
			hash = shown.signed_after(&hash, &shown.address());
			for input in inputs {
				hash = domain::hash(Domain::Input, &[&hash, input]);
			}
			for op in updates.by_ref().take(entry.updates) {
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
		let signers = self.signers.iter().map(key_of).zip(self.signatures());
		let signers = signers.map(|(key, signature)| (key, commitment, signature));
		let policies = self.policies_signatures(network, commitment);
		for (i, (key, message, signature)) in (0..).zip(signers.chain(policies)) {
			let key = PublicKey::<H>::from_bytes(key);
			if !key.verify(&message, CONTEXT, signature) {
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

/// How a transaction being made spends from a policy.
#[derive(Clone, Copy, Debug)]
pub struct Using<'a> {
	pub policy: Policy<'a>,
	/// Which of its ways.
	pub way: u8,
	/// What it spends, in any order: one alone, if the way binds the outputs.
	pub inputs: &'a [Input],
	/// The records that names it owns are to have.
	pub updates: &'a [name::Record],
	/// Which of the way's keys sign, a bit each.
	pub signing: u32,
	/// What the way's lock is of, if it has one.
	pub secret: Option<Hash>,
	/// The number of the state, if the way is a channel's.
	pub state: u32,
	/// How many of the outputs, from the first, the way binds, if it does.
	pub covered: u16,
}

impl Using<'_> {
	/// The way: if the policy has it, and is one.
	fn way(&self) -> Result<Way<'_>, Error> {
		let way = self.policy.0.get(usize::from(self.way));
		way.filter(|_| self.policy.is_sound())
			.copied()
			.ok_or_else(|| Error::new(Code::PolicyMalformed))
	}

	/// Its bytes in a transaction.
	fn write(&self, bytes: &mut Vec<u8>) -> Result<(), Error> {
		let way = self.way()?;
		let kind = match way.outputs {
			Outputs::Any => 0,
			Outputs::These(_) => THESE,
			Outputs::Channel { .. } => CHANNEL,
		};
		let locked = way.lock.map_or(0, |_| LOCKED);
		bytes.extend([kind | locked, self.way, way.need, way.keys.len() as u8]);
		bytes.extend(way.after.to_le_bytes());
		bytes.extend(way.older.to_le_bytes());
		bytes.extend((self.updates.len() as u16).to_le_bytes());
		bytes.extend((self.inputs.len() as u32).to_le_bytes());
		bytes.extend(self.signing.to_le_bytes());
		bytes.extend(self.policy.beside(self.way).as_flattened());
		bytes.extend(way.keys.as_flattened());
		if way.lock.is_some() {
			bytes.extend(self.secret.unwrap_or_default());
		}
		if let Outputs::Channel { channel, above } = way.outputs {
			bytes.extend(channel);
			bytes.extend(above.to_le_bytes());
			bytes.extend(self.state.to_le_bytes());
		}
		if way.binds() {
			bytes.extend(self.covered.to_le_bytes());
		}
		Ok(())
	}
}

/// The signature by `key` of the state numbered `state` of a channel, whose
/// outputs are of the hash `cover` ([`policy::cover`]): for any transaction
/// that makes them, spending any output of the channel, on `network`.
pub fn sign_state<H: sphincs::Params<Signature = [u8; SIGNATURE_SIZE]>>(
	key: &SecretKey<H>,
	network: &Network,
	channel: &Hash,
	state: u32,
	cover: &Hash,
) -> [u8; SIGNATURE_SIZE] {
	sign(key, &policy::state_signed(network, channel, state, cover))
}

/// Whether `signature` is `address`'s key's of that state ([`sign_state`]):
/// for whoever is given one, before they rely on it.
pub fn verify_state<H: sphincs::Params<Signature = [u8; SIGNATURE_SIZE]>>(
	address: &Address,
	network: &Network,
	channel: &Hash,
	state: u32,
	cover: &Hash,
	signature: &[u8; SIGNATURE_SIZE],
) -> bool {
	let message = policy::state_signed(network, channel, state, cover);
	PublicKey::<H>::from_bytes(address).verify(&message, CONTEXT, signature)
}

fn sign<H: sphincs::Params<Signature = [u8; SIGNATURE_SIZE]>>(
	key: &SecretKey<H>,
	message: &Hash,
) -> [u8; SIGNATURE_SIZE] {
	key.sign(message, CONTEXT, None)
		.expect("the context isn't too long")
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

	/// The same, and spends from policies, as each of `using` says, in any
	/// order. Fails if what's shown of one isn't of it: a secret that isn't
	/// the lock's, or other outputs.
	pub fn with_policies(
		inputs: &[(Address, Input)],
		using: &[Using],
		outputs: &[Output],
	) -> Result<Self, Error> {
		Self::with_all(inputs, using, outputs, &[], &[])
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
		Self::with_all(inputs, &[], outputs, ops, updates)
	}

	/// All that one can do.
	pub fn with_all(
		inputs: &[(Address, Input)],
		using: &[Using],
		outputs: &[Output],
		ops: &[Op],
		updates: &[(Address, name::Record)],
	) -> Result<Self, Error> {
		let mut using = using.to_vec();
		for used in &using {
			used.way()?;
		}
		let binds = |used: &Using| used.way().is_ok_and(|way| way.binds());
		using.sort_by_key(|used| (binds(used), used.policy.address()));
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
		let owned: usize = using.iter().map(|used| used.updates.len()).sum();
		bytes.extend(&count(ops.len() + updates.len() + owned)[..2]);
		bytes.extend(&count(using.len())[..2]);
		for key in &keys {
			bytes.extend(key);
			bytes.extend(count(inputs.iter().filter(|(k, _)| k == key).count()));
			let theirs = updates.iter().filter(|(k, _)| k == key).count();
			bytes.extend(&count(theirs)[..2]);
		}
		for used in &using {
			used.write(&mut bytes)?;
		}
		for (_, input) in &inputs {
			bytes.extend(input.to_bytes());
		}
		for used in &using {
			let mut inputs = used.inputs.to_vec();
			inputs.sort_by_key(|input| input.position);
			bytes.extend(inputs.iter().flat_map(|input| input.to_bytes()));
		}
		bytes.extend(outputs.as_flattened());
		for op in &ops {
			op.write(&mut bytes);
		}
		for (_, record) in &updates {
			Op::Update { record: *record }.write(&mut bytes);
		}
		for used in &using {
			let mut updates = used.updates.to_vec();
			updates.sort_by_key(|record| record.name.place());
			for record in updates {
				Op::Update { record }.write(&mut bytes);
			}
		}
		let ways = using.iter().map(|used| used.way().expect("seen above"));
		let signatures = keys.len() + ways.map(|way| usize::from(way.need)).sum::<usize>();
		bytes.resize(bytes.len() + signatures * SIGNATURE_SIZE, 0);
		let transaction = Transaction::read(&bytes)?;
		// What's shown comes to each policy: or the state has no output it
		// could spend.
		let addresses = transaction.policies().map(|(shown, _)| shown.address());
		if !addresses.eq(using.iter().map(|used| used.policy.address())) {
			return Err(Error::new(Code::PolicyMalformed));
		}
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

	/// Where the signatures begin.
	fn signatures_at(&self, transaction: &Transaction) -> usize {
		let stamp = transaction.stamp.map_or(0, |_| STAMP);
		self.bytes.len() - stamp - transaction.signatures.len() * SIGNATURE_SIZE
	}

	/// Signs it with `key`, everywhere it's to: as a signer, and as a key of
	/// a policy's way that signs. Whether it's to anywhere.
	pub fn sign<H: sphincs::Params<Signature = [u8; SIGNATURE_SIZE]>>(
		&mut self,
		network: &Network,
		key: &SecretKey<H>,
	) -> bool {
		let transaction = Transaction::read(&self.bytes).expect("read when made");
		let address = key.public_key().to_bytes();
		let commitment = transaction.commitment(network);
		let stamp = transaction.stamp().copied();
		let start = self.signatures_at(&transaction);
		let signers = transaction.signers;
		let mut salted = None;
		let mut made: Vec<(usize, [u8; SIGNATURE_SIZE])> = Vec::new();
		if let Some(at) = signers.iter().position(|signer| *key_of(signer) == address) {
			let signature = match stamp {
				Some(stamp) if at == 0 => {
					let made = key.sign_to(&commitment, CONTEXT, &stamp, |salt| {
						randomizer(&stamp, salt)
					});
					let (signature, salt) = made.expect("the context isn't too long");
					salted = Some(salt);
					signature
				}
				_ => sign(key, &commitment),
			};
			made.push((at, signature));
		}
		let policies = transaction.policies_signatures(network, commitment);
		for (at, (signer, message, _)) in (signers.len()..).zip(policies) {
			if *signer == address {
				made.push((at, sign(key, &message)));
			}
		}
		if let Some(salt) = salted {
			let end = self.bytes.len();
			self.bytes[end - SALT..].copy_from_slice(&salt);
		}
		for (at, signature) in &made {
			let start = start + at * SIGNATURE_SIZE;
			self.bytes[start..start + SIGNATURE_SIZE].copy_from_slice(signature);
		}
		!made.is_empty()
	}

	/// Puts `signature`, made by the key `key` before the transaction was
	/// ([`sign_state`]), where that key signs the state of the channel it
	/// spends from. Whether it does.
	pub fn put(&mut self, key: &Address, signature: &[u8; SIGNATURE_SIZE]) -> bool {
		let transaction = Transaction::read(&self.bytes).expect("read when made");
		let start = self.signatures_at(&transaction);
		let signing = transaction.policies().flat_map(|(shown, _)| {
			let channel = matches!(shown.way.outputs, Outputs::Channel { .. });
			shown.signers().map(move |signer| channel && signer == key)
		});
		let places: Vec<usize> = (transaction.signers.len()..)
			.zip(signing)
			.filter_map(|(at, theirs)| theirs.then_some(at))
			.collect();
		for at in &places {
			let start = start + at * SIGNATURE_SIZE;
			self.bytes[start..start + SIGNATURE_SIZE].copy_from_slice(signature);
		}
		!places.is_empty()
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
			"d377569f26d76a42b7a9571c90cd5ebd9b3e696284d8c61ce3034a166de72003"
		);
		assert_ne!(transaction.commitment(&DEV), transaction.commitment(&MAIN));
	}

	#[test]
	fn the_parts_of_an_output() {
		let output = output(&A, 5, &[7; MEMO]);
		let expected = [&[1; 32][..], &[5, 0, 0, 0, 0, 0, 0, 0], &[7; 16]].concat();
		assert_eq!(output[..], expected);
		assert_eq!(address(&output), &A);
		assert_eq!((value(&output), memo(&output)), (5, [7; MEMO]));
	}

	#[test]
	fn reading_gives_what_was_written() {
		let draft = example();
		let bytes = draft.as_bytes();
		assert_eq!(bytes.len(), 12 + 2 * 38 + 3 * 30 + 2 * 56 + 2 * 6208);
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
		for (at, len) in [(0, 4), (4, 4), (8, 2), (44, 4)] {
			let mut bytes = bytes.to_vec();
			bytes[at..at + len].fill(0xFF);
			assert_eq!(error(Transaction::read(&bytes)), Code::TransactionLength);
		}
		// Policies, where there are none: what's there isn't one.
		let mut policies = bytes.to_vec();
		policies[10] = 1;
		let e = error(Transaction::read(&policies));
		assert_eq!(e, Code::PolicyMalformed);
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
		assert_eq!(bytes.len(), 12 + 38 + 30 + 56 + all + 6208);
		let transaction = Transaction::read(bytes).unwrap();
		let mut sorted = ops.to_vec();
		sorted.sort_by_key(op_order);
		assert!(transaction.named().iter().eq(sorted.iter().copied()));
		sorted.push(Op::Update { record: bob });
		assert!(transaction.ops().iter().eq(sorted.iter().copied()));
		assert!(transaction.updates().eq([(A, Op::Update { record: bob })]));
		assert_eq!(sorted[0], commit(1));
		assert_eq!(transaction.ops().bytes().len(), all);
		assert_eq!(transaction.fee(), Some(1000));
		// Each operation's bytes are signed.
		let commitment = transaction.commitment(&DEV);
		let start = 12 + 38 + 30 + 56;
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
		assert!(owned.updates().eq([(B, Op::Update { record: bob })]));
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
		let owners: Vec<_> = both.updates().map(|(key, _)| key).collect();
		assert_eq!(owners, [A, B]);
		// An operation cut short, or of no kind, is no transaction.
		let mut bytes = named(paid, &[out], &[commit(1)]);
		let at = 12 + 38 + 30 + 56;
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
		other[start - MEMO - 8] += 1;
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

	const C: Address = [3; 32];

	fn using<'a>(policy: Policy<'a>, way: u8, inputs: &'a [Input]) -> Using<'a> {
		let need = policy.0[usize::from(way)].need;
		Using {
			policy,
			way,
			inputs,
			updates: &[],
			signing: (1 << need) - 1,
			secret: None,
			state: 0,
			covered: 0,
		}
	}

	/// A signer, and a policy in two of its ways: by a key and a secret, of
	/// two inputs; and as a channel, with two outputs bound and one that's
	/// not.
	fn with_policies() -> Draft {
		let ways = policy::tests::example();
		let policy = Policy(&ways);
		let locked = [input(9, 3000, 5), input(4, 2000, 4)];
		let channel = [input(6, 700, 6)];
		let using = [
			Using {
				state: 8,
				covered: 2,
				..using(policy, 3, &channel)
			},
			Using {
				secret: Some([9; 32]),
				..using(policy, 1, &locked)
			},
		];
		let [one, two] = policy::tests::bound();
		let outputs = [one, two, output(&C, 50, &[8; MEMO])];
		Draft::with_policies(&[(A, input(3, 1000, 3))], &using, &outputs).unwrap()
	}

	/// Where the policies of [`with_policies`] begin, and the inputs.
	const FIRST: usize = COUNTS + SIGNER;
	const SECOND: usize = FIRST + NUMBERS + 4 * 32 + 32 + 32;
	const AFTER: usize = SECOND + NUMBERS + 4 * 32 + 2 * 32 + 32 + 4 + 4 + 2;

	#[test]
	fn policies_are_read_as_written() {
		let draft = with_policies();
		let bytes = draft.as_bytes();
		assert_eq!(bytes.len(), AFTER + 4 * 30 + 3 * 56 + 4 * 6208);
		let transaction = Transaction::read(bytes).unwrap();
		let address = Policy(&policy::tests::example()).address();
		let spends: Vec<_> = transaction.spends().collect();
		assert_eq!(
			spends,
			[
				(3, output(&A, 1000, &[3; MEMO])),
				(4, output(&address, 2000, &[4; MEMO])),
				(9, output(&address, 3000, &[5; MEMO])),
				(6, output(&address, 700, &[6; MEMO])),
			]
		);
		assert!(transaction.positions().eq([3, 4, 9, 6]));
		assert_eq!(transaction.fee(), Some(750));
		assert_eq!(transaction.covered(), policy::tests::bound());
		assert!(transaction.has_policies());
		let ways = policy::tests::example();
		let [(locked, _), (channel, inputs)]: [_; 2] = transaction
			.policies()
			.collect::<Vec<_>>()
			.try_into()
			.unwrap();
		assert_eq!((locked.way, locked.index), (ways[1], 1));
		assert_eq!((locked.secret, locked.state), (Some([9; 32]), 0));
		assert_eq!(locked.cover, policy::NOTHING);
		assert_eq!((channel.way, channel.index), (ways[3], 3));
		assert_eq!((channel.secret, channel.state), (None, 8));
		assert_eq!(channel.cover, policy::cover(&policy::tests::bound()));
		assert_eq!(inputs, [input(6, 700, 6).to_bytes()]);
		// This is part of the protocol, so it mustn't change. It comes from a
		// separate implementation.
		assert_eq!(
			hex(&transaction.commitment(&DEV)),
			"d016f29345d97819f5c0e1b50e135a7700fec2ff1bccebcb26d835b17b2a43cb"
		);
		// Whose signatures it has, and of what.
		let id = [1; 32];
		let signed: Vec<_> = transaction
			.policies_signatures(&DEV, id)
			.map(|(key, message, _)| (*key, message))
			.collect();
		let cover = policy::cover(transaction.covered());
		let state = policy::state_signed(&DEV, &[5; 32], 8, &cover);
		assert_eq!(signed, [(C, id), (A, state), (B, state)]);
		assert_eq!(transaction.signatures().len(), 1);
	}

	/// What's shown of a policy that can't be of one, a byte at a time.
	#[test]
	fn each_rule_of_the_policies_format() {
		let draft = with_policies();
		let with = |changes: &[(usize, u8)]| {
			let mut bytes = draft.as_bytes().to_vec();
			for (at, value) in changes {
				bytes[*at] = *value;
			}
			bytes
		};
		assert!(Transaction::read(&with(&[])).is_ok());
		let state = AFTER - 6;
		for (at, value) in [
			// What the way has: nothing else, and not two that bind.
			(FIRST, 8 | LOCKED),
			(SECOND, CHANNEL | THESE),
			// Which way, how many keys it needs and lists, which sign.
			(FIRST + 1, 16),
			(FIRST + 2, 0),
			(FIRST + 2, 2),
			(FIRST + 3, 0),
			(FIRST + 16, 0),
			(FIRST + 16, 2),
			(FIRST + 16, 3),
			(FIRST + 19, 128),
			// An input at the least; and one that binds, one input alone, no
			// names, and an output, of those there are.
			(FIRST + 12, 0),
			(SECOND + 12, 2),
			(SECOND + 12, 0),
			(SECOND + 10, 1),
			(state + 4, 0),
			(state + 4, 4),
			(state + 5, 1),
			// A state above the way's.
			(state, 7),
			(state, 0),
		] {
			let e = error(Transaction::read(&with(&[(at, value)])));
			assert_eq!(e, Code::PolicyMalformed, "{value} at {at}");
		}
		assert!(Transaction::read(&with(&[(state + 4, 3)])).is_ok());
		assert!(Transaction::read(&with(&[(state + 3, 1)])).is_ok());
		// Two inputs of a policy the other way round, or one twice.
		let inputs = AFTER + INPUT;
		for positions in [[9, 4], [4, 4]] {
			let bytes = with(&[(inputs, positions[0]), (inputs + INPUT, positions[1])]);
			assert_eq!(error(Transaction::read(&bytes)), Code::InputsOutOfOrder);
		}
		// Cut in each of its parts.
		for len in (FIRST..AFTER).step_by(7) {
			let e = error(Transaction::read(&draft.as_bytes()[..len]));
			assert_eq!(e, Code::TransactionLength, "{len}");
		}
	}

	/// The policies' order: by address, none twice, and one that binds last.
	#[test]
	fn policies_have_one_order() {
		let ways = [[Way::signed(1, &[A])], [Way::signed(1, &[B])]];
		let bound = [output(&A, 5, &[0; MEMO])];
		let binding = [Way {
			outputs: Outputs::These(policy::cover(&bound)),
			..Way::OPEN
		}];
		let inputs = [[input(1, 10, 0)], [input(2, 10, 0)], [input(3, 10, 0)]];
		let using = [
			using(Policy(&ways[0]), 0, &inputs[0]),
			using(Policy(&ways[1]), 0, &inputs[1]),
			Using {
				covered: 1,
				..using(Policy(&binding), 0, &inputs[2])
			},
		];
		let draft = Draft::with_policies(&[], &using, &bound).unwrap();
		let again = Draft::with_policies(&[], &[using[2], using[1], using[0]], &bound).unwrap();
		assert_eq!(draft.as_bytes(), again.as_bytes());
		// What's shown of each: of the first two as long.
		let bytes = draft.as_bytes();
		let (signed, open) = (NUMBERS + 4 * 32 + 32, NUMBERS + 4 * 32 + 2);
		let (head, rest) = bytes.split_at(COUNTS);
		let (first, rest) = rest.split_at(signed);
		let (second, rest) = rest.split_at(signed);
		let (last, rest) = rest.split_at(open);
		for (shown, code) in [
			([first, second, last], None),
			([second, first, last], Some(Code::PoliciesOutOfOrder)),
			([first, first, last], Some(Code::PoliciesOutOfOrder)),
			([first, last, second], Some(Code::PoliciesOutOfOrder)),
			([last, first, second], Some(Code::PoliciesOutOfOrder)),
		] {
			let bytes = [head, shown[0], shown[1], shown[2], rest].concat();
			assert_eq!(
				Transaction::read(&bytes).err().map(|e| e.code().clone()),
				code
			);
		}
		// Two that bind.
		let twice = [head, first, last, last, rest].concat();
		let mut twice = twice;
		let signatures = twice.len() - SIGNATURE_SIZE;
		twice.truncate(signatures);
		assert_eq!(error(Transaction::read(&twice)), Code::PoliciesOutOfOrder);
		// Its outputs and names are held to the same rules as any's.
		let free = [output(&A, 0, &[0; MEMO])];
		let e = error(Draft::with_policies(&[], &using[..1], &free));
		assert_eq!(e, Code::OutputWithoutValue);
		// Nothing made: it's all for whoever makes the block.
		assert!(Draft::with_policies(&[], &using[..1], &[]).is_ok());
	}

	/// What's said to be shown has to be the policy's.
	#[test]
	fn a_draft_shows_what_the_policy_asks() {
		let ways = policy::tests::example();
		let bound = policy::tests::bound();
		let one = [input(4, 2000, 4)];
		let try_with = |using: Using, outputs: &[Output]| {
			let draft = Draft::with_policies(&[], &[using], outputs);
			draft.map(|_| ()).map_err(|e| e.code().clone())
		};
		let of = |way| using(Policy(&ways), way, &one);
		let bad = Err(Code::PolicyMalformed);
		let secret = |secret| Using { secret, ..of(1) };
		assert_eq!(try_with(secret(Some([9; 32])), &bound), Ok(()));
		assert_eq!(try_with(secret(Some([8; 32])), &bound), bad);
		assert_eq!(try_with(secret(None), &bound), bad);
		let covers = |covered| Using { covered, ..of(2) };
		assert_eq!(try_with(covers(2), &bound), Ok(()));
		assert_eq!(try_with(covers(1), &bound), bad);
		let [first, second] = bound;
		assert_eq!(try_with(covers(2), &[second, first]), bad);
		assert_eq!(try_with(covers(2), &[first, second, first]), Ok(()));
		// A way it doesn't have, or a policy that isn't one.
		let none = Using { way: 4, ..of(0) };
		assert_eq!(try_with(none, &bound), bad);
		let unsound = [Way::signed(2, &[A])];
		assert_eq!(try_with(using(Policy(&unsound), 0, &one), &bound), bad);
		let many = [Way::OPEN; policy::WAYS + 1];
		assert_eq!(try_with(using(Policy(&many), 0, &one), &bound), bad);
	}

	/// Every byte that isn't a signature is in the ID, but how many outputs a
	/// channel's keys signed: another number, and it's not what they signed.
	#[test]
	fn the_commitment_covers_policies() {
		let draft = with_policies();
		let bytes = draft.as_bytes();
		let read = Transaction::read(bytes).unwrap();
		let id = read.commitment(&DEV);
		let signed = bytes.len() - 4 * SIGNATURE_SIZE;
		let messages = |transaction: &Transaction| -> Vec<_> {
			let signed = transaction.policies_signatures(&DEV, id);
			signed.map(|(key, message, _)| (*key, message)).collect()
		};
		let (mut others, mut same) = (0, Vec::new());
		for at in FIRST..signed {
			for bit in [0, 1, 7] {
				let mut bytes = bytes.to_vec();
				bytes[at] ^= 1 << bit;
				let Ok(transaction) = Transaction::read(&bytes) else {
					continue;
				};
				match transaction.commitment(&DEV) == id {
					true => {
						assert_ne!(messages(&transaction), messages(&read));
						same.push(at);
					}
					false => others += 1,
				}
			}
		}
		assert_eq!(same, [AFTER - 2], "3 of them, where 2 were signed");
		assert!(others > 3 * (signed - FIRST) / 2, "{others}");
	}

	/// Whoever signs for a policy: the ID, or a channel's state, which can be
	/// signed long before.
	#[test]
	fn a_policys_keys_sign() {
		let mut rng = Rng::new().unwrap();
		let keys: [SecretKey<Quick>; 3] = [(); 3].map(|_| SecretKey::generate(&mut rng));
		let addresses = keys.each_ref().map(|key| key.public_key().to_bytes());
		let ways = [
			Way::signed(2, &addresses),
			Way {
				outputs: Outputs::Channel {
					channel: [5; 32],
					above: 0,
				},
				..Way::signed(2, &addresses[..2])
			},
		];
		let bound = [output(&A, 15, &[0; MEMO])];
		let inputs = [[input(1, 10, 0)], [input(2, 10, 0)]];
		let using = [
			// The first key and the third.
			Using {
				signing: 0b101,
				..using(Policy(&ways), 0, &inputs[0])
			},
			Using {
				state: 3,
				covered: 1,
				..using(Policy(&ways), 1, &inputs[1])
			},
		];
		let signer = [(addresses[0], input(3, 10, 0))];
		let mut draft = Draft::with_policies(&signer, &using, &bound).unwrap();
		draft = draft.stamped(&[7; 32]);
		let check = |bytes: &[u8]| {
			let transaction = Transaction::read(bytes).unwrap();
			transaction.verify_with::<Quick>(&DEV).map(|_| ())
		};
		let bad = |i| Code::SignatureInvalid(i);
		assert_eq!(error(check(draft.as_bytes())), bad(0));
		// The first is the signer, and signs for both ways too.
		assert!(draft.sign(&DEV, &keys[0]));
		assert_eq!(error(check(draft.as_bytes())), bad(2));
		assert!(draft.sign(&DEV, &keys[2]));
		assert_eq!(error(check(draft.as_bytes())), bad(4));
		// The second only the state: made with no transaction at hand.
		let cover = policy::cover(&bound);
		let state = |key, network, state| sign_state(key, network, &[5; 32], state, &cover);
		let theirs = state(&keys[1], &DEV, 3);
		type Made = [u8; SIGNATURE_SIZE];
		let holds = |channel: &Hash, cover: &Hash, signature: &Made| {
			verify_state::<Quick>(&addresses[1], &DEV, channel, 3, cover, signature)
		};
		assert!(holds(&[5; 32], &cover, &theirs));
		assert!(!holds(&[4; 32], &cover, &theirs) && !holds(&[5; 32], &[6; 32], &theirs));
		for wrong in [
			state(&keys[0], &DEV, 3),
			state(&keys[1], &DEV, 2),
			state(&keys[1], &MAIN, 3),
		] {
			assert!(!holds(&[5; 32], &cover, &wrong));
			let mut draft = draft.clone();
			assert!(draft.put(&addresses[1], &wrong));
			assert_eq!(error(check(draft.as_bytes())), bad(4));
		}
		let mut by_itself = draft.clone();
		assert!(draft.put(&addresses[1], &theirs));
		check(draft.as_bytes()).unwrap();
		assert!(by_itself.sign(&DEV, &keys[1]));
		assert_eq!(by_itself.as_bytes(), draft.as_bytes());
		assert!(!draft.put(&A, &theirs), "no key of it");
		// The third signs for the other policy alone; and the first for both,
		// so its state goes where the channel is.
		assert!(!draft.put(&addresses[2], &theirs));
		let whole = draft.as_bytes().to_vec();
		let first = whole.len() - STAMP - 2 * SIGNATURE_SIZE;
		draft.bytes[first..first + SIGNATURE_SIZE].fill(0);
		assert_eq!(error(check(draft.as_bytes())), bad(3));
		assert!(draft.put(&addresses[0], &state(&keys[0], &DEV, 3)));
		assert_eq!(draft.as_bytes(), whole);
		let stranger = SecretKey::<Quick>::from_bytes(&[1; 64]);
		assert!(!draft.clone().sign(&DEV, &stranger));
		// Each of the five is needed.
		let good = draft.as_bytes();
		let start = good.len() - STAMP - 5 * SIGNATURE_SIZE;
		for i in 0..5 {
			let mut bytes = good.to_vec();
			bytes[start + i * SIGNATURE_SIZE + 100] ^= 1;
			assert_eq!(error(check(&bytes)), bad(i as u32));
		}
		// The state's signatures do for another transaction with its outputs,
		// and the ID's don't.
		let other = [Using {
			inputs: &inputs[0],
			..using[1]
		}];
		let more = [bound[0], output(&B, 1, &[0; MEMO])];
		let mut other = Draft::with_policies(&[], &other, &more).unwrap();
		assert!(other.put(&addresses[1], &theirs));
		assert!(other.put(&addresses[0], &state(&keys[0], &DEV, 3)));
		check(other.as_bytes()).unwrap();
		assert_eq!(allocations_during(|| check(good).unwrap()), 0);
	}

	/// A key listed twice counts twice, and signs twice: whether by itself or
	/// with what it signed before.
	#[test]
	fn a_key_listed_twice_signs_twice() {
		let key = SecretKey::<Quick>::generate(&mut Rng::new().unwrap());
		let mine = key.public_key().to_bytes();
		let keys = [mine, B, mine];
		let ways = [Way {
			outputs: Outputs::Channel {
				channel: [5; 32],
				above: 0,
			},
			..Way::signed(2, &keys)
		}];
		let bound = [output(&A, 15, &[0; MEMO])];
		let one = [input(1, 20, 0)];
		let using = Using {
			signing: 0b101,
			state: 1,
			covered: 1,
			..using(Policy(&ways), 0, &one)
		};
		let mut signed = Draft::with_policies(&[], &[using], &bound).unwrap();
		let mut put = signed.clone();
		assert!(signed.sign(&DEV, &key));
		let state = sign_state(&key, &DEV, &[5; 32], 1, &policy::cover(&bound));
		assert!(put.put(&mine, &state));
		assert_eq!(put.as_bytes(), signed.as_bytes());
		let transaction = Transaction::read(put.as_bytes()).unwrap();
		transaction.verify_with::<Quick>(&DEV).unwrap();
	}

	/// A transaction that nobody signs, spent by a secret alone: with no
	/// signature, it has no stamp.
	#[test]
	fn a_secret_alone_opens_a_policy() {
		let ways = [Way {
			lock: Some(policy::lock(&[9; 32])),
			..Way::OPEN
		}];
		let one = [input(4, 20, 4)];
		let using = Using {
			secret: Some([9; 32]),
			..using(Policy(&ways), 0, &one)
		};
		let draft = Draft::with_policies(&[], &[using], &[output(&A, 15, &[0; MEMO])]).unwrap();
		let transaction = Transaction::read(draft.as_bytes()).unwrap();
		transaction.verify(&MAIN).unwrap();
		let stamped = [draft.as_bytes(), &[7; STAMP]].concat();
		assert_eq!(error(Transaction::read(&stamped)), Code::TransactionLength);
		// Its names are its own to update.
		let theirs = [record("bob", B)];
		let using = Using {
			updates: &theirs,
			..using
		};
		let draft = Draft::with_policies(&[(C, input(5, 1, 0))], &[using], &[]).unwrap();
		let transaction = Transaction::read(draft.as_bytes()).unwrap();
		let owner = Policy(&ways).address();
		let update = Op::Update { record: theirs[0] };
		assert!(transaction.updates().eq([(owner, update)]));
		assert!(transaction.ops().iter().eq([update]));
		let mut other = draft.as_bytes().to_vec();
		let last = other.len() - SIGNATURE_SIZE - 1;
		other[last] ^= 1;
		let other = Transaction::read(&other).unwrap();
		assert_ne!(other.ops(), transaction.ops());
		assert_ne!(other.commitment(&DEV), transaction.commitment(&DEV));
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

	/// The same of policies: read or refused, and what's read holds
	/// together.
	fn policies_round(seed: u64) {
		let mut rng = FuzzRng::new(seed);
		let mut bytes = with_policies().as_bytes().to_vec();
		for _ in 0..1 + rng.below(4) {
			let at = match rng.one_in(3) {
				true => rng.below(COUNTS),
				false => FIRST + rng.below(AFTER + 80 - FIRST),
			};
			bytes[at] = match rng.one_in(2) {
				true => rng.below(5) as u8,
				false => rng.next() as u8,
			};
		}
		if rng.one_in(4) {
			let at = FIRST + rng.below(AFTER - FIRST);
			bytes.drain(at..at + 1 + rng.below(40));
		}
		let Ok(transaction) = Transaction::read(&bytes) else {
			return;
		};
		let id = transaction.commitment(&DEV);
		let positions = transaction.spends().map(|s| s.0);
		assert!(positions.eq(transaction.positions()));
		let signing = transaction.policies_signatures(&DEV, id).count();
		let signatures = transaction.signatures().len() + signing;
		assert_eq!(signatures, transaction.signatures.len());
		let binding = transaction
			.policies()
			.filter(|(shown, _)| shown.way.binds());
		assert_eq!(
			binding.count(),
			usize::from(!transaction.covered().is_empty())
		);
		assert_eq!(transaction.updates().count(), transaction.updated.count());
		let _ = transaction.fee();
	}

	#[test]
	fn any_bytes_are_read_or_refused() {
		for seed in 0..2000 {
			round(seed);
			policies_round(seed);
		}
	}

	#[test]
	#[ignore = "fuzz: slow, has its own CI job"]
	#[cfg(not(coverage))]
	fn fuzz_transactions() {
		fuzz("transactions", |seed| {
			round(seed);
			policies_round(seed);
		});
	}
}
