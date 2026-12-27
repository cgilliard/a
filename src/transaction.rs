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
//!   how many signers (4) | how many outputs (4)
//!   for each signer, by key:   public key (32) | how many inputs (4)
//!   for each input, by signer and then position:
//!                              position (6) | value (8) | memo (4)
//!   for each output:           the output (44)
//!   for each signer:           signature (6,208)
//! ```
//!
//! Signers and inputs have one order they can be in, so none is there twice.
//!
//! # What's signed
//!
//! The commitment: a hash that takes in one thing after another, starting from
//! the network's nonce. For each signer it takes in the key and then their
//! inputs; after all of them, the outputs. Each kind of thing is hashed for a
//! use of its own (see `domain`), so what's what is never in doubt, and no
//! counts are needed. Each takes one compression of BLAKE3, as that's what a
//! proof pays for (and an output one more, for its hash as in the state).

use crate::domain::{self, Domain, Hash};
use crate::error::{Code, Error};
use crate::network::Network;
use crate::sphincs::{self, PUBLIC_KEY_SIZE, PublicKey, SIGNATURE_SIZE, SecretKey};
use crate::state_tree::{OUTPUT, Output};

/// What an output is paid to: a public key's bytes.
pub type Address = [u8; PUBLIC_KEY_SIZE];

pub const MEMO: usize = 4;
/// Set by whoever makes an output: the number the recipient asked for, to
/// tell their payments apart, or zeros. The chain doesn't look at it.
pub type Memo = [u8; MEMO];

pub(crate) const COUNTS: usize = 8;
pub(crate) const SIGNER: usize = PUBLIC_KEY_SIZE + 4;
pub(crate) const POSITION: usize = 6;
pub(crate) const INPUT: usize = POSITION + 8 + MEMO;

/// What a signature is for: `sphincs`'s context.
pub(crate) const CONTEXT: &[u8] = b"tabminer transaction";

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
	signatures: &'a [[u8; SIGNATURE_SIZE]],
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

fn count(bytes: &[u8]) -> u64 {
	u64::from(u32::from_le_bytes(bytes.try_into().unwrap()))
}

fn key_of(signer: &[u8; SIGNER]) -> &Address {
	signer.first_chunk().unwrap()
}

fn inputs_of(signer: &[u8; SIGNER]) -> u64 {
	count(&signer[PUBLIC_KEY_SIZE..])
}

impl<'a> Transaction<'a> {
	/// The transaction that `bytes` are, all of them.
	pub fn read(bytes: &'a [u8]) -> Result<Self, Error> {
		let Some((counts, mut rest)) = bytes.split_at_checked(COUNTS) else {
			return Err(Error::new(Code::TransactionLength));
		};
		let (signer_count, output_count) = (count(&counts[..4]), count(&counts[4..]));
		let signers: &[[u8; SIGNER]] = records(&mut rest, signer_count)?;
		let input_count = signers.iter().map(inputs_of).sum();
		let transaction = Self {
			signers,
			inputs: records(&mut rest, input_count)?,
			outputs: records(&mut rest, output_count)?,
			signatures: records(&mut rest, signer_count)?,
		};
		if !rest.is_empty() {
			return Err(Error::new(Code::TransactionLength));
		}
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
		for (_, inputs) in self.signers() {
			if inputs.is_empty() {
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
		for (key, inputs) in self.signers() {
			hash = domain::hash(Domain::Signer, &[&hash, key]);
			for input in inputs {
				hash = domain::hash(Domain::Input, &[&hash, input]);
			}
		}
		for output in self.outputs {
			let output = domain::hash(Domain::Output, &[output]);
			hash = domain::hash(Domain::NewOutput, &[&hash, &output]);
		}
		hash
	}

	/// Checks the signatures.
	pub fn verify(self, network: &Network) -> Result<Signed<'a>, Error> {
		self.verify_with::<sphincs::Blake3>(network)
	}

	pub(crate) fn verify_with<H: sphincs::Params<Signature = [u8; SIGNATURE_SIZE]>>(
		self,
		network: &Network,
	) -> Result<Signed<'a>, Error> {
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
		let mut inputs = inputs.to_vec();
		inputs.sort_by_key(|(key, input)| (*key, input.position));
		let signers = || inputs.chunk_by(|a, b| a.0 == b.0);
		let count = |n: usize| (n as u32).to_le_bytes();
		let mut bytes = Vec::new();
		bytes.extend(count(signers().count()));
		bytes.extend(count(outputs.len()));
		for inputs in signers() {
			bytes.extend(inputs[0].0);
			bytes.extend(count(inputs.len()));
		}
		for (_, input) in &inputs {
			bytes.extend(input.to_bytes());
		}
		bytes.extend(outputs.as_flattened());
		bytes.resize(bytes.len() + signers().count() * SIGNATURE_SIZE, 0);
		Transaction::read(&bytes)?;
		Ok(Self { bytes })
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
		let start = self.bytes.len() - (signers.len() - at) * SIGNATURE_SIZE;
		let commitment = transaction.commitment(network);
		let signature = key
			.sign(&commitment, CONTEXT, None)
			.expect("the context isn't too long");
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
		assert_eq!(bytes.len(), 8 + 2 * 36 + 3 * 18 + 2 * 44 + 2 * 6208);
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
		let mut bytes = Vec::new();
		bytes.extend((signers.len() as u32).to_le_bytes());
		bytes.extend((outputs.len() as u32).to_le_bytes());
		for (key, inputs) in signers {
			bytes.extend(key);
			bytes.extend((inputs.len() as u32).to_le_bytes());
		}
		for input in signers.iter().flat_map(|s| s.1) {
			bytes.extend(input.to_bytes());
		}
		bytes.extend(outputs.as_flattened());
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
		// Counts as high as they go: how many signers, outputs, inputs.
		for at in [0, 4, 40] {
			let mut bytes = bytes.to_vec();
			bytes[at..at + 4].fill(0xFF);
			assert_eq!(error(Transaction::read(&bytes)), Code::TransactionLength);
		}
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
