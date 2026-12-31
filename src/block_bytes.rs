//! A block as it's sent and kept: its header, the positions it spends, the
//! outputs it makes, and the chain's proof with it in. The reference's way
//! of writing one, in the order of its parts.
//!
//! - **The header,** 236 bytes ([`crate::header`]).
//! - **What it spends:** how many positions, in three bytes, and each in six,
//!   rising.
//! - **What it makes:** how many outputs, in two bytes, and each in 56.
//! - **What it does to names:** how many operations, in two bytes, and each
//!   as [`crate::name::Op`] writes it: the commit, then the reveals and then
//!   the updates, each by the name's place.
//! - **The secrets shown in it:** how many, in two bytes, and each in 32, in
//!   the order they were shown ([`crate::policy`]).
//! - **The chain's proof,** all the rest ([`crate::chained::Chained::write`]).
//!
//! Nothing else says where a part begins: the header is of one length, and
//! so is each position and output, and an operation's kind says its. A
//! count is in as few bytes as hold the most a block may have of it:
//! 262,500 positions, 35,795 outputs, 12,210 operations and 49,218 secrets.
//!
//! Numbers are written their lowest byte first. What it spends and makes is
//! at most [`MAX_BODY`] bytes, and the proof is never more than its shape
//! lets it be ([`PROOF_MOST`]): so a block is at most [`MOST`] bytes.
//!
//! # What the header says it does
//!
//! The header's `body` is the hash of what the block spends and what it
//! makes, as the reference has it ([`body_of`]): each a hash that takes in
//! one thing after another, of the two. What it makes is its outputs, then
//! its operations on names, and then the secrets shown in it. A node holds a
//! block's bytes to it before anything is done with them: a body that isn't
//! the header's is no block of that header, and nothing is done to find out
//! more. That the block does what it says, and leaves the state the header
//! says, is for the proof, and for the state as the block is applied.
//!
//! So the list of secrets is all of them, in their order: the state after the
//! block has their hash in the block's slot ([`crate::slots`]), and the proof
//! puts each one shown in it.
//!
//! Nothing allocates as a block is written or read.

use crate::block_body::{Changes, SECRET, SPEND};
use crate::chained::{Chained, PROOF_MOST};
use crate::domain::{self, Domain, Hash};
use crate::header::{self, Header};
use crate::name::{self, Ops};
use crate::state::MAX_BODY;
use crate::state_tree::{OUTPUT, Output};
use crate::transaction;

/// The bytes the counts of the positions spent and of the outputs made are
/// written in: as few as hold the most a block may have.
const SPENT_COUNT: usize = 3;
const MADE_COUNT: usize = 2;
const OPS_COUNT: usize = 2;
const SECRETS_COUNT: usize = 2;
const COUNTS: usize = SPENT_COUNT + MADE_COUNT + OPS_COUNT + SECRETS_COUNT;
const _: () = assert!(MAX_BODY / SPEND < 1 << (8 * SPENT_COUNT));
const _: () = assert!(MAX_BODY / OUTPUT < 1 << (8 * MADE_COUNT));
// A block has one commit at the most, so operations are of 129 bytes or
// more but for one.
const _: () = assert!(1 + MAX_BODY / name::UPDATE_BYTES < 1 << (8 * OPS_COUNT));

const _: () = assert!(MAX_BODY / SECRET < 1 << (8 * SECRETS_COUNT));

/// The most bytes a block may be: its header, the counts, the most it may
/// spend and make, and the most its proof may be.
pub const MOST: usize = header::BYTES + COUNTS + MAX_BODY + PROOF_MOST;

/// What a header says its block does, `body`: the hash of what it spends and
/// of what it makes, each a hash of one thing after another.
pub fn body_of(body: &Changes) -> Hash {
	let Changes {
		spent,
		outputs,
		ops,
		secrets,
	} = body;
	let spends = spent.iter().fold([0; 32], |spends, &position| {
		domain::hash(Domain::Spends, &[&spends, &position.to_le_bytes()[..SPEND]])
	});
	let makes = outputs.iter().fold([0; 32], |makes, output| {
		domain::hash(Domain::Makes, &[&makes, output])
	});
	let makes = ops.each_bytes().fold(makes, |makes, op| {
		let op = domain::hash(Domain::NameOp, &[op]);
		domain::hash(Domain::MakesNamed, &[&makes, &op])
	});
	let makes = secrets.iter().fold(makes, |makes, secret| {
		domain::hash(Domain::MakesShown, &[&makes, secret])
	});
	domain::hash(Domain::Body, &[&spends, &makes])
}

/// How many bytes a block that does `body`, with the chain's proof
/// `chained`, is.
pub fn len(body: &Changes, chained: &Chained) -> usize {
	header::BYTES + COUNTS + body.bytes() + chained.bytes()
}

/// Writes the block of `header` that does `body`, with the chain's proof
/// `chained`, after what `out` has: which is to have room for it ([`len`]).
/// The header is to say what the block does ([`body_of`]), and that to be no
/// more than a block may do: as a block that's been made is. Nothing
/// allocates.
pub fn write(header: &Header, body: &Changes, chained: &Chained, out: &mut Vec<u8>) {
	let Changes {
		spent,
		outputs,
		ops,
		secrets,
	} = body;
	assert!(
		body.bytes() <= MAX_BODY,
		"more than a block may spend and make"
	);
	assert!(
		transaction::check_ops(ops.iter()).is_ok(),
		"operations out of their order"
	);
	assert!(
		spent.windows(2).all(|two| two[0] < two[1]),
		"positions that don't rise"
	);
	assert!(
		spent.iter().all(|&position| position >> (8 * SPEND) == 0),
		"a position past the most there may be"
	);
	assert!(
		header.body == body_of(body),
		"a header that doesn't say what its block does"
	);
	assert!(
		out.capacity() - out.len() >= len(body, chained),
		"no room for the block"
	);
	out.extend_from_slice(&header.to_bytes());
	let count = |count: usize| (count as u32).to_le_bytes();
	out.extend_from_slice(&count(spent.len())[..SPENT_COUNT]);
	for position in *spent {
		out.extend_from_slice(&position.to_le_bytes()[..SPEND]);
	}
	out.extend_from_slice(&count(outputs.len())[..MADE_COUNT]);
	outputs
		.iter()
		.for_each(|output| out.extend_from_slice(output));
	out.extend_from_slice(&count(ops.count())[..OPS_COUNT]);
	out.extend_from_slice(ops.bytes());
	out.extend_from_slice(&count(secrets.len())[..SECRETS_COUNT]);
	secrets
		.iter()
		.for_each(|secret| out.extend_from_slice(secret));
	chained.write(out);
}

/// A block, as its bytes are read: its header, the outputs it makes, its
/// operations on names, the secrets shown in it and the bytes of the chain's
/// proof with it in, where they lie in its bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Block<'a> {
	pub header: Header,
	pub outputs: &'a [Output],
	pub ops: Ops<'a>,
	pub secrets: &'a [Hash],
	/// For [`crate::chained::Checking::received`].
	pub proof: &'a [u8],
}

/// The block that `bytes` are, with the positions it spends into `spent`,
/// which is to have room for as many as a block may spend
/// ([`crate::state::MAX_CHANGES`]). None if they're no block: cut short or
/// with too much, of more than a block may spend and make, of positions
/// that don't rise, of operations not in their order or more commits or
/// reveals than a block may have, or a name twice, of more proof than a
/// proof may be, or of a body other than its header says. What's in `spent`
/// is then no block's. Nothing allocates.
pub fn read<'a>(bytes: &'a [u8], spent: &mut Vec<u64>) -> Option<Block<'a>> {
	spent.clear();
	if bytes.len() > MOST {
		return None;
	}
	let (header, rest) = bytes.split_first_chunk::<{ header::BYTES }>()?;
	let header = Header::from_bytes(header);
	// How many of `each` bytes follow, and they: no more than the body may
	// be, with what came before.
	let mut body = 0;
	let count = |rest: &'a [u8], counted: usize| -> Option<(usize, &'a [u8])> {
		let (count, rest) = rest.split_at_checked(counted)?;
		let mut whole = [0; 4];
		whole[..counted].copy_from_slice(count);
		Some((u32::from_le_bytes(whole) as usize, rest))
	};
	let run = |body: &mut usize, rest: &'a [u8], (counted, each): (usize, usize)| {
		let (count, rest) = count(rest, counted)?;
		*body += count * each;
		(*body <= MAX_BODY).then_some(())?;
		rest.split_at_checked(count * each)
	};
	let (positions, rest) = run(&mut body, rest, (SPENT_COUNT, SPEND))?;
	let (made, rest) = run(&mut body, rest, (MADE_COUNT, OUTPUT))?;
	let (ops_count, rest) = count(rest, OPS_COUNT)?;
	// Each is read only as far as the body's most.
	let room = &rest[..rest.len().min(MAX_BODY - body)];
	let (ops, _) = Ops::read(room, ops_count as u64)?;
	body += ops.bytes().len();
	let (shown, proof) = run(
		&mut body,
		&rest[ops.bytes().len()..],
		(SECRETS_COUNT, SECRET),
	)?;
	transaction::check_ops(ops.iter()).ok()?;
	assert!(
		spent.capacity() >= positions.len() / SPEND,
		"no room for what a block may spend"
	);
	for position in positions.as_chunks::<SPEND>().0 {
		let mut whole = [0; 8];
		whole[..SPEND].copy_from_slice(position);
		let position = u64::from_le_bytes(whole);
		if spent.last().is_some_and(|&last| last >= position) {
			spent.clear();
			return None;
		}
		spent.push(position);
	}
	let outputs = made.as_chunks::<OUTPUT>().0;
	let secrets = shown.as_chunks::<SECRET>().0;
	let body = Changes {
		spent,
		outputs,
		ops,
		secrets,
	};
	if proof.len() > PROOF_MOST || header.body != body_of(&body) {
		spent.clear();
		return None;
	}
	Some(Block {
		header,
		outputs,
		ops,
		secrets,
		proof,
	})
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::chained::main_nodes;
	use crate::state::MAX_CHANGES;
	use crate::test_support::{FuzzRng, allocations_during};

	/// What a block does that spends `spent`, makes `outputs` and does `ops`.
	pub(crate) fn changes<'a>(
		spent: &'a [u64],
		outputs: &'a [Output],
		ops: Ops<'a>,
	) -> Changes<'a> {
		Changes {
			spent,
			outputs,
			ops,
			secrets: &[],
		}
	}

	/// A chain's proof to write: of the main network's shape, all zeros.
	fn chained() -> Chained {
		let mut chained = Chained::of(&main_nodes());
		chained.name = Some([3; 32]);
		chained
	}

	/// The bytes of the block that does `body`, of a header that says so.
	fn whole(body: &Changes) -> Vec<u8> {
		let header = Header {
			body: body_of(body),
			..header_of(&[], &[])
		};
		let chained = chained();
		let mut bytes = Vec::with_capacity(len(body, &chained));
		write(&header, body, &chained, &mut bytes);
		assert_eq!(bytes.len(), len(body, &chained));
		bytes
	}

	/// A header that says it's of a block that spends `spent` and makes
	/// `outputs`.
	fn header_of(spent: &[u64], outputs: &[Output]) -> Header {
		Header {
			height: 7,
			time: 1_700_000_000,
			body: body_of(&changes(spent, outputs, Ops::default())),
			state: [4; 32],
			..Header::default()
		}
	}

	fn written(spent: &[u64], outputs: &[Output], chained: &Chained) -> Vec<u8> {
		let mut bytes = Vec::with_capacity(len(&changes(spent, outputs, Ops::default()), chained));
		write(
			&header_of(spent, outputs),
			&changes(spent, outputs, Ops::default()),
			chained,
			&mut bytes,
		);
		bytes
	}

	fn room() -> Vec<u64> {
		Vec::with_capacity(MAX_CHANGES)
	}

	#[test]
	fn a_block_is_read_as_it_was_written() {
		let chained = chained();
		let mut proof = Vec::with_capacity(chained.bytes());
		chained.write(&mut proof);
		let outputs: Vec<Output> = (0..3u8).map(|at| [at; OUTPUT]).collect();
		let mut spent = room();
		for spends in [&[][..], &[0], &[5, 9, (1 << 48) - 1]] {
			for outputs in [&[][..], &outputs[..1], &outputs] {
				let bytes = written(spends, outputs, &chained);
				assert_eq!(
					bytes.len(),
					len(&changes(spends, outputs, Ops::default()), &chained)
				);
				let block = read(&bytes, &mut spent).unwrap();
				assert_eq!(block.header, header_of(spends, outputs));
				assert_eq!((&spent[..], block.outputs), (spends, outputs));
				assert_eq!(block.proof, proof);
				// Nine bytes say where each part begins: the counts.
				let parts = header::BYTES + SPEND * spends.len() + OUTPUT * outputs.len();
				assert_eq!(bytes.len(), parts + 9 + proof.len());
			}
		}
		// The most a block may be: the header, the counts, the body's most
		// and the proof's.
		assert_eq!(MOST, 236 + 9 + 1_575_000 + 440_746);
	}

	fn record(name: &str) -> name::Record {
		name::Record {
			name: name::Name::new(name).unwrap(),
			owner: [1; 32],
			value: [2; 32],
			data: [3; 32],
		}
	}

	/// A commit, a reveal of "alice", and updates of "bob" and "carol",
	/// in their order; and their bytes.
	fn some_ops() -> (Vec<name::Op>, Vec<u8>) {
		let mut ops = vec![
			name::Op::Commit {
				commitment: [4; 32],
			},
			name::Op::Reveal {
				record: record("alice"),
				salt: [5; 32],
				height: 6,
			},
			name::Op::Update {
				record: record("bob"),
			},
			name::Op::Update {
				record: record("carol"),
			},
		];
		ops.sort_by_key(transaction::op_order);
		let mut bytes = Vec::new();
		ops.iter().for_each(|op| op.write(&mut bytes));
		(ops, bytes)
	}

	fn ops_of(bytes: &[u8], count: usize) -> Ops<'_> {
		Ops::read(bytes, count as u64).unwrap().0
	}

	/// A block's operations on names are after its outputs, and read as
	/// written; the header's body takes them in, each and in its order.
	#[test]
	fn a_block_with_operations_on_names() {
		let chained = chained();
		let (list, bytes) = some_ops();
		let ops = ops_of(&bytes, list.len());
		let (spends, outputs) = ([5, 9], [[1; OUTPUT]]);
		let header = Header {
			body: body_of(&changes(&spends, &outputs, ops)),
			..header_of(&spends, &outputs)
		};
		let mut block = Vec::with_capacity(len(&changes(&spends, &outputs, ops), &chained));
		write(
			&header,
			&changes(&spends, &outputs, ops),
			&chained,
			&mut block,
		);
		assert_eq!(
			block.len(),
			len(&changes(&spends, &outputs, Ops::default()), &chained) + bytes.len()
		);
		let mut spent = room();
		let read = read(&block, &mut spent).unwrap();
		assert_eq!(
			(read.header, read.outputs, read.ops),
			(header, &outputs[..], ops)
		);
		assert!(read.ops.iter().eq(list.iter().copied()));
		// Each operation, and their order, is in the body.
		let none = body_of(&changes(&spends, &outputs, Ops::default()));
		let fewer = ops_of(&bytes, list.len() - 1);
		assert!(![none, body_of(&changes(&spends, &outputs, fewer))].contains(&header.body));
		let mut swapped = Vec::new();
		[list[0], list[2], list[1], list[3]]
			.iter()
			.for_each(|op| op.write(&mut swapped));
		let other = body_of(&changes(&spends, &outputs, ops_of(&swapped, 4)));
		assert_ne!(other, header.body);
	}

	/// The secrets shown are listed after the operations, and read as written:
	/// one of them left out, one more, one twice or two the other way round
	/// is another body than the header's.
	#[test]
	fn a_block_with_secrets_shown() {
		let (list, bytes) = some_ops();
		let ops = ops_of(&bytes, list.len());
		let secrets = [[7; 32], [8; 32], [7; 32]];
		let body = Changes {
			secrets: &secrets,
			..changes(&[5, 9], &[[1; OUTPUT]], ops)
		};
		let block = whole(&body);
		let without = len(&changes(&[5, 9], &[[1; OUTPUT]], ops), &chained());
		assert_eq!(block.len(), without + 3 * 32);
		let mut spent = room();
		let got = read(&block, &mut spent).unwrap();
		assert_eq!((got.ops, got.secrets), (ops, &secrets[..]));
		assert_eq!((got.outputs, &spent[..]), (body.outputs, body.spent));
		// Any other list is another body, and so no block of the header.
		let others: [&[Hash]; 6] = [
			&[],
			&secrets[..2],
			&secrets[1..],
			&[[8; 32], [7; 32], [7; 32]],
			&[[7; 32], [8; 32], [7; 32], [7; 32]],
			&[[7; 32], [8; 32], [9; 32]],
		];
		for secrets in others {
			let other = Changes { secrets, ..body };
			assert_ne!(body_of(&other), body_of(&body));
			let mut other = whole(&other);
			assert!(read(&other, &mut spent).is_some());
			other[..header::BYTES].copy_from_slice(&block[..header::BYTES]);
			assert!(read(&other, &mut spent).is_none());
			assert!(spent.is_empty());
		}
		// A block of nothing but secrets isn't one of an output or an
		// operation of the same bytes, nor cut short.
		let alone = Changes {
			secrets: &secrets,
			..Changes::default()
		};
		assert_ne!(body_of(&alone), body_of(&Changes::default()));
		let alone = whole(&alone);
		let to = header::BYTES + 9 + 3 * 32;
		for cut in header::BYTES..to {
			assert!(read(&alone[..cut], &mut spent).is_none(), "{cut}");
		}
		assert!(read(&alone[..to], &mut spent).is_some());
	}

	/// The secrets count with the rest of the body: as many as it may hold,
	/// and none over.
	#[test]
	fn no_more_secrets_than_a_body_may_hold() {
		let secrets = vec![[3; 32]; MAX_BODY / SECRET];
		assert_eq!(secrets.len(), 49_218);
		// What's left of the body, 24 bytes, is four positions.
		let body = Changes {
			secrets: &secrets,
			..changes(&[1, 2, 3, 4], &[], Ops::default())
		};
		assert_eq!(body.bytes(), MAX_BODY);
		let bytes = whole(&body);
		let mut spent = room();
		assert_eq!(read(&bytes, &mut spent).unwrap().secrets.len(), 49_218);
		// With one position more it's too much, though its header says so.
		let over = Changes {
			spent: &[1, 2, 3, 4, 5],
			..body
		};
		let header = Header {
			body: body_of(&over),
			..header_of(&[], &[])
		};
		let mut more = bytes.clone();
		more[..header::BYTES].copy_from_slice(&header.to_bytes());
		more[header::BYTES] = 5;
		let at = header::BYTES + 3 + 4 * SPEND;
		more.splice(at..at, [5, 0, 0, 0, 0, 0]);
		assert!(read(&more, &mut spent).is_none());
	}

	/// Operations not in their order, or of a name twice, or more commits
	/// than a block may have, are no block's, though the header says them.
	#[test]
	fn operations_that_are_no_blocks() {
		let chained = chained();
		let (list, _) = some_ops();
		let twice = [list[0], list[2], list[2]];
		let swapped = [list[0], list[2], list[1]];
		let commits = [list[0], list[0]];
		let mut spent = room();
		for ops in [&twice[..], &swapped, &commits] {
			let mut bytes = Vec::new();
			ops.iter().for_each(|op| op.write(&mut bytes));
			let ops = ops_of(&bytes, ops.len());
			let header = Header {
				body: body_of(&changes(&[], &[], ops)),
				..header_of(&[], &[])
			};
			let mut block = Vec::with_capacity(MOST);
			block.extend_from_slice(&header.to_bytes());
			block.extend_from_slice(&[0; 5]);
			block.extend_from_slice(&(ops.count() as u16).to_le_bytes());
			block.extend_from_slice(ops.bytes());
			block.extend_from_slice(&[0; 2]);
			chained.write(&mut block);
			assert!(read(&block, &mut spent).is_none());
		}
	}

	#[test]
	#[should_panic(expected = "operations out of their order")]
	fn operations_written_out_of_order() {
		let (list, _) = some_ops();
		let mut bytes = Vec::new();
		[list[1], list[0]]
			.iter()
			.for_each(|op| op.write(&mut bytes));
		let ops = ops_of(&bytes, 2);
		let header = Header {
			body: body_of(&changes(&[], &[], ops)),
			..header_of(&[], &[])
		};
		write(
			&header,
			&changes(&[], &[], ops),
			&chained(),
			&mut Vec::with_capacity(MOST),
		);
	}

	#[test]
	fn the_body_a_header_says() {
		// Of what's spent, and what's made, and the order of each: none is
		// another's.
		let (a, b) = ([1; OUTPUT], [2; OUTPUT]);
		let bodies = [
			body_of(&changes(&[], &[], Ops::default())),
			body_of(&changes(&[1], &[], Ops::default())),
			body_of(&changes(&[2], &[], Ops::default())),
			body_of(&changes(&[1, 2], &[], Ops::default())),
			body_of(&changes(&[], &[a], Ops::default())),
			body_of(&changes(&[], &[a, b], Ops::default())),
			body_of(&changes(&[], &[b, a], Ops::default())),
			body_of(&changes(&[1], &[a], Ops::default())),
		];
		for (at, body) in bodies.iter().enumerate() {
			assert!(bodies[..at].iter().all(|other| other != body), "{at}");
		}
	}

	#[test]
	fn bytes_that_are_no_block() {
		let chained = chained();
		let (spends, outputs) = ([5, 9], [[1; OUTPUT]]);
		let bytes = written(&spends, &outputs, &chained);
		let mut spent = room();
		// Cut short before the proof: the proof is all the rest, and a proof
		// cut short is no proof that's taken.
		// (Less the counts of the operations and of the secrets, which are
		// none.)
		let made_to = header::BYTES + 5 + 2 * SPEND + OUTPUT;
		let proof_at = made_to + 4;
		for len in 0..proof_at {
			assert!(read(&bytes[..len], &mut spent).is_none(), "{len} bytes");
		}
		assert!(read(&bytes[..proof_at], &mut spent).is_some());
		// Of another body than the header says: a position or an output
		// other, or a count.
		for at in [header::BYTES + 3, header::BYTES + 3 + SPEND, made_to - 1] {
			let mut other = bytes.clone();
			other[at] ^= 1;
			assert!(read(&other, &mut spent).is_none(), "{at}");
			assert!(spent.is_empty());
		}
		let mut other = bytes.clone();
		other[header::BYTES] = 1;
		assert!(read(&other, &mut spent).is_none());
		// Positions that don't rise, though the header says so.
		for spends in [[9, 5], [5, 5]] {
			let mut other = bytes.clone();
			let header = header_of(&spends, &outputs);
			other[..header::BYTES].copy_from_slice(&header.to_bytes());
			for (at, position) in spends.iter().enumerate() {
				let from = header::BYTES + 3 + SPEND * at;
				other[from..from + SPEND].copy_from_slice(&position.to_le_bytes()[..SPEND]);
			}
			assert!(read(&other, &mut spent).is_none());
			assert!(spent.is_empty());
		}
		// More proof than a proof may be, or more bytes than a block.
		let mut longer = bytes.clone();
		longer.resize(proof_at + PROOF_MOST + 1, 0);
		assert!(read(&longer, &mut spent).is_none());
		assert!(read(&vec![0; MOST + 1], &mut spent).is_none());
	}

	#[test]
	fn no_more_than_a_body_may_be() {
		// As many positions as a body may hold, and nothing made: a block.
		// With one output more, or one position more, there's none, though
		// the bytes are all there.
		let chained = chained();
		let all: Vec<u64> = (0..MAX_CHANGES as u64).collect();
		let mut spent = room();
		let bytes = written(&all, &[], &chained);
		assert!(read(&bytes, &mut spent).unwrap().outputs.is_empty());
		assert_eq!(spent.len(), MAX_CHANGES);
		let at = header::BYTES + 3 + SPEND * MAX_CHANGES;
		let mut more = bytes.clone();
		more[at..at + 2].copy_from_slice(&1u16.to_le_bytes());
		more.splice(at + 2..at + 2, [7; OUTPUT]);
		assert!(read(&more, &mut spent).is_none());
		let mut more = bytes.clone();
		more[header::BYTES..header::BYTES + 3]
			.copy_from_slice(&(MAX_CHANGES as u32 + 1).to_le_bytes()[..3]);
		more.splice(at..at, [0xff; SPEND]);
		assert!(read(&more, &mut spent).is_none());
		// And as many outputs as a body may hold.
		let outputs = vec![[1; OUTPUT]; MAX_BODY / OUTPUT];
		let bytes = written(&[], &outputs, &chained);
		assert_eq!(read(&bytes, &mut spent).unwrap().outputs.len(), 28_125);
	}

	#[test]
	fn nothing_allocates() {
		let chained = chained();
		let (spends, outputs) = ([5, 9], [[1; OUTPUT]]);
		let header = header_of(&spends, &outputs);
		let mut bytes =
			Vec::with_capacity(len(&changes(&spends, &outputs, Ops::default()), &chained));
		let n = allocations_during(|| {
			write(
				&header,
				&changes(&spends, &outputs, Ops::default()),
				&chained,
				&mut bytes,
			)
		});
		assert_eq!(n, 0);
		let mut spent = room();
		assert_eq!(
			allocations_during(|| assert!(read(&bytes, &mut spent).is_some())),
			0
		);
		assert_eq!(
			allocations_during(|| assert!(read(&bytes[..9], &mut spent).is_none())),
			0
		);
	}

	#[test]
	fn nearly_a_block() {
		// Bytes a block's, with a bit turned, a byte more or less, or cut:
		// nothing brings the reader to a stop, and what's read is written
		// as the bytes it was read from.
		let bytes = whole(&Changes {
			secrets: &[[3; 32], [4; 32]],
			..changes(&[5, 9, 11], &[[1; OUTPUT], [2; OUTPUT]], Ops::default())
		});
		let mut spent = room();
		let mut rng = FuzzRng::new(0xb10c);
		for _ in 0..2000 {
			let mut other = bytes.clone();
			let at = rng.below(other.len());
			match rng.below(4) {
				0 => other[at] ^= 1 << rng.below(8),
				1 => other.truncate(at),
				2 => other.insert(at, rng.next() as u8),
				_ => drop(other.remove(at)),
			}
			if let Some(block) = read(&other, &mut spent) {
				let mut again = Vec::with_capacity(other.len());
				again.extend_from_slice(&block.header.to_bytes());
				again.extend_from_slice(&(spent.len() as u32).to_le_bytes()[..3]);
				spent
					.iter()
					.for_each(|p| again.extend_from_slice(&p.to_le_bytes()[..SPEND]));
				again.extend_from_slice(&(block.outputs.len() as u16).to_le_bytes());
				block
					.outputs
					.iter()
					.for_each(|o| again.extend_from_slice(o));
				again.extend_from_slice(&(block.ops.count() as u16).to_le_bytes());
				again.extend_from_slice(block.ops.bytes());
				again.extend_from_slice(&(block.secrets.len() as u16).to_le_bytes());
				again.extend(block.secrets.iter().flatten());
				again.extend_from_slice(block.proof);
				assert_eq!(again, other);
			}
		}
	}

	#[test]
	#[should_panic(expected = "positions that don't rise")]
	fn positions_written_that_dont_rise() {
		let chained = chained();
		let mut bytes = Vec::with_capacity(MOST);
		write(
			&header_of(&[5, 5], &[]),
			&changes(&[5, 5], &[], Ops::default()),
			&chained,
			&mut bytes,
		);
	}

	#[test]
	#[should_panic(expected = "a header that doesn't say what its block does")]
	fn a_header_of_another_body() {
		let chained = chained();
		let mut bytes = Vec::with_capacity(MOST);
		write(
			&header_of(&[5], &[]),
			&changes(&[6], &[], Ops::default()),
			&chained,
			&mut bytes,
		);
	}

	#[test]
	#[should_panic(expected = "a position past the most there may be")]
	fn a_position_past_the_most() {
		let chained = chained();
		let mut bytes = Vec::with_capacity(MOST);
		write(
			&header_of(&[1 << 48], &[]),
			&changes(&[1 << 48], &[], Ops::default()),
			&chained,
			&mut bytes,
		);
	}

	#[test]
	#[should_panic(expected = "more than a block may spend and make")]
	fn more_than_a_block_may_be() {
		let chained = chained();
		let all: Vec<u64> = (0..MAX_CHANGES as u64 + 1).collect();
		write(
			&header_of(&all, &[]),
			&changes(&all, &[], Ops::default()),
			&chained,
			&mut Vec::new(),
		);
	}

	#[test]
	#[should_panic(expected = "no room for the block")]
	fn no_room_for_the_block() {
		write(
			&header_of(&[], &[]),
			&changes(&[], &[], Ops::default()),
			&chained(),
			&mut Vec::new(),
		);
	}

	#[test]
	#[should_panic(expected = "no room for what a block may spend")]
	fn no_room_for_what_is_spent() {
		let bytes = written(&[5], &[], &chained());
		read(&bytes, &mut Vec::new());
	}
}
