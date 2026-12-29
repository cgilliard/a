//! Whether a block is one to take: from its bytes, the chain's tip, and the
//! chain's proof that comes with it. As the reference has it, but for the
//! order: what the chain's proof states is known from the header, so the
//! proof is checked before the state is touched.
//!
//! Cheapest first, and nothing is changed until the last:
//!
//! 1. **The bytes** ([`block_bytes::read`]): what a block is laid out as, no
//!    more than a block may be, and the body the header says.
//! 2. **The header follows the tip** ([`Header::follows`]): it names it and
//!    is one higher; its time is after the middle one of the last eleven
//!    and no more than two hours ahead; and the result it claims meets the
//!    target after the tip. Two hashes.
//! 3. **What it states adds up:** its `statement` is the hash of how far the
//!    chain has come with the block ([`Reach`]): its height, the position
//!    the next output takes, the state it says, and the header before. One
//!    hash.
//! 4. **Its work** ([`Header::worked`]), about 2.4 ms. A block's proof shows
//!    the work of the header before it, not its own.
//! 5. **The chain's proof,** from where the chain begins to the header's
//!    `statement`: about 4 ms.
//! 6. **Applied to the state** ([`State::apply`]), whose root is then to be
//!    the one the header says. All of it, or nothing.
//!
//! A block refused at any of the first five changes nothing, and nothing
//! is kept of it. One that the state refuses after them leaves the state as
//! it was, and is refused too ([`Refused::Change`]): the chain's proof
//! states how far the chain comes, not the body that's to take it there,
//! so whoever mines a block can pair a proof that holds with a body that
//! doesn't do what it says. The body is the header's, so every copy of the
//! block is the same: it's the header that's false, not whoever sent it.
//!
//! A proof is checked once, when its block is taken, and not again: not
//! when a branch is put back, nor when the block is read from the store.
//!
//! Nothing allocates in checking a block, whether it's taken or not.
//!
//! [`State::apply`]: crate::state::State::apply

use crate::block_bytes;
use crate::domain::Hash;
use crate::header::{Header, Invalid};
use crate::name::Ops;
use crate::reach::Reach;
use crate::state::{StateChange, Verified};
use crate::state_tree::Output;
use crate::target::Schedule;
use crate::work::Params;

/// What a network's blocks are held to.
#[derive(Clone, Copy, Debug)]
pub struct Rules {
	/// The hash of how far the chain had come where it begins: where every
	/// chain's proof begins.
	pub begin: Hash,
	/// When the chain began, in seconds: its targets follow from it.
	pub began: u64,
	pub schedule: Schedule,
	pub work: Params,
}

/// The chain's last block, as a block after it is checked against.
#[derive(Clone, Copy, Debug)]
pub struct Tip<'a> {
	pub header: Header,
	/// The times of it and of up to ten headers before it, in any order.
	pub times: &'a [u64],
	/// The position the next output takes: the state's
	/// ([`crate::state::State::next_position`]).
	pub next: u64,
}

/// Why a block isn't taken, before the state is touched.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
	/// Its bytes aren't a block's, or not of the body its header says.
	Unread,
	/// Its header doesn't follow the tip, or its work wasn't done.
	Header(Invalid),
	/// What its header states isn't how far the chain has come with it.
	Statement,
	/// The chain's proof with it isn't one of the chain to it.
	Proof,
	/// What it does to the state isn't what its header says: it spends
	/// what isn't there, or out of order, or the state after it isn't the
	/// one the header says ([`crate::state::State::apply`]).
	Change,
}

/// Whether `error`, from applying a block that was checked, is the block's
/// doing: [`Refused::Change`]. Any other is the node's, as a read or write
/// that failed.
pub fn is_false_change(error: &crate::error::Error) -> bool {
	use crate::error::Code;
	matches!(
		error.code(),
		Code::SpentOutOfOrder
			| Code::OutputMissing(_)
			| Code::StateHashWrong
			| Code::NameOpsTooMany
			| Code::CommitmentMissing
			| Code::NameTwice
			| Code::NameTaken
			| Code::NameNotRegistered
	)
}

/// A block that was checked: its header, and what it does to the state,
/// for [`crate::state::State::apply`].
#[derive(Clone, Copy, Debug)]
pub struct Checked<'a> {
	pub header: Header,
	pub outputs: &'a [Output],
	pub ops: Ops<'a>,
	/// The secrets shown in it, in their order.
	pub secrets: &'a [Hash],
	pub change: Verified<'a>,
}

/// Whether `bytes` are a block to take after `tip`, at the time `now`, by
/// `rules`: checked in the order above, up to the state. `spent` is room for
/// what a block may spend (`state::MAX_CHANGES`). `proof` is given the
/// chain's proof's bytes, where the chain begins and where it is to have
/// come, and says whether they're a proof of that
/// ([`crate::chained::Checking::received`]), so that a step may be taken
/// from it. Nothing allocates.
pub fn check<'a>(
	rules: &Rules,
	tip: &Tip,
	now: u64,
	bytes: &'a [u8],
	spent: &'a mut Vec<u64>,
	proof: impl FnOnce(&[u8], &Hash, &Hash) -> bool,
) -> Result<Checked<'a>, Refused> {
	let block = block_bytes::read(bytes, spent).ok_or(Refused::Unread)?;
	let header = block.header;
	let before = &tip.header;
	let target = (rules.schedule).after(rules.began, before.height, before.time);
	header
		.follows(before, tip.times, now, &target)
		.map_err(Refused::Header)?;
	let reach = Reach {
		height: header.height,
		next: tip.next + block.outputs.len() as u64,
		state: header.state,
		tip: header.before,
	};
	if reach.hash() != header.statement {
		return Err(Refused::Statement);
	}
	if header.worked(&rules.work).is_none() {
		return Err(Refused::Header(Invalid::Work));
	}
	if !proof(block.proof, &rules.begin, &header.statement) {
		return Err(Refused::Proof);
	}
	let change = StateChange {
		spent,
		outputs: block.outputs,
		hash: header.state,
		tip: header.id(),
		ops: block.ops,
		secrets: block.secrets,
	};
	Ok(Checked {
		header,
		outputs: block.outputs,
		ops: block.ops,
		secrets: block.secrets,
		change: Verified::checked(change),
	})
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::block_body::Changes;
	use crate::block_bytes::{body_of, len, write};
	use crate::chained::{Chained, Checking, MAIN, main_nodes};
	use crate::error::Code;
	use crate::header::{AHEAD, MEDIAN};
	use crate::name::{Name, Op, Record};
	use crate::state::{self, MAX_CHANGES};
	use crate::state_tree::tests::{Model, output, state_after};
	use crate::target::Target;
	use crate::test_support::{allocations_during, temp_dir};
	use crate::work;
	use std::fs;

	/// Work that is quick.
	const SMALL: Params = Params {
		steps: 4,
		reads: 2,
		log_items: 6,
		log_most: 8,
		epoch: 10,
		log_cache: 6,
	};

	/// Rules any result meets.
	fn rules() -> Rules {
		Rules {
			begin: [8; 32],
			began: 1_000,
			schedule: Schedule::main(Target::MOST, Target::MOST),
			work: SMALL,
		}
	}

	const NOW: u64 = 1_000_000;
	const TIMES: [u64; MEDIAN] = [
		NOW - 50,
		NOW - 10,
		NOW - 90,
		NOW - 70,
		NOW - 30,
		NOW - 110,
		NOW - 20,
		NOW - 60,
		NOW - 80,
		NOW - 40,
		NOW - 100,
	];

	/// The tip: a header at height 5 (its own fields matter only for its id),
	/// with `next` outputs before.
	fn tip(next: u64) -> Tip<'static> {
		let header = Header {
			height: 5,
			time: NOW - 10,
			state: [3; 32],
			..Header::default()
		};
		Tip {
			header,
			times: &TIMES,
			next,
		}
	}

	/// What a block does that spends `spent`, makes `outputs` and does `ops`.
	fn changes<'a>(spent: &'a [u64], outputs: &'a [Output], ops: Ops<'a>) -> Changes<'a> {
		Changes {
			spent,
			outputs,
			ops,
			secrets: &[],
		}
	}

	/// The header's mix, as its work comes to.
	fn worked(header: Header) -> Header {
		let worked = work::work(&SMALL, header.height, &header.work(), &header.nonce);
		Header {
			mix: worked.mix,
			..header
		}
	}

	/// A block after `tip` that spends `spent` and makes `outputs`, leaving
	/// the state `state`: all as it's to be, but for what `change` makes
	/// of the header before it's worked.
	fn block(
		tip: &Tip,
		(spent, outputs): (&[u64], &[Output]),
		state: Hash,
		change: impl FnOnce(&mut Header),
	) -> Vec<u8> {
		block_of(tip, &changes(spent, outputs, Ops::default()), state, change)
	}

	/// The same, of a block that does `body`.
	fn block_of(
		tip: &Tip,
		body: &Changes,
		state: Hash,
		change: impl FnOnce(&mut Header),
	) -> Vec<u8> {
		let mut header = Header {
			before: tip.header.id(),
			height: tip.header.height + 1,
			time: NOW - 5,
			body: body_of(body),
			state,
			aux: [6; 32],
			nonce: [7; 32],
			..Header::default()
		};
		let reach = Reach {
			height: header.height,
			next: tip.next + body.outputs.len() as u64,
			state,
			tip: header.before,
		};
		header.statement = reach.hash();
		change(&mut header);
		let header = worked(header);
		let mut chained = Chained::of(&main_nodes());
		chained.name = Some(MAIN[1]);
		let mut bytes = Vec::with_capacity(len(body, &chained));
		write(&header, body, &chained, &mut bytes);
		bytes
	}

	/// What a proof given to the check is to be: of the chain from where it
	/// begins to `end`, and the bytes after the block's spends and outputs.
	fn proof_of<'a>(bytes: &'a [u8], end: Hash) -> impl FnOnce(&[u8], &Hash, &Hash) -> bool + 'a {
		move |proof, begin, to| {
			assert!(bytes.ends_with(proof) && !proof.is_empty());
			assert_eq!((begin, to), (&rules().begin, &end));
			true
		}
	}

	/// What's made of a header before it's worked.
	type Change = fn(&mut Header);

	fn refused(tip: &Tip, bytes: &[u8]) -> Refused {
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		check(&rules(), tip, NOW, bytes, &mut spent, |_, _, _| true).unwrap_err()
	}

	#[test]
	fn a_block_taken_and_applied() {
		// Two blocks: the first makes three outputs, and the second spends
		// two of them and makes one. Each is checked, its proof given what
		// it's to be of, and applied: the state is then what its header
		// says.
		let dir = temp_dir("block_check");
		let path = dir.join("state.dat");
		state::create(&path).unwrap();
		let mut state = state::open(&path).unwrap();
		let mut model = Model::new();
		let mut tip = tip(0);
		let mut firsts = Vec::new();
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		let blocks: [(&[u64], &[Output]); 2] = [
			(&[], &[output(1), output(2), output(3)]),
			(&[0, 2], &[output(4)]),
		];
		let mut times = TIMES;
		for (spends, outputs) in blocks {
			for position in spends {
				model.remove(position);
			}
			for (at, made) in outputs.iter().enumerate() {
				model.insert(tip.next + at as u64, *made);
			}
			firsts.push(tip.next);
			let bytes = block(
				&tip,
				(spends, outputs),
				state_after(&model, &firsts),
				|_| {},
			);
			let header = Header::from_bytes(bytes[..236].try_into().unwrap());
			let proof = proof_of(&bytes, header.statement);
			let checked = check(&rules(), &tip, NOW, &bytes, &mut spent, proof).unwrap();
			assert_eq!(checked.header, header);
			assert_eq!(checked.outputs, outputs);
			state.apply(checked.change).unwrap();
			assert_eq!(state.hash(), header.state);
			times[0] = header.time;
			tip = Tip {
				header,
				times: &times,
				next: state.next_position(),
			};
		}
		assert_eq!(tip.next, 4);
		drop(state);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_block_the_state_refuses() {
		// Its header and proof hold, of a state that isn't what the block
		// leaves, or of an output that isn't there, or a name or a
		// commitment: the state, which is to be had, refuses it, and is as
		// it was. It's the block's doing, not the node's.
		let dir = temp_dir("block_check_refused");
		let path = dir.join("state.dat");
		state::create(&path).unwrap();
		let mut state = state::open(&path).unwrap();
		let tip = tip(0);
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		let before = state.hash();
		let record = Record {
			name: Name::new("alice").unwrap(),
			owner: [1; 32],
			value: [2; 32],
			data: [3; 32],
		};
		let (salt, height) = ([4; 32], 1);
		let ops = [
			Op::Update { record },
			Op::Reveal {
				record,
				salt,
				height,
			},
		];
		let ops = ops.map(|op| {
			let mut bytes = Vec::new();
			op.write(&mut bytes);
			bytes
		});
		let [update, reveal] = [0, 1].map(|at: usize| Ops::read(&ops[at], 1).unwrap().0);
		let outputs = [output(1)];
		let refused = [
			(changes(&[], &outputs, Ops::default()), Code::StateHashWrong),
			(changes(&[0], &[], Ops::default()), Code::OutputMissing(0)),
			(changes(&[], &[], update), Code::NameNotRegistered),
			(changes(&[], &[], reveal), Code::CommitmentMissing),
		];
		for (body, code) in refused {
			let bytes = block_of(&tip, &body, [9; 32], |_| {});
			let pass = |_: &[u8], _: &Hash, _: &Hash| true;
			let checked = check(&rules(), &tip, NOW, &bytes, &mut spent, pass).unwrap();
			let error = state.apply(checked.change).unwrap_err();
			assert_eq!(*error.code(), code);
			assert!(is_false_change(&error), "{code:?}");
			assert_eq!((state.hash(), state.next_position()), (before, 0));
		}
		let ours = crate::error::Error::new(Code::PastLastBlock(1));
		assert!(!is_false_change(&ours));
		drop(state);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn what_is_refused_before_the_state() {
		let tip = tip(7);
		let made = [output(1)];
		let body = (&[][..], &made[..]);
		let good = block(&tip, body, [4; 32], |_| {});
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		let header = Header::from_bytes(good[..236].try_into().unwrap());
		let proof = proof_of(&good, header.statement);
		assert!(check(&rules(), &tip, NOW, &good, &mut spent, proof).is_ok());
		// 1. Bytes that aren't a block's, or of another body than the
		// header says.
		assert_eq!(refused(&tip, &good[..100]), Refused::Unread);
		let mut other = good.clone();
		other[236 + 5] ^= 1;
		assert_eq!(refused(&tip, &other), Refused::Unread);
		// 2. A header that doesn't follow the tip.
		let changed = |change: Change| refused(&tip, &block(&tip, body, [4; 32], change));
		let cases: [(Change, Invalid); 4] = [
			(|h| h.before = [1; 32], Invalid::Orphan),
			(|h| h.height = 7, Invalid::Height),
			(|h| h.time = NOW - 60, Invalid::Early),
			(|h| h.time = NOW + AHEAD + 1, Invalid::Late),
		];
		for (change, invalid) in cases {
			assert_eq!(changed(change), Refused::Header(invalid));
		}
		// Just after the middle time, and just within two hours ahead.
		for time in [NOW - 59, NOW + AHEAD] {
			let bytes = block(&tip, body, [4; 32], |h| h.time = time);
			let pass = |_: &[u8], _: &Hash, _: &Hash| true;
			assert!(check(&rules(), &tip, NOW, &bytes, &mut spent, pass).is_ok());
		}
		// A result that doesn't meet a target of 64 bits.
		let hard = Rules {
			schedule: Schedule::main(Target::of_zeros(64), Target::of_zeros(64)),
			..rules()
		};
		let pass = |_: &[u8], _: &Hash, _: &Hash| true;
		let refused_hard = check(&hard, &tip, NOW, &good, &mut spent, pass).unwrap_err();
		assert_eq!(refused_hard, Refused::Header(Invalid::Target));
		// 3. What it states, of another state than it says, or another
		// statement: or of a tip whose next position is another.
		assert_eq!(changed(|h| h.state = [5; 32]), Refused::Statement);
		assert_eq!(changed(|h| h.statement = [0; 32]), Refused::Statement);
		assert_eq!(refused(&Tip { next: 8, ..tip }, &good), Refused::Statement);
		// 4. A mix that isn't what its work comes to.
		let mut other = good.clone();
		other[172] ^= 1;
		assert_eq!(refused(&tip, &other), Refused::Header(Invalid::Work));
		// 5. A proof that isn't one.
		let fail = |_: &[u8], _: &Hash, _: &Hash| false;
		assert_eq!(
			check(&rules(), &tip, NOW, &good, &mut spent, fail).unwrap_err(),
			Refused::Proof
		);
	}

	#[test]
	fn a_proof_that_is_no_chains() {
		// Checked as the node checks it: the proof with the block is of a
		// name in the set, but no proof.
		let nodes = main_nodes();
		let mut checking = Checking::new(&nodes, &MAIN);
		let mut into = Chained::of(&nodes);
		let tip = tip(0);
		let bytes = block(&tip, (&[], &[output(1)]), [4; 32], |_| {});
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		let proof = |proof: &[u8], begin: &Hash, end: &Hash| {
			checking.received(proof, begin, end, &mut into)
		};
		let refused = check(&rules(), &tip, NOW, &bytes, &mut spent, proof).unwrap_err();
		assert_eq!(refused, Refused::Proof);
		assert_eq!(into.name, None);
	}

	#[test]
	fn nothing_allocates() {
		let tip = tip(0);
		let made = [output(1), output(2)];
		let good = block(&tip, (&[], &made), [4; 32], |_| {});
		let other = block(&tip, (&[], &made), [4; 32], |h| h.state = [5; 32]);
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		let pass = |_: &[u8], _: &Hash, _: &Hash| true;
		// The work's cache is made once, the first time.
		assert!(check(&rules(), &tip, NOW, &good, &mut spent, pass).is_ok());
		let n = allocations_during(|| {
			assert!(check(&rules(), &tip, NOW, &good, &mut spent, pass).is_ok());
			assert!(check(&rules(), &tip, NOW, &other, &mut spent, pass).is_err());
			assert!(check(&rules(), &tip, NOW, &good[..9], &mut spent, pass).is_err());
		});
		assert_eq!(n, 0);
	}
}
