//! Policies: outputs that whoever meets their conditions can spend, not one
//! key's owner alone (see `docs/policies.md`). The chain has the conditions;
//! channels, routes and shared wallets are made of them by whoever wants to.
//!
//! # A policy
//!
//! Up to sixteen ways to spend an output ([`Way`]), the leaves of a tree
//! whose root is what the output is paid to: an address as any key's is.
//! Whoever spends it shows one way, and the hashes beside its path to the
//! root ([`Shown`]). The other ways aren't seen.
//!
//! # A way
//!
//! It has each of these at most once, and all it has are to hold:
//!
//! - **keys:** so many of up to 32 sign the transaction;
//! - **a secret:** 32 bytes are shown that SHA-256 makes its lock of, as in
//!   Bitcoin and Lightning, so one secret can open a lock on each chain;
//! - **after:** the block's height is at least this;
//! - **older:** the output was made at least so many blocks before;
//! - **outputs** ([`Outputs`]): the transaction makes just these; or its keys
//!   sign a channel, the number of a state of it and the outputs, in place
//!   of the transaction, and the number is above the way's.
//!
//! # Covered outputs
//!
//! A way that holds the transaction to some outputs **binds** it: they are
//! its first outputs, and the policy is its last spender, with one input. So
//! there's one such input at the most in a transaction, and two can't be
//! spent for the outputs of one.
//!
//! The outputs' hash ([`cover`]) takes them in from the last to the first.
//! So a proof, going through them from the first, holds one hash, of those
//! to come, and it's nothing once they all have.
//!
//! # Channels
//!
//! What a channel's keys sign ([`state_signed`]) says no input: so it holds
//! for any output of the channel, and a later state can be put in place of
//! any earlier one, wherever that is on the chain. It takes in the network,
//! so it's worth nothing on another.

use crate::domain::{self, Domain, Hash};
use crate::logic::EMPTY;
use crate::network::Network;
use crate::scrypt::sha256;
use crate::state_tree::Output;
use crate::transaction::Address;

/// The levels of a policy's tree, and how many ways it has at the most.
pub const LEVELS: usize = 4;
pub const WAYS: usize = 1 << LEVELS;
/// How many keys a way lists at the most.
pub const KEYS: usize = 32;

/// The hash of no outputs, of no keys, and of a way that isn't there.
pub const NOTHING: Hash = EMPTY;

/// What a way is hashed as having, a bit each.
pub(crate) const THESE: u8 = 1;
pub(crate) const CHANNEL: u8 = 2;
pub(crate) const LOCKED: u8 = 4;

/// What a way holds the transaction's outputs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outputs {
	/// Nothing: they're whatever its signers sign.
	Any,
	/// They begin with those of this hash ([`cover`]), and no signature is
	/// needed for them.
	These(Hash),
	/// They begin with those that the way's keys signed as a state of this
	/// channel, numbered above this.
	Channel { channel: Hash, above: u32 },
}

/// A way to spend an output: what has to hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Way<'a> {
	/// How many of `keys` have to sign: none if there are none.
	pub need: u8,
	pub keys: &'a [Address],
	/// What a secret has to hash to ([`lock`]).
	pub lock: Option<Hash>,
	/// The least height of the block.
	pub after: u32,
	/// How many blocks old the output is at the least.
	pub older: u16,
	pub outputs: Outputs,
}

/// The hash of `keys`, taken in one after another; nothing, of none.
pub(crate) fn listed(keys: &[Address]) -> Hash {
	keys.iter().fold(EMPTY, |so_far, key| {
		domain::hash(Domain::WayKeys, &[&so_far, key])
	})
}

/// The lock that `secret` opens.
pub fn lock(secret: &Hash) -> Hash {
	sha256(&[secret])
}

/// The hash of covered outputs: of one whose leaf in the state is `leaf`, and
/// then those of the hash `rest`, which is nothing after the last.
pub fn covered(leaf: &Hash, rest: &Hash) -> Hash {
	domain::hash(Domain::Covered, &[leaf, rest])
}

/// The hash of `outputs`, as a way that binds a transaction to them has it.
pub fn cover(outputs: &[Output]) -> Hash {
	outputs.iter().rev().fold(EMPTY, |rest, output| {
		covered(&domain::hash(Domain::Output, &[output]), &rest)
	})
}

/// What a channel's keys sign for its state of the number `state` to be the
/// outputs of the hash `cover`.
pub fn state_signed(network: &Network, channel: &Hash, state: u32, cover: &Hash) -> Hash {
	let begun = domain::hash(Domain::Transaction, &[&network.nonce]);
	let channel = domain::hash(Domain::Channel, &[&begun, channel]);
	domain::hash_numbered(Domain::ChannelState, state, &[&channel, cover])
}

/// The height of the block that an output was made before, if it's at least
/// `older` blocks old in the block at `height`: so it's at a position below
/// that block's first. `None` if none is so old. (All that can be spent is
/// one block old, so to ask for none or one is the same.)
pub fn made_before(height: u32, older: u16) -> Option<u32> {
	let before = height.checked_sub(u32::from(older).saturating_sub(1));
	before.filter(|before| *before > 0)
}

impl<'a> Way<'a> {
	/// One that anybody can spend by: for the conditions to be added to.
	pub const OPEN: Self = Self {
		need: 0,
		keys: &[],
		lock: None,
		after: 0,
		older: 0,
		outputs: Outputs::Any,
	};

	/// `need` of `keys`.
	pub const fn signed(need: u8, keys: &'a [Address]) -> Self {
		Self {
			need,
			keys,
			..Self::OPEN
		}
	}

	/// Whether it's one: no more keys than it may list, and some of them to
	/// sign, or none listed; and a channel's are signed by some.
	pub fn is_sound(&self) -> bool {
		let count = self.keys.len();
		let keys = match self.need {
			0 => count == 0,
			need => usize::from(need) <= count && count <= KEYS,
		};
		keys && (self.need > 0 || !matches!(self.outputs, Outputs::Channel { .. }))
	}

	/// Whether it holds a transaction to some outputs.
	pub fn binds(&self) -> bool {
		self.outputs != Outputs::Any
	}

	/// The height of the block whose slot says whether an output is as old as
	/// the way asks, for one spent in the block at `height`: none if it asks
	/// for no more than any output is, or if none can be so old yet.
	pub fn aged(&self, height: u32) -> Option<u32> {
		made_before(height, self.older).filter(|_| self.older > 1)
	}

	/// Its hash: a leaf of the policy's tree. Two compressions, and one for
	/// each key.
	pub fn hash(&self) -> Hash {
		let (kind, of, above) = match self.outputs {
			Outputs::Any => (0, EMPTY, 0),
			Outputs::These(cover) => (THESE, cover, 0),
			Outputs::Channel { channel, above } => (CHANNEL, channel, above),
		};
		let locked = self.lock.map_or(0, |_| LOCKED);
		let numbers = [
			u32::from(self.need),
			self.after,
			u32::from(self.older),
			above,
			u32::from(kind | locked),
		];
		domain::hash(
			Domain::Way,
			&[
				&listed(self.keys),
				&self.lock.unwrap_or(EMPTY),
				&of,
				numbers.map(u32::to_le_bytes).as_flattened(),
			],
		)
	}
}

/// The node of a policy's tree over `left` and `right`.
fn node(left: &Hash, right: &Hash) -> Hash {
	domain::hash(Domain::WayNode, &[left, right])
}

/// The root of the tree whose leaf `index` is `way`, with `beside` the hashes
/// beside its path, the lowest first.
pub fn climb(way: &Hash, index: u8, beside: &[Hash; LEVELS]) -> Address {
	(0..)
		.zip(beside)
		.fold(*way, |under, (level, other)| match index >> level & 1 {
			0 => node(&under, other),
			_ => node(other, &under),
		})
}

/// A policy, as whoever makes one or spends from one has it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Policy<'a>(pub &'a [Way<'a>]);

impl Policy<'_> {
	/// Whether it's one: of a way or more, and no more than there may be, and
	/// each of them sound.
	pub fn is_sound(&self) -> bool {
		(1..=WAYS).contains(&self.0.len()) && self.0.iter().all(Way::is_sound)
	}

	/// The hash at `place` of the tree's `level`, the ways' the lowest:
	/// nothing where there's no way.
	fn at(&self, level: usize, place: usize) -> Hash {
		match level {
			0 => self.0.get(place).map_or(EMPTY, Way::hash),
			_ => node(
				&self.at(level - 1, 2 * place),
				&self.at(level - 1, 2 * place + 1),
			),
		}
	}

	/// What an output under it is paid to.
	pub fn address(&self) -> Address {
		self.at(LEVELS, 0)
	}

	/// The hashes beside the path of the way `index`, the lowest first.
	pub fn beside(&self, index: u8) -> [Hash; LEVELS] {
		std::array::from_fn(|level| self.at(level, usize::from(index) >> level ^ 1))
	}
}

/// What whoever spends from a policy shows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shown<'a> {
	/// The way they spend it: its lock, what the secret hashes to; and its
	/// outputs, those the transaction covers.
	pub way: Way<'a>,
	/// Which of the policy's it is, and the hashes beside its path.
	pub index: u8,
	pub beside: &'a [Hash; LEVELS],
	/// Which of its keys sign, a bit each: as many as it needs.
	pub signing: u32,
	pub secret: Option<Hash>,
	/// The number of the channel's state, if it's a channel's.
	pub state: u32,
	/// The hash of the outputs covered: nothing, if it binds none.
	pub cover: Hash,
}

impl<'a> Shown<'a> {
	/// What the outputs it spends are paid to.
	pub fn address(&self) -> Address {
		climb(&self.way.hash(), self.index, self.beside)
	}

	/// The keys that sign.
	pub fn signers(&self) -> impl Iterator<Item = &'a Address> + use<'a> {
		let signing = self.signing;
		let keys = (0..).zip(self.way.keys);
		keys.filter_map(move |(at, key)| (signing >> at & 1 == 1).then_some(key))
	}

	/// Whether as many of the way's keys sign as it needs, and none it doesn't
	/// list.
	pub fn signs_enough(&self) -> bool {
		u64::from(self.signing) >> self.way.keys.len() == 0
			&& self.signing.count_ones() == u32::from(self.way.need)
	}

	/// What they sign, in a transaction of the ID `id`: that, or a state of
	/// their channel.
	pub fn message(&self, network: &Network, id: &Hash) -> Hash {
		match &self.way.outputs {
			Outputs::Channel { channel, .. } => {
				state_signed(network, channel, self.state, &self.cover)
			}
			_ => *id,
		}
	}

	/// What a transaction's signers sign of it, after `hash`: the policy, and
	/// the way with the state's number. A compression each.
	pub(crate) fn signed_after(&self, hash: &Hash, address: &Address) -> Hash {
		let hash = domain::hash(Domain::Policy, &[hash, address]);
		domain::hash_numbered(Domain::WayShown, self.state, &[&hash, &self.way.hash()])
	}
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::block_body::{BlockBody, View};
	use crate::error::{Code, Error};
	use crate::logic::{Broken, Named, Registers};
	use crate::name::{Name, Record};
	use crate::network::{DEV, MAIN};
	use crate::rand::Rng;
	use crate::slots::{self, During, Slot};
	use crate::sphincs::SecretKey;
	use crate::sphincs::tests::Quick;
	use crate::test_support::allocations_during;
	use crate::transaction::{Draft, Input, Transaction, Using, output, sign_state};
	use std::collections::BTreeMap;

	const A: Address = [1; 32];
	const B: Address = [2; 32];
	const C: Address = [3; 32];

	fn hex(hash: &Hash) -> String {
		hash.iter().map(|b| format!("{b:02x}")).collect()
	}

	/// The outputs that the ways of [`example`] bind.
	pub(crate) fn bound() -> [Output; 2] {
		[output(&A, 500, &[6; 16]), output(&B, 5400, &[7; 16])]
	}

	/// A policy with a way of each kind.
	pub(crate) fn example() -> [Way<'static>; 4] {
		[
			Way::signed(2, &[A, B]),
			Way {
				lock: Some(lock(&[9; 32])),
				after: 1000,
				older: 144,
				..Way::signed(1, &[C])
			},
			Way {
				outputs: Outputs::These(cover(&bound())),
				..Way::OPEN
			},
			Way {
				outputs: Outputs::Channel {
					channel: [5; 32],
					above: 7,
				},
				..Way::signed(2, &[A, B])
			},
		]
	}

	/// These are part of the protocol, so they mustn't change. They come from
	/// a separate implementation.
	#[test]
	fn the_hashes_are_as_defined() {
		let ways = example();
		assert_eq!(
			ways.map(|way| hex(&way.hash())),
			[
				"612ef08f6b570f925f7ffd466bba11ceae3c75310226872fd6bf12232cfd6b72",
				"40f60da8e7d3b7c43ccc5c85ef00a5de56b257f1bfc46cb3564874fd4e45093f",
				"b39b25f604173a3c34c04f9119db67695b24fe035fbd7d11630214a66f42decc",
				"c0e7851f4cd760185a64621f347f72823443f6cf7313ae99ebc6b062752f2c59",
			]
		);
		assert_eq!(
			hex(&Policy(&ways).address()),
			"fbd743e18b86826fc43273352db51f22c2ca6305a8deb3332a5285c29d5fdcf8"
		);
		assert_eq!(
			hex(&cover(&bound())),
			"31a88e24680c77235640c5fd574d2bc725f24411f9e69e520dcda8831d51fcd0"
		);
		assert_eq!(
			hex(&state_signed(&DEV, &[5; 32], 0x0102_0304, &cover(&bound()))),
			"6f55a467720f49f3f22a0a0e1f5f8191b8f9fc5e57ad506b5393f72f22d15ce1"
		);
	}

	/// Nothing a way asks can be another without its hash being another.
	#[test]
	fn each_part_of_a_way_is_in_its_hash() {
		let of = |outputs| Way {
			outputs,
			..Way::OPEN
		};
		let channel = |channel, above| of(Outputs::Channel { channel, above });
		let ways = [
			Way::OPEN,
			Way::signed(1, &[A]),
			Way::signed(1, &[B]),
			Way::signed(1, &[A, B]),
			Way::signed(1, &[B, A]),
			Way::signed(2, &[A, B]),
			Way::signed(1, &[A, A]),
			Way::signed(1, &[NOTHING]),
			Way {
				lock: Some(NOTHING),
				..Way::OPEN
			},
			Way {
				lock: Some(A),
				..Way::OPEN
			},
			Way {
				after: 1,
				..Way::OPEN
			},
			Way {
				older: 1,
				..Way::OPEN
			},
			of(Outputs::These(NOTHING)),
			of(Outputs::These(A)),
			channel(NOTHING, 0),
			channel(A, 0),
			channel(A, 1),
		];
		let hashes: Vec<Hash> = ways.iter().map(Way::hash).collect();
		for (at, hash) in hashes.iter().enumerate() {
			assert_eq!(hashes.iter().position(|h| h == hash), Some(at), "{at}");
		}
		// The outputs bound: which, how many and in what order.
		let [one, two] = bound();
		let covers: [&[Output]; 6] = [&[], &[one], &[two], &[one, two], &[two, one], &[one, one]];
		let covers = covers.map(cover);
		assert_eq!(covers[0], NOTHING);
		for (at, hash) in covers.iter().enumerate() {
			assert_eq!(covers.iter().position(|h| h == hash), Some(at), "{at}");
		}
	}

	#[test]
	fn which_ways_and_policies_are_sound() {
		let keys = [A; KEYS + 1];
		let signed = |need, count| Way::signed(need, &keys[..count]).is_sound();
		for (need, count, sound) in [
			(0, 0, true),
			(0, 1, false),
			(1, 0, false),
			(1, 1, true),
			(2, 1, false),
			(1, KEYS, true),
			(KEYS as u8, KEYS, true),
			(33, KEYS, false),
			(1, KEYS + 1, false),
			(33, KEYS + 1, false),
		] {
			assert_eq!(signed(need, count), sound, "{need} of {count}");
		}
		// With no keys, anybody could name a channel's outputs.
		let channel = Outputs::Channel {
			channel: [5; 32],
			above: 0,
		};
		let open = Way {
			outputs: channel,
			..Way::OPEN
		};
		assert!(!open.is_sound());
		let these = Way {
			outputs: Outputs::These(A),
			..Way::OPEN
		};
		assert!(these.is_sound() && these.binds() && open.binds() && !Way::OPEN.binds());
		let ways = [Way::OPEN; WAYS + 1];
		assert!(!Policy(&[]).is_sound());
		assert!(Policy(&ways[..1]).is_sound() && Policy(&ways[..WAYS]).is_sound());
		assert!(!Policy(&ways).is_sound());
		assert!(!Policy(&[Way::OPEN, open]).is_sound());
	}

	/// Each way comes to the policy's address by its own place, and by no
	/// other; nor does another way, or with another hash beside it.
	#[test]
	fn a_way_comes_to_its_policys_address() {
		let mut ways = [Way::OPEN; WAYS];
		for (after, way) in (0..).zip(&mut ways) {
			way.after = after;
		}
		let mut addresses = Vec::new();
		for count in [1, 2, 3, 5, 16] {
			let policy = Policy(&ways[..count]);
			let address = policy.address();
			assert!(!addresses.contains(&address));
			addresses.push(address);
			for index in 0..count as u8 {
				let way = ways[usize::from(index)].hash();
				let beside = policy.beside(index);
				assert_eq!(climb(&way, index, &beside), address);
				for other in (0..WAYS as u8).filter(|other| *other != index) {
					assert_ne!(climb(&way, other, &beside), address);
				}
				assert_ne!(climb(&Way::signed(1, &[A]).hash(), index, &beside), address);
				for level in 0..LEVELS {
					let mut beside = beside;
					beside[level][31] ^= 1;
					assert_ne!(climb(&way, index, &beside), address);
				}
			}
		}
	}

	#[test]
	fn how_old_an_output_is() {
		for (height, older, before) in [
			// Any from an earlier block will do.
			(10, 0, Some(10)),
			(10, 1, Some(10)),
			(10, 2, Some(9)),
			(10, 10, Some(1)),
			// Only the first block's is as old as that: then none.
			(10, 11, None),
			(10, u16::MAX, None),
			(0, 0, None),
			(100_000, u16::MAX, Some(34_466)),
			(u32::MAX, 0, Some(u32::MAX)),
		] {
			assert_eq!(made_before(height, older), before, "{older} at {height}");
		}
	}

	#[test]
	fn who_signs_and_what() {
		let ways = example();
		let beside = Policy(&ways).beside(3);
		let mut shown = Shown {
			way: Way::signed(2, &[A, B, C]),
			index: 0,
			beside: &beside,
			signing: 0b101,
			secret: None,
			state: 0,
			cover: NOTHING,
		};
		assert!(shown.signers().eq([&A, &C]));
		for (signing, enough) in [
			(0b101, true),
			(0b011, true),
			(0b110, true),
			(0b001, false),
			(0b111, false),
			(0, false),
			// A key that isn't there.
			(0b1001, false),
			(1 << 31 | 1, false),
		] {
			shown.signing = signing;
			assert_eq!(shown.signs_enough(), enough, "{signing:b}");
		}
		let all = [A; KEYS];
		shown.way = Way::signed(KEYS as u8, &all);
		shown.signing = u32::MAX;
		assert!(shown.signs_enough() && shown.signers().count() == KEYS);
		// The ID, but of a channel the state: whatever the ID.
		assert_eq!(shown.message(&DEV, &[4; 32]), [4; 32]);
		(shown.way, shown.state, shown.cover) = (ways[3], 8, [6; 32]);
		let state = shown.message(&DEV, &[4; 32]);
		assert_eq!(shown.message(&DEV, &[5; 32]), state);
		let others = [
			state_signed(&MAIN, &[5; 32], 8, &[6; 32]),
			state_signed(&DEV, &[4; 32], 8, &[6; 32]),
			state_signed(&DEV, &[5; 32], 9, &[6; 32]),
			state_signed(&DEV, &[5; 32], 8, &[7; 32]),
		];
		assert_eq!(state_signed(&DEV, &[5; 32], 8, &[6; 32]), state);
		assert!(!others.contains(&state));
		let n = allocations_during(|| {
			assert!(shown.way.is_sound());
			let _ = (shown.address(), shown.message(&DEV, &[4; 32]));
			let _ = (cover(&bound()), Policy(&ways).address(), lock(&[9; 32]));
		});
		assert_eq!(n, 0);
	}

	/// A chain with nothing but its outputs and names: each block's
	/// transactions are held to the body's rules and the logic's, which have
	/// to agree, and the signatures are checked.
	struct Chain {
		unspent: BTreeMap<u64, Output>,
		names: BTreeMap<u128, Record>,
		/// The first position of each block, and of the next; and the slots,
		/// each its height's.
		firsts: Vec<u64>,
		slots: Vec<Slot>,
	}

	impl View for &Chain {
		fn unspent(&mut self, position: u64) -> Result<Option<Output>, Error> {
			Ok(self.unspent.get(&position).copied())
		}

		fn owner(&mut self, place: u128) -> Result<Option<Address>, Error> {
			Ok(self.names.get(&place).map(|record| record.owner))
		}

		fn slot(&mut self, slot: u32) -> Result<Option<Slot>, Error> {
			Ok(self.slots.get(slot as usize).copied())
		}

		fn height(&self) -> u32 {
			self.next()
		}
	}

	#[derive(Debug, PartialEq)]
	enum No {
		Body(Code),
		Logic(Broken),
	}

	impl Chain {
		/// Whose first block made `outputs`.
		fn new(outputs: &[Output]) -> Self {
			Self {
				unspent: (0..).zip(outputs.iter().copied()).collect(),
				names: BTreeMap::new(),
				firsts: vec![0, outputs.len() as u64],
				slots: vec![Slot::begun(0, 0)],
			}
		}

		/// The next block's height.
		fn next(&self) -> u32 {
			self.firsts.len() as u32 - 1
		}

		/// Blocks with nothing in them, up to the one before `height`.
		fn until(&mut self, height: u32) {
			while self.next() < height {
				let first = *self.firsts.last().unwrap();
				self.slots.push(Slot::begun(first, self.next()));
				self.firsts.push(first);
			}
		}

		/// The output at `position`, as an input.
		fn input(&self, position: u64) -> Input {
			Input::of(position, &self.unspent[&position])
		}

		/// The next block, of `draft` alone: where its first output is. If
		/// it's refused, why; by the body and by the logic.
		fn block(&mut self, draft: &Draft) -> Result<u64, [No; 2]> {
			let read = Transaction::read(draft.as_bytes()).unwrap();
			let signed = read.verify_with::<Quick>(&DEV).expect("signed");
			let height = self.next();
			let first = *self.firsts.last().unwrap();
			let mut body = BlockBody::new();
			let added = body.add(&signed, &*self);
			let mut registers = Registers::begin(height, first).unwrap();
			let (mut changes, mut named) = (Vec::new(), Vec::<Named>::new());
			let mut during = During::begin(first, height);
			let done = registers.transaction(
				&DEV,
				&signed,
				|change| changes.push(change),
				|change| named.push(change),
				|place| self.names.get(&place).copied(),
				(&mut during, |slot| self.slots.get(slot as usize).copied()),
			);
			// What isn't there is for whoever keeps the outputs to find.
			let missing = changes.iter().any(|change| {
				let there = self.unspent.get(&change.position);
				let leaf = there.map_or(NOTHING, |o| domain::hash(Domain::Output, &[o]));
				leaf != change.before
			});
			match (added, done) {
				(Ok(()), Ok(())) if !missing => {}
				(Err(e), Ok(())) if missing => {
					let nothing = No::Logic(Broken::NotEarlier);
					return Err([No::Body(e.code().clone()), nothing]);
				}
				(Err(e), Err(broken)) => {
					return Err([No::Body(e.code().clone()), No::Logic(broken)]);
				}
				(added, done) => panic!("{added:?}, but {done:?}"),
			}
			// All of it came as its ID has it: the next could follow.
			assert_eq!(
				(registers.id, registers.body),
				(read.commitment(&DEV), registers.id)
			);
			assert_eq!(registers.head(&DEV, &[0; 32]), Ok(()));
			// The secrets it lists are those the block's slot has the hash of.
			let secrets: Vec<Hash> = crate::block_body::secrets(&read).collect();
			assert_eq!(during.own().secrets, slots::all_shown(&secrets));
			self.slots.push(*during.own());
			for (position, output) in read.spends() {
				assert_eq!(self.unspent.remove(&position), Some(output));
			}
			for (position, output) in (first..).zip(read.outputs()) {
				self.unspent.insert(position, *output);
			}
			for (_, op) in read.updates() {
				let crate::name::Op::Update { record } = op else {
					unreachable!()
				};
				self.names.insert(record.name.place(), record);
			}
			self.firsts.push(first + read.outputs().len() as u64);
			Ok(first)
		}
	}

	fn keys<const N: usize>() -> ([SecretKey<Quick>; N], [Address; N]) {
		let mut rng = Rng::new().unwrap();
		let keys = [(); N].map(|_| SecretKey::generate(&mut rng));
		let addresses = keys.each_ref().map(|key| key.public_key().to_bytes());
		(keys, addresses)
	}

	fn paid(address: &Address, value: u64) -> Output {
		output(address, value, &[0; 16])
	}

	/// How a way of `policy` is used with no more than its keys: all of them.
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

	/// Signed with each of `keys`, which are all to sign.
	fn signed(mut draft: Draft, keys: &[&SecretKey<Quick>]) -> Draft {
		for key in keys {
			assert!(draft.sign(&DEV, key));
		}
		draft
	}

	/// The conditions of time, each to the block: refused in the one before
	/// it holds, by the body and the logic alike, and not in the next.
	#[test]
	fn time_and_age() {
		let ([a, b], [alice, bob]) = keys();
		let keys = [alice, bob];
		let older = |older| Way {
			older,
			..Way::signed(1, &keys[1..])
		};
		let ways = [
			Way {
				after: 20,
				..Way::signed(1, &keys[..1])
			},
			older(5),
			older(2),
			older(1),
			Way::signed(2, &keys),
		];
		let policy = Policy(&ways);
		// Made in block 1: so it's five blocks old in block 6.
		let early = || {
			let body = No::Body(Code::PolicyTooEarly(20));
			[body, No::Logic(Broken::TooEarly)]
		};
		let young = || {
			let body = No::Body(Code::OutputTooYoung(1));
			[body, No::Logic(Broken::TooYoung)]
		};
		type Refused<'a> = Option<&'a dyn Fn() -> [No; 2]>;
		let cases: [(u8, &[&SecretKey<Quick>], u32, Refused); 5] = [
			(0, &[&a], 20, Some(&early)),
			(1, &[&b], 6, Some(&young)),
			(2, &[&b], 3, Some(&young)),
			(3, &[&b], 2, None),
			(4, &[&a, &b], 2, None),
		];
		for (way, keys, opens, refused) in cases {
			let mut chain = Chain::new(&[paid(&alice, 100)]);
			let from = [(alice, chain.input(0))];
			let fund = Draft::new(&from, &[paid(&policy.address(), 100)]).unwrap();
			assert_eq!(chain.block(&signed(fund, &[&a])), Ok(1));
			let inputs = [chain.input(1)];
			let using = [using(policy, way, &inputs)];
			let spend = Draft::with_policies(&[], &using, &[paid(&bob, 100)]);
			let spend = signed(spend.unwrap(), keys);
			if let Some(refused) = refused {
				for height in [2, opens - 1] {
					chain.until(height);
					assert_eq!(chain.block(&spend), Err(refused()), "{way} at {height}");
				}
			}
			chain.until(opens);
			assert_eq!(chain.next(), opens);
			chain.block(&spend).unwrap();
		}
	}

	/// A policy shown for an output that isn't paid to it spends nothing.
	#[test]
	fn anothers_policy_doesnt_open_an_output() {
		let ([a], [alice]) = keys();
		let keys = [alice];
		let (theirs, mine) = ([Way::signed(1, &[B])], [Way::signed(1, &keys)]);
		let mut chain = Chain::new(&[paid(&Policy(&theirs).address(), 100)]);
		let inputs = [chain.input(0)];
		let using = using(Policy(&mine), 0, &inputs);
		let draft = Draft::with_policies(&[], &[using], &[paid(&alice, 100)]).unwrap();
		let [body, _] = chain.block(&signed(draft, &[&a])).unwrap_err();
		assert_eq!(body, No::Body(Code::OutputDiffers(0)));
	}

	/// A name that a policy owns is updated as its ways allow.
	#[test]
	fn a_policy_owns_a_name() {
		let ([a, b], [alice, bob]) = keys();
		let keys = [alice, bob];
		let ways = [Way::signed(2, &keys)];
		let policy = Policy(&ways);
		let mut chain = Chain::new(&[paid(&policy.address(), 100), paid(&alice, 50)]);
		let record = |owner| Record {
			name: Name::new("ours").unwrap(),
			owner,
			value: [5; 32],
			data: [6; 32],
		};
		let place = record(alice).name.place();
		chain.names.insert(place, record(policy.address()));
		let inputs = [chain.input(0)];
		let updates = [record(alice)];
		let ours = Using {
			updates: &updates,
			..using(policy, 0, &inputs)
		};
		let draft = Draft::with_policies(&[], &[ours], &[paid(&bob, 100)]).unwrap();
		let mut other = Chain {
			unspent: chain.unspent.clone(),
			names: [(place, record(bob))].into(),
			firsts: chain.firsts.clone(),
			slots: chain.slots.clone(),
		};
		let draft = signed(draft, &[&a, &b]);
		let not_ours = [No::Body(Code::NameNotOwned), No::Logic(Broken::NotOwned)];
		assert_eq!(other.block(&draft), Err(not_ours));
		chain.block(&draft).unwrap();
		assert_eq!(chain.names[&place].owner, alice);
		// Then it's Alice's.
		let draft = Draft::with_names(
			&[(alice, chain.input(1))],
			&[paid(&bob, 50)],
			&[],
			&[(alice, record(bob))],
		);
		chain.block(&signed(draft.unwrap(), &[&a])).unwrap();
		assert_eq!(chain.names[&place].owner, bob);
	}

	/// How long whoever is cheated has, in blocks.
	const WAIT: u16 = 10;
	const CHANNEL_ID: Hash = [5; 32];

	/// The ways out of a channel whose newest state on the chain is of the
	/// number `state`: both agree; a later state; or after a while, its
	/// settlement, to the outputs of the hash `settled`.
	fn channel_ways<'a>(keys: &'a [Address], state: u32, settled: Option<Hash>) -> Vec<Way<'a>> {
		let mut ways = vec![
			Way::signed(2, keys),
			Way {
				outputs: Outputs::Channel {
					channel: CHANNEL_ID,
					above: state,
				},
				..Way::signed(2, keys)
			},
		];
		ways.extend(settled.map(|settled| Way {
			older: WAIT,
			outputs: Outputs::These(settled),
			..Way::OPEN
		}));
		ways
	}

	/// A channel made of the conditions, as wallets might: opened, paid
	/// through off the chain, cheated with an old state, which the newest
	/// takes the place of, and settled, with a payment on its way to someone
	/// else.
	#[test]
	fn a_channel_from_its_opening_to_its_end() {
		let ([a, b, r], [alice, bob, _router]) = keys();
		let keys = [alice, bob];
		let mut chain = Chain::new(&[paid(&alice, 1000), paid(&alice, 40), paid(&bob, 40)]);
		// Open: the channel's output may be updated by any state above 0.
		let opened = channel_ways(&keys, 0, None);
		let opened = Policy(&opened);
		let open = Draft::new(&[(alice, chain.input(0))], &[paid(&opened.address(), 1000)]);
		let funding = chain.block(&signed(open.unwrap(), &[&a])).unwrap();

		// Each state: what's Alice's, what's Bob's; and in the last, a
		// payment of 100 that's Bob's if he shows a secret, and after block
		// 60 is Alice's again.
		let secret = [7; 32];
		let paying = [
			Way {
				lock: Some(lock(&secret)),
				..Way::signed(1, &keys[1..])
			},
			Way {
				after: 60,
				..Way::signed(1, &keys[..1])
			},
		];
		let paying = Policy(&paying);
		let settlements = [
			vec![paid(&alice, 900), paid(&bob, 100)],
			vec![paid(&alice, 600), paid(&bob, 400)],
			vec![
				paid(&alice, 300),
				paid(&bob, 600),
				paid(&paying.address(), 100),
			],
		];
		// What both hold of each: signed when it was agreed, with no word of
		// what it'd spend.
		let ways: Vec<_> = (1..)
			.zip(&settlements)
			.map(|(state, settled)| channel_ways(&keys, state, Some(cover(settled))))
			.collect();
		let updated: Vec<_> = ways
			.iter()
			.map(|ways| paid(&Policy(ways).address(), 1000))
			.collect();
		let signatures: Vec<_> = (1..)
			.zip(&updated)
			.map(|(state, out)| {
				let cover = cover(&[*out]);
				[&a, &b].map(|key| sign_state(key, &DEV, &CHANNEL_ID, state, &cover))
			})
			.collect();
		// State `state` put on the chain from an output of `policy`, with a
		// fee from `fee`, whose owner takes the change.
		let update = |chain: &Chain, policy, at, state: usize, fee, key: &SecretKey<Quick>| {
			let inputs = [chain.input(at)];
			let using = Using {
				state: state as u32,
				covered: 1,
				..using(policy, 1, &inputs)
			};
			let owner = key.public_key().to_bytes();
			let outputs = [updated[state - 1], paid(&owner, 30)];
			let mut draft =
				Draft::with_policies(&[(owner, chain.input(fee))], &[using], &outputs).unwrap();
			for (address, signature) in keys.iter().zip(&signatures[state - 1]) {
				assert!(draft.put(address, signature));
			}
			assert!(draft.sign(&DEV, key));
			draft
		};
		// Alice puts the first state there, long after it.
		let first = update(&chain, opened, funding, 1, 1, &a);
		let old = chain.block(&first).unwrap();
		// She can't have it settled before Bob has had his time to see it.
		let settle = |chain: &Chain, policy, at, outputs: &[Output]| {
			let inputs = [chain.input(at)];
			let using = Using {
				covered: outputs.len() as u16,
				..using(policy, 2, &inputs)
			};
			Draft::with_policies(&[], &[using], outputs)
		};
		let early = settle(&chain, Policy(&ways[0]), old, &settlements[0]).unwrap();
		let young = || {
			[
				No::Body(Code::OutputTooYoung(old)),
				No::Logic(Broken::TooYoung),
			]
		};
		assert_eq!(chain.block(&early), Err(young()));
		// Nor to other outputs than those agreed.
		let e = settle(&chain, Policy(&ways[0]), old, &settlements[1]).unwrap_err();
		assert_eq!(*e.code(), Code::PolicyMalformed);
		// Bob puts the last in its place: signed for no output in
		// particular, it does for this one.
		chain.until(chain.next() + u32::from(WAIT) - 2);
		assert_eq!(chain.block(&early), Err(young()));
		let last = update(&chain, Policy(&ways[0]), old, 3, 2, &b);
		let newest = chain.block(&last).unwrap();
		// The first is spent, and neither it nor the second can take the
		// last's place.
		chain.until(chain.next() + u32::from(WAIT));
		let gone = chain.block(&early).unwrap_err();
		assert_eq!(gone[0], No::Body(Code::OutputMissing(old)));
		for state in 1..=3 {
			let inputs = [chain.input(newest)];
			let using = Using {
				state,
				covered: 1,
				..using(Policy(&ways[2]), 1, &inputs)
			};
			let outputs = [updated[state as usize - 1]];
			let e = Draft::with_policies(&[], &[using], &outputs).unwrap_err();
			assert_eq!(*e.code(), Code::PolicyMalformed, "{state}");
		}
		// Anybody has it settled then: there's nothing to sign.
		let end = settle(&chain, Policy(&ways[2]), newest, &settlements[2]).unwrap();
		let settled = chain.block(&end).unwrap();
		assert_eq!(chain.unspent[&settled], paid(&alice, 300));
		assert_eq!(chain.unspent[&(settled + 1)], paid(&bob, 600));

		// The payment: Alice's only after block 60, and Bob's by the secret.
		let inputs = [chain.input(settled + 2)];
		let back = Draft::with_policies(&[], &[using(paying, 1, &inputs)], &[paid(&alice, 100)]);
		let back = signed(back.unwrap(), &[&a]);
		let early = [
			No::Body(Code::PolicyTooEarly(60)),
			No::Logic(Broken::TooEarly),
		];
		assert_eq!(chain.block(&back), Err(early));
		let with = |secret| {
			let using = Using {
				secret,
				..using(paying, 0, &inputs)
			};
			Draft::with_policies(&[], &[using], &[paid(&bob, 100)])
		};
		for wrong in [None, Some([8; 32])] {
			assert_eq!(*with(wrong).unwrap_err().code(), Code::PolicyMalformed);
		}
		let claimed = signed(with(Some(secret)).unwrap(), &[&b]);
		assert!(
			!claimed.clone().sign(&DEV, &r),
			"the router is no part of it"
		);
		chain.block(&claimed).unwrap();
		// Whoever sees that has the secret.
		let read = Transaction::read(claimed.as_bytes()).unwrap();
		assert_eq!(read.policies().next().unwrap().0.secret, Some(secret));
	}

	/// Two channels with states of the same outputs: were both to be spent
	/// in one transaction, those would be made once, and the rest be anyone's.
	/// So two that bind outputs can't be in one, whichever way it's tried.
	#[test]
	fn outputs_are_bound_for_one_input() {
		let ways = [Way {
			outputs: Outputs::These(cover(&[paid(&A, 100)])),
			..Way::OPEN
		}];
		let policy = Policy(&ways);
		let chain = Chain::new(&[paid(&policy.address(), 100), paid(&policy.address(), 100)]);
		let inputs = [chain.input(0), chain.input(1)];
		let outputs = [paid(&A, 100), paid(&C, 100)];
		let one = |inputs| Using {
			covered: 1,
			..using(policy, 0, inputs)
		};
		let code = |using: &[Using]| {
			let draft = Draft::with_policies(&[], using, &outputs);
			draft.map(|_| ()).map_err(|e| e.code().clone())
		};
		assert_eq!(code(&[one(&inputs)]), Err(Code::PolicyMalformed));
		let both = [one(&inputs[..1]), one(&inputs[1..])];
		assert_eq!(code(&both), Err(Code::PoliciesOutOfOrder));
		assert_eq!(code(&both[..1]), Ok(()));
		// Nor in the logic, whatever a transaction's bytes could say.
		let mut registers = Registers::begin(1, 2).unwrap();
		let draft = Draft::with_policies(&[], &both[..1], &outputs).unwrap();
		let read = Transaction::read(draft.as_bytes()).unwrap();
		let (shown, _) = read.policies().next().unwrap();
		registers.head(&DEV, &[1; 32]).unwrap();
		let spend = |registers: &mut Registers, at: usize| {
			registers.policy(&DEV, &shown, &inputs[at], |_| None)
		};
		let change = spend(&mut registers, 0).unwrap().change;
		assert_eq!(change.position, 0);
		assert_eq!(spend(&mut registers, 1), Err(Broken::OutOfPlace));
		assert_eq!(registers.input(&inputs[1]), Err(Broken::OutOfPlace));
		registers.covered(&outputs[0], &NOTHING).unwrap();
		assert_eq!(spend(&mut registers, 1), Err(Broken::OutOfPlace));
	}
}
