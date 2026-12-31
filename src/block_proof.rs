//! A block's proof, as it's gathered: every table of it, from the block's
//! transactions, the state they change, and the header before the block's.
//!
//! # Leaves
//!
//! A leaf is a proof of some tables: sixteen at the most, as a proof can be
//! of ([`crate::argument`]). There are three sorts.
//!
//! **The root's** is a block's first, and for a small block all of it:
//!
//! - the root ([`crate::block`]), which states how far the chain had come
//!   and has come with the block;
//! - the hashing ([`crate::compression`]), of all that every table asks;
//! - the signatures' climbs, their WOTS+ keys and the signatures
//!   themselves ([`crate::climb`], [`crate::wots`], [`crate::signed`]);
//! - the items, a table of each kind but names' and policies'
//!   ([`crate::items`]);
//! - the changes of the state's outputs, all of a leaf's together
//!   ([`crate::shared`]), and of its blocks' slots, for the block's own
//!   ([`crate::change`]);
//! - the work of the header before: the text, the cache, the items, the
//!   steps and the mixing ([`crate::worked`]).
//!
//! **One ahead** is of transactions, and of no block: anybody can make it as
//! soon as they have the transactions ([`crate::ahead`]). It has the hashing,
//! the signatures and the items; the list of what they do ([`crate::list`]),
//! with the lowest levels of the ways up from what they spend, as many as
//! whoever makes it chooses ([`crate::coin_climb`], [`Ways::climb`]); and
//! either the operations on names, a table of each kind, or the policies that
//! are spent from, the outputs they bind, their ways' keys
//! ([`crate::items::policies`]) and the locks of the secrets they show
//! ([`crate::locks`]).
//!
//! **A state's** does to the state what's on a list ([`crate::part`],
//! [`crate::doing`]): the hashing, the list, what's done of coins and of names
//! and slots, and the changes of the outputs, the slots and the names.
//!
//! # A block's leaves
//!
//! A block may have any number of transactions, of any shape: its bytes are
//! its only limit. The root's leaf has the first of them, as many whole ones
//! as it has room for ([`ROOT_ROOM`]), of payments only. The rest go in leaves
//! ahead, cut wherever one is full, within a transaction too, and what each
//! lists is done in a state's leaf. Which room each is of is the prover's to
//! choose: every leaf of every room is held to the same rules, and a chain's
//! proof names each shape ([`crate::node`]). So is how many leaves ahead a
//! state's takes: any run of them, joined ([`crate::chained`]).
//!
//! # Gathering
//!
//! [`Proving::begin`] from how far the chain had come, with the header
//! before the block's; then each of the block's transactions, in the block's
//! order ([`Proving::transaction`]); then its reward ([`Proving::reward`]);
//! then [`Proving::end`]. Each leaf is given to be proven once it's gathered
//! ([`Full`]), as the next takes its room. This is the serial way, which our
//! own miner goes: a leaf ahead, then what it does, then the next.
//!
//! Each change of the state is given its path, the nodes beside its way up, by
//! whoever has the state ([`Ways`]): as the state is when the change is made,
//! after those before it.
//!
//! What a refused transaction leaves gathered is of no use: the block
//! isn't one. Nor is a proof of one whose header before isn't the chain's.
//!
//! # Each sort by itself
//!
//! Whoever proves transactions before they know the block gathers the leaves
//! ahead alone ([`Proving::begin_ahead`], [`Proving::end_ahead`]). Nothing of
//! the state is asked but what an operation or a policy has to show: the
//! record a name has, and the first position of an earlier block; and what's
//! beside a coin, if its lowest levels are to be climbed. And once the
//! block is known, a state's leaf alone, of any list
//! ([`Proving::begin_state`], [`Proving::entry`], [`Proving::end_state`]). They
//! need room for only those ([`Rooms`]).
//!
//! # Memory
//!
//! The circuits and the programs are made once ([`Circuits::new`]), and
//! so is the room of a proving ([`Proving::with_rooms`]): for so many of each
//! thing, and every table's words at their most. After that, nothing
//! allocates.

use crate::ahead::{self, Ahead};
use crate::argument::TABLES_MOST;
use crate::block::{self, Given, Root};
use crate::change::{self, Changes};
use crate::circuit::{Circuit, Table};
use crate::climb::{self, Climbs};
use crate::coin_climb;
use crate::compression::{self, Compressions};
use crate::doing::{self, Doing};
use crate::domain::Hash;
use crate::header::Header;
use crate::items::policies::{self, Keys};
use crate::items::{self, Items, KINDS, Kind, To};
use crate::list::{self, Entry, List};
use crate::locks::{self, Locks};
use crate::logic::{Broken, Change, EMPTY, Named, Of as Tree, Registers};
use crate::name::{self, Op, Record};
use crate::network::Network;
use crate::part;
use crate::policy::{self, Shown};
use crate::reach::{Reach, Trees, Within};
use crate::shared::{self, LEVELS, Shared};
use crate::signed::{self, Asked, Signatures};
use crate::slots::{self, During, SLOTS_HEIGHT, Slot};
use crate::sphincs::SIGNATURE_SIZE;
use crate::state_tree::Output;
use crate::transaction::{INPUT, Signed, Transaction};
use crate::work::{self, MIX, Params, WINDOWS};
use crate::worked::{self, Of, TEXT_ROW, Work};
use crate::wots::{self, Wots};

/// How many tables a block's proofs are of, and which each is.
pub const TABLES: usize = 32;
pub mod table {
	pub const ROOT: usize = 0;
	pub const COMPRESSION: usize = 1;
	pub const CLIMB: usize = 2;
	pub const WOTS: usize = 3;
	pub const SIGNED: usize = 4;
	/// The items' of the root's leaf, a kind each, in
	/// [`crate::items::KINDS`]'s order.
	pub const ITEMS: usize = 5;
	pub const CHANGE: usize = 9;
	pub const SLOTS: usize = 10;
	pub const TEXT: usize = 11;
	pub const CACHE: usize = 12;
	pub const WORK_ITEMS: usize = 13;
	pub const STEPS: usize = 14;
	pub const MIXING: usize = 15;
	pub const NAMES: usize = 16;
	/// The keys of policies' ways, and the locks of the secrets they show.
	pub const WAY_KEYS: usize = 17;
	pub const LOCKS: usize = 18;
	/// The items' of a leaf ahead, a kind each, in [`crate::items::Kind`]'s
	/// order; and the list.
	pub const AHEAD: usize = 19;
	pub const LIST: usize = 28;
	/// What a list does, in [`crate::doing::Kind`]'s order: coins, and names
	/// and slots.
	pub const COINS: usize = 29;
	pub const NAMED: usize = 30;
	/// The lowest levels climbed from the coins that a leaf ahead spends.
	pub const COIN_CLIMB: usize = 31;
}

/// Which tables a leaf is of, in its order: the root's; one ahead, with
/// operations on names or with policies; and a state's.
pub const ROOT_TABLES: [usize; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
pub const AHEAD_TABLES: [usize; 14] = [0, 1, 2, 3, 4, 19, 20, 21, 22, 28, 31, 23, 24, 25];
pub const AHEAD_POLICY_TABLES: [usize; 15] =
	[0, 1, 2, 3, 4, 19, 20, 21, 22, 28, 31, 26, 27, 17, 18];
pub const STATE_TABLES: [usize; 8] = [0, 1, 28, 29, 30, 9, 10, 16];
const _: () = assert!(ROOT_TABLES.len() <= TABLES_MOST && STATE_TABLES.len() <= TABLES_MOST);
const _: () = assert!(AHEAD_TABLES.len() <= TABLES_MOST);
const _: () = assert!(AHEAD_POLICY_TABLES.len() <= TABLES_MOST);

/// The tables of `leaf`.
pub fn tables_of(leaf: Leaf) -> &'static [usize] {
	match leaf {
		Leaf::Root => &ROOT_TABLES,
		Leaf::Ahead(_) => &AHEAD_TABLES,
		Leaf::AheadPolicies(_) => &AHEAD_POLICY_TABLES,
		Leaf::State(_) => &STATE_TABLES,
	}
}

/// What gives the prover the state as each change is made ([`Proving`]):
/// whoever has it.
pub trait Ways {
	/// The nodes beside the way up from `change`'s place in the tree of
	/// outputs, as it is when it's made.
	fn output(&mut self, change: &Change) -> [Hash; LEVELS];
	/// Those of `named`'s, in its tree, into `path`: as many as its levels.
	fn named(&mut self, named: &Named, path: &mut [Hash]);
	/// The record of the name at `place`, if one is registered.
	fn record(&mut self, place: u128) -> Option<Record>;
	/// What the slot `slot` kept before the block, if anything.
	fn slot(&mut self, slot: u32) -> Option<Slot>;

	/// How many of the lowest levels of the way up from the coin at `position` a
	/// leaf ahead is to climb, with the nodes beside it into `path`, from the
	/// lowest, as the state is now. It's for whoever proves transactions well
	/// before their block: what's climbed needn't be in the block's own leaves,
	/// if no other block changes anything under where it comes to. None, unless
	/// it's said: our own miner already has the block.
	fn climb(&mut self, _position: u64, _path: &mut [Hash; LEVELS]) -> usize {
		0
	}
}

/// The nodes of an empty tree of `levels`, from the lowest.
fn empty_path(node: crate::domain::Domain, path: &mut [Hash]) {
	let mut at = EMPTY;
	for beside in path {
		*beside = at;
		at = crate::domain::hash(node, &[&at, &at]);
	}
}

/// The ways of a block of no operations on names, of `paths`, the outputs':
/// the names and the slots empty.
impl<F: FnMut(&Change) -> [Hash; LEVELS]> Ways for F {
	fn output(&mut self, change: &Change) -> [Hash; LEVELS] {
		self(change)
	}

	fn named(&mut self, named: &Named, path: &mut [Hash]) {
		let node = match named.of {
			Tree::Names => change::NAMES.node,
			Tree::Slots => change::SLOTS.node,
		};
		empty_path(node, path);
	}

	fn record(&mut self, _: u128) -> Option<Record> {
		None
	}

	fn slot(&mut self, _: u32) -> Option<Slot> {
		None
	}
}

/// The hashes each thing asks for: a signer, an input, an output, a commit,
/// a reveal, an update, a policy, an output that one binds, a key of one's
/// way, a level climbed from a coin, and a change of each tree.
const SIGNER_ASKS: usize = 1;
const INPUT_ASKS: usize = 2;
const OUTPUT_ASKS: usize = 2;
const COMMIT_ASKS: usize = 1;
const REVEAL_ASKS: usize = 6;
const UPDATE_ASKS: usize = 6;
const POLICY_ASKS: usize = 12;
const COVERED_ASKS: usize = OUTPUT_ASKS + 1;
const WAY_KEY_ASKS: usize = 1;
const LEVEL_ASKS: usize = 2;
const NAME_ASKS: usize = 2 * name::HEIGHT as usize;
const SLOT_ASKS: usize = 2 * SLOTS_HEIGHT as usize;

/// The circuits of a block's proof, a table's each, and the programs of the
/// text and of the cache: for a network, and work as it has it.
pub struct Circuits {
	pub params: Params,
	pub circuits: [Circuit; TABLES],
	/// The first row of a leaf ahead ([`crate::ahead`]) and of a state's
	/// ([`crate::part`]), in place of the root.
	pub ahead: Circuit,
	pub part: Circuit,
	pub text: Vec<u32>,
	pub cache: Vec<u32>,
}

impl Circuits {
	/// Allocates: made once.
	pub fn new(network: &Network, params: Params) -> Self {
		let item = |kind| items::circuit(kind, To::State, network);
		let ahead = |kind| items::circuit(kind, To::List, network);
		let circuits = [
			block::circuit(&params),
			compression::circuit(),
			climb::circuit(),
			wots::circuit(),
			signed::circuit(),
			item(Kind::Head),
			item(Kind::Signer),
			item(Kind::Input),
			item(Kind::Output),
			shared::circuit(),
			change::circuit(&change::SLOTS),
			worked::text(),
			worked::text(),
			worked::items(),
			worked::steps(params.steps, params.log_cache),
			worked::mixing(params.reads),
			change::circuit(&change::NAMES),
			policies::keys_circuit(),
			locks::circuit(),
			ahead(Kind::Head),
			ahead(Kind::Signer),
			ahead(Kind::Input),
			ahead(Kind::Output),
			ahead(Kind::Commit),
			ahead(Kind::Reveal),
			ahead(Kind::Update),
			ahead(Kind::Policy),
			ahead(Kind::Covered),
			list::circuit(),
			doing::circuit(doing::Kind::Coins),
			doing::circuit(doing::Kind::Named),
			coin_climb::circuit(),
		];
		Self {
			params,
			circuits,
			ahead: ahead::circuit(),
			part: part::circuit(),
			text: worked::program(),
			cache: worked::cache_program(params.log_cache),
		}
	}

	/// The circuits of a leaf's tables.
	pub fn of(&self, leaf: Leaf) -> impl Iterator<Item = &Circuit> + Clone {
		tables_of(leaf).iter().map(move |at| self.table(leaf, *at))
	}

	/// The circuit of the table `at` of `leaf`: the first is its own row's.
	fn table(&self, leaf: Leaf, at: usize) -> &Circuit {
		match (at, leaf) {
			(table::ROOT, Leaf::State(_)) => &self.part,
			(table::ROOT, Leaf::Ahead(_) | Leaf::AheadPolicies(_)) => &self.ahead,
			_ => &self.circuits[at],
		}
	}

	/// The fewest rows the steps' table is to have, as a power of two: so
	/// that its words are no fewer than the programs', and the rows of all
	/// the tables more ([`crate::argument`]).
	fn least_steps(&self) -> usize {
		let programs = self.text.len() + self.cache.len();
		let bits = programs.next_power_of_two().trailing_zeros();
		let cols = self.circuits[table::STEPS].log_cols as u32;
		bits.saturating_sub(cols) as usize
	}
}

/// How many of each thing a leaf of transactions has room for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Room {
	/// Its transactions, the reward among them.
	pub transactions: usize,
	pub signers: usize,
	pub inputs: usize,
	pub outputs: usize,
	/// Its signatures: its signers', and those of its policies' keys.
	pub signatures: usize,
	/// Its operations on names: none in the root's leaf.
	pub commits: usize,
	pub reveals: usize,
	pub updates: usize,
	/// Its policies, the outputs they bind, and the keys their ways list: none
	/// in the root's leaf, nor in one that has operations on names.
	pub policies: usize,
	pub covered: usize,
	pub keys: usize,
	/// The levels climbed from what it spends, in all: none in the root's leaf.
	pub levels: usize,
}

/// What a room is of: the items, by their kind, and then the keys of
/// policies' ways and the signatures.
const COUNTS: usize = items::ALL + 2;
const WAY_KEYS: usize = items::ALL;
const SIGNATURES: usize = items::ALL + 1;

impl Room {
	/// Room for nothing: for rooms to say what they have.
	pub const NONE: Self = Self {
		transactions: 0,
		signers: 0,
		inputs: 0,
		outputs: 0,
		signatures: 0,
		commits: 0,
		reveals: 0,
		updates: 0,
		policies: 0,
		covered: 0,
		keys: 0,
		levels: 0,
	};

	/// The most hashes its items ask for.
	fn asks(&self) -> usize {
		let signed = self.signers * SIGNER_ASKS + self.signatures * signed::MOST;
		let paid = self.inputs * INPUT_ASKS + self.outputs * OUTPUT_ASKS;
		let named =
			self.commits * COMMIT_ASKS + self.reveals * REVEAL_ASKS + self.updates * UPDATE_ASKS;
		let policies = self.policies * POLICY_ASKS + self.covered * COVERED_ASKS;
		let keys = self.keys * WAY_KEY_ASKS;
		signed + paid + named + policies + keys + self.levels * LEVEL_ASKS
	}

	/// The most blocks of a list that its items make: an end for each head and
	/// one more, a policy's three at the most, and two for a name's record; and a
	/// block more for each coin spent that's climbed from.
	const fn listed(&self) -> usize {
		self.unclimbed() + least(self.spends(), self.levels)
	}

	/// The same, with nothing climbed: as many rows as a state's leaf may take to
	/// go through it, whatever of it is left out.
	const fn unclimbed(&self) -> usize {
		let ends = self.transactions + 1;
		let coins = self.inputs + self.outputs + self.covered + 3 * self.policies;
		ends + coins + self.commits + 2 * (self.reveals + self.updates)
	}

	/// The most coins that what it holds spends, and makes: a policy spends its
	/// first input itself.
	const fn spends(&self) -> usize {
		self.inputs + self.policies
	}

	const fn makes(&self) -> usize {
		self.outputs + self.covered
	}

	/// How many it has room for of `kind`.
	fn of(&self, kind: Kind) -> usize {
		self.counts()[kind as usize]
	}

	/// How many it has room for of each thing.
	const fn counts(&self) -> [usize; COUNTS] {
		[
			self.transactions,
			self.signers,
			self.inputs,
			self.outputs,
			self.commits,
			self.reveals,
			self.updates,
			self.policies,
			self.covered,
			self.keys,
			self.signatures,
		]
	}

	/// The leaf ahead that the room numbered `at` is of, this one.
	const fn ahead(&self, at: usize) -> Leaf {
		match self.policies {
			0 => Leaf::Ahead(at),
			_ => Leaf::AheadPolicies(at),
		}
	}

	/// Whether a transaction that takes `takes` goes in whole, with `has` in it,
	/// and leaves room for the reward: one output, of a transaction alone.
	fn holds(&self, has: &[usize; COUNTS], takes: &[usize; COUNTS]) -> bool {
		let mut with = [0; COUNTS];
		(with[Kind::Head as usize], with[Kind::Output as usize]) = (1, 1);
		let each = with.iter_mut().zip(has.iter().zip(takes));
		each.for_each(|(with, (has, takes))| *with += has + takes);
		self.counts()
			.iter()
			.zip(&with)
			.all(|(most, with)| with <= most)
	}

	/// Whether the item of `kind` that takes `takes` goes in it, with `has` in
	/// it: if there's room; and a transaction that has policies, `to_come`,
	/// begins only where they have some, as they'd close any other leaf.
	fn fits(
		&self,
		has: &[usize; COUNTS],
		(kind, takes): (Kind, &[usize; COUNTS]),
		to_come: usize,
	) -> bool {
		if kind == Kind::Head && to_come > 0 && self.policies == 0 {
			return false;
		}
		let mut each = self.counts().into_iter().zip(has.iter().zip(takes));
		each.all(|(most, (has, takes))| *takes == 0 || has + takes <= most)
	}
}

/// What an item of `kind` takes of a room: a signer has a signature, and a
/// policy so many, of the keys its way lists.
fn takes(kind: Kind, keys: usize, signatures: usize) -> [usize; COUNTS] {
	let mut takes = [0; COUNTS];
	takes[kind as usize] = 1;
	(takes[WAY_KEYS], takes[SIGNATURES]) = (keys, signatures);
	takes
}

/// What a policy that shows `shown` does.
fn policy_takes(shown: &Shown) -> [usize; COUNTS] {
	let way = &shown.way;
	takes(Kind::Policy, way.keys.len(), way.need.into())
}

/// What all of `transaction` does.
fn takes_all(transaction: &Transaction) -> [usize; COUNTS] {
	let mut all = [0; COUNTS];
	let mut take = |kind: Kind, count: usize| all[kind as usize] += count;
	take(Kind::Head, 1);
	for (_, inputs) in transaction.signers() {
		take(Kind::Signer, 1);
		take(Kind::Input, inputs.len());
	}
	let covered = transaction.covered().len();
	take(Kind::Covered, covered);
	take(Kind::Output, transaction.outputs().len() - covered);
	for op in transaction.ops().iter() {
		match op {
			Op::Commit { .. } => take(Kind::Commit, 1),
			Op::Reveal { .. } => take(Kind::Reveal, 1),
			Op::Update { .. } => take(Kind::Update, 1),
		}
	}
	all[SIGNATURES] = all[Kind::Signer as usize];
	for (shown, inputs) in transaction.policies() {
		for (all, takes) in all.iter_mut().zip(policy_takes(&shown)) {
			*all += takes;
		}
		// (The first is the policy's own.)
		all[Kind::Input as usize] += inputs.len() - 1;
	}
	all
}

/// The lesser of two.
const fn least(a: usize, b: usize) -> usize {
	if a < b { a } else { b }
}

/// How much of a list a state's leaf has room to do. How many coins it may
/// change isn't among them, as it goes by where they are: what they share of
/// their ways up, and how far up they were climbed ahead.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StateRoom {
	/// The hashes that all of it asks for.
	pub hashes: usize,
	/// The nodes of the tree of outputs that change.
	pub nodes: usize,
	/// The list's blocks, whether they're done or left out; and of its entries
	/// the coins and the ends, a row each, with any block of what's left out.
	pub blocks: usize,
	pub coins: usize,
	/// The changes of the names; and of the slots, each a look at one too.
	pub names: usize,
	pub slots: usize,
}

impl StateRoom {
	/// Room for nothing.
	const NONE: Self = Self {
		hashes: 0,
		nodes: 0,
		blocks: 0,
		coins: 0,
		names: 0,
		slots: 0,
	};

	/// What there has to be room for, to do whatever a leaf ahead of `room` may
	/// list and pay the reward: wherever what's spent is, with nothing climbed
	/// ahead that's still good. What's made is side by side; and a block has one
	/// commit at the most, and so many reveals.
	const fn most_of(room: &Room) -> Self {
		let nodes = shared::most(room.spends(), room.makes() + 1);
		let reveals = least(room.reveals, name::REVEALS);
		let names = reveals + room.updates;
		let slots = least(room.commits, name::COMMITS) + reveals + 2 * room.policies;
		let trees = 2 * nodes + names * NAME_ASKS + slots * (SLOT_ASKS + doing::ASKS);
		Self {
			hashes: trees + room.listed() + part::ASKS,
			nodes,
			blocks: room.listed(),
			coins: room.unclimbed(),
			names,
			slots,
		}
	}

	/// Whether there's room for that.
	const fn takes(&self, room: &Room) -> bool {
		let most = Self::most_of(room);
		most.hashes <= self.hashes
			&& most.nodes <= self.nodes
			&& most.blocks <= self.blocks
			&& most.coins <= self.coins
			&& most.names <= self.names
			&& most.slots <= self.slots
	}
}

/// The room of a block's first leaf, the root's: a block that fits it is
/// proven in one leaf, as most are. It's of as many signers as its hashing has
/// room for in 2^14 rows: one more would double them.
pub const ROOT_ROOM: Room = Room {
	transactions: 16,
	signers: 15,
	inputs: 32,
	outputs: 64,
	signatures: 15,
	..Room::NONE
};

/// The rooms of the leaves ahead: of payments and operations on names, and a
/// larger; of a few signers' many inputs and outputs, for payouts and for
/// gathering coins together; and of policies, and a larger. Each may climb 16
/// levels from every coin it spends: on a chain of a hundred years, 7 to 18 are
/// best, the fewest for the newest coins.
pub const AHEAD_ROOMS: [Room; 5] = [
	Room {
		transactions: 64,
		signers: 64,
		inputs: 256,
		outputs: 256,
		signatures: 64,
		commits: 16,
		reveals: 16,
		updates: 32,
		levels: 16 * 256,
		..Room::NONE
	},
	Room {
		transactions: 256,
		signers: 256,
		inputs: 1024,
		outputs: 1024,
		signatures: 256,
		commits: 64,
		reveals: 64,
		updates: 128,
		levels: 16 * 1024,
		..Room::NONE
	},
	Room {
		transactions: 4,
		signers: 4,
		inputs: 1536,
		outputs: 2048,
		signatures: 4,
		levels: 16 * 1536,
		..Room::NONE
	},
	Room {
		transactions: 16,
		signers: 12,
		inputs: 64,
		outputs: 64,
		signatures: 44,
		policies: 12,
		covered: 64,
		keys: 2 * policy::KEYS,
		levels: 16 * (64 + 12),
		..Room::NONE
	},
	Room {
		transactions: 64,
		signers: 32,
		inputs: 256,
		outputs: 256,
		signatures: 96,
		policies: 32,
		covered: 256,
		keys: 4 * policy::KEYS,
		levels: 16 * (256 + 32),
		..Room::NONE
	},
];

/// The rooms of a state's leaves: for what one small leaf ahead lists; and for
/// more, or for runs of several. The larger have room for as many blocks of a
/// list as there are of coins that were climbed from, whose ways up take so many
/// fewer hashes.
pub const STATE_ROOMS: [StateRoom; 3] = [
	StateRoom {
		hashes: 1 << 15,
		nodes: 1 << 14,
		blocks: 1 << 10,
		coins: 1 << 10,
		names: 37,
		slots: 70,
	},
	StateRoom {
		hashes: 1 << 17,
		nodes: 1 << 16,
		blocks: 1 << 15,
		coins: 1 << 14,
		names: 69,
		slots: 134,
	},
	StateRoom {
		hashes: 1 << 18,
		nodes: 1 << 17,
		blocks: 1 << 16,
		coins: 1 << 15,
		names: 133,
		slots: 262,
	},
];

/// The rooms that a prover has leaves of: the root's, if it has one; those
/// ahead; and the state's.
#[derive(Clone, Copy, Debug)]
pub struct Rooms<'a> {
	pub root: Option<Room>,
	pub ahead: &'a [Room],
	pub state: &'a [StateRoom],
}

/// Every room there is of a leaf of the main network's: what a chain's proof
/// is held to be of.
pub const ROOMS: Rooms<'static> = Rooms {
	root: Some(ROOT_ROOM),
	ahead: &AHEAD_ROOMS,
	state: &STATE_ROOMS,
};

/// Those that our own miner has: the small ones, as it proves a leaf at a time
/// and has the memory for one.
pub const OUR_ROOMS: Rooms<'static> = Rooms {
	root: Some(ROOT_ROOM),
	ahead: &OUR_AHEAD,
	state: &[STATE_ROOMS[0]],
};
const OUR_AHEAD: [Room; 2] = [AHEAD_ROOMS[0], AHEAD_ROOMS[3]];
const _: () = done_by(&ROOMS);
const _: () = done_by(&OUR_ROOMS);

/// What any leaf ahead of `rooms` lists, one of its state's has room to do.
const fn done_by(rooms: &Rooms) {
	let mut at = 0;
	while at < rooms.ahead.len() {
		let mut state = 0;
		while !rooms.state[state].takes(&rooms.ahead[at]) {
			state += 1;
		}
		at += 1;
	}
}

impl Rooms<'_> {
	/// Every leaf they're of, in order: the root's, those ahead, the state's.
	pub fn leaves(&self) -> impl Iterator<Item = Leaf> {
		let root = self.root.map(|_| Leaf::Root);
		let ahead = self.ahead.iter().enumerate();
		let ahead = ahead.map(|(at, room)| room.ahead(at));
		let state = (0..self.state.len()).map(Leaf::State);
		root.into_iter().chain(ahead).chain(state)
	}

	/// The most rows each table of `leaf` has, as powers of two, in the leaf's
	/// order ([`tables_of`]), of `circuits`: a leaf of its room has no more, and
	/// is made to have no fewer.
	pub fn most_of(&self, circuits: &Circuits, leaf: Leaf) -> [usize; TABLES_MOST] {
		in_order(
			leaf,
			&rows_most(circuits, leaf, &self.sizes(circuits, leaf)),
		)
	}

	/// The most words of each table of `leaf`, of `circuits`: none for a table
	/// it isn't of.
	fn sizes(&self, circuits: &Circuits, leaf: Leaf) -> [usize; TABLES] {
		match leaf {
			Leaf::Root => {
				let room = self.root.expect("a root's room");
				sizes(circuits, leaf, &room, &StateRoom::NONE)
			}
			Leaf::Ahead(at) | Leaf::AheadPolicies(at) => {
				sizes(circuits, leaf, &self.ahead[at], &StateRoom::NONE)
			}
			Leaf::State(at) => sizes(circuits, leaf, &Room::NONE, &self.state[at]),
		}
	}
}
const _: () = any_policy(&AHEAD_ROOMS);
const _: () = any_policy(&OUR_AHEAD);

/// Any policy goes in one leaf of `rooms`: a way's keys are a thread within it.
const fn any_policy(rooms: &[Room]) {
	let mut policies = false;
	let mut at = 0;
	while at < rooms.len() {
		let room = &rooms[at];
		if room.policies > 0 {
			policies = true;
			assert!(room.keys >= policy::KEYS && room.signatures >= policy::KEYS);
			assert!(room.transactions > 0 && room.signers > 0 && room.covered > 0);
		}
		at += 1;
	}
	assert!(policies);
}

/// A leaf of a block's proof: the root's; one ahead, of the room of that
/// number, that may have operations on names, or policies; or a state's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Leaf {
	Root,
	Ahead(usize),
	AheadPolicies(usize),
	State(usize),
}

impl Leaf {
	/// Whether it's one ahead: of transactions, and of no block.
	pub fn is_ahead(&self) -> bool {
		matches!(self, Self::Ahead(_) | Self::AheadPolicies(_))
	}
}

/// Which of `parts`, rooms of leaves ahead, to go on in, for `left` items of `kind` to come: the
/// first, unless they're more than it has room for, and another has more.
/// (Any is held to the same rules: which is the prover's to say.)
///
/// If the transaction has policies to come, `to_come`, it goes on in a part
/// that has them, if the run fits one: a policy's signers come before it, and
/// a part of anything else would end where it begins.
fn choose(parts: &[Room], kind: Kind, left: usize, to_come: usize) -> usize {
	let fits = |room: &Room| room.policies > 0 && left <= room.of(kind);
	if let Some(at) = parts.iter().position(fits).filter(|_| to_come > 0) {
		return at;
	}
	let most = (0..parts.len()).max_by_key(|at| (parts[*at].of(kind), usize::MAX - at));
	match most {
		Some(most) if left > parts[0].of(kind) => most,
		_ => 0,
	}
}

/// How many leaves a block's proof takes, counted as gathering cuts it, a
/// transaction at a time in the block's order, and then its reward: for
/// choosing what a block has, without gathering it.
#[derive(Clone, Copy, Debug)]
pub struct Leaves {
	/// The root's room, while its leaf is being filled.
	root: Option<Room>,
	ahead: &'static [Room],
	/// The room ahead that's being filled, once one is.
	room: Option<usize>,
	/// What the leaf being filled has, of each kind.
	counts: [usize; COUNTS],
	leaves: usize,
	/// How many policies the transaction has still to come.
	to_come: usize,
}

impl Leaves {
	/// Of a block begun, of leaves of `rooms`.
	pub const fn new(rooms: &Rooms<'static>) -> Self {
		Self {
			root: rooms.root,
			ahead: rooms.ahead,
			room: None,
			counts: [0; COUNTS],
			leaves: 1,
			to_come: 0,
		}
	}

	/// Of transactions that come after others in the block, and begin with one
	/// that has policies: so it begins a leaf, whatever's before it.
	pub const fn after_others(rooms: &Rooms<'static>) -> Self {
		Self {
			root: None,
			leaves: 0,
			..Self::new(rooms)
		}
	}

	/// How many so far. (There's always room for the reward: in the root's leaf,
	/// or in the last of the state's.)
	pub fn count(&self) -> usize {
		self.leaves
	}

	/// Whether `transaction` would go in the root's leaf, with those so far.
	pub fn roots_holds(&self, transaction: &Transaction) -> bool {
		let holds = |root: Room| root.holds(&self.counts, &takes_all(transaction));
		self.root.is_some_and(holds)
	}

	pub fn add(&mut self, transaction: &Transaction) {
		if self.roots_holds(transaction) {
			return self.has(&takes_all(transaction));
		}
		self.root = None;
		self.to_come = transaction.policies().count();
		self.fit(Kind::Head, 1);
		let mut updates = transaction.updates().peekable();
		for (key, inputs) in transaction.signers() {
			self.fits(Kind::Signer, 1, &takes(Kind::Signer, 0, 1));
			for at in 0..inputs.len() {
				self.fit(Kind::Input, inputs.len() - at);
			}
			while updates.next_if(|(owner, _)| owner == key).is_some() {
				self.fit(Kind::Update, 1);
			}
		}
		for (shown, inputs) in transaction.policies() {
			self.fits(Kind::Policy, 1, &policy_takes(&shown));
			self.to_come -= 1;
			for at in 1..inputs.len() {
				self.fit(Kind::Input, inputs.len() - at);
			}
			let address = shown.address();
			while updates.next_if(|(owner, _)| *owner == address).is_some() {
				self.fit(Kind::Update, 1);
			}
		}
		let covered = transaction.covered().len();
		let outputs = transaction.outputs().len() - covered;
		for (kind, count) in [(Kind::Covered, covered), (Kind::Output, outputs)] {
			for at in 0..count {
				self.fit(kind, count - at);
			}
		}
		for op in transaction.named().iter() {
			match op {
				Op::Commit { .. } => self.fit(Kind::Commit, 1),
				_ => self.fit(Kind::Reveal, 1),
			}
		}
	}

	/// An item of `kind`, that takes nothing else.
	fn fit(&mut self, kind: Kind, left: usize) {
		self.fits(kind, left, &takes(kind, 0, 0));
	}

	fn fits(&mut self, kind: Kind, left: usize, takes: &[usize; COUNTS]) {
		let (counts, to_come) = (&self.counts, self.to_come);
		let room = self.room.map(|at| &self.ahead[at]);
		if !room.is_some_and(|room| room.fits(counts, (kind, takes), to_come)) {
			// One ahead, and the state's that does what it lists.
			self.leaves += 2;
			self.room = Some(choose(self.ahead, kind, left, to_come));
			self.counts = [0; COUNTS];
		}
		self.has(takes);
	}

	fn has(&mut self, takes: &[usize; COUNTS]) {
		for (count, takes) in self.counts.iter_mut().zip(takes) {
			*count += takes;
		}
	}
}

/// Of `all`, a word of each table, those of `leaf`'s, in its order.
fn in_order(leaf: Leaf, all: &[usize; TABLES]) -> [usize; TABLES_MOST] {
	let mut own = [0; TABLES_MOST];
	for (own, at) in own.iter_mut().zip(tables_of(leaf)) {
		*own = all[*at];
	}
	own
}

/// What's called with each leaf once it's gathered: to take its tables and
/// prove it, before the next takes its room.
pub type Full<'a> = &'a mut dyn FnMut(&mut Proving);

/// A block's proof, as it's gathered: a leaf at a time.
pub struct Proving {
	network: Network,
	params: Params,
	least: usize,
	/// Of the block: how far the chain had come, the header before its, and
	/// what that one's work mixed.
	came: Reach,
	header: Header,
	mixed: (u32, [u32; MIX]),
	/// The logic's registers, in the root's leaf and then in the run of those
	/// ahead.
	registers: Registers,
	/// The state's trees as the chain had them, and the leaf the block's
	/// slot kept; and the trees, and the slots the block writes, as the
	/// changes so far leave them.
	began: Trees,
	kept: Hash,
	trees: Trees,
	during: During,
	asked: Compressions,
	climbs: Climbs,
	keys: Wots,
	signatures: Signatures,
	items: Items,
	changes: Shared,
	slots: Changes,
	names: Changes,
	list: List,
	coin_climbs: coin_climb::Climbs,
	doing: Doing,
	way_keys: Keys,
	locks: Locks,
	work: Work,
	/// The leaf, the room of one of transactions and what's in it, and its row.
	leaf: Leaf,
	room: Room,
	counts: [usize; COUNTS],
	/// How many policies the transaction has still to come.
	to_come: usize,
	root: Root,
	ahead: ahead::Row,
	part: part::Row,
	/// How far the block had come where the state's leaf began, and after the
	/// leaf last closed. And how far a run of transactions ahead of theirs has:
	/// where the leaf being gathered began, or the one last closed ended; and
	/// where the list a state's leaf does begins, and what that begins with.
	within: Within,
	run: Ahead,
	from: Ahead,
	begun: doing::Registers,
	/// What the leaf ahead being gathered lists, for the state's after it; and
	/// what the miner's paid, once it's given.
	entries: Vec<Entry>,
	reward: Option<Output>,
	/// Its leaves, in [`Rooms::leaves`]'s order; the room of each of
	/// transactions, and of each of the state's; and the most rows of each table
	/// of each, as powers of two.
	leaves: Vec<Leaf>,
	rooms: Vec<Room>,
	states: Vec<StateRoom>,
	mosts: Vec<[usize; TABLES]>,
	/// The words of each table.
	words: [Vec<u32>; TABLES],
	/// The most rows of each table of the leaf.
	most: [usize; TABLES],
}

/// That the first of `ahead`, if there's any, has room for every kind of item
/// but policies'.
fn some_of_every_kind(ahead: &[Room]) {
	if let Some(first) = ahead.first() {
		let mut kinds = KINDS.iter().chain(&items::NAMED_KINDS);
		let every = kinds.all(|kind| first.of(*kind) > 0);
		assert!(every, "a first room ahead without room for every kind");
	}
}

/// How many words `rows` rows of `circuit` are, made a power of two.
fn room(circuit: &Circuit, rows: usize) -> usize {
	rows.next_power_of_two() << circuit.log_cols
}

/// The rows, as powers of two, of tables of `leaf` of the words `sizes`.
fn rows_most(circuits: &Circuits, leaf: Leaf, sizes: &[usize; TABLES]) -> [usize; TABLES] {
	std::array::from_fn(|at| {
		(sizes[at] >> circuits.table(leaf, at).log_cols).trailing_zeros() as usize
	})
}

/// The most words of each table of `leaf`, of `circuits`: of transactions, of
/// `room`; or the state's, of `state`. None for a table it isn't of.
fn sizes(circuits: &Circuits, leaf: Leaf, room: &Room, state: &StateRoom) -> [usize; TABLES] {
	let params = circuits.params;
	// The work's items, of which each read has two.
	let items = 2 * params.reads as usize;
	let of = |table: usize, rows: usize| self::room(&circuits.circuits[table], rows);
	let first = self::room(circuits.table(leaf, table::ROOT), 1);
	let signatures = room.signatures;
	let (asks, nodes, slots, listed) = match leaf {
		Leaf::Root => {
			let nodes = shared::most(room.spends(), room.makes());
			let asks = room.asks() + 2 * nodes + SLOT_ASKS + block::ASKS + 3 * items;
			(asks, nodes, 1, 0)
		}
		Leaf::Ahead(_) | Leaf::AheadPolicies(_) => {
			let listed = room.listed();
			(room.asks() + listed + ahead::ASKS, 0, 0, listed)
		}
		Leaf::State(_) => (state.hashes, state.nodes, state.slots, state.blocks),
	};
	let mut sizes = [0; TABLES];
	for (at, size) in sizes.iter_mut().enumerate() {
		if !tables_of(leaf).contains(&at) {
			continue;
		}
		*size = match (at, kind_of(at)) {
			(_, Some(kind)) => of(at, room.of(kind)),
			(table::ROOT, _) => first,
			(table::COMPRESSION, _) => of(at, asks),
			(table::CLIMB, _) => of(at, signatures * signed::LEVELS),
			(table::WOTS, _) => of(at, signatures * signed::KEYS * wots::ROWS),
			(table::SIGNED, _) => of(at, signatures),
			(table::CHANGE, _) => of(at, nodes),
			(table::SLOTS, _) => of(at, slots * SLOTS_HEIGHT as usize),
			(table::TEXT, _) => TEXT_ROW * WINDOWS,
			(table::CACHE, _) => TEXT_ROW << params.log_cache,
			(table::WORK_ITEMS, _) => of(at, items),
			(table::STEPS, _) => {
				let steps = items * params.steps as usize;
				of(at, steps.max(1 << circuits.least_steps()))
			}
			(table::MIXING, _) => of(at, params.reads as usize),
			(table::NAMES, _) => of(at, state.names * name::HEIGHT as usize),
			(table::WAY_KEYS, _) => of(at, room.keys),
			(table::LOCKS, _) => of(at, room.policies * locks::ROWS),
			(table::LIST, _) => of(at, listed),
			(table::COIN_CLIMB, _) => of(at, room.levels),
			(table::COINS, _) => of(at, state.coins),
			(table::NAMED, _) => of(at, state.names + state.slots),
			_ => unreachable!("no such table"),
		};
	}
	sizes
}

impl Proving {
	/// Room for a block that fits a root's leaf of `room`, with the circuits
	/// `circuits` are. Allocates: made once.
	pub fn with_room(network: &Network, circuits: &Circuits, room: Room) -> Self {
		let root = Rooms {
			root: Some(room),
			ahead: &[],
			state: &[],
		};
		Self::with_rooms(network, circuits, &root)
	}

	/// Room for a leaf at a time, each of one of `rooms`: with the root's and
	/// some of the others, for a block of any size; with those ahead alone, for
	/// transactions ahead of their block; with the state's alone, for doing
	/// their lists. The first room ahead has some of every kind of item but
	/// policies'. Allocates: made once.
	pub fn with_rooms(network: &Network, circuits: &Circuits, of: &Rooms) -> Self {
		some_of_every_kind(of.ahead);
		let params = circuits.params;
		let leaves: Vec<Leaf> = of.leaves().collect();
		let all: Vec<[usize; TABLES]> = leaves
			.iter()
			.map(|leaf| of.sizes(circuits, *leaf))
			.collect();
		let mosts: Vec<[usize; TABLES]> = (leaves.iter().zip(&all))
			.map(|(leaf, sizes)| rows_most(circuits, *leaf, sizes))
			.collect();
		let most = |at: usize| all.iter().map(|sizes| sizes[at]).max().unwrap_or(0);
		let words: [Vec<u32>; TABLES] = std::array::from_fn(|at| Vec::with_capacity(most(at)));
		let rows = |at: usize| most(at) >> circuits.circuits[at].log_cols;
		let rooms: Vec<Room> = of.root.iter().chain(of.ahead).copied().collect();
		let biggest = |count: fn(&Room) -> usize| rooms.iter().map(count).max().unwrap_or(0);
		let state = |count: fn(&StateRoom) -> usize| of.state.iter().map(count).max().unwrap_or(0);
		let root = of.root.unwrap_or(Room::NONE);
		let counts =
			items::EVERY.map(|kind| rooms.iter().map(|room| room.of(kind)).max().unwrap_or(0));
		let signatures = biggest(|room| room.signatures);
		let listed = of.ahead.iter().map(Room::listed).max().unwrap_or(0);
		let blocks = state(|room| room.blocks);
		let nodes = shared::most(root.spends(), root.makes()).max(state(|room| room.nodes));
		// (The reward is on no list.)
		let coins = state(|room| room.coins);
		let first = Registers::begin(1, 0).expect("the first block has coins");
		Self {
			network: *network,
			params,
			least: circuits.least_steps(),
			came: Reach::default(),
			header: Header::default(),
			mixed: (0, [0; MIX]),
			registers: first,
			began: Trees::default(),
			kept: EMPTY,
			trees: Trees::default(),
			during: During::begin(0, 1),
			asked: Compressions::with_room(rows(table::COMPRESSION).max(1)),
			climbs: Climbs::with_room(signatures * signed::LEVELS),
			keys: Wots::with_room(signatures * signed::KEYS),
			signatures: Signatures::with_room(signatures),
			items: Items::with_room(network, counts),
			changes: Shared::with_room((coins + 1).max(root.spends() + root.makes()), nodes),
			slots: Changes::with_room(change::SLOTS, state(|room| room.slots).max(1)),
			names: Changes::with_room(change::NAMES, state(|room| room.names)),
			list: List::with_room(listed.max(blocks)),
			coin_climbs: coin_climb::Climbs::with_room(biggest(|room| room.levels)),
			doing: Doing::with_room(coins, state(|room| room.names + room.slots)),
			way_keys: Keys::with_room(biggest(|room| room.keys)),
			locks: Locks::with_room(biggest(|room| room.policies)),
			work: Work::with_room(params, 1),
			leaf: leaves[0],
			room: Room::NONE,
			counts: [0; COUNTS],
			to_come: 0,
			root: Root::default(),
			ahead: ahead::Row::default(),
			part: part::Row::default(),
			within: Within::default(),
			run: Ahead::begin(1, 0),
			from: Ahead::begin(1, 0),
			begun: doing::Registers::default(),
			entries: Vec::with_capacity(listed),
			reward: None,
			most: mosts[0],
			leaves,
			rooms,
			states: of.state.to_vec(),
			mosts,
			words,
		}
	}

	/// The most rows each table of the leaf has, as powers of two, in the
	/// leaf's order ([`tables_of`]): a table of a leaf of its room has no
	/// more.
	pub fn most(&self) -> [usize; TABLES_MOST] {
		in_order(self.leaf, &self.most)
	}

	/// Which leaf is being gathered.
	pub fn leaf(&self) -> Leaf {
		self.leaf
	}

	/// Begins a block after `came`, with `header` the header before the
	/// block's: the chain's, at the height it had come to; and `trees` the
	/// roots of the state's trees then, of which `came`'s state is. The
	/// block's own slot is written, over what `ways` has there. What's
	/// gathered before is let go, and the room kept. A block past the last
	/// is refused: it has no coins to begin with.
	pub fn begin(
		&mut self,
		came: &Reach,
		header: &Header,
		trees: &Trees,
		ways: &mut impl Ways,
	) -> Result<(), Broken> {
		let height = came.height.checked_add(1).ok_or(Broken::PastLast)?;
		self.registers = Registers::begin(height, came.next)?;
		self.came = *came;
		self.header = *header;
		(self.began, self.trees) = (*trees, *trees);
		self.reward = None;
		self.open(Leaf::Root);
		self.during = During::begin(came.next, height);
		let kept = ways.slot(slots::of(height));
		self.kept = kept.map_or(EMPTY, |slot| slot.leaf());
		let begun = self.registers.begun(&self.kept);
		self.named(&begun, ways);
		let mask = self.params.mask_at(came.height);
		let seed = work::seed(&header.work(), &header.nonce);
		self.mixed = (mask, self.work.push(mask, &seed));
		self.work.at_least(self.least);
		self.asked.append(&self.work.asked);
		Ok(())
	}

	/// Begins transactions ahead of their block, after `came`: as
	/// [`Ahead::begin`] has it, or as far as a run of them had come, for more to
	/// follow it. They're held to the rules as if in the block that says, whose
	/// height and first position they may be put in a block after, but not
	/// before.
	///
	/// The ways given with them are only looked at, for a name's record and for
	/// how old a block is: nothing's changed in them. (A block changes a name once
	/// at the most. Whoever gathers for more than one block has to give the record
	/// that the one before leaves.)
	pub fn begin_ahead(&mut self, came: &Ahead) {
		(self.run, self.registers) = (*came, came.registers);
		self.during = During::begin(came.registers.first, came.registers.height);
		let first = self.leaves.iter().find(|leaf| leaf.is_ahead());
		self.open(*first.expect("room for a run"));
	}

	/// Begins a state's leaf, of the room `at` of those it has: of a block that
	/// had come to `within`, with what's on the list of a run that had come to
	/// `from`. `during` has the block's slots as they are then: its own, and the
	/// commitments it has revealed.
	///
	/// If the block is part way through a transaction, the list goes on with it.
	/// If it isn't, and the list begins part way through one, the rest of that
	/// is left out.
	pub fn begin_state(&mut self, at: usize, within: &Within, during: &During, from: &Ahead) {
		(self.within, self.trees, self.during) = (*within, within.trees, *during);
		self.from = *from;
		self.reward = None;
		self.open(Leaf::State(at));
	}

	/// Opens `leaf`: what was gathered of the one before is let go.
	fn open(&mut self, leaf: Leaf) {
		let at = self.leaves.iter().position(|own| *own == leaf);
		let at = at.expect("room for a leaf of its sort");
		self.leaf = leaf;
		// (The state's leaves come last, and have rooms of their own.)
		self.room = self.rooms.get(at).copied().unwrap_or(Room::NONE);
		self.counts = [0; COUNTS];
		self.most = self.mosts[at];
		self.asked.clear();
		self.climbs.clear();
		self.keys.clear();
		self.signatures.clear();
		let (to, number, came) = match leaf {
			Leaf::Root => (To::State, 0, &self.run),
			Leaf::Ahead(_) | Leaf::AheadPolicies(_) => (To::List, self.run.number, &self.run),
			Leaf::State(_) => (To::List, 0, &self.from),
		};
		self.items.clear_from(to, number);
		self.list.clear_from(came.registers.count, &came.list);
		self.begun = part::begun(&self.within, came);
		self.doing.clear_from(&self.begun);
		if leaf.is_ahead() {
			self.entries.clear();
		}
		self.changes.clear();
		self.slots.clear();
		self.names.clear();
		self.coin_climbs.clear();
		self.way_keys.clear();
		self.locks.clear();
		self.work.clear();
	}

	/// The next of the block's transactions, `signed`: or of a run ahead of
	/// theirs. `ways` gives the state as each change is made. As it was read, its
	/// signers come where they may and its outputs have values
	/// ([`Registers::transaction`]): so only its head, its inputs, its policies
	/// and its operations on names can be refused.
	///
	/// In a block it goes in the root's leaf, if that has room for all of it and
	/// for the reward still, and nothing has gone after it. Otherwise it goes
	/// ahead, in the leaf being gathered; and where that hasn't room for the next
	/// item, even within the transaction, it's closed, and what it lists is done
	/// to the state in the next. Each leaf that's done with is given to `full`.
	pub fn transaction(
		&mut self,
		signed: &Signed,
		ways: &mut impl Ways,
		full: Full,
	) -> Result<(), Broken> {
		let transaction = signed.transaction();
		if self.leaf == Leaf::Root {
			let takes = takes_all(&transaction);
			if self.room.holds(&self.counts, &takes) {
				self.count(&takes);
				return self.gather(signed, ways, full);
			}
			self.after_root(full);
		}
		assert!(self.leaf.is_ahead(), "a transaction with no leaf begun");
		self.gather(signed, ways, full)
	}

	/// Ends the root's leaf, the block going on after it: how far it has come,
	/// and its slots, for a state's leaf after it ([`Self::begin_state`]).
	pub fn end_root(&mut self) -> (Within, During) {
		assert!(self.leaf == Leaf::Root, "a root's leaf");
		self.close_root(false);
		(self.within, self.during)
	}

	/// Ends the root's leaf, and begins a run of transactions as if in this
	/// block.
	fn after_root(&mut self, full: Full) {
		let (_, during) = self.end_root();
		full(self);
		let (first, height) = (self.registers.first, self.registers.height);
		self.begin_ahead(&Ahead::begin(height, first));
		self.during = during;
	}

	/// The block's reward, after all its transactions: `signed`, of one output
	/// and nothing else. It goes in the root's leaf, which has kept room for it,
	/// if that has all the block; and otherwise it's paid where the block ends.
	pub fn reward(&mut self, signed: &Signed) -> Result<(), Broken> {
		let transaction = signed.transaction();
		let [output] = transaction.outputs() else {
			return Err(Broken::OutOfPlace);
		};
		let mut alone = [0; COUNTS];
		(alone[Kind::Head as usize], alone[Kind::Output as usize]) = (1, 1);
		if takes_all(&transaction) != alone {
			return Err(Broken::OutOfPlace);
		}
		self.reward = Some(*output);
		if self.leaf == Leaf::Root {
			self.count(&alone);
			let id = transaction.commitment(&self.network);
			self.items.head(&mut self.registers, &id)?;
		}
		Ok(())
	}

	/// The items of `signed`, in the leaf being gathered: which has room for
	/// them all, if it's the root's.
	fn gather(&mut self, signed: &Signed, ways: &mut impl Ways, full: Full) -> Result<(), Broken> {
		let transaction = signed.transaction();
		let id = transaction.commitment(&self.network);
		self.to_come = transaction.policies().count();
		self.fit(Kind::Head, 1, ways, full)?;
		self.items.head(&mut self.registers, &id)?;
		if self.leaf.is_ahead() {
			let (spent, made) = self.registers.settled();
			self.put_on_list(&Entry::End { spent, made });
		}
		let signers = transaction.signers().zip(transaction.signatures());
		let mut updates = transaction.updates().peekable();
		for ((key, inputs), signature) in signers {
			let signer = takes(Kind::Signer, 0, 1);
			self.fits(Kind::Signer, 1, &signer, ways, full)?;
			let (key, message) = self
				.items
				.signer(&mut self.registers, key, &mut self.asked)
				.expect("a signer after a head or an input");
			self.sign(&key, &message, signature);
			self.inputs(inputs, ways, full)?;
			while let Some((_, op)) = updates.next_if(|(owner, _)| *owner == key) {
				self.update(op, ways, full)?;
			}
		}
		let network = self.network;
		let mut signatures = transaction.policies_signatures(&network, id);
		for (shown, inputs) in transaction.policies() {
			self.fits(Kind::Policy, 1, &policy_takes(&shown), ways, full)?;
			self.to_come -= 1;
			let (first, inputs) = inputs.split_first().expect("a policy has an input");
			let input = crate::transaction::Input::from_bytes(first);
			let during = &self.during;
			let spending = self.items.policy(
				&mut self.registers,
				(&shown, &input),
				|height| during.at(height, |slot| ways.slot(slot)),
				&mut self.asked,
				(&mut self.way_keys, &mut self.locks),
			)?;
			let signing = usize::from(shown.way.need);
			for (key, message, signature) in signatures.by_ref().take(signing) {
				self.sign(key, &message, signature);
			}
			self.spent(Kind::Policy, &spending.change, ways);
			if let Some(aged) = spending.aged {
				let Slot { height, first, .. } = aged.before;
				self.put_on_list(&Entry::Aged { height, first });
			}
			if let Some(secret) = shown.secret {
				self.put_on_list(&Entry::Shown { secret });
			}
			self.inputs(inputs, ways, full)?;
			// (One that binds the outputs has none, and no key in hand.)
			let address = self.registers.key;
			while let Some((_, op)) = updates.next_if(|(owner, _)| *owner == address) {
				self.update(op, ways, full)?;
			}
		}
		let (covered, outputs) = transaction.outputs().split_at(transaction.covered().len());
		for (at, output) in covered.iter().enumerate() {
			self.fit(Kind::Covered, covered.len() - at, ways, full)?;
			let rest = policy::cover(&covered[at + 1..]);
			let output = (output, &rest);
			let change = (self.items).covered(&mut self.registers, output, &mut self.asked)?;
			self.made(&change, ways);
		}
		for (at, output) in outputs.iter().enumerate() {
			self.fit(Kind::Output, outputs.len() - at, ways, full)?;
			self.output(output, ways);
		}
		for op in transaction.named().iter() {
			match op {
				Op::Commit { commitment } => {
					self.fit(Kind::Commit, 1, ways, full)?;
					let (registers, asked) = (&mut self.registers, &mut self.asked);
					self.items.committing(registers, &commitment, asked)?;
					self.put_on_list(&Entry::Committed { commitment });
				}
				Op::Reveal {
					record,
					salt,
					height,
				} => {
					self.fit(Kind::Reveal, 1, ways, full)?;
					let (registers, asked) = (&mut self.registers, &mut self.asked);
					let shown = (&record, &salt, height);
					let named = self.items.revealing(registers, shown, asked)?;
					self.put_on_list(&Entry::Revealed {
						height,
						commitment: record.commit(&salt),
						place: named.place,
						record: named.after,
					});
				}
				Op::Update { .. } => unreachable!("the updates are the signers'"),
			}
		}
		Ok(())
	}

	/// The output `output`, which has a value.
	fn output(&mut self, output: &Output, ways: &mut impl Ways) {
		let change = self
			.items
			.output(&mut self.registers, output, &mut self.asked)
			.expect("an output with a value");
		self.made(&change, ways);
	}

	/// The signature of `message` by `key`. One that isn't makes a row that
	/// doesn't hold: as a transaction is signed, it's of no matter here.
	fn sign(&mut self, key: &Hash, message: &Hash, signature: &[u8; SIGNATURE_SIZE]) {
		let asked = Asked {
			compressions: &mut self.asked,
			keys: &mut self.keys,
			climbs: &mut self.climbs,
		};
		self.signatures.push(key, message, signature, asked);
	}

	/// The inputs `inputs` of the signer in hand, or the policy.
	fn inputs(
		&mut self,
		inputs: &[[u8; INPUT]],
		ways: &mut impl Ways,
		full: Full,
	) -> Result<(), Broken> {
		for (at, input) in inputs.iter().enumerate() {
			self.fit(Kind::Input, inputs.len() - at, ways, full)?;
			let input = crate::transaction::Input::from_bytes(input);
			let change = (self.items).input(&mut self.registers, &input, &mut self.asked)?;
			self.spent(Kind::Input, &change, ways);
		}
		Ok(())
	}

	/// The update `op` of the signer in hand, or the policy.
	fn update(&mut self, op: Op, ways: &mut impl Ways, full: Full) -> Result<(), Broken> {
		let Op::Update { record } = op else {
			unreachable!("an update")
		};
		self.fit(Kind::Update, 1, ways, full)?;
		let was = ways.record(record.name.place()).ok_or(Broken::NotOwned)?;
		let named = (self.items).update(&mut self.registers, &record, &was, &mut self.asked)?;
		self.put_on_list(&Entry::Updated {
			place: named.place,
			was: named.before,
			record: named.after,
		});
		Ok(())
	}

	/// Makes room for an item of `kind` that takes nothing else, `left` of
	/// them to come in a run.
	fn fit(
		&mut self,
		kind: Kind,
		left: usize,
		ways: &mut impl Ways,
		full: Full,
	) -> Result<(), Broken> {
		self.fits(kind, left, &takes(kind, 0, 0), ways, full)
	}

	/// Makes room for an item of `kind` that takes `takes`, `left` of them to
	/// come in a run: if the leaf ahead hasn't room, it's closed, and the next
	/// opened. (The root's has been found to have it.)
	fn fits(
		&mut self,
		kind: Kind,
		left: usize,
		takes: &[usize; COUNTS],
		ways: &mut impl Ways,
		full: Full,
	) -> Result<(), Broken> {
		if self.leaf == Leaf::Root {
			return Ok(());
		}
		if !self.room.fits(&self.counts, (kind, takes), self.to_come) {
			// (There may be nothing yet: then another leaf is begun with.)
			if self.counts != [0; COUNTS] {
				self.close_ahead();
				full(self);
				self.do_list(None, false, ways, full)?;
			}
			let first = self.leaves.iter().position(Leaf::is_ahead);
			let first = first.expect("room for a run");
			let ahead = &self.rooms[first..];
			let at = first + choose(ahead, kind, left, self.to_come);
			self.open(self.leaves[at]);
		}
		self.count(takes);
		Ok(())
	}

	fn count(&mut self, takes: &[usize; COUNTS]) {
		for (count, takes) in self.counts.iter_mut().zip(takes) {
			*count += takes;
		}
	}

	/// What the leaf ahead that's just been closed lists, done to the state in
	/// a leaf of its own, if this is of a block: then given to `full`. The block
	/// ends with it if `closes`, and `reward` is paid in it.
	fn do_list(
		&mut self,
		reward: Option<&Output>,
		closes: bool,
		ways: &mut impl Ways,
		full: Full,
	) -> Result<(), Broken> {
		let (leaf, run) = (self.leaf, self.run);
		if self.leaves[0] != Leaf::Root {
			return Ok(());
		}
		let at = self.leaves.iter().position(|own| *own == leaf);
		let room = &self.rooms[at.expect("a leaf it has room for")];
		let state = self.states.iter().position(|state| state.takes(room));
		let state = state.expect("room to do what it lists");
		self.open(Leaf::State(state));
		let entries = std::mem::take(&mut self.entries);
		let done = entries.iter().try_for_each(|entry| self.entry(entry, ways));
		self.entries = entries;
		done?;
		self.close_state(&run, reward, closes, ways)?;
		full(self);
		Ok(())
	}

	/// The next entry of the list that a state's leaf does ([`Self::begin_state`]):
	/// done, or left out as its transaction is.
	pub fn entry(&mut self, entry: &Entry, ways: &mut impl Ways) -> Result<(), Broken> {
		self.list.push(entry, &mut self.asked);
		let during = &self.during;
		let slots = |height| during.at(height, |slot| ways.slot(slot));
		let does = self.doing.push(entry, slots, &mut self.asked)?;
		if let Some(change) = &does.coin {
			self.changes.push(change, &ways.output(change));
			if let Entry::Spent {
				climbed: Some(climbed),
				..
			} = entry
			{
				self.changes.climbed(climbed);
			}
		}
		if let Some(slotted) = &does.slotted {
			if slotted.before != slotted.after {
				self.during.put(&slotted.after);
			}
			self.named(&slotted.named(), ways);
		}
		if let Some(named) = &does.named {
			self.named(named, ways);
		}
		Ok(())
	}

	/// The transaction whose entries come next is left out of the block. It's to
	/// be called only where the one before has ended, or where the list begins
	/// between two.
	pub fn leave_out(&mut self) {
		self.doing.leave_out();
		if self.doing.is_empty() {
			self.begun = *self.doing.registers();
		}
	}

	/// Ends a state's leaf, with all of the list that a run had come to `to`
	/// with: `reward` is paid in it, if there's one; and the block ends with it,
	/// if `closes`. How far the block has come then, and its slots, for the next
	/// ([`Self::begin_state`]).
	pub fn end_state(
		&mut self,
		to: &Ahead,
		reward: Option<&Output>,
		closes: bool,
		ways: &mut impl Ways,
	) -> Result<(Within, During), Broken> {
		assert!(matches!(self.leaf, Leaf::State(_)), "a state's leaf");
		self.close_state(to, reward, closes, ways)?;
		Ok((self.within, self.during))
	}

	fn close_state(
		&mut self,
		to: &Ahead,
		reward: Option<&Output>,
		closes: bool,
		ways: &mut impl Ways,
	) -> Result<(), Broken> {
		let done = *self.doing.registers();
		if let Some(output) = reward {
			if crate::transaction::value(output) == 0 {
				return Err(Broken::NoValue);
			}
			let change = Change {
				position: done.next,
				before: EMPTY,
				after: crate::domain::hash(crate::domain::Domain::Output, &[output]),
			};
			self.changes.push(&change, &ways.output(&change));
		}
		self.close_outputs();
		self.doing.climbed(|at| self.changes.is_climbed(at));
		let given = part::Given {
			came: &self.within,
			run: [&self.from, to],
			doing: [&self.begun, &done],
			changed: &self.trees,
			counts: [self.names.count(), self.slots.count()],
			reward,
			closes,
		};
		let within = part::within_after(&given);
		if closes && within.open != [0; 32] {
			return Err(Broken::NotWhole);
		}
		if closes && within.made != within.spent {
			return Err(Broken::Unbalanced);
		}
		self.part = part::part(&given, &mut self.asked);
		(self.within, self.from) = (within, *to);
		Ok(())
	}

	/// How many outputs the leaf changes so far; and whether the one numbered `at`
	/// is changed at the node it was climbed to: for tests.
	#[cfg(all(test, not(coverage)))]
	pub(crate) fn changed(&self) -> usize {
		self.changes.len()
	}

	#[cfg(all(test, not(coverage)))]
	pub(crate) fn is_climbed(&self, at: usize) -> bool {
		self.changes.is_climbed(at)
	}

	/// A coin made: put in the state in the root's leaf, and listed in one ahead.
	fn made(&mut self, change: &Change, ways: &mut impl Ways) {
		match self.leaf {
			Leaf::Root => self.changes.push(change, &ways.output(change)),
			_ => self.put_on_list(&Entry::Made { coin: change.after }),
		}
	}

	/// The coin that the last item of `kind` spends: taken from the state in the
	/// root's leaf. In one ahead it's listed, and as many of its lowest levels
	/// are climbed as `ways` says to, if there's room.
	fn spent(&mut self, kind: Kind, change: &Change, ways: &mut impl Ways) {
		if self.leaf == Leaf::Root {
			return self.changes.push(change, &ways.output(change));
		}
		let (position, coin) = (change.position, change.before);
		let mut path = [EMPTY; LEVELS];
		let left = self.room.levels - self.coin_climbs.len();
		let levels = ways.climb(position, &mut path).min(left).min(LEVELS);
		let climbed = (levels > 0).then(|| {
			self.items.climbs(kind);
			let (number, asked) = (self.list.count(), &mut self.asked);
			let path = &path[..levels];
			(self.coin_climbs).push(number, (position, &coin), path, asked)
		});
		self.put_on_list(&Entry::Spent {
			position,
			coin,
			climbed,
		});
	}

	/// What an item does, put on the list; which the registers count.
	fn put_on_list(&mut self, entry: &Entry) {
		self.list.push(entry, &mut self.asked);
		self.entries.push(*entry);
		self.registers.count = self.list.count();
	}

	/// A change of the names or of the slots.
	fn named(&mut self, named: &Named, ways: &mut impl Ways) {
		let trees = &mut self.trees;
		let (changes, root) = match named.of {
			Tree::Names => (&mut self.names, &mut trees.names),
			Tree::Slots => (&mut self.slots, &mut trees.slots),
		};
		let mut path = [EMPTY; name::HEIGHT as usize];
		let path = &mut path[..changes.levels()];
		ways.named(named, path);
		let (leaves, count) = ([named.before, named.after], changes.count());
		let [before, after] = changes.push(named.place, leaves, count, path, &mut self.asked);
		assert!(before == *root, "a path that isn't of the state");
		*root = after;
	}

	/// The outputs' root, as all the leaf's changes of them leave it.
	fn close_outputs(&mut self) {
		let outputs = &mut self.trees.outputs;
		let [before, after] = self.changes.close(outputs, &mut self.asked);
		assert!(before == *outputs, "paths that aren't of the state");
		*outputs = after;
	}

	/// Closes the root's leaf, the block ending with it if `closes`: its row is
	/// made, and how far the block has come after it.
	fn close_root(&mut self, closes: bool) {
		self.close_outputs();
		let given = Given {
			came: &self.came,
			header: &self.header,
			mixed: (self.mixed.0, &self.mixed.1),
			last: (self.items.number(), &self.registers),
			trees: &self.began,
			kept: &self.kept,
			changed: &self.trees,
			closes,
		};
		self.root = block::root(&self.params, &given, &mut self.asked);
		let tip = self.header.id();
		self.within = block::within_after(&self.registers, &self.trees, &tip);
	}

	/// Closes a leaf ahead: with the end of its last transaction, if that's
	/// whole.
	fn close_ahead(&mut self) {
		let last = self.registers;
		let ends = last.is_whole();
		if ends {
			self.put_on_list(&ahead::end_of(&last));
			self.registers = last.between(self.list.count());
		}
		let after = Ahead {
			number: self.items.number(),
			registers: self.registers,
			list: *self.list.hash(),
		};
		self.ahead = ahead::part((&self.run, &last, &after), ends, &mut self.asked);
		(self.from, self.run) = (self.run, after);
	}

	/// Ends the block, with its last leaves, each given to `full`: how far the
	/// chain has come with it, as the proof states.
	pub fn end(&mut self, ways: &mut impl Ways, full: Full) -> Result<Reach, Broken> {
		if self.leaf == Leaf::Root {
			if let Some(output) = self.reward {
				self.output(&output, ways);
			}
			self.registers.end()?;
			self.close_root(true);
			full(self);
		} else {
			if !self.registers.is_whole() {
				return Err(Broken::NotWhole);
			}
			self.close_ahead();
			full(self);
			let reward = self.reward;
			self.do_list(reward.as_ref(), true, ways, full)?;
		}
		Ok(Reach {
			height: self.within.height,
			next: self.within.next,
			state: self.trees.state(),
			tip: self.within.tip,
		})
	}

	/// Ends the transactions gathered ahead of their block, with the last leaf:
	/// how far they've come, as its proof states.
	pub fn end_ahead(&mut self) -> Result<Ahead, Broken> {
		assert!(self.leaf.is_ahead(), "a leaf ahead");
		if !self.registers.is_whole() {
			return Err(Broken::NotWhole);
		}
		self.close_ahead();
		Ok(self.run)
	}

	/// How far the transactions ahead have come, after the leaf last closed.
	pub fn run(&self) -> &Ahead {
		&self.run
	}

	/// What the leaf ahead that was last closed lists, in its order: for
	/// whoever does it to the state.
	pub fn listed(&self) -> &[Entry] {
		&self.entries
	}

	/// The words of every table of the leaf, of `circuits`, made: divided
	/// among the prover's threads. And the tables, in the leaf's order
	/// ([`tables_of`]). It's for a leaf that has been closed: given to [`Full`],
	/// or ended. Each table is of the most rows a leaf of the room has
	/// ([`Proving::most`]), the rows a leaf doesn't use idle: so the proof
	/// of every leaf of a room is of one shape.
	pub fn tables<'a>(&'a mut self, circuits: &'a Circuits) -> Tables<'a> {
		let leaf = self.leaf;
		let own = tables_of(leaf);
		for at in own {
			self.at_least(*at, self.most[*at]);
		}
		let mut words = std::mem::replace(&mut self.words, [const { Vec::new() }; TABLES]);
		for &at in own {
			let circuit = circuits.table(leaf, at);
			let (size, words) = (self.size(circuit, at), &mut words[at]);
			assert!(
				size == (1 << circuit.log_cols) << self.most[at] && size <= words.capacity(),
				"more rows than there's room for"
			);
			words.clear();
			words.resize(size, 0);
			self.rows(circuit, at, words);
		}
		self.words = words;
		let public: &[u32] = match leaf {
			Leaf::Root => &self.root.public,
			Leaf::Ahead(_) | Leaf::AheadPolicies(_) => &self.ahead.public,
			Leaf::State(_) => &self.part.public,
		};
		let table = |at: usize| Table {
			circuit: circuits.table(leaf, at),
			words: &self.words[at],
			program: match at {
				table::TEXT => &circuits.text,
				table::CACHE => &circuits.cache,
				_ => &[],
			},
			public: match at {
				table::ROOT => public,
				_ => &[],
			},
		};
		let all = std::array::from_fn(|at| table(own.get(at).copied().unwrap_or(table::ROOT)));
		Tables {
			all,
			count: own.len(),
		}
	}

	/// Has the table `at` be of `2^log_rows` rows at the least. (The work's are
	/// of as many as it is, whatever else a leaf has.)
	fn at_least(&mut self, at: usize, log_rows: usize) {
		if let Some(kind) = kind_of(at) {
			return self.items.at_least(kind, log_rows);
		}
		match at {
			table::COMPRESSION => self.asked.at_least(log_rows),
			table::CLIMB => self.climbs.at_least(log_rows),
			table::WOTS => self.keys.at_least(log_rows),
			table::SIGNED => self.signatures.at_least(log_rows),
			table::CHANGE => self.changes.at_least(log_rows),
			table::SLOTS => self.slots.at_least(log_rows),
			table::NAMES => self.names.at_least(log_rows),
			table::WAY_KEYS => self.way_keys.at_least(log_rows),
			table::LOCKS => self.locks.at_least(log_rows),
			table::LIST => self.list.at_least(log_rows),
			table::COIN_CLIMB => self.coin_climbs.at_least(log_rows),
			table::COINS => self.doing.at_least(doing::Kind::Coins, log_rows),
			table::NAMED => self.doing.at_least(doing::Kind::Named, log_rows),
			_ => {}
		}
	}

	/// How many words the table `at` is, of the circuit `circuit`.
	fn size(&self, circuit: &Circuit, at: usize) -> usize {
		let log_rows = match (at, kind_of(at)) {
			(_, Some(kind)) => self.items.log_rows(kind),
			(table::ROOT, _) => 0,
			(table::TEXT, _) => return TEXT_ROW * WINDOWS,
			(table::CACHE, _) => return TEXT_ROW << self.params.log_cache,
			(table::COMPRESSION, _) => self.asked.log_rows(),
			(table::CLIMB, _) => self.climbs.log_rows(),
			(table::WOTS, _) => self.keys.log_rows(),
			(table::SIGNED, _) => self.signatures.log_rows(),
			(table::CHANGE, _) => self.changes.log_rows(),
			(table::SLOTS, _) => self.slots.log_rows(),
			(table::WORK_ITEMS, _) => self.work.log_rows(Of::Items),
			(table::STEPS, _) => self.work.log_rows(Of::Steps),
			(table::MIXING, _) => self.work.log_rows(Of::Mixing),
			(table::NAMES, _) => self.names.log_rows(),
			(table::WAY_KEYS, _) => self.way_keys.log_rows(),
			(table::LOCKS, _) => self.locks.log_rows(),
			(table::LIST, _) => self.list.log_rows(),
			(table::COIN_CLIMB, _) => self.coin_climbs.log_rows(),
			(table::COINS, _) => self.doing.log_rows(doing::Kind::Coins),
			(table::NAMED, _) => self.doing.log_rows(doing::Kind::Named),
			_ => unreachable!("no such table"),
		};
		(1 << circuit.log_cols) << log_rows
	}

	/// Into `out`, the rows of the table `at`, of the circuit `circuit`.
	fn rows(&self, circuit: &Circuit, at: usize, out: &mut [u32]) {
		if let Some(kind) = kind_of(at) {
			return self.items.rows(kind, circuit, out);
		}
		match at {
			table::ROOT => match self.leaf {
				Leaf::Root => block::rows(&self.root, &self.params, circuit, out),
				Leaf::Ahead(_) | Leaf::AheadPolicies(_) => ahead::rows(&self.ahead, circuit, out),
				Leaf::State(_) => part::rows(&self.part, circuit, out),
			},
			table::COMPRESSION => self.asked.rows(circuit, out),
			table::CLIMB => self.climbs.rows(circuit, out),
			table::WOTS => self.keys.rows(circuit, out),
			table::SIGNED => self.signatures.rows(circuit, out),
			table::CHANGE => self.changes.rows(circuit, out),
			table::SLOTS => self.slots.rows(circuit, out),
			table::TEXT => self.work.text(out),
			table::CACHE => self.work.cache(out),
			table::WORK_ITEMS => self.work.rows(Of::Items, circuit, out),
			table::STEPS => self.work.rows(Of::Steps, circuit, out),
			table::MIXING => self.work.rows(Of::Mixing, circuit, out),
			table::NAMES => self.names.rows(circuit, out),
			table::WAY_KEYS => self.way_keys.rows(circuit, out),
			table::LOCKS => self.locks.rows(circuit, out),
			table::LIST => self.list.rows(circuit, out),
			table::COIN_CLIMB => self.coin_climbs.rows(circuit, out),
			table::COINS => self.doing.rows(doing::Kind::Coins, circuit, out),
			table::NAMED => self.doing.rows(doing::Kind::Named, circuit, out),
			_ => unreachable!("no such table"),
		}
	}
}

/// The kind of item whose table the one numbered `at` is, if it's one's.
fn kind_of(at: usize) -> Option<Kind> {
	let runs: [(usize, &[Kind]); 2] = [(table::ITEMS, &KINDS), (table::AHEAD, &items::EVERY)];
	runs.into_iter().find_map(|(first, kinds)| {
		let which = at.checked_sub(first)?;
		kinds.get(which).copied()
	})
}

/// A leaf's tables, in its order ([`tables_of`]).
pub struct Tables<'a> {
	all: [Table<'a>; TABLES_MOST],
	count: usize,
}

impl<'a> std::ops::Deref for Tables<'a> {
	type Target = [Table<'a>];
	fn deref(&self) -> &[Table<'a>] {
		&self.all[..self.count]
	}
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::circuit::balanced;
	use crate::coins::{COIN, LAST_BLOCK, new_coins};
	use crate::domain::{self, Domain};
	use crate::logic::EMPTY;
	use crate::network::DEV;
	use crate::state_tree::Output;
	use crate::state_tree::tests::{Model, hash_of};
	use crate::test_support::allocations_during;
	use crate::transaction::{Address, Draft, Input, Transaction, output};
	use crate::work::MIX;
	use std::collections::BTreeMap;
	use std::sync::OnceLock;

	/// Work that's quick, of three ages.
	pub(crate) const SMALL: Params = Params {
		steps: 5,
		reads: 3,
		log_items: 6,
		log_most: 8,
		epoch: 10,
		log_cache: 6,
	};

	pub(crate) fn circuits() -> &'static Circuits {
		static MADE: OnceLock<Circuits> = OnceLock::new();
		MADE.get_or_init(|| Circuits::new(&DEV, SMALL))
	}

	// Keys whose halves differ, as a real key's do.
	pub(crate) const A: Address = *b"one key, its halves not the same";
	pub(crate) const B: Address = *b"and another key, of other halves";

	pub(crate) fn paid(address: &Address, value: u64) -> Output {
		output(address, value, &[9; 16])
	}

	/// A tree as its leaves' hashes, by place.
	pub(crate) struct Sparse {
		levels: usize,
		node: Domain,
		leaves: BTreeMap<u128, Hash>,
	}

	impl Sparse {
		fn new(levels: usize, node: Domain) -> Self {
			Self {
				levels,
				node,
				leaves: BTreeMap::new(),
			}
		}

		/// The hash of the part at `base`, of `height`.
		fn node(&self, base: u128, height: usize) -> Hash {
			let end = base.saturating_add(1 << height);
			if self.leaves.range(base..end).next().is_none() {
				return (0..height)
					.fold(EMPTY, |below, _| domain::hash(self.node, &[&below, &below]));
			}
			if height == 0 {
				return self.leaves[&base];
			}
			let half = 1 << (height - 1);
			let (low, high) = (
				self.node(base, height - 1),
				self.node(base + half, height - 1),
			);
			domain::hash(self.node, &[&low, &high])
		}

		fn root(&self) -> Hash {
			self.node(0, self.levels)
		}

		/// The path of `place` into `path`, and its leaf made `after`, from
		/// `before`.
		fn changed(&mut self, place: u128, [before, after]: [Hash; 2], path: &mut [Hash]) {
			for (level, beside) in path.iter_mut().enumerate() {
				*beside = self.node(((place >> level) ^ 1) << level, level);
			}
			assert_eq!(self.leaves.get(&place).copied().unwrap_or(EMPTY), before);
			match after == EMPTY {
				true => self.leaves.remove(&place),
				false => self.leaves.insert(place, after),
			};
		}
	}

	/// The state: its trees as their leaves' hashes; the records of the
	/// names; and what each slot keeps, as it was before the block.
	pub(crate) struct State {
		outputs: Sparse,
		names: Sparse,
		slots: Sparse,
		records: BTreeMap<u128, Record>,
		kept: BTreeMap<u32, Slot>,
		/// How many levels are climbed ahead, from each coin that's spent there.
		pub(crate) climbs: usize,
	}

	impl State {
		pub(crate) fn of(model: &Model) -> Self {
			let mut outputs = Sparse::new(LEVELS, Domain::StateNode);
			for (at, output) in model {
				let leaf = domain::hash(Domain::Output, &[output]);
				outputs.leaves.insert(u128::from(*at), leaf);
			}
			Self {
				outputs,
				names: Sparse::new(name::HEIGHT as usize, Domain::NamesNode),
				slots: Sparse::new(SLOTS_HEIGHT as usize, Domain::SlotsNode),
				records: BTreeMap::new(),
				kept: BTreeMap::new(),
				climbs: 0,
			}
		}

		/// The roots of its trees.
		pub(crate) fn trees(&self) -> Trees {
			let roots = [&self.outputs, &self.names, &self.slots].map(Sparse::root);
			Trees::of(&roots[0], &roots[1], &roots[2])
		}

		/// Its hash, as a header names it.
		pub(crate) fn root(&self) -> Hash {
			self.trees().state()
		}

		/// The root of its outputs.
		pub(crate) fn outputs(&self) -> Hash {
			self.outputs.root()
		}

		/// With `record` registered.
		pub(crate) fn register(&mut self, record: &Record) {
			let place = record.name.place();
			self.names.leaves.insert(place, record.hash());
			self.records.insert(place, *record);
		}

		/// With `slot` where its block writes it.
		pub(crate) fn keep(&mut self, slot: &Slot) {
			let at = slots::of(slot.height);
			self.slots.leaves.insert(at.into(), slot.leaf());
			self.kept.insert(at, *slot);
		}

		/// The path of `change`, and the change made.
		pub(crate) fn changed(&mut self, change: &Change) -> [Hash; LEVELS] {
			let mut path = [EMPTY; LEVELS];
			let leaves = [change.before, change.after];
			(self.outputs).changed(change.position.into(), leaves, &mut path);
			path
		}
	}

	impl Ways for State {
		fn output(&mut self, change: &Change) -> [Hash; LEVELS] {
			self.changed(change)
		}

		fn named(&mut self, named: &Named, path: &mut [Hash]) {
			let leaves = [named.before, named.after];
			match named.of {
				Tree::Names => self.names.changed(named.place, leaves, path),
				Tree::Slots => self.slots.changed(named.place, leaves, path),
			}
		}

		fn record(&mut self, place: u128) -> Option<Record> {
			self.records.get(&place).copied()
		}

		fn slot(&mut self, slot: u32) -> Option<Slot> {
			self.kept.get(&slot).copied()
		}

		fn climb(&mut self, position: u64, path: &mut [Hash; LEVELS]) -> usize {
			for (level, beside) in path[..self.climbs].iter_mut().enumerate() {
				let place = ((position >> level) ^ 1) << level;
				*beside = self.outputs.node(place.into(), level);
			}
			self.climbs
		}
	}

	/// The ways of a block that changes no outputs.
	pub(crate) fn none(_: &Change) -> [Hash; LEVELS] {
		unreachable!("no outputs")
	}

	pub(crate) fn unspent() -> Model {
		[(3, paid(&A, 100)), (5, paid(&A, 200)), (8, paid(&B, 300))].into()
	}

	pub(crate) fn spend(unspent: &Model, positions: &[u64], outputs: &[Output]) -> Draft {
		let key = |p: &u64| *crate::transaction::address(&unspent[p]);
		let inputs: Vec<_> = positions
			.iter()
			.map(|p| (key(p), Input::of(*p, &unspent[p])))
			.collect();
		Draft::new(&inputs, outputs).unwrap()
	}

	/// Two payments, one with two signers, and the reward, after `came`.
	pub(crate) fn drafts(came: &Reach) -> Vec<Draft> {
		let unspent = unspent();
		let first = spend(&unspent, &[3, 8], &[paid(&B, 50), paid(&A, 240)]);
		let second = spend(&unspent, &[5], &[paid(&B, 195)]);
		let coins = new_coins(came.height + 1).unwrap();
		let reward = Draft::new(&[], &[paid(&A, 115 + coins)]).unwrap();
		vec![first, second, reward]
	}

	pub(crate) fn signed(draft: &Draft) -> Signed<'_> {
		Signed::without_checking(Transaction::read(draft.as_bytes()).unwrap())
	}

	pub(crate) fn came() -> Reach {
		Reach {
			height: 14,
			next: 20,
			state: State::of(&unspent()).root(),
			tip: [4; 32],
		}
	}

	/// The header the chain holds at `came`'s height, worked as `params`
	/// has it.
	pub(crate) fn header(came: &Reach, params: &Params) -> Header {
		let header = Header {
			before: came.tip,
			height: came.height,
			time: 1000,
			body: [5; 32],
			state: came.state,
			statement: came.hash(),
			aux: [6; 32],
			mix: [0; 32],
			nonce: [7; 32],
		};
		let seed = work::seed(&header.work(), &header.nonce);
		let mask = params.mask_at(came.height);
		let mix: [u32; MIX] =
			work::mixing(params.reads, mask, &seed, |index| work::item(params, index));
		let bytes: Vec<u8> = mix.iter().flat_map(|word| word.to_le_bytes()).collect();
		Header {
			mix: domain::hash(Domain::WorkMix, &[&bytes]),
			..header
		}
	}

	pub(crate) const ROOM: Room = Room {
		transactions: 3,
		signers: 3,
		inputs: 3,
		outputs: 4,
		signatures: 3,
		..Room::NONE
	};

	/// The block of `drafts`, the last of them its reward, once it's begun: how
	/// far the chain comes.
	pub(crate) fn all_of(
		proving: &mut Proving,
		drafts: &[Draft],
		ways: &mut impl Ways,
		full: Full,
	) -> Result<Reach, Broken> {
		let (reward, rest) = drafts.split_last().unwrap();
		for draft in rest {
			proving.transaction(&signed(draft), ways, full)?;
		}
		proving.reward(&signed(reward))?;
		proving.end(ways, full)
	}

	/// The block of `drafts` after `came`, gathered in one leaf: how far it
	/// comes, and the state's root after it.
	fn gathered(
		proving: &mut Proving,
		came: &Reach,
		drafts: &[Draft],
		header: &Header,
	) -> (Result<Reach, Broken>, Hash) {
		let mut state = State::of(&unspent());
		let trees = state.trees();
		proving.begin(came, header, &trees, &mut state).unwrap();
		let mut leaves = 0;
		let after = all_of(proving, drafts, &mut state, &mut |_| leaves += 1);
		assert_eq!(leaves, usize::from(after.is_ok()));
		(after, state.root())
	}

	/// Whether every table holds but the hashing's and those of `but`, and
	/// all that's asked is done. The hashing's holds as its own tests say,
	/// and is slow to look through: what it's asked is what's looked at.
	fn holds_but(tables: &[Table], but: &[usize]) -> bool {
		let looked = |at: &usize| *at != table::COMPRESSION && !but.contains(at);
		let others = tables.iter().enumerate().filter(|(at, _)| looked(at));
		others.clone().all(|(_, table)| table.broken().is_none()) && balanced(tables)
	}

	fn holds_but_signatures(tables: &[Table]) -> bool {
		holds_but(tables, &[table::SIGNED])
	}

	#[test]
	fn a_block() {
		// It comes to the next height, past its outputs, to the state its
		// changes leave and to the header before's id: as the root states.
		let came = came();
		let header = header(&came, &SMALL);
		let mut proving = Proving::with_room(&DEV, circuits(), ROOM);
		let (after, root) = gathered(&mut proving, &came, &drafts(&came), &header);
		let after = after.unwrap();
		let expected = Reach {
			height: 15,
			next: 24,
			state: root,
			tip: header.id(),
		};
		assert_eq!(after, expected);
		assert_eq!(proving.changes.len(), 7);
		let most = proving.most();
		let tables = proving.tables(circuits());
		// Every table is of the most rows a block of the room has, though
		// this block uses fewer: so every block of a room is proven in one
		// shape.
		let rows: Vec<usize> = tables.iter().map(Table::rows).collect();
		assert_eq!(rows, most.map(|most| 1 << most));
		assert_eq!(
			tables[table::ROOT].public,
			&block::stated(&came.hash(), &after.hash())
		);
		// Its signatures are none, so the table of them doesn't hold; but
		// all else does, and what's asked is done.
		assert!(tables[table::SIGNED].broken().is_some());
		assert!(holds_but_signatures(&tables));
		// Another block, gathered with the same room.
		let later = Reach { height: 15, ..came };
		let header = crate::block_proof::tests::header(&later, &SMALL);
		let (again, _) = gathered(&mut proving, &later, &drafts(&later), &header);
		assert_eq!(again.unwrap().height, 16);
		assert!(holds_but_signatures(&proving.tables(circuits())));
	}

	#[test]
	fn a_reward_alone() {
		// The outputs' root as the state's file has it.
		let came = came();
		assert_eq!(hash_of(&unspent()), State::of(&unspent()).outputs());
		let header = header(&came, &SMALL);
		let reward = Draft::new(&[], &[paid(&A, 1500 * COIN)]).unwrap();
		let mut proving = Proving::with_room(
			&DEV,
			circuits(),
			Room {
				transactions: 1,
				outputs: 1,
				..Room::NONE
			},
		);
		let (after, _) = gathered(&mut proving, &came, std::slice::from_ref(&reward), &header);
		assert_eq!(after.unwrap().next, 21);
		let tables = proving.tables(circuits());
		assert!(holds_but(&tables, &[]));
		// In a room for more: every table of the room's most rows, nearly
		// all idle, and holding.
		let mut roomy = Proving::with_room(&DEV, circuits(), ROOM);
		let (after, _) = gathered(&mut roomy, &came, &[reward], &header);
		assert_eq!(after.unwrap().next, 21);
		let most = roomy.most();
		assert!(roomy.changes.log_rows() < most[table::CHANGE]);
		let tables = roomy.tables(circuits());
		let rows: Vec<usize> = tables.iter().map(Table::rows).collect();
		assert_eq!(rows, most.map(|most| 1 << most));
		assert!(holds_but(&tables, &[]));
	}

	#[test]
	fn the_same_output_twice_is_two() {
		// A payment of two outputs the same, bytes and all: each has its
		// place, and one is spent while the other is left.
		let came = came();
		let twin = paid(&A, 100);
		let coins = new_coins(came.height + 1).unwrap();
		let pays = spend(&unspent(), &[5], &[twin, twin]);
		let reward = Draft::new(&[], &[paid(&A, coins)]).unwrap();
		let mut state = State::of(&unspent());
		let mut proving = Proving::with_room(&DEV, circuits(), ROOM);
		let mut block = |came: &Reach, state: &mut State, drafts: &[Draft]| {
			let (trees, header) = (state.trees(), header(came, &SMALL));
			proving.begin(came, &header, &trees, state).unwrap();
			let after = all_of(&mut proving, drafts, state, &mut |_| ()).unwrap();
			assert!(holds_but_signatures(&proving.tables(circuits())));
			assert_eq!(after.state, state.root());
			after
		};
		let after = block(&came, &mut state, &[pays, reward.clone()]);
		assert_eq!(after.next, 23);
		let leaf = domain::hash(Domain::Output, &[&twin]);
		let at = |state: &State, position| state.outputs.leaves.get(&position).copied();
		assert_eq!([20, 21].map(|to| at(&state, to)), [Some(leaf); 2]);
		// The next block spends the one at 21.
		let spends = Draft::new(&[(A, Input::of(21, &twin))], &[paid(&B, 100)]).unwrap();
		block(&after, &mut state, &[spends, reward]);
		assert_eq!([20, 21].map(|to| at(&state, to)), [Some(leaf), None]);
	}

	#[test]
	fn the_work_is_of_the_header_befores_height() {
		// The header before is the last of an age, and the block the first
		// of the next: the pairs are those of the header's.
		let came = Reach {
			height: 19,
			..came()
		};
		assert_ne!(SMALL.mask_at(19), SMALL.mask_at(20));
		let reward = Draft::new(&[], &[paid(&A, 1500 * COIN)]).unwrap();
		let mut proving = Proving::with_room(&DEV, circuits(), ROOM);
		let header = header(&came, &SMALL);
		let (after, _) = gathered(&mut proving, &came, &[reward], &header);
		assert_eq!(after.unwrap().height, 20);
		assert!(holds_but(&proving.tables(circuits()), &[]));
	}

	#[test]
	fn a_block_of_another_header_isnt_the_chains() {
		// The header before is to state how far the chain had come, and go
		// on from its tip: one that doesn't, which the root opens as though
		// it did, has another id than its own: so the leaf doesn't state how
		// far the chain comes with it.
		let came = came();
		let header = header(&came, &SMALL);
		let states_it = |header: &Header| {
			let mut proving = Proving::with_room(&DEV, circuits(), ROOM);
			let (after, _) = gathered(&mut proving, &came, &drafts(&came), header);
			let after = after.unwrap();
			assert_eq!(after.tip, header.id());
			let tables = proving.tables(circuits());
			let stated = ends(tables[table::ROOT].public);
			assert_eq!(stated[0], came.hash());
			stated[1] == after.hash()
		};
		assert!(states_it(&header));
		for other in [
			Header {
				statement: [1; 32],
				..header
			},
			Header {
				before: [1; 32],
				..header
			},
		] {
			assert!(!states_it(&other));
		}
		// And one whose mix is another has another id too.
		let other = Header {
			nonce: [8; 32],
			..header
		};
		assert!(!states_it(&other));
	}

	#[test]
	fn a_block_that_isnt_one_is_refused() {
		let came = came();
		let header = header(&came, &SMALL);
		let mut proving = Proving::with_room(&DEV, circuits(), ROOM);
		let trees = State::of(&unspent()).trees();
		// Past the last, or after a height that goes round.
		for height in [LAST_BLOCK, u32::MAX] {
			assert_eq!(
				proving.begin(&Reach { height, ..came }, &header, &trees, &mut none),
				Err(Broken::PastLast)
			);
		}
		// With more paid than was given, or a transaction not finished.
		let mut drafts = drafts(&came);
		drafts[2] = Draft::new(&[], &[paid(&A, 116 + 1500 * COIN)]).unwrap();
		assert_eq!(
			gathered(&mut proving, &came, &drafts, &header).0,
			Err(Broken::Unbalanced)
		);
		// With a reward that's more than one output, or spends.
		let mut state = State::of(&unspent());
		let more = Draft::new(&[], &[paid(&A, 1), paid(&A, 1)]).unwrap();
		let spends = spend(&unspent(), &[5], &[paid(&A, 200)]);
		for reward in [more, spends] {
			let trees = state.trees();
			proving.begin(&came, &header, &trees, &mut state).unwrap();
			let refused = proving.reward(&signed(&reward));
			assert_eq!(refused, Err(Broken::OutOfPlace));
			state = State::of(&unspent());
		}
		let trees = state.trees();
		proving.begin(&came, &header, &trees, &mut state).unwrap();
		let later = Input::of(20, &paid(&A, 1));
		let late = Draft::new(&[(A, later)], &[paid(&B, 1)]).unwrap();
		let mut takes = || proving.transaction(&signed(&late), &mut state, &mut |_| ());
		assert_eq!(takes(), Err(Broken::NotEarlier));
		// And after that, it isn't whole: another is refused.
		assert_eq!(takes(), Err(Broken::NotWhole));
	}

	/// Rooms so small that a block is of many leaves: the root's has room for
	/// the reward alone. Those ahead are of one of each thing but two outputs, of
	/// four outputs, and of policies of few keys.
	pub(crate) const LITTLE: Room = Room {
		transactions: 1,
		signers: 1,
		inputs: 1,
		outputs: 1,
		signatures: 1,
		..Room::NONE
	};
	/// (Each may climb so many levels from what it spends.)
	const NAMED: Room = Room {
		levels: 8,
		outputs: 2,
		commits: 1,
		reveals: 1,
		updates: 1,
		..LITTLE
	};
	const PAID: Room = Room {
		transactions: 1,
		outputs: 4,
		..Room::NONE
	};
	const BOUND: Room = Room {
		levels: 24,
		transactions: 2,
		outputs: 2,
		signatures: 3,
		policies: 2,
		covered: 2,
		keys: 5,
		..LITTLE
	};
	/// A state's, for what any one of those lists.
	const DOES: StateRoom = StateRoom {
		hashes: 1024,
		nodes: 256,
		blocks: 32,
		coins: 16,
		names: 2,
		slots: 4,
	};
	/// And one for what several do.
	pub(crate) const WIDE: StateRoom = StateRoom {
		hashes: 4096,
		nodes: 512,
		blocks: 64,
		coins: 64,
		names: 4,
		slots: 16,
	};
	pub(crate) const LITTLE_ROOMS: Rooms<'static> = Rooms {
		root: Some(LITTLE),
		ahead: &[NAMED, PAID],
		state: &[DOES],
	};
	pub(crate) const POLICY_ROOMS: Rooms<'static> = Rooms {
		ahead: &[NAMED, PAID, BOUND],
		..LITTLE_ROOMS
	};
	const _: () = done_by(&POLICY_ROOMS);

	/// Which leaf one is, and what it states.
	pub(crate) type Stated = (Leaf, Vec<u32>);

	/// Takes a leaf's tables: that each table is of its most rows, and all
	/// holds but the signatures. What it states.
	pub(crate) fn leafed(proving: &mut Proving) -> Stated {
		let (leaf, most) = (proving.leaf(), proving.most());
		let tables = proving.tables(circuits());
		let shapes = circuits().of(leaf).zip(tables.iter());
		assert!(
			shapes
				.clone()
				.all(|(circuit, table)| std::ptr::eq(circuit, table.circuit))
		);
		assert_eq!(shapes.count(), tables.len());
		let count = tables_of(leaf).len();
		assert_eq!(tables.len(), count);
		let rows = tables.iter().map(Table::rows);
		assert!(rows.eq(most[..count].iter().map(|most| 1 << most)));
		assert!(holds_but_signatures(&tables), "{leaf:?}");
		(leaf, tables[table::ROOT].public.to_vec())
	}

	/// The hashes that a leaf states: what it begins from and ends with; and for
	/// a state's, what the list it does does.
	pub(crate) fn ends(stated: &[u32]) -> Vec<Hash> {
		let (hashes, rest) = stated.as_chunks::<8>();
		assert!(rest.is_empty());
		let hash = |words: &[u32; 8]| -> Hash {
			std::array::from_fn(|at| words[at / 4].to_le_bytes()[at % 4])
		};
		hashes.iter().map(hash).collect()
	}

	/// That `leaves` are a block's: the root's from how far the chain had `come`,
	/// and each state's from what the one before ended with, by the list of the
	/// leaf ahead before it; which are a run, each from what the one before ended
	/// with. What the block ends with.
	pub(crate) fn follows(leaves: &[Stated], came: &Hash) -> Hash {
		let (root, rest) = leaves.split_first().unwrap();
		let root = (root.0, ends(&root.1));
		assert_eq!((root.0, root.1.len(), root.1[0]), (Leaf::Root, 2, *came));
		let (mut at, mut run) = (root.1[1], None);
		for pair in rest.chunks(2) {
			let [(ahead, listed), (state, done)] = pair else {
				panic!("a list that isn't done");
			};
			assert!(ahead.is_ahead() && matches!(state, Leaf::State(_)));
			let (listed, done) = (ends(listed), ends(done));
			assert_eq!((done[0], &done[2..]), (at, &listed[..]));
			assert!(run.is_none_or(|run| run == listed[0]));
			(at, run) = (done[1], Some(listed[1]));
		}
		at
	}

	/// The block of `drafts` after `came`, the last of them its reward, gathered
	/// in leaves of `rooms` from `state`: how far it comes, and its leaves. Each
	/// holds, and they follow one another; the state is as its changes leave it;
	/// and they're as many as they're counted to be.
	pub(crate) fn in_leaves(
		rooms: &Rooms<'static>,
		came: &Reach,
		state: &mut State,
		drafts: &[Draft],
	) -> (Reach, Vec<Leaf>) {
		let mut proving = Proving::with_rooms(&DEV, circuits(), rooms);
		let (trees, header) = (state.trees(), header(came, &SMALL));
		proving.begin(came, &header, &trees, state).unwrap();
		let mut leaves = Vec::new();
		let mut full = |proving: &mut Proving| leaves.push(leafed(proving));
		let after = all_of(&mut proving, drafts, state, &mut full).unwrap();
		assert_eq!(after.state, state.root());
		assert_eq!(follows(&leaves, &came.hash()), after.hash());
		let mut counted = super::Leaves::new(rooms);
		for draft in &drafts[..drafts.len() - 1] {
			counted.add(&signed(draft).transaction());
		}
		assert_eq!(counted.count(), leaves.len());
		(after, leaves.into_iter().map(|(leaf, _)| leaf).collect())
	}

	/// The leaves of a block whose lists are of `ahead`.
	fn of_lists(ahead: &[Leaf]) -> Vec<Leaf> {
		let each = ahead.iter().flat_map(|leaf| [*leaf, Leaf::State(0)]);
		std::iter::once(Leaf::Root).chain(each).collect()
	}

	pub(crate) fn record(name: &str, owner: Address) -> Record {
		Record {
			name: name::Name::new(name).unwrap(),
			owner,
			value: [5; 32],
			data: [6; 32],
		}
	}

	/// A block whose payment commits to a name, reveals another and hands
	/// a third to another owner; with the state before it, in which the
	/// third is its owner's and the second's commitment is kept, in the slot
	/// of a block that showed a secret too. The slot the block writes has
	/// what one long before left there.
	pub(crate) fn naming(came: &Reach) -> (Vec<Draft>, State) {
		let unspent = unspent();
		let mut state = State::of(&unspent);
		let salt = [8; 32];
		let alice = record("alice", A);
		let slot = Slot::begun(2, came.height - 5).showing(&[3; 32]);
		state.keep(&slot.committed(&alice.commit(&salt)));
		let old = Slot::begun(1, came.height + 1).committed(&[9; 32]);
		state.keep(&old);
		state.register(&record("bob", B));
		let ops = [
			Op::Commit {
				commitment: [7; 32],
			},
			Op::Reveal {
				record: alice,
				salt,
				height: came.height - 5,
			},
		];
		let inputs = [
			(A, Input::of(3, &unspent[&3])),
			(B, Input::of(8, &unspent[&8])),
		];
		let updates = [(B, record("bob", A))];
		let paying = Draft::with_names(&inputs, &[paid(&A, 350)], &ops, &updates).unwrap();
		let coins = new_coins(came.height + 1).unwrap();
		let reward = Draft::new(&[], &[paid(&A, 50 + coins)]).unwrap();
		(vec![paying, reward], state)
	}

	#[test]
	fn a_block_of_operations_on_names() {
		// Not in the root's leaf, which has no room for them. The block comes to
		// the state its changes leave, the names' and the slots' with the outputs'.
		let (drafts, mut state) = naming(&came());
		let (came, trees) = (came_with(&state), state.trees());
		let rooms = Rooms {
			root: Some(ROOM),
			..LITTLE_ROOMS
		};
		let (_, leaves) = in_leaves(&rooms, &came, &mut state, &drafts);
		assert_ne!(state.trees().names, trees.names);
		assert_ne!(state.trees().slots, trees.slots);
		assert_eq!(leaves, of_lists(&[Leaf::Ahead(0); 2]));
	}

	/// The keys of the tests' policies.
	const KEYS: [Address; 3] = [A, B, [3; 32]];

	/// What a block of policies spends, and what they are: one of a name's
	/// owner, two of three keys and of an age; a channel's, with a lock; one
	/// that binds its outputs, signed by none; and one of three keys, twice.
	pub(crate) struct Policies {
		pub drafts: Vec<Draft>,
		pub state: State,
	}

	/// A block of policies of `keys` after `came`, with nothing of their conditions
	/// broken: or if `young`, the first's outputs too young.
	pub(crate) fn policies(came: &Reach, keys: [Address; 3], young: bool) -> Policies {
		use crate::policy::{Outputs, Policy, Way, cover, lock};
		use crate::transaction::Using;
		let [a, b, _] = keys;
		let (secret, channel) = ([8; 32], [0xc4; 32]);
		let bound = [paid(&a, 30), paid(&b, 31)];
		let owner = [
			Way::OPEN,
			Way {
				older: 5,
				..Way::signed(2, &keys)
			},
		];
		let state_of = [
			Way::signed(2, &keys[..2]),
			Way {
				lock: Some(lock(&secret)),
				after: came.height + 1,
				outputs: Outputs::Channel { channel, above: 8 },
				..Way::signed(2, &keys[..2])
			},
		];
		let these = [Way {
			outputs: Outputs::These(cover(&bound)),
			..Way::OPEN
		}];
		let three = [Way::signed(3, &keys)];
		let [owner, state_of, these, three] =
			[&owner[..], &state_of[..], &these[..], &three[..]].map(Policy);
		let unspent: Model = [
			(1, paid(&owner.address(), 100)),
			(2, paid(&owner.address(), 50)),
			(4, paid(&state_of.address(), 1000)),
			(6, paid(&these.address(), 70)),
			(7, paid(&a, 500)),
			(9, paid(&three.address(), 10)),
			(10, paid(&three.address(), 11)),
		]
		.into();
		let input = |at: u64| Input::of(at, &unspent[&at]);
		let using = |policy, way, inputs| Using {
			policy,
			way,
			inputs,
			updates: &[],
			signing: 0b11,
			secret: None,
			state: 0,
			covered: 0,
		};
		let spent = [vec![1, 2], vec![4], vec![6], vec![9], vec![10]];
		let spent = spent.map(|spent| spent.into_iter().map(input).collect::<Vec<_>>());
		let mut state = State::of(&unspent);
		state.register(&record("carol", owner.address()));
		// The slot of the block that the first's outputs are to be before.
		let first = if young { 2 } else { 3 };
		state.keep(&Slot::begun(first, came.height + 1 - 4).showing(&[1; 32]));
		let handed = [record("carol", b)];
		let first = Using {
			updates: &handed,
			signing: 0b101,
			..using(owner, 1, &spent[0])
		};
		let second = Using {
			secret: Some(secret),
			state: 9,
			covered: 2,
			..using(state_of, 1, &spent[1])
		};
		let third = Using {
			signing: 0,
			covered: 2,
			..using(these, 0, &spent[2])
		};
		let outputs = [paid(&a, 600), paid(&b, 400), paid(&a, 500)];
		let left = [bound[0], bound[1], paid(&b, 9)];
		let made = |inputs: &[(Address, Input)], used, outputs: &[Output]| {
			Draft::with_policies(inputs, &[used], outputs).unwrap()
		};
		let mut drafts = vec![
			made(&[], first, &[paid(&a, 150)]),
			made(&[(a, input(7))], second, &outputs),
			made(&[], third, &left),
		];
		for inputs in &spent[3..] {
			let used = Using {
				signing: 0b111,
				..using(three, 0, inputs)
			};
			drafts.push(made(&[], used, &[paid(&a, inputs[0].value)]));
		}
		let coins = new_coins(came.height + 1).unwrap();
		drafts.push(Draft::new(&[], &[paid(&a, coins)]).unwrap());
		Policies { drafts, state }
	}

	/// How far the chain came before a block that begins with `state`.
	fn came_with(state: &State) -> Reach {
		Reach {
			state: state.root(),
			..came()
		}
	}

	#[test]
	fn a_room_has_rows_for_every_change() {
		// What's spent may be far from all the rest; what's made is side by side,
		// but may begin at the last place under many nodes.
		let root = shared::most(ROOT_ROOM.spends(), ROOT_ROOM.makes());
		let root = (ROOT_ROOM.spends(), ROOT_ROOM.makes(), root);
		// (With the reward.)
		let state = |room: &Room| {
			(
				room.spends(),
				room.makes() + 1,
				StateRoom::most_of(room).nodes,
			)
		};
		for (spent, made, most) in AHEAD_ROOMS.iter().map(state).chain([root]) {
			let (spent, made) = (spent as u64, made as u64);
			let apart = (1 << LEVELS) / spent;
			let places = (0..spent).map(|at| at * apart + apart / 2);
			let places = places.chain((0..made).map(|at| (1 << 40) - 1 + at));
			let nodes: std::collections::BTreeSet<(usize, u64)> = places
				.flat_map(|at| (1..=LEVELS).map(move |height| (height, at >> height)))
				.collect();
			assert!(nodes.len() <= most, "{spent} and {made}: {}", nodes.len());
		}
	}

	#[test]
	fn a_part_ahead_has_room_for_all_that_its_items_list() {
		use crate::list::Climbed;
		// To the block: a head's end, and one more at the part's own; what's spent
		// or made; what an operation does; and of a policy, what it spends, an age
		// and a secret. And one more for each coin that there's a level to climb of.
		let hash = [1; 32];
		let of =
			|entries: &[Entry]| -> usize { entries.iter().map(|entry| entry.blocks().1).sum() };
		let end = of(&[Entry::End { spent: 1, made: 1 }]);
		let spent = Entry::Spent {
			position: 1,
			coin: hash,
			climbed: None,
		};
		let climbed = Entry::Spent {
			position: 1,
			coin: hash,
			climbed: Some(Climbed {
				levels: 1,
				nodes: [hash; 2],
			}),
		};
		let made = of(&[Entry::Made { coin: hash }]);
		let committed = of(&[Entry::Committed { commitment: hash }]);
		let revealed = of(&[Entry::Revealed {
			height: 1,
			commitment: hash,
			place: 1,
			record: hash,
		}]);
		let updated = of(&[Entry::Updated {
			place: 1,
			was: hash,
			record: hash,
		}]);
		let aged = Entry::Aged {
			height: 1,
			first: 1,
		};
		let policy = of(&[spent, aged, Entry::Shown { secret: hash }]);
		for room in AHEAD_ROOMS.iter().chain(POLICY_ROOMS.ahead) {
			let coins = room.inputs * of(&[spent]) + (room.outputs + room.covered) * made;
			let names = room.commits * committed + room.reveals * revealed + room.updates * updated;
			let ends = (room.transactions + 1) * end;
			let all = ends + coins + names + room.policies * policy;
			assert_eq!(room.unclimbed(), all);
			let more = room.spends().min(room.levels) * (of(&[climbed]) - of(&[spent]));
			assert_eq!(room.listed(), all + more);
		}
	}

	#[test]
	fn the_leaves_are_of_sizes_that_there_is_memory_for() {
		// What a prover has in memory of a leaf goes by its tables' words, each at
		// its most rows. Each has rows for the most that a leaf of its room asks.
		let main = crate::network::MAIN;
		let circuits = Circuits::new(&main, crate::work::Params::MAIN);
		let words = |leaf: Leaf| -> usize {
			let most = ROOMS.most_of(&circuits, leaf);
			let tables = circuits.of(leaf).zip(most);
			tables
				.map(|(circuit, rows)| 1 << (circuit.log_cols + rows))
				.sum()
		};
		let all: Vec<usize> = ROOMS.leaves().map(words).collect();
		let ahead = [52_132_096, 208_527_616, 40_177_536, 51_376_384, 104_476_928];
		let states = [20_546_560, 84_476_928, 168_952_832];
		assert_eq!((all[0], &all[1..6]), (31_139_328, &ahead[..]));
		assert_eq!(all[6..], states);
		for leaf in ROOMS.leaves() {
			let most = ROOMS.most_of(&circuits, leaf);
			let rows = |table: usize| {
				let at = tables_of(leaf).iter().position(|at| *at == table);
				1 << most[at.unwrap()]
			};
			let hashes = rows(table::COMPRESSION);
			match leaf {
				Leaf::Root => {}
				Leaf::Ahead(at) | Leaf::AheadPolicies(at) => {
					let room = &AHEAD_ROOMS[at];
					assert!(room.asks() + room.listed() + ahead::ASKS <= hashes);
					assert!(room.listed() <= rows(table::LIST));
				}
				Leaf::State(at) => {
					let room = &STATE_ROOMS[at];
					assert_eq!(room.hashes, hashes);
					assert_eq!(room.nodes, rows(table::CHANGE));
					assert_eq!(room.blocks, rows(table::LIST));
					assert_eq!(room.coins, rows(table::COINS));
					assert!(room.names + room.slots <= rows(table::NAMED));
				}
			}
		}
	}

	#[test]
	fn what_a_leaf_ahead_lists_a_states_has_room_to_do() {
		let done = |room: &Room, states: &[StateRoom]| {
			states
				.iter()
				.position(|state| state.takes(room))
				.expect("room to do it")
		};
		let by = AHEAD_ROOMS.each_ref().map(|room| done(room, &STATE_ROOMS));
		assert_eq!(by, [0, 2, 1, 0, 1]);
		// Not in a room with less of anything.
		let (state, all) = (DOES, NAMED);
		assert!(state.takes(&all) && state.takes(&BOUND));
		let less = |to: fn(&mut StateRoom)| {
			let mut state = state;
			to(&mut state);
			state
		};
		for state in [
			less(|state| state.hashes /= 2),
			less(|state| state.nodes /= 2),
			less(|state| state.blocks /= 2),
			less(|state| state.coins /= 2),
			less(|state| state.slots = 3),
		] {
			assert!(!state.takes(&BOUND), "{state:?}");
		}
		assert!(!less(|state| state.names = 1).takes(&all));
		// However many commits and reveals there's room for, a block has so many.
		let many = Room {
			commits: 4,
			reveals: 0,
			updates: 0,
			..NAMED
		};
		assert!(less(|state| (state.names, state.slots) = (0, 1)).takes(&many));
	}

	#[test]
	fn a_block_of_policies() {
		// The block comes to the state its changes leave.
		let Policies { drafts, mut state } = policies(&came(), KEYS, false);
		let came = came_with(&state);
		let rooms = Rooms {
			root: Some(ROOM),
			..POLICY_ROOMS
		};
		let (_, leaves) = in_leaves(&rooms, &came, &mut state, &drafts);
		// The name is its new owner's; the block's slot has the secret; and
		// the slot that was looked at is as it was.
		let handed = record("carol", B);
		assert_eq!(state.names.leaves[&handed.name.place()], handed.hash());
		let own = Slot::begun(came.next, came.height + 1).showing(&[8; 32]);
		let theirs = Slot::begun(3, came.height - 3).showing(&[1; 32]);
		for slot in [own, theirs] {
			let at = u128::from(slots::of(slot.height));
			assert_eq!(state.slots.leaves[&at], slot.leaf());
		}
		assert_eq!(state.slots.leaves.len(), 2);
		// A policy's name goes on in a leaf that has names. The third's
		// outputs, and the last's keys, are more than there's room for with
		// what's there: each begins another leaf.
		let (names, bound) = (Leaf::Ahead(0), Leaf::AheadPolicies(2));
		assert_eq!(leaves, of_lists(&[bound, names, bound, bound, bound]));
	}

	#[test]
	fn a_policys_signers_are_in_its_part() {
		// Each as a channel's end is put out: a policy that two sign, with
		// an output that it binds, and a signer who pays the fee and takes
		// the change. A part has room for one's signatures, so it's a part
		// each: no signer's is begun in a part that has no policies. The
		// last goes on with more outputs than there's room for, with no
		// policy to come: in a part of any kind.
		use crate::policy::{Outputs, Policy, Way, cover};
		use crate::transaction::Using;
		let keys = [A, B];
		let bound = [paid(&B, 90)];
		let ways = [Way {
			outputs: Outputs::These(cover(&bound)),
			..Way::signed(2, &keys)
		}];
		let policy = Policy(&ways);
		let mut unspent: Model = (0..3)
			.flat_map(|at| {
				[
					(2 * at, paid(&policy.address(), 90)),
					(2 * at + 1, paid(&A, 7)),
				]
			})
			.collect();
		unspent.insert(6, paid(&B, 3));
		let mut state = State::of(&unspent);
		let came = came_with(&state);
		let input = |at: u64| Input::of(at, &unspent[&at]);
		let mut drafts = vec![spend(&unspent, &[6], &[paid(&B, 3)])];
		for at in 0..3 {
			let using = Using {
				policy,
				way: 0,
				inputs: &[input(2 * at)],
				updates: &[],
				signing: 0b11,
				secret: None,
				state: 0,
				covered: 1,
			};
			let mut outputs = vec![bound[0]];
			match at {
				2 => outputs.extend([5, 1, 1].map(|value| paid(&A, value))),
				_ => outputs.push(paid(&A, 7)),
			}
			let fee = [(A, input(2 * at + 1))];
			drafts.push(Draft::with_policies(&fee, &[using], &outputs).unwrap());
		}
		let coins = new_coins(came.height + 1).unwrap();
		drafts.push(Draft::new(&[], &[paid(&A, coins)]).unwrap());
		let (_, leaves) = in_leaves(&POLICY_ROOMS, &came, &mut state, &drafts);
		let (bound, any) = (Leaf::AheadPolicies(2), Leaf::Ahead(0));
		assert_eq!(leaves, of_lists(&[any, bound, bound, bound, any]));
	}

	/// Those that go in the root's leaf, then the rest that have no policies, and
	/// then those that have, take as many leaves counted apart, as the miner
	/// chooses them, as they do in the block.
	#[test]
	fn leaves_counted_apart_are_as_many() {
		use crate::policy::{Policy, Way};
		use crate::test_support::FuzzRng;
		use crate::transaction::Using;
		let mut rng = FuzzRng::new(7);
		let keys: Vec<Address> = (0..32).map(|at| [at; 32]).collect();
		let mut found = [0; 3];
		for _ in 0..200 {
			let mut whole = super::Leaves::new(&OUR_ROOMS);
			let after = super::Leaves::after_others(&OUR_ROOMS);
			let mut apart = [whole, after, after];
			let last = rng.below(60);
			let mut goes = 0;
			for nth in 0..last + rng.below(60) {
				let payers: Vec<_> = (0..1 + rng.below(3))
					.map(|at| ([at as u8 + 1; 32], Input::of(at as u64, &paid(&A, 9))))
					.collect();
				let few = [1 + rng.below(3), 1 + rng.below(40)][rng.below(8) / 7];
				let outputs = vec![paid(&B, 1); few];
				let most = [3, 32][rng.below(8) / 7];
				let listed = 1 + rng.below(most);
				let ways = [Way::signed(1 + rng.below(listed) as u8, &keys[..listed])];
				let using = Using {
					policy: Policy(&ways),
					way: 0,
					inputs: &[Input::of(90, &paid(&A, 9))],
					updates: &[],
					signing: u32::MAX >> (32 - ways[0].need),
					secret: None,
					state: 0,
					covered: 0,
				};
				let using = &[using][..usize::from(nth >= last)];
				let draft = Draft::with_policies(&payers, using, &outputs).unwrap();
				let transaction = Transaction::read(draft.as_bytes()).unwrap();
				goes = match using {
					[] if goes == 0 && whole.roots_holds(&transaction) => 0,
					[] => 1,
					_ => 2,
				};
				found[goes] += 1;
				whole.add(&transaction);
				apart[goes].add(&transaction);
			}
			let apart: usize = apart.iter().map(super::Leaves::count).sum();
			assert_eq!(whole.count(), apart);
		}
		assert!(found.iter().all(|count| *count > 100), "{found:?}");
	}

	#[test]
	fn a_part_full_of_policies() {
		// All that a part has room for, of everything its policies may ask
		// of it: the ages of what they spend, secrets, keys, signatures and
		// outputs that they bind.
		use crate::policy::{Outputs, Policy, Way, cover, lock};
		use crate::transaction::Using;
		let bound = [paid(&A, 30), paid(&B, 31)];
		let (secret, came) = ([8; 32], came());
		let asks = Way {
			lock: Some(lock(&secret)),
			older: 5,
			after: came.height + 1,
			..Way::OPEN
		};
		let first = [Way {
			need: 1,
			keys: &KEYS,
			..asks
		}];
		let second = [Way {
			need: 1,
			keys: &KEYS[..2],
			outputs: Outputs::These(cover(&bound)),
			..asks
		}];
		let [first, second] = [&first, &second].map(|ways| Policy(ways));
		let unspent: Model = [
			(1, paid(&first.address(), 100)),
			(2, paid(&second.address(), 70)),
			(7, paid(&A, 5)),
		]
		.into();
		let input = |at: u64| Input::of(at, &unspent[&at]);
		let mut state = State::of(&unspent);
		state.keep(&Slot::begun(3, came.height - 3));
		let came = came_with(&state);
		let spends = [[input(1)], [input(2)]];
		let using = |policy, inputs, covered| Using {
			policy,
			way: 0,
			inputs,
			updates: &[],
			signing: 1,
			secret: Some(secret),
			state: 0,
			covered,
		};
		let using = [using(first, &spends[0], 0), using(second, &spends[1], 2)];
		let coins = new_coins(came.height + 1).unwrap();
		let drafts = [
			Draft::with_policies(&[], &using[..1], &[paid(&A, 100)]),
			Draft::with_policies(
				&[(A, input(7))],
				&using[1..],
				&[bound[0], bound[1], paid(&A, 14)],
			),
			Draft::new(&[], &[paid(&A, coins)]),
		]
		.map(Result::unwrap);
		let mut proving = Proving::with_rooms(&DEV, circuits(), &POLICY_ROOMS);
		let (trees, header) = (state.trees(), header(&came, &SMALL));
		let mut leaves = Vec::new();
		proving.begin(&came, &header, &trees, &mut state).unwrap();
		let mut full = |proving: &mut Proving| {
			leaves.push((leafed(proving).0, proving.counts, proving.during));
		};
		let after = all_of(&mut proving, &drafts, &mut state, &mut full).unwrap();
		assert_eq!(after.state, state.root());
		let of: Vec<Leaf> = leaves.iter().map(|leaf| leaf.0).collect();
		assert_eq!(of, of_lists(&[Leaf::AheadPolicies(2)]));
		assert_eq!(leaves[1].1, BOUND.counts());
		let secrets = slots::all_shown(&[secret, secret]);
		assert_eq!(leaves[2].2.own().secrets, secrets);
	}

	#[test]
	fn a_policy_whose_conditions_arent_met_isnt_gathered() {
		// An output younger than its way asks; or whose age there's no slot
		// to say.
		for kept in [true, false] {
			let Policies { drafts, mut state } = policies(&came(), KEYS, true);
			let came = came_with(&state);
			let trees = state.trees();
			if !kept {
				state.kept.clear();
			}
			let mut proving = Proving::with_rooms(&DEV, circuits(), &POLICY_ROOMS);
			let header = header(&came, &SMALL);
			proving.begin(&came, &header, &trees, &mut state).unwrap();
			let result = proving.transaction(&signed(&drafts[0]), &mut state, &mut |_| ());
			assert_eq!(result, Err(Broken::TooYoung));
		}
	}

	/// What a state gave a block, to be given again with nothing allocated.
	struct Given {
		state: State,
		outputs: Vec<[Hash; LEVELS]>,
		named: Vec<Vec<Hash>>,
		records: Vec<Option<Record>>,
		slots: Vec<Option<Slot>>,
		/// How many of each it has given again, once it does.
		again: Option<[usize; 4]>,
	}

	impl Given {
		fn of(state: State) -> Self {
			Self {
				state,
				outputs: Vec::new(),
				named: Vec::new(),
				records: Vec::new(),
				slots: Vec::new(),
				again: None,
			}
		}

		/// Which of its `of` to give again: or `None`, as it's given first.
		fn next(&mut self, of: usize) -> Option<usize> {
			let at = &mut self.again.as_mut()?[of];
			*at += 1;
			Some(*at - 1)
		}
	}

	impl Ways for Given {
		fn output(&mut self, change: &Change) -> [Hash; LEVELS] {
			if let Some(at) = self.next(0) {
				return self.outputs[at];
			}
			self.outputs.push(self.state.output(change));
			self.outputs[self.outputs.len() - 1]
		}

		fn named(&mut self, named: &Named, path: &mut [Hash]) {
			if let Some(at) = self.next(1) {
				return path.copy_from_slice(&self.named[at]);
			}
			self.state.named(named, path);
			self.named.push(path.to_vec());
		}

		fn record(&mut self, place: u128) -> Option<Record> {
			if let Some(at) = self.next(2) {
				return self.records[at];
			}
			self.records.push(self.state.record(place));
			self.records[self.records.len() - 1]
		}

		fn slot(&mut self, slot: u32) -> Option<Slot> {
			if let Some(at) = self.next(3) {
				return self.slots[at];
			}
			self.slots.push(self.state.slot(slot));
			self.slots[self.slots.len() - 1]
		}
	}

	#[test]
	fn nothing_allocates() {
		// In one leaf; and in many: of payments, of names and of policies.
		let whole = Rooms {
			root: Some(ROOM),
			..LITTLE_ROOMS
		};
		let payments = || (drafts(&came()), State::of(&unspent()));
		let bound = || {
			let Policies { drafts, state } = policies(&came(), KEYS, false);
			(drafts, state)
		};
		for (rooms, (drafts, state), leaves) in [
			(whole, payments(), 1),
			(LITTLE_ROOMS, payments(), 7),
			(LITTLE_ROOMS, naming(&came()), 5),
			(POLICY_ROOMS, bound(), 11),
		] {
			let came = came_with(&state);
			let (header, trees) = (header(&came, &SMALL), state.trees());
			let signed: Vec<Signed> = drafts.iter().map(signed).collect();
			let (reward, rest) = signed.split_last().unwrap();
			let mut proving = Proving::with_rooms(&DEV, circuits(), &rooms);
			let mut given = Given::of(state);
			let mut count = 0;
			let mut block = |given: &mut Given| {
				let mut full = |proving: &mut Proving| {
					proving.tables(circuits());
					count += 1;
				};
				proving.begin(&came, &header, &trees, given).unwrap();
				for transaction in rest {
					proving.transaction(transaction, given, &mut full).unwrap();
				}
				proving.reward(reward).unwrap();
				proving.end(given, &mut full).unwrap();
			};
			block(&mut given);
			given.again = Some([0; 4]);
			assert_eq!(allocations_during(|| block(&mut given)), 0);
			assert_eq!(count, 2 * leaves);
		}
	}

	#[test]
	fn a_slot_changed_in_the_block_is_as_it_was_left() {
		// The commit and the reveal of a block, and then either again: the
		// block's slot has a commitment by then, and the other's none.
		let (drafts, state) = naming(&came());
		let came = came_with(&state);
		let read = Transaction::read(drafts[0].as_bytes()).unwrap();
		let ops: Vec<Op> = read.ops().iter().collect();
		let [Op::Commit { .. }, Op::Reveal { .. }, ..] = ops[..] else {
			panic!("{ops:?}");
		};
		let header = header(&came, &SMALL);
		for (op, refused) in [(ops[0], Broken::TooMany), (ops[1], Broken::NotCommitted)] {
			let mut state = naming(&came).1;
			let mut proving = Proving::with_rooms(&DEV, circuits(), &LITTLE_ROOMS);
			let trees = state.trees();
			proving.begin(&came, &header, &trees, &mut state).unwrap();
			let inputs = [(A, Input::of(5, &unspent()[&5]))];
			let again = Draft::with_names(&inputs, &[paid(&A, 1)], &[op], &[]).unwrap();
			let [first, reward] = drafts.clone().try_into().unwrap();
			let mut full = |proving: &mut Proving| _ = leafed(proving);
			let all = [first, again, reward];
			let result = all_of(&mut proving, &all, &mut state, &mut full);
			assert_eq!(result, Err(refused));
		}
	}

	#[test]
	fn a_block_in_leaves() {
		// Cut where a leaf is full, within a transaction too: the first's
		// second signer is in the second leaf ahead, with the second's head; the
		// second's signer in the third. It comes to what the block in one leaf does.
		let (came, drafts) = (came(), drafts(&came()));
		let mut state = State::of(&unspent());
		let (after, leaves) = in_leaves(&LITTLE_ROOMS, &came, &mut state, &drafts);
		assert_eq!(leaves, of_lists(&[Leaf::Ahead(0); 3]));
		let whole = Rooms {
			root: Some(ROOM),
			..LITTLE_ROOMS
		};
		let mut state = State::of(&unspent());
		let expected = in_leaves(&whole, &came, &mut state, &drafts);
		assert_eq!(expected, (after, vec![Leaf::Root]));
		// The root's leaf has nothing but the block's beginning. The first list
		// ends part way through the first transaction, and so does what's done;
		// the second, part way through the second; and then there's no more.
		let mut proving = Proving::with_rooms(&DEV, circuits(), &LITTLE_ROOMS);
		let mut state = State::of(&unspent());
		let (trees, header) = (state.trees(), header(&came, &SMALL));
		proving.begin(&came, &header, &trees, &mut state).unwrap();
		let mut runs = Vec::new();
		let mut full = |proving: &mut Proving| match proving.leaf {
			Leaf::Ahead(_) => {}
			_ => runs.push((proving.within, proving.run)),
		};
		all_of(&mut proving, &drafts, &mut state, &mut full).unwrap();
		let [root, first, second, last] = runs[..] else {
			panic!("{}", runs.len());
		};
		let mut begun = State::of(&unspent());
		begun.keep(&Slot::begun(came.next, 15));
		let coins = u128::from(new_coins(15).unwrap());
		let expected = Within {
			first: 20,
			height: 15,
			next: 20,
			spent: coins,
			trees: begun.trees(),
			tip: header.id(),
			..Within::default()
		};
		assert_eq!(root.0, expected);
		assert_eq!(first.0.open, first.1.hash());
		assert_eq!(second.0.open, second.1.hash());
		assert_eq!(last.0.open, [0; 32]);
		// (What a transaction spends and makes counts once it's whole.)
		let sums = [first, second, last].map(|(within, _)| (within.spent, within.made));
		let all = coins + 600;
		assert_eq!(sums, [(coins, 0), (coins + 400, 290), (all, all)]);
		assert_eq!([first, second, last].map(|(to, _)| to.next), [20, 22, 24]);
		// Another block, gathered with the same rooms: a reward alone, in
		// one leaf, which ends the block.
		let reward = Draft::new(&[], &[paid(&A, 1500 * COIN)]).unwrap();
		let mut state = State::of(&unspent());
		let trees = state.trees();
		proving.begin(&came, &header, &trees, &mut state).unwrap();
		let mut leaves = Vec::new();
		let mut full = |proving: &mut Proving| leaves.push(leafed(proving));
		let alone = all_of(&mut proving, &[reward], &mut state, &mut full).unwrap();
		assert_eq!(leaves.len(), 1);
		assert_eq!(follows(&leaves, &came.hash()), alone.hash());
	}

	#[test]
	fn a_transaction_is_cut_anywhere() {
		// One larger than any leaf has room for: of three signers, of three
		// inputs, one and one, and of twelve outputs. The first two outputs are in
		// the leaf of the last signer; then ten to come, more than the first room
		// ahead has: four and four in the one of outputs alone, and the last two in
		// the first.
		let unspent: Model = (0..5)
			.map(|at| (3 * at, paid([&A, &A, &A, &B, &[3; 32]][at as usize], 10)))
			.collect();
		let mut state = State::of(&unspent);
		let came = came_with(&state);
		let outputs: Vec<Output> = (1..=12).map(|value| paid(&B, value % 5 + 1)).collect();
		let paid_out: u64 = (1..=12).map(|value| value % 5 + 1).sum();
		let large = spend(&unspent, &[0, 3, 6, 9, 12], &outputs);
		let coins = new_coins(came.height + 1).unwrap();
		let reward = Draft::new(&[], &[paid(&A, coins + 50 - paid_out)]).unwrap();
		let (after, leaves) = in_leaves(&LITTLE_ROOMS, &came, &mut state, &[large, reward]);
		assert_eq!(after.next, came.next + 13);
		let (first, outputs) = (Leaf::Ahead(0), Leaf::Ahead(1));
		let expected = [first, first, first, first, first, outputs, outputs, first];
		assert_eq!(leaves, of_lists(&expected));
	}

	#[test]
	fn the_root_takes_whole_transactions_first() {
		// As many as there's room for, with the reward still: of the first, of
		// two signers, and the second, and the reward, which all but fill the room.
		let leaves = |root: Room, drafts: &[Draft]| {
			let rooms = Rooms {
				root: Some(root),
				..LITTLE_ROOMS
			};
			in_leaves(&rooms, &came(), &mut State::of(&unspent()), drafts).1
		};
		let drafts = drafts(&came());
		assert_eq!(leaves(ROOM, &drafts), [Leaf::Root]);
		// With room for one less of anything, the second goes ahead.
		let less = |to: fn(&mut Room)| {
			let mut room = ROOM;
			to(&mut room);
			room
		};
		let one = of_lists(&[Leaf::Ahead(0)]);
		for room in [
			less(|room| room.transactions = 2),
			less(|room| room.signers = 2),
			less(|room| room.inputs = 2),
			less(|room| room.outputs = 3),
			less(|room| room.signatures = 2),
		] {
			assert_eq!(leaves(room, &drafts), one, "{room:?}");
		}
		// And if the first hasn't room, nor does what comes after it go in, which
		// would have.
		let room = less(|room| room.signers = 1);
		let three = of_lists(&[Leaf::Ahead(0); 3]);
		assert_eq!(leaves(room, &drafts), three);
		let turned = [drafts[1].clone(), drafts[0].clone(), drafts[2].clone()];
		let two = of_lists(&[Leaf::Ahead(0); 2]);
		assert_eq!(leaves(room, &turned), two);
	}

	#[test]
	#[should_panic(expected = "room for a run")]
	fn a_block_too_big_for_one_leaf() {
		let came = came();
		let mut proving = Proving::with_room(&DEV, circuits(), LITTLE);
		let _ = gathered(&mut proving, &came, &drafts(&came), &header(&came, &SMALL));
	}

	#[test]
	#[should_panic(expected = "a first room ahead without room for every kind")]
	fn a_first_room_ahead_without_room_for_every_kind() {
		let rooms = Rooms {
			ahead: &LITTLE_ROOMS.ahead[1..],
			..LITTLE_ROOMS
		};
		Proving::with_rooms(&DEV, circuits(), &rooms);
	}

	#[test]
	#[should_panic(expected = "paths that aren't of the state")]
	fn a_path_that_isnt_of_the_state() {
		let came = came();
		let mut proving = Proving::with_room(&DEV, circuits(), ROOM);
		let trees = State::of(&unspent()).trees();
		proving
			.begin(&came, &header(&came, &SMALL), &trees, &mut none)
			.unwrap();
		let mut other = |_: &Change| [[1; 32]; LEVELS];
		let _ = all_of(&mut proving, &drafts(&came), &mut other, &mut |_| ());
	}

	#[test]
	fn the_steps_are_more_than_the_programs() {
		// The main network's: 2^20 words of text and 2^23 of cache.
		let main = Circuits {
			params: Params::MAIN,
			circuits: Circuits::new(&DEV, SMALL).circuits,
			part: part::circuit(),
			ahead: ahead::circuit(),
			text: vec![0; 1 << 20],
			cache: vec![0; 1 << 23],
		};
		let cols = main.circuits[table::STEPS].log_cols;
		assert_eq!(main.least_steps() + cols, 24);
		assert_eq!(circuits().least_steps() + cols, 21);
	}

	/// A commitment for the tests: of no strength, and quick.
	#[cfg(not(coverage))]
	fn template() -> crate::commit::Params {
		crate::commit::Params {
			variables: 0,
			log_rate: 1,
			arity: 2,
			last: 1,
			join: None,
			queries: 4,
			query_bits: 0,
			round_bits: 0,
		}
	}

	/// Proves `tables`, and gives whether the proof is taken: and whether
	/// it is by one who's told the block came to `other`.
	#[cfg(not(coverage))]
	fn proven(tables: &[Table], other: &[u32]) -> (bool, bool) {
		use crate::argument::{Proof, Prover, Stated, Verifier, commit_programs};
		use crate::transcript::Transcript;
		let stated: Vec<Stated> = tables.iter().map(Stated::of).collect();
		let programs = commit_programs(&template(), tables);
		let mut proof = Proof::shaped(&template(), &stated);
		let mut transcript = Transcript::new(b"block");
		Prover::new(&template(), &stated).prove(
			tables,
			Some(&programs),
			&mut transcript,
			&mut proof,
		);
		let takes = |stated: &[Stated]| {
			let mut transcript = Transcript::new(b"block");
			let mut verifier = Verifier::new(&template(), stated);
			verifier.verify(stated, Some(&programs.root()), &proof, &mut transcript)
		};
		let mut told = stated.clone();
		told[table::ROOT].public = other;
		(takes(&stated), takes(&told))
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_main_block_proven() {
		// Of real keys, signed, with the main network's work: two inputs
		// of one key and three outputs, and the reward.
		use crate::sphincs::SecretKey;
		let keys: [SecretKey; 2] =
			[1, 2].map(|n| SecretKey::from_seeds([n; 16], [n + 2; 16], [n + 4; 16]));
		let [a, b] = keys.each_ref().map(|key| key.public_key().to_bytes());
		let unspent: Model = [(3, paid(&a, 100)), (5, paid(&a, 200)), (8, paid(&b, 300))].into();
		let came = Reach {
			state: State::of(&unspent).root(),
			..came()
		};
		let mut payment = spend(
			&unspent,
			&[3, 5],
			&[paid(&b, 50), paid(&a, 240), paid(&b, 5)],
		);
		assert!(payment.sign(&DEV, &keys[0]));
		let reward = Draft::new(&[], &[paid(&a, 5 + 1500 * COIN)]).unwrap();
		let drafts = [payment, reward];
		let room = Room {
			transactions: 2,
			signers: 1,
			inputs: 2,
			outputs: 4,
			signatures: 1,
			..Room::NONE
		};
		let circuits = Circuits::new(&DEV, Params::MAIN);
		let mut proving = Proving::with_room(&DEV, &circuits, room);
		let header = header(&came, &Params::MAIN);
		let mut state = State::of(&unspent);
		let trees = state.trees();
		proving.begin(&came, &header, &trees, &mut state).unwrap();
		let [payment, reward] = drafts.each_ref().map(|draft| {
			let transaction = Transaction::read(draft.as_bytes()).unwrap();
			transaction.verify(&DEV).unwrap()
		});
		let full: Full = &mut |_| ();
		proving.transaction(&payment, &mut state, full).unwrap();
		proving.reward(&reward).unwrap();
		let after = proving.end(&mut state, full).unwrap();
		assert_eq!(
			(after.next, after.state, after.tip),
			(24, state.root(), header.id())
		);
		let other = block::stated(&came.hash(), &Reach { next: 25, ..after }.hash());
		let most = proving.most();
		let tables = proving.tables(&circuits);
		assert!(holds_but(&tables, &[]));
		assert_eq!(tables[table::STEPS].rows(), 1 << 16);
		// The room is the block's: no table has fewer rows than its most.
		let rows: Vec<usize> = tables.iter().map(Table::rows).collect();
		assert_eq!(rows, most.map(|most| 1 << most));
		assert_eq!(proven(&tables, &other), (true, false));
	}

	/// Transactions gathered ahead of their block.
	mod runs {
		use super::*;
		use crate::list::{BLOCK, Block, Climbed, Entry, kind};
		use crate::logic::Slotted;
		use std::iter::Peekable;

		/// The state as it's looked at ahead of a block: nothing changes it.
		struct Looks<'a>(&'a mut State);

		impl Ways for Looks<'_> {
			fn output(&mut self, _: &Change) -> [Hash; LEVELS] {
				unreachable!("nothing's changed ahead")
			}

			fn named(&mut self, _: &Named, _: &mut [Hash]) {
				unreachable!("nothing's changed ahead")
			}

			fn record(&mut self, place: u128) -> Option<Record> {
				self.0.record(place)
			}

			fn slot(&mut self, slot: u32) -> Option<Slot> {
				self.0.slot(slot)
			}

			fn climb(&mut self, position: u64, path: &mut [Hash; LEVELS]) -> usize {
				self.0.climb(position, path)
			}
		}

		/// The entry that `list` begins with: which is written in one way.
		fn read(list: &mut Peekable<impl Iterator<Item = Block>>) -> Option<Entry> {
			let block = list.next()?;
			let hash = |block: &Block, at: usize| -> Hash {
				std::array::from_fn(|byte| block[at + byte / 4].to_le_bytes()[byte % 4])
			};
			let four =
				|at: usize| (0..4).fold(0, |of, i| of | u128::from(block[at + i]) << (32 * i));
			let two = |at: usize| u64::from(block[at]) | u64::from(block[at + 1]) << 32;
			let climbed = list.next_if(|next| next[0] == kind::CLIMBED);
			let mut second = || {
				let block = list.next().expect("the second of two");
				assert_eq!(block[0], kind::WAS);
				(block, hash(&block, 4))
			};
			let mut blocks = vec![block];
			blocks.extend(climbed);
			let entry = match block[0] {
				kind::SPENT => Entry::Spent {
					position: two(1),
					coin: hash(&block, 4),
					climbed: climbed.map(|second| {
						let mut with = [0; BLOCK];
						with[..4].copy_from_slice(&block[12..]);
						with[4..8].copy_from_slice(&second[4..8]);
						Climbed {
							levels: second[3],
							nodes: [hash(&with, 0), hash(&second, 8)],
						}
					}),
				},
				kind::MADE => Entry::Made {
					coin: hash(&block, 4),
				},
				kind::END => Entry::End {
					spent: four(4),
					made: four(8),
				},
				kind::UPDATED => {
					let (block_of, was) = second();
					blocks.push(block_of);
					Entry::Updated {
						place: four(4),
						was,
						record: hash(&block, 8),
					}
				}
				kind::REVEALED => {
					let (block_of, commitment) = second();
					blocks.push(block_of);
					Entry::Revealed {
						height: block[1],
						commitment,
						place: four(4),
						record: hash(&block, 8),
					}
				}
				kind::COMMITTED => Entry::Committed {
					commitment: hash(&block, 4),
				},
				kind::SHOWN => Entry::Shown {
					secret: hash(&block, 4),
				},
				kind::AGED => Entry::Aged {
					height: block[1],
					first: two(2),
				},
				kind => panic!("a block of kind {kind}"),
			};
			let (written, count) = entry.blocks();
			assert_eq!(written[..count], blocks);
			Some(entry)
		}

		/// A block being made of lists: what a proof that knows the block has to do
		/// with each entry, and to see.
		struct Doing {
			state: State,
			during: During,
			came: Reach,
			next: u64,
			spent: u128,
			made: u128,
			committed: bool,
		}

		impl Doing {
			fn begin(mut state: State, came: &Reach) -> Self {
				let own = Slot::begun(came.next, came.height + 1);
				let at = slots::of(own.height);
				let before = state.slot(at).map_or(EMPTY, |slot| slot.leaf());
				let begun = Named {
					of: Tree::Slots,
					place: at.into(),
					before,
					after: own.leaf(),
				};
				state.named(&begun, &mut [EMPTY; SLOTS_HEIGHT as usize]);
				Self {
					state,
					during: During::begin(came.next, came.height + 1),
					came: *came,
					next: came.next,
					spent: 0,
					made: 0,
					committed: false,
				}
			}

			fn slotted(&mut self, before: Slot, after: Slot) {
				self.during.put(&after);
				let named = Slotted { before, after }.named();
				self.state
					.named(&named, &mut [EMPTY; SLOTS_HEIGHT as usize]);
			}

			fn at(&mut self, height: u32) -> Slot {
				let state = &mut self.state;
				let slot = self.during.at(height, |slot| state.slot(slot));
				slot.expect("a block whose slot is kept")
			}

			fn name(&mut self, place: u128, before: Hash, after: Hash) {
				let named = Named {
					of: Tree::Names,
					place,
					before,
					after,
				};
				self.state
					.named(&named, &mut [EMPTY; name::HEIGHT as usize]);
			}

			fn make(&mut self, coin: Hash) {
				self.state.changed(&Change {
					position: self.next,
					before: EMPTY,
					after: coin,
				});
				self.next += 1;
			}

			fn entry(&mut self, entry: &Entry) {
				match *entry {
					Entry::Spent { position, coin, .. } => {
						assert!(position < self.came.next);
						self.state.changed(&Change {
							position,
							before: coin,
							after: EMPTY,
						});
					}
					Entry::Made { coin } => self.make(coin),
					Entry::End { spent, made } => {
						self.spent += spent;
						self.made += made;
					}
					Entry::Updated { place, was, record } => self.name(place, was, record),
					Entry::Revealed {
						height,
						commitment,
						place,
						record,
					} => {
						assert!(name::in_time(height, self.came.height + 1));
						let slot = self.at(height);
						assert_eq!(slot.commitment, commitment);
						self.slotted(slot, slot.revealed());
						self.name(place, EMPTY, record);
					}
					Entry::Committed { commitment } => {
						assert!(!std::mem::replace(&mut self.committed, true));
						let own = *self.during.own();
						self.slotted(own, own.committed(&commitment));
					}
					Entry::Shown { secret } => {
						let own = *self.during.own();
						self.slotted(own, own.showing(&secret));
					}
					Entry::Aged { height, first } => assert_eq!(self.at(height).first, first),
				}
			}

			/// The block of `lists` and then `reward`: how far the chain has come.
			fn all(mut self, entries: &[Entry], reward: &Draft) -> (u64, Hash) {
				entries.iter().for_each(|entry| self.entry(entry));
				for output in signed(reward).transaction().outputs() {
					self.made += u128::from(crate::transaction::value(output));
					self.make(domain::hash(Domain::Output, &[output]));
				}
				let coins = new_coins(self.came.height + 1).unwrap();
				assert_eq!(self.made, self.spent + u128::from(coins));
				(self.next, self.state.root())
			}
		}

		/// A list, that one leaf ahead has, or a run of them: how far the run had
		/// come before it, and has with it; and its entries.
		#[derive(Clone)]
		struct Listed {
			from: Ahead,
			to: Ahead,
			entries: Vec<Entry>,
		}

		/// The rooms ahead of the tests' alone; and those of a state's, that has
		/// room for what several of them list, with the root's.
		const AHEAD: Rooms<'static> = Rooms {
			root: None,
			state: &[],
			..POLICY_ROOMS
		};
		const STATES: Rooms<'static> = Rooms {
			ahead: &[],
			state: &[WIDE],
			..POLICY_ROOMS
		};

		/// A run of `drafts` gathered after `from`: its leaves, and what each lists.
		fn run_of(from: &Ahead, state: &mut State, drafts: &[Draft]) -> (Vec<Leaf>, Vec<Listed>) {
			let mut proving = Proving::with_rooms(&DEV, circuits(), &AHEAD);
			let (mut leaves, mut lists) = (Vec::new(), Vec::new());
			let mut came = *from;
			let mut full = |proving: &mut Proving| {
				let to = *proving.run();
				let (leaf, stated) = leafed(proving);
				assert_eq!(ends(&stated), [came.hash(), to.hash()]);
				// The list says what its entries do, and is all that it states.
				let mut blocks = proving.list.blocks().peekable();
				let entries: Vec<Entry> = std::iter::from_fn(|| read(&mut blocks)).collect();
				assert_eq!(entries, proving.listed());
				let count: usize = entries.iter().map(|entry| entry.blocks().1).sum();
				let count = came.registers.count + count as u32;
				let list = entries
					.iter()
					.fold(came.list, |list, entry| list::with(&list, entry));
				assert_eq!((to.registers.count, to.list), (count, list));
				leaves.push(leaf);
				lists.push(Listed {
					from: came,
					to,
					entries,
				});
				came = to;
			};
			proving.begin_ahead(from);
			for draft in drafts {
				proving
					.transaction(&signed(draft), &mut Looks(state), &mut full)
					.unwrap();
			}
			let after = proving.end_ahead().unwrap();
			full(&mut proving);
			assert_eq!(after, *proving.run());
			assert!(after.is_between());
			(leaves, lists)
		}

		/// `lists`, each going on from the one before, as one: what a proof that
		/// their leaves are joined in lists.
		fn joined(lists: &[Listed]) -> Listed {
			assert!(lists.windows(2).all(|pair| pair[0].to == pair[1].from));
			Listed {
				from: lists[0].from,
				to: lists[lists.len() - 1].to,
				entries: lists.iter().flat_map(|list| list.entries.clone()).collect(),
			}
		}

		/// What the transactions of `lists` leave to the miner, each.
		fn fees(lists: &[Listed]) -> Vec<u64> {
			let ends = lists.iter().flat_map(|list| &list.entries);
			ends.filter_map(|entry| match entry {
				Entry::End { spent, made } if *spent > 0 => Some((spent - made) as u64),
				_ => None,
			})
			.collect()
		}

		/// The reward of the block after `came`, of `fees`.
		fn reward_of(came: &Reach, fees: u64) -> Draft {
			let coins = new_coins(came.height + 1).unwrap();
			Draft::new(&[], &[paid(&A, coins + fees)]).unwrap()
		}

		/// Does `list` to `state` in the state's leaf that's begun, but for the
		/// transactions whose numbers are among `out`: `number` is the next's.
		fn done(
			proving: &mut Proving,
			(list, out): (&Listed, &[usize]),
			number: &mut usize,
			state: &mut State,
		) {
			let mut between = list.from.is_between();
			for at in 0..=list.entries.len() {
				let next = list.entries.get(at);
				let begins = match next {
					Some(Entry::End { .. }) => false,
					Some(_) => between,
					None => between && !list.to.is_between(),
				};
				if begins {
					if out.contains(number) {
						proving.leave_out();
					}
					*number += 1;
				}
				between = matches!(next, Some(Entry::End { .. }));
				if let Some(entry) = next {
					proving.entry(entry, state).unwrap();
				}
			}
		}

		/// The block after `came` that does `lists`, a leaf each, but for the
		/// transactions whose numbers are among `out`, and then pays the `reward`:
		/// how far the chain comes. Each leaf holds, and they follow one another.
		fn by_lists(
			came: &Reach,
			state: &mut State,
			(lists, out): (&[Listed], &[usize]),
			reward: &Draft,
		) -> Reach {
			let mut proving = Proving::with_rooms(&DEV, circuits(), &STATES);
			let (trees, header) = (state.trees(), header(came, &SMALL));
			proving.begin(came, &header, &trees, state).unwrap();
			let (mut within, mut during) = proving.end_root();
			let root = ends(&leafed(&mut proving).1);
			assert_eq!(root[0], came.hash());
			let mut at = root[1];
			let reward = signed(reward);
			let mut number = 0;
			for (which, list) in lists.iter().enumerate() {
				let last = which + 1 == lists.len();
				let pays = reward.transaction().outputs().first().filter(|_| last);
				proving.begin_state(0, &within, &during, &list.from);
				done(&mut proving, (list, out), &mut number, state);
				(within, during) = proving.end_state(&list.to, pays, last, state).unwrap();
				let states = ends(&leafed(&mut proving).1);
				assert_eq!(states[0], at);
				assert_eq!(states[2..], [list.from.hash(), list.to.hash()]);
				at = states[1];
			}
			let after = Reach {
				height: within.height,
				next: within.next,
				state: within.trees.state(),
				tip: within.tip,
			};
			assert_eq!((at, after.state), (after.hash(), state.root()));
			after
		}

		/// How far the chain comes with the block of `drafts` after `came`.
		fn block_of(came: &Reach, mut state: State, drafts: &[Draft]) -> Reach {
			in_leaves(&POLICY_ROOMS, came, &mut state, drafts).0
		}

		/// As if in the block after `came`.
		fn as_if(came: &Reach) -> Ahead {
			Ahead::begin(came.height + 1, came.next)
		}

		type Blocks = [(fn() -> (Vec<Draft>, State), Vec<Leaf>); 3];

		/// Blocks of payments, of names and of policies, and the leaves that their
		/// transactions but the reward go in.
		fn blocks() -> Blocks {
			let (names, ways) = (Leaf::Ahead(0), Leaf::AheadPolicies(2));
			[
				(
					|| (drafts(&came()), State::of(&unspent())),
					vec![names, names, names],
				),
				(|| naming(&came()), vec![names, names]),
				(
					|| {
						let Policies { drafts, state } = policies(&came(), KEYS, false);
						(drafts, state)
					},
					vec![ways, names, ways, ways, ways],
				),
			]
		}

		#[test]
		fn what_a_run_does_is_what_its_block_does() {
			// Gathered with nothing known of the block but one it's as if in, and
			// then done to the state: a leaf's list at a time, or all of them at once.
			// It comes to the state that the block does, and to the one that doing
			// what the list says, by hand, comes to.
			// However many levels were climbed from what it spends.
			// (Of the last, more than any leaf has room for.)
			for (made, kinds) in blocks() {
				let (drafts, state) = made();
				let came = came_with(&state);
				let expected = block_of(&came, state, &drafts);
				for climbs in [0, 1, 2, 30] {
					let mut state = made().1;
					state.climbs = climbs;
					let (reward, run) = drafts.split_last().unwrap();
					let (leaves, lists) = run_of(&as_if(&came), &mut state, run);
					assert_eq!(leaves, kinds);
					let all = joined(&lists);
					let model = Doing::begin(state, &came).all(&all.entries, reward);
					assert_eq!(model, (expected.next, expected.state));
					for lists in [lists, vec![all]] {
						let after = by_lists(&came, &mut made().1, (&lists, &[]), reward);
						assert_eq!(after, expected);
					}
					// Its own leaves ahead may be climbed in as well.
					let mut state = made().1;
					state.climbs = climbs;
					assert_eq!(block_of(&came, state, &drafts), expected);
				}
			}
		}

		#[test]
		fn a_coin_is_spent_from_where_it_was_climbed_to() {
			// While that's so still: while nothing else under the node is changed, by
			// another block since or by this one. It comes to the same either way.
			// (The run spends the outputs 8, 3 and 5, and makes the 20th and on.)
			let drafts = drafts(&came());
			let (reward, run) = drafts.split_last().unwrap();
			for (climbs, since, from) in [
				(0, None, [false; 3]),
				(2, None, [true; 3]),
				(3, None, [true, false, false]),
				(5, None, [false; 3]),
				(2, Some(9), [false, true, true]),
				(3, Some(13), [false; 3]),
				(2, Some(13), [true; 3]),
			] {
				let mut then = State::of(&unspent());
				then.climbs = climbs;
				let lists = run_of(&as_if(&came()), &mut then, run).1;
				let now = || {
					let mut unspent = unspent();
					unspent.extend(since.map(|at| (at, paid(&B, 7))));
					State::of(&unspent)
				};
				let came = came_with(&now());
				let expected = block_of(&came, now(), &drafts);
				let after = by_lists(&came, &mut now(), (&lists, &[]), reward);
				assert_eq!(after, expected);
				// All of them in one leaf of the state's.
				let (mut state, list) = (now(), joined(&lists));
				let mut proving = Proving::with_rooms(&DEV, circuits(), &STATES);
				let (trees, header) = (state.trees(), header(&came, &SMALL));
				proving.begin(&came, &header, &trees, &mut state).unwrap();
				let (within, during) = proving.end_root();
				proving.begin_state(0, &within, &during, &list.from);
				done(&mut proving, (&list, &[]), &mut 0, &mut state);
				let after = proving.end_state(&list.to, None, false, &mut state);
				assert_eq!(after.unwrap().0.trees.state(), state.root());
				assert!(holds_but(&proving.tables(circuits()), &[]));
				let coins = list.entries.iter();
				let coins =
					coins.filter(|it| matches!(it, Entry::Spent { .. } | Entry::Made { .. }));
				let spent = coins.enumerate().filter_map(|(at, entry)| match entry {
					Entry::Spent { .. } => Some(proving.changes.is_climbed(at)),
					_ => None,
				});
				assert_eq!(spent.collect::<Vec<_>>(), from, "{climbs} {since:?}");
				// It's the state that has the say, not whoever makes the proof: from a
				// node that isn't so, or isn't alone, no coin is spent.
				if climbs > 0 && from != [true; 3] {
					proving.doing.climbed(|_| true);
					assert!(!holds_but(&proving.tables(circuits()), &[]));
				}
			}
		}

		#[test]
		fn a_run_goes_on_from_another() {
			// Each transaction a run of its own, gathered from how far the one before
			// had come: they do the same, in the same block. Or each from nothing, and
			// the lists done one after another, in any order.
			for (made, _) in blocks() {
				let (drafts, mut state) = made();
				let came = came_with(&state);
				let (reward, run) = drafts.split_last().unwrap();
				let expected = block_of(&came, made().1, &drafts);
				let (mut from, mut lists) = (as_if(&came), Vec::new());
				for draft in run {
					let of = run_of(&from, &mut state, std::slice::from_ref(draft)).1;
					from = joined(&of).to;
					lists.extend(of);
				}
				let after = by_lists(&came, &mut made().1, (&lists, &[]), reward);
				assert_eq!(after, expected);
				let mut turned: Vec<Draft> = run.iter().rev().cloned().collect();
				let mut lists = Vec::new();
				for draft in &turned {
					let of = run_of(&as_if(&came), &mut state, std::slice::from_ref(draft)).1;
					lists.push(joined(&of));
				}
				turned.push(reward.clone());
				let expected = block_of(&came, made().1, &turned);
				let after = by_lists(&came, &mut made().1, (&lists, &[]), reward);
				assert_eq!(after, expected);
			}
		}

		#[test]
		fn what_a_block_doesnt_have_is_left_out() {
			// Any of the transactions of a run, wherever they are in it, and wherever
			// its leaves were cut: the block is the one of the others.
			for (made, _) in blocks() {
				let (drafts, mut state) = made();
				state.climbs = 2;
				let came = came_with(&state);
				let run = &drafts[..drafts.len() - 1];
				let lists = run_of(&as_if(&came), &mut state, run).1;
				let fees = fees(&lists);
				assert_eq!(fees.len(), run.len());
				let one = [joined(&lists)];
				let every = 1 << run.len();
				for mask in (0..every).filter(|mask| every < 8 || mask % 5 == 0) {
					let (out, had): (Vec<usize>, Vec<usize>) =
						(0..run.len()).partition(|at| mask >> at & 1 == 1);
					let reward = reward_of(&came, had.iter().map(|at| fees[*at]).sum());
					let mut block: Vec<Draft> = had.iter().map(|at| run[*at].clone()).collect();
					block.push(reward.clone());
					let expected = block_of(&came, made().1, &block);
					for lists in [&lists[..], &one] {
						let after = by_lists(&came, &mut made().1, (lists, &out), &reward);
						assert_eq!(after, expected, "{out:?}");
					}
				}
			}
		}

		#[test]
		fn a_run_is_good_in_a_later_block() {
			// As if in a block, it does what one two higher does that begins further
			// on: whose own state has the slots of those between.
			let (drafts, mut state) = (drafts(&came()), State::of(&unspent()));
			let came = came_with(&state);
			let lists = run_of(&as_if(&came), &mut state, &drafts[..2]).1;
			let later = Reach {
				height: came.height + 2,
				next: came.next + 70,
				..came
			};
			let reward = reward_of(&later, fees(&lists).iter().sum());
			let drafts = [drafts[0].clone(), drafts[1].clone(), reward.clone()];
			let expected = block_of(&later, State::of(&unspent()), &drafts);
			let after = by_lists(&later, &mut state, (&lists, &[]), &reward);
			assert_eq!(after, expected);
		}

		/// Whether the leaf holds that does `list` first in the block after `came`,
		/// which goes on after it; and begins, if `out`, as if with one left out.
		fn holds_first(came: &Reach, list: &Listed, out: bool) -> bool {
			let mut state = State::of(&unspent());
			let mut proving = Proving::with_rooms(&DEV, circuits(), &STATES);
			let trees = state.trees();
			(proving.begin(came, &header(came, &SMALL), &trees, &mut state)).unwrap();
			let (within, during) = proving.end_root();
			proving.begin_state(0, &within, &during, &list.from);
			if out {
				proving.leave_out();
			}
			done(&mut proving, (list, &[]), &mut 0, &mut state);
			let after = proving.end_state(&list.to, None, false, &mut state);
			after.unwrap();
			holds_but(&proving.tables(circuits()), &[])
		}

		#[test]
		fn a_run_isnt_good_in_an_earlier_block() {
			// What was so in a block higher, or that begins further on, may not be so
			// in this.
			let (drafts, mut state) = (drafts(&came()), State::of(&unspent()));
			let came = came_with(&state);
			for (above, on, holds) in [(0, 0, true), (1, 0, false), (0, 1, false)] {
				let from = Ahead::begin(came.height + 1 + above, came.next + on);
				let lists = run_of(&from, &mut state, &drafts[..2]).1;
				// (A list between two begins with the end of the one before, which is
				// nothing: so that may be left out, and the first done.)
				for out in [false, true] {
					assert_eq!(holds_first(&came, &joined(&lists), out), holds);
				}
			}
		}

		#[test]
		fn whats_done_is_all_that_the_run_lists() {
			// And nothing else: not an entry more or fewer, or changed, or in another
			// place, of what the proof of the run says.
			let (drafts, mut state) = (drafts(&came()), State::of(&unspent()));
			let came = came_with(&state);
			let lists = run_of(&as_if(&came), &mut state, &drafts[..2]).1;
			let list = joined(&lists);
			assert!(holds_first(&came, &list, false));
			let coins: Vec<usize> = (0..list.entries.len())
				.filter(|at| matches!(list.entries[*at], Entry::Made { .. }))
				.collect();
			let [first, second, _] = coins[..] else {
				panic!("{coins:?}");
			};
			let changes: [&dyn Fn(&mut Listed); 9] = [
				&|list| list.entries.insert(first, list.entries[first]),
				&|list| _ = list.entries.remove(first),
				&|list| _ = list.entries.pop(),
				&|list| list.entries.swap(first, second),
				&|list| list.entries[first] = Entry::Made { coin: [7; 32] },
				&|list| list.entries.push(Entry::End { spent: 0, made: 0 }),
				&|list| match list.entries.last_mut() {
					Some(Entry::End { spent, .. }) => *spent += 1,
					last => panic!("{last:?}"),
				},
				// All of it done, and said to be some; and the other way about.
				&|list| list.to = lists[1].to,
				&|list| list.entries.clone_from(&lists[0].entries),
			];
			for (at, change) in changes.iter().enumerate() {
				let mut other = list.clone();
				change(&mut other);
				assert!(!holds_first(&came, &other, false), "{at}");
			}
		}

		#[test]
		fn a_transaction_begun_is_done_to_its_end() {
			// The first leaf's list ends part way through a transaction that the
			// block has. The block can't end there; the rest isn't left out; and it's
			// that run, and no other, that goes on.
			let (drafts, mut state) = (drafts(&came()), State::of(&unspent()));
			let came = came_with(&state);
			let lists = run_of(&as_if(&came), &mut state, &drafts[..2]).1;
			let other = run_of(&as_if(&came), &mut state, &drafts[1..2]).1;
			// (The other begins between two, or part way.)
			let part = Listed {
				to: lists[2].to,
				..lists[2].clone()
			};
			let goes_on = |next: &Listed, leave: bool, closes: bool| {
				let mut state = State::of(&unspent());
				let mut proving = Proving::with_rooms(&DEV, circuits(), &STATES);
				let (trees, header) = (state.trees(), header(&came, &SMALL));
				proving.begin(&came, &header, &trees, &mut state).unwrap();
				let (within, during) = proving.end_root();
				proving.begin_state(0, &within, &during, &lists[0].from);
				done(&mut proving, (&lists[0], &[]), &mut 0, &mut state);
				let to = &lists[0].to;
				let (within, during) = proving.end_state(to, None, closes, &mut state)?;
				assert!(holds_but(&proving.tables(circuits()), &[]));
				assert_ne!(within.open, [0; 32]);
				proving.begin_state(0, &within, &during, &next.from);
				if leave {
					proving.leave_out();
				}
				done(&mut proving, (next, &[]), &mut 1, &mut state);
				proving.end_state(&next.to, None, false, &mut state)?;
				Ok(holds_but(&proving.tables(circuits()), &[]))
			};
			assert_eq!(goes_on(&lists[1], false, false), Ok(true));
			assert_eq!(goes_on(&lists[1], false, true), Err(Broken::NotWhole));
			assert_eq!(goes_on(&lists[1], true, false), Ok(false));
			assert_eq!(goes_on(&part, false, false), Ok(false));
			assert_eq!(goes_on(&other[0], false, false), Ok(false));
		}

		#[test]
		fn what_isnt_so_yet_isnt_gathered() {
			// As if in an earlier block: a way that's for a height to come, and a coin
			// that was made after it.
			let Policies { drafts, mut state } = policies(&came(), KEYS, false);
			let came = came_with(&state);
			let mut gathered = |from: &Ahead, drafts: &[Draft]| {
				let mut proving = Proving::with_rooms(&DEV, circuits(), &AHEAD);
				proving.begin_ahead(from);
				drafts.iter().try_for_each(|draft| {
					let ways = &mut Looks(&mut state);
					proving.transaction(&signed(draft), ways, &mut |_| ())
				})
			};
			assert_eq!(gathered(&as_if(&came), &drafts[..2]), Ok(()));
			let earlier = Ahead::begin(came.height, came.next);
			assert_eq!(gathered(&earlier, &drafts[1..2]), Err(Broken::TooEarly));
			let earlier = Ahead::begin(came.height + 1, 6);
			assert_eq!(gathered(&earlier, &drafts[2..3]), Err(Broken::NotEarlier));
			assert_eq!(gathered(&earlier, &drafts[1..2]), Err(Broken::NotEarlier));
		}

		#[test]
		fn a_run_ends_between_transactions() {
			let mut proving = Proving::with_rooms(&DEV, circuits(), &AHEAD);
			let came = as_if(&came());
			// One of nothing: with an end that says so.
			proving.begin_ahead(&came);
			let after = proving.end_ahead().unwrap();
			assert!(after.is_between());
			assert_eq!((after.number, after.registers.count), (0, 1));
			let (_, stated) = leafed(&mut proving);
			assert_eq!(ends(&stated), [came.hash(), after.hash()]);
			// One that goes on from within a transaction, and never ends it.
			let mut within = came;
			within.registers.head(&DEV, &[7; 32]).unwrap();
			proving.begin_ahead(&within);
			assert_eq!(proving.end_ahead(), Err(Broken::NotWhole));
		}

		#[test]
		fn a_block_pays_out_what_it_takes_in() {
			// Of lists, with the reward: no more, and no less. Nor is it paid nothing.
			let (drafts, mut state) = (drafts(&came()), State::of(&unspent()));
			let came = came_with(&state);
			let lists = run_of(&as_if(&came), &mut state, &drafts[..2]).1;
			let fees: u64 = fees(&lists).iter().sum();
			let list = joined(&lists);
			let pays = |output: Option<Output>| {
				let mut state = State::of(&unspent());
				let mut proving = Proving::with_rooms(&DEV, circuits(), &STATES);
				let (trees, header) = (state.trees(), header(&came, &SMALL));
				proving.begin(&came, &header, &trees, &mut state).unwrap();
				let (within, during) = proving.end_root();
				proving.begin_state(0, &within, &during, &list.from);
				done(&mut proving, (&list, &[]), &mut 0, &mut state);
				let after = proving.end_state(&list.to, output.as_ref(), true, &mut state);
				after.map(|(within, _)| within.next)
			};
			let coins = new_coins(came.height + 1).unwrap();
			let all = coins + fees;
			assert_eq!(pays(Some(paid(&A, all))), Ok(came.next + 4));
			for other in [all - 1, all + 1] {
				assert_eq!(pays(Some(paid(&A, other))), Err(Broken::Unbalanced));
			}
			assert_eq!(pays(None), Err(Broken::Unbalanced));
			assert_eq!(pays(Some(paid(&A, 0))), Err(Broken::NoValue));
		}

		#[test]
		fn no_table_can_be_left_out() {
			// Of any leaf: any that says something, with its rows not in use. What the
			// others say to it, or it to them, is said by none. (But the signatures',
			// which the tests don't make.)
			let mut found = [false; TABLES];
			let whole = Rooms {
				root: Some(ROOM),
				..POLICY_ROOMS
			};
			let mut full = |proving: &mut Proving| {
				let own = tables_of(proving.leaf());
				let tables = proving.tables(circuits());
				assert!(holds_but_signatures(&tables));
				for (at, table) in tables.iter().enumerate() {
					if own[at] == table::SIGNED || table.traffic() == Default::default() {
						continue;
					}
					let nothing = vec![0; table.words.len()];
					let mut others = tables.to_vec();
					others[at].words = &nothing;
					// (The bus first: most often it's that, and then the rest that
					// holds needn't be looked at again.)
					let holds = balanced(&others) && holds_but_signatures(&others);
					assert!(!holds, "table {}", own[at]);
					found[own[at]] = true;
				}
			};
			for (made, _) in blocks() {
				let (drafts, mut state) = made();
				state.climbs = 1;
				let came = came_with(&state);
				let mut proving = Proving::with_rooms(&DEV, circuits(), &whole);
				let (trees, header) = (state.trees(), header(&came, &SMALL));
				proving.begin(&came, &header, &trees, &mut state).unwrap();
				all_of(&mut proving, &drafts, &mut state, &mut full).unwrap();
			}
			// Each table there is was in use in one.
			for (at, found) in found.iter().enumerate() {
				assert!(*found || at == table::SIGNED, "table {at}");
			}
		}

		#[test]
		fn nothing_allocates_by_itself() {
			// Neither what's gathered ahead, nor what's done of its list.
			for (made, _) in blocks() {
				let (drafts, mut state) = made();
				state.climbs = 2;
				let came = came_with(&state);
				let from = as_if(&came);
				let (reward, run) = drafts.split_last().unwrap();
				let all: Vec<Signed> = run.iter().map(signed).collect();
				let mut proving = Proving::with_rooms(&DEV, circuits(), &AHEAD);
				let mut gather = || {
					proving.begin_ahead(&from);
					for signed in &all {
						let full: Full = &mut |proving| _ = proving.tables(circuits());
						let ways = &mut Looks(&mut state);
						proving.transaction(signed, ways, full).unwrap();
					}
					proving.end_ahead().unwrap();
					_ = proving.tables(circuits());
				};
				gather();
				assert_eq!(allocations_during(gather), 0);
				let list = joined(&run_of(&from, &mut state, run).1);
				let mut proving = Proving::with_rooms(&DEV, circuits(), &STATES);
				let (trees, header) = (state.trees(), header(&came, &SMALL));
				let mut given = Given::of(state);
				let reward = signed(reward);
				let output = reward.transaction().outputs().first();
				let mut does = |given: &mut Given| {
					proving.begin(&came, &header, &trees, given).unwrap();
					let (within, during) = proving.end_root();
					proving.begin_state(0, &within, &during, &list.from);
					for entry in &list.entries {
						proving.entry(entry, given).unwrap();
					}
					proving.end_state(&list.to, output, true, given).unwrap();
					_ = proving.tables(circuits());
				};
				does(&mut given);
				given.again = Some([0; 4]);
				assert_eq!(allocations_during(|| does(&mut given)), 0);
			}
		}

		#[test]
		#[should_panic(expected = "room for a run")]
		fn a_run_in_a_blocks_rooms() {
			let mut proving = Proving::with_room(&DEV, circuits(), ROOM);
			proving.begin_ahead(&as_if(&came()));
		}

		#[test]
		#[should_panic(expected = "room for a leaf of its sort")]
		fn a_block_in_a_runs_rooms() {
			let mut proving = Proving::with_rooms(&DEV, circuits(), &AHEAD);
			let mut state = State::of(&unspent());
			let trees = state.trees();
			let came = came();
			_ = proving.begin(&came, &header(&came, &SMALL), &trees, &mut state);
		}
	}
}
