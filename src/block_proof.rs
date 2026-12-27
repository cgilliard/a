//! A block's proof, as it's gathered: every table of it, from the block's
//! transactions, the state they change, and the header before the block's.
//!
//! What the tables are, and in what order:
//!
//! - the root ([`crate::block`]), which states how far the chain had come
//!   and has come with the block;
//! - the hashing ([`crate::compression`]), of all that every table asks;
//! - the signatures' climbs, their WOTS+ keys and the signatures
//!   themselves ([`crate::climb`], [`crate::wots`], [`crate::signed`]);
//! - the items, a table of each kind ([`crate::items`]);
//! - the changes of the state's outputs, and of its commitments' slots
//!   ([`crate::change`]);
//! - the work of the header before: the text, the cache, the items, the
//!   steps and the mixing ([`crate::worked`]);
//! - the operations on names, a table of each kind, and the changes of the
//!   names.
//!
//! A leaf has sixteen at the most, as a proof can be of
//! ([`crate::argument`]): the root's has all but the names' four, and a
//! part all but the work's five. So the operations on names are in parts,
//! as the reference has them: a block with any is of two leaves at the
//! least. The root's empties the block's own slot, for which it has the
//! slots' changes.
//!
//! # Gathering
//!
//! [`Proving::begin`] from how far the chain had come, with the header
//! before the block's; then each of the block's transactions, the reward
//! among them, in the block's order ([`Proving::transaction`]); then
//! [`Proving::end`]. Each change of the state is given its path, the nodes
//! beside its way up, by whoever has the state ([`Ways`]): as the state is
//! when the change is made, after those before it.
//!
//! # Parts
//!
//! A block may have any number of transactions, of any shape: its bytes
//! are its only limit. One leaf holds what its room does ([`Room`]); a
//! block of more is proven in parts ([`crate::part`]), cut wherever a leaf
//! is full, within a transaction too ([`Proving::transaction_in_parts`]).
//! The first leaf is the root's, of [`ROOT_ROOM`], with the work; each part
//! after is of one of [`PART_ROOMS`], with the first ten tables, its own row
//! in place of the root. Each leaf begins where the one before ends: how far
//! the block has come ([`crate::reach::Within`]). Which part's room each
//! is, is the prover's to choose: every leaf of every room is held to the
//! same rules, and a chain's proof names each shape ([`crate::node`]).
//!
//! What a refused transaction leaves gathered is of no use: the block
//! isn't one. Nor is a proof of one whose header before isn't the chain's.
//!
//! # Memory
//!
//! The circuits and the programs are made once ([`Circuits::new`]), and
//! so is the room of a proving ([`Proving::with_room`]): for so many of each
//! thing, and every table's words at their most. After that, nothing
//! allocates.

use crate::argument::TABLES_MOST;
use crate::block::{self, Given, Root};
use crate::change::{self, Changes, LEVELS};
use crate::circuit::{Circuit, Table};
use crate::climb::{self, Climbs};
use crate::compression::{self, Compressions};
use crate::domain::Hash;
use crate::header::Header;
use crate::items::{self, Items, KINDS, Kind};
use crate::logic::{Broken, Change, EMPTY, Named, Of as Tree, Registers};
use crate::name::{self, Op, Record};
use crate::names::SLOTS_HEIGHT;
use crate::network::Network;
use crate::part;
use crate::reach::{Reach, Trees, Within};
use crate::signed::{self, Asked, Signatures};
use crate::transaction::{Signed, Transaction};
use crate::work::{self, MIX, Params, WINDOWS};
use crate::worked::{self, Of, TEXT_ROW, Work};
use crate::wots::{self, Wots};

/// How many tables a block's proofs are of, and which each is.
pub const TABLES: usize = 20;
pub mod table {
	pub const ROOT: usize = 0;
	pub const COMPRESSION: usize = 1;
	pub const CLIMB: usize = 2;
	pub const WOTS: usize = 3;
	pub const SIGNED: usize = 4;
	/// The items', a kind each, in [`crate::items::KINDS`]'s order.
	pub const ITEMS: usize = 5;
	pub const CHANGE: usize = 9;
	pub const SLOTS: usize = 10;
	pub const TEXT: usize = 11;
	pub const CACHE: usize = 12;
	pub const WORK_ITEMS: usize = 13;
	pub const STEPS: usize = 14;
	pub const MIXING: usize = 15;
	/// The items' of the operations on names, in
	/// [`crate::items::NAMED_KINDS`]'s order; the changes of the names.
	pub const NAMED: usize = 16;
	pub const NAMES: usize = 19;
}

/// Which tables a leaf is of, in its order: the root's, and a part's.
pub const ROOT_TABLES: [usize; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
pub const PART_TABLES: [usize; 15] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 18, 19];
const _: () = assert!(ROOT_TABLES.len() <= TABLES_MOST && PART_TABLES.len() <= TABLES_MOST);

/// The tables of `leaf`.
pub fn tables_of(leaf: Leaf) -> &'static [usize] {
	match leaf {
		Leaf::Root => &ROOT_TABLES,
		Leaf::Part(_) => &PART_TABLES,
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
	/// The leaf the commitments' slot `slot` keeps.
	fn kept(&mut self, slot: u32) -> Hash;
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

	fn kept(&mut self, _: u32) -> Hash {
		EMPTY
	}
}

/// The hashes each thing asks for: a signer, an input, an output, a commit,
/// a reveal, an update, a change of each tree, and the root.
const SIGNER_ASKS: usize = 1;
const INPUT_ASKS: usize = 2;
const OUTPUT_ASKS: usize = 2;
const COMMIT_ASKS: usize = 2;
const REVEAL_ASKS: usize = 7;
const UPDATE_ASKS: usize = 6;
const CHANGE_ASKS: usize = 2 * LEVELS;
const NAME_ASKS: usize = 2 * name::HEIGHT as usize;
const SLOT_ASKS: usize = 2 * SLOTS_HEIGHT as usize;
const ROOT_ASKS: usize = block::ASKS;

/// The circuits of a block's proof, a table's each, and the programs of the
/// text and of the cache: for a network, and work as it has it.
pub struct Circuits {
	pub params: Params,
	pub circuits: [Circuit; TABLES],
	/// A part's own row, in place of the root ([`crate::part`]).
	pub part: Circuit,
	pub text: Vec<u32>,
	pub cache: Vec<u32>,
}

impl Circuits {
	/// Allocates: made once.
	pub fn new(network: &Network, params: Params) -> Self {
		let item = |kind| items::circuit(kind, network);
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
			change::circuit(&change::OUTPUTS),
			change::circuit(&change::SLOTS),
			worked::text(),
			worked::text(),
			worked::items(),
			worked::steps(params.steps, params.log_cache),
			worked::mixing(params.reads),
			item(Kind::Commit),
			item(Kind::Reveal),
			item(Kind::Update),
			change::circuit(&change::NAMES),
		];
		Self {
			params,
			circuits,
			part: part::circuit(),
			text: worked::program(),
			cache: worked::cache_program(params.log_cache),
		}
	}

	/// The circuits of a leaf's tables: the root's leaf's, or a part's.
	pub fn of(&self, leaf: Leaf) -> impl Iterator<Item = &Circuit> + Clone {
		let first = match leaf {
			Leaf::Root => &self.circuits[table::ROOT],
			Leaf::Part(_) => &self.part,
		};
		let rest = tables_of(leaf)[1..].iter().map(|at| &self.circuits[*at]);
		std::iter::once(first).chain(rest)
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

/// How many of each thing a block's proof has room for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Room {
	/// Its transactions, the reward among them.
	pub transactions: usize,
	pub signers: usize,
	pub inputs: usize,
	pub outputs: usize,
	/// Its operations on names: none in the root's leaf.
	pub commits: usize,
	pub reveals: usize,
	pub updates: usize,
}

impl Room {
	/// The most hashes the items of a block of it ask for.
	fn asks(&self) -> usize {
		let signers = self.signers * (SIGNER_ASKS + signed::MOST);
		let items = self.inputs * INPUT_ASKS + self.outputs * OUTPUT_ASKS;
		let named =
			self.commits * COMMIT_ASKS + self.reveals * REVEAL_ASKS + self.updates * UPDATE_ASKS;
		let changes = (self.inputs + self.outputs) * CHANGE_ASKS
			+ self.names() * NAME_ASKS
			+ self.slotted() * SLOT_ASKS;
		signers + items + named + changes
	}

	/// How many changes of the names it has room for, and of the slots: of
	/// those, the root's emptying of the block's own.
	fn names(&self) -> usize {
		self.reveals + self.updates
	}

	fn slotted(&self) -> usize {
		(self.commits + self.reveals).max(1)
	}

	/// How many it has room for of `kind`.
	fn of(&self, kind: Kind) -> usize {
		match kind {
			Kind::Head => self.transactions,
			Kind::Signer => self.signers,
			Kind::Input => self.inputs,
			Kind::Output => self.outputs,
			Kind::Commit => self.commits,
			Kind::Reveal => self.reveals,
			Kind::Update => self.updates,
		}
	}
}

/// The room of a block's first leaf, the root's: a block that fits it is
/// proven in one leaf, as most are.
pub const ROOT_ROOM: Room = Room {
	transactions: 16,
	signers: 8,
	inputs: 16,
	outputs: 32,
	commits: 0,
	reveals: 0,
	updates: 0,
};

/// The rooms of the parts after it, for a block that doesn't: of some of
/// every kind of item; of outputs, for payouts; and of one signer's inputs,
/// for gathering coins together. Each is of a little under 2^25 words, as
/// the root's leaf is, so a prover needs no more memory for a part than for
/// the root's.
pub const PART_ROOMS: [Room; 3] = [
	Room {
		transactions: 32,
		signers: 16,
		inputs: 32,
		outputs: 64,
		commits: name::COMMITS,
		reveals: name::REVEALS,
		updates: 8,
	},
	Room {
		transactions: 1,
		signers: 0,
		inputs: 0,
		outputs: 256,
		commits: 0,
		reveals: 0,
		updates: 0,
	},
	Room {
		transactions: 1,
		signers: 1,
		inputs: 256,
		outputs: 1,
		commits: 0,
		reveals: 0,
		updates: 0,
	},
];

/// The leaf of a block's proof being gathered: its first, of the root, or
/// a part after it, of the room of that number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Leaf {
	Root,
	Part(usize),
}

/// Which of `parts` to go on in, for `left` items of `kind` to come: the
/// first, unless they're more than it has room for, and another has more.
fn choose(parts: &[Room], kind: Kind, left: usize) -> usize {
	let most = (0..parts.len()).max_by_key(|at| (parts[*at].of(kind), usize::MAX - at));
	match most {
		Some(most) if left > parts[0].of(kind) => most,
		_ => 0,
	}
}

/// How many leaves a block's proof takes, counted as gathering cuts it, a
/// transaction at a time in the block's order (the reward among them):
/// for choosing what a block has, without gathering it.
#[derive(Clone, Copy, Debug)]
pub struct Leaves {
	root: Room,
	parts: &'static [Room],
	/// The room of the leaf being filled: 0 the root's, else the part's
	/// before it; and how many of each kind it has.
	room: usize,
	counts: [usize; items::ALL],
	leaves: usize,
}

impl Leaves {
	/// Of a block begun, in `root`'s room and then `parts`'.
	pub const fn new(root: Room, parts: &'static [Room]) -> Self {
		Self {
			root,
			parts,
			room: 0,
			counts: [0; items::ALL],
			leaves: 1,
		}
	}

	pub fn count(&self) -> usize {
		self.leaves
	}

	pub fn add(&mut self, transaction: &Transaction) {
		self.fit(Kind::Head, 1);
		let mut updates = transaction.updates().peekable();
		for (key, inputs) in transaction.signers() {
			self.fit(Kind::Signer, 1);
			for at in 0..inputs.len() {
				self.fit(Kind::Input, inputs.len() - at);
			}
			while updates.next_if(|(owner, _)| *owner == key).is_some() {
				self.fit(Kind::Update, 1);
			}
		}
		let outputs = transaction.outputs().len();
		for at in 0..outputs {
			self.fit(Kind::Output, outputs - at);
		}
		for op in transaction.named().iter() {
			match op {
				Op::Commit { .. } => self.fit(Kind::Commit, 1),
				_ => self.fit(Kind::Reveal, 1),
			}
		}
	}

	/// The reward: a transaction of an output alone.
	pub fn add_reward(&mut self) {
		self.fit(Kind::Head, 1);
		self.fit(Kind::Output, 1);
	}

	fn fit(&mut self, kind: Kind, left: usize) {
		let room = match self.room {
			0 => self.root,
			part => self.parts[part - 1],
		};
		let at = kind as usize;
		if self.counts[at] >= room.of(kind) {
			self.leaves += 1;
			self.room = 1 + choose(self.parts, kind, left);
			self.counts = [0; items::ALL];
		}
		self.counts[at] += 1;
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

/// What's called with a leaf that's full, and isn't the block's last: to
/// take its tables and prove it, before the next part is gathered.
pub type Full<'a> = &'a mut dyn FnMut(&mut Proving);

/// A block's proof, as it's gathered.
pub struct Proving {
	network: Network,
	params: Params,
	least: usize,
	came: Reach,
	header: Header,
	mixed: (u32, [u32; MIX]),
	registers: Registers,
	/// The state's trees as the chain had them, and the leaf the block's
	/// slot kept; and as the changes so far leave them.
	began: Trees,
	kept: Hash,
	trees: Trees,
	asked: Compressions,
	climbs: Climbs,
	keys: Wots,
	signatures: Signatures,
	items: Items,
	changes: Changes,
	slots: Changes,
	names: Changes,
	work: Work,
	/// The leaf, its room, and its row: the root's or a part's.
	leaf: Leaf,
	room: Room,
	root: Root,
	part: part::Row,
	/// How far the block had come where the part began; and after the leaf
	/// last closed.
	within: Within,
	/// The rooms of the root's leaf and of the parts, and the most rows of
	/// each table of each, as powers of two.
	rooms: Vec<Room>,
	mosts: Vec<[usize; TABLES]>,
	/// The words of each table.
	words: [Vec<u32>; TABLES],
	/// The most rows of each table of the leaf.
	most: [usize; TABLES],
}

/// How many words `rows` rows of `circuit` are, made a power of two.
fn room(circuit: &Circuit, rows: usize) -> usize {
	rows.next_power_of_two() << circuit.log_cols
}

/// The most words of each table of a leaf of `room`, the root's if `root`,
/// of `circuits`, with `items` items of the work: none for a part's tables
/// of the work.
fn sizes(circuits: &Circuits, room: Room, root: bool, items: usize) -> [usize; TABLES] {
	let params = circuits.params;
	let all = &circuits.circuits;
	let of = |table: usize, rows: usize| self::room(&all[table], rows);
	let Room {
		transactions,
		signers,
		inputs,
		outputs,
		..
	} = room;
	let (first, asks) = match root {
		true => (of(table::ROOT, 1), ROOT_ASKS + 3 * items),
		false => (self::room(&circuits.part, 1), part::ASKS),
	};
	let mut sizes = [
		first,
		of(table::COMPRESSION, room.asks() + asks),
		of(table::CLIMB, signers * signed::LEVELS),
		of(table::WOTS, signers * signed::KEYS * wots::ROWS),
		of(table::SIGNED, signers),
		of(table::ITEMS, transactions),
		of(table::ITEMS + 1, signers),
		of(table::ITEMS + 2, inputs),
		of(table::ITEMS + 3, outputs),
		of(table::CHANGE, (inputs + outputs) * LEVELS),
		of(table::SLOTS, room.slotted() * SLOTS_HEIGHT as usize),
		TEXT_ROW * WINDOWS,
		TEXT_ROW << params.log_cache,
		of(table::WORK_ITEMS, items),
		of(
			table::STEPS,
			(items * params.steps as usize).max(1 << circuits.least_steps()),
		),
		of(table::MIXING, params.reads as usize),
		of(table::NAMED, room.commits),
		of(table::NAMED + 1, room.reveals),
		of(table::NAMED + 2, room.updates),
		of(table::NAMES, room.names() * name::HEIGHT as usize),
	];
	let leaf = if root { Leaf::Root } else { Leaf::Part(0) };
	for (at, size) in sizes.iter_mut().enumerate() {
		if !tables_of(leaf).contains(&at) {
			*size = 0;
		}
	}
	sizes
}

impl Proving {
	/// Room for a block of `room`, in one leaf, with the circuits
	/// `circuits` are. Allocates: made once.
	pub fn with_room(network: &Network, circuits: &Circuits, room: Room) -> Self {
		Self::with_rooms(network, circuits, room, &[])
	}

	/// Room for a block of any size: its first leaf of the room `root`, and
	/// each part after of one of `parts`, the first of which has room for
	/// some of every kind of item. Allocates: made once.
	pub fn with_rooms(network: &Network, circuits: &Circuits, root: Room, parts: &[Room]) -> Self {
		if let Some(first) = parts.first() {
			let kinds = KINDS.iter().chain(&items::NAMED_KINDS);
			let every = kinds.clone().all(|kind| first.of(*kind) > 0);
			assert!(every, "a first part without room for every kind");
		}
		let params = circuits.params;
		let least = circuits.least_steps();
		let items = 2 * params.reads as usize;
		let rooms: Vec<Room> = std::iter::once(root).chain(parts.iter().copied()).collect();
		let all: Vec<[usize; TABLES]> = rooms
			.iter()
			.enumerate()
			.map(|(at, room)| sizes(circuits, *room, at == 0, items))
			.collect();
		let circuit = |at: usize, of: usize| match (at, of) {
			(table::ROOT, 1..) => &circuits.part,
			_ => &circuits.circuits[at],
		};
		let mosts: Vec<[usize; TABLES]> = all
			.iter()
			.enumerate()
			.map(|(of, sizes)| {
				std::array::from_fn(|at| {
					(sizes[at] >> circuit(at, of).log_cols).trailing_zeros() as usize
				})
			})
			.collect();
		let most = |at: usize| all.iter().map(|sizes| sizes[at]).max().unwrap_or(0);
		let words: [Vec<u32>; TABLES] = std::array::from_fn(|at| Vec::with_capacity(most(at)));
		let biggest = |count: fn(&Room) -> usize| rooms.iter().map(count).max().unwrap_or(0);
		let kinds = [
			Kind::Head,
			Kind::Signer,
			Kind::Input,
			Kind::Output,
			Kind::Commit,
			Kind::Reveal,
			Kind::Update,
		];
		let counts = kinds.map(|kind| rooms.iter().map(|room| room.of(kind)).max().unwrap_or(0));
		let signers = biggest(|room| room.signers);
		let changes = biggest(|room| room.inputs + room.outputs);
		let names = biggest(Room::names);
		let slotted = biggest(Room::slotted);
		let first = Registers::begin(1, 0).expect("the first block has coins");
		let asks =
			(most(table::COMPRESSION) >> circuits.circuits[table::COMPRESSION].log_cols).max(1);
		Self {
			network: *network,
			params,
			least,
			came: Reach::default(),
			header: Header::default(),
			mixed: (0, [0; MIX]),
			registers: first,
			began: Trees::default(),
			kept: EMPTY,
			trees: Trees::default(),
			asked: Compressions::with_room(asks),
			climbs: Climbs::with_room(signers * signed::LEVELS),
			keys: Wots::with_room(signers * signed::KEYS),
			signatures: Signatures::with_room(signers),
			items: Items::with_room(network, counts),
			changes: Changes::with_room(change::OUTPUTS, changes),
			slots: Changes::with_room(change::SLOTS, slotted),
			names: Changes::with_room(change::NAMES, names),
			work: Work::with_room(params, 1),
			leaf: Leaf::Root,
			room: root,
			root: Root::default(),
			part: part::Row::default(),
			within: Within {
				number: 0,
				registers: first,
				trees: Trees::default(),
				tip: [0; 32],
			},
			most: mosts[0],
			rooms,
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

	/// Every leaf it has room for: the root's, and a part of each room.
	pub fn leaves(&self) -> impl Iterator<Item = Leaf> + use<> {
		let parts = (0..self.rooms.len() - 1).map(Leaf::Part);
		std::iter::once(Leaf::Root).chain(parts)
	}

	/// The most rows each table of `leaf` has, as [`Proving::most`].
	pub fn most_of(&self, leaf: Leaf) -> [usize; TABLES_MOST] {
		let most = match leaf {
			Leaf::Root => &self.mosts[0],
			Leaf::Part(at) => &self.mosts[at + 1],
		};
		in_order(leaf, most)
	}

	/// Begins a block after `came`, with `header` the header before the
	/// block's: the chain's, at the height it had come to; and `trees` the
	/// roots of the state's trees then, of which `came`'s state is. The
	/// block's own slot is emptied, as `ways` has it. What's gathered before
	/// is let go, and the room kept. A block past the last is refused: it
	/// has no coins to begin with.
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
		self.began = Trees::of(&trees.outputs, &trees.names, &trees.slots);
		self.trees = self.began;
		self.open(Leaf::Root, 0);
		self.kept = ways.kept(self.registers.slot);
		let emptied = self.registers.emptied(&self.kept);
		self.named(&emptied, ways);
		let mask = self.params.mask_at(came.height);
		let seed = work::seed(&header.work(), &header.nonce);
		self.mixed = (mask, self.work.push(mask, &seed));
		self.work.at_least(self.least);
		self.asked.append(&self.work.asked);
		Ok(())
	}

	/// Opens `leaf`, of the room numbered `room`: what was gathered of the
	/// one before is let go.
	fn open(&mut self, leaf: Leaf, room: usize) {
		self.leaf = leaf;
		self.room = self.rooms[room];
		self.most = self.mosts[room];
		self.asked.clear();
		self.climbs.clear();
		self.keys.clear();
		self.signatures.clear();
		let number = match leaf {
			Leaf::Root => 0,
			Leaf::Part(_) => self.within.number,
		};
		self.items.clear_from(number);
		self.changes.clear();
		self.slots.clear();
		self.names.clear();
		self.work.clear();
	}

	/// The next of the block's transactions, `signed`. `ways` gives the
	/// state as each change is made. As it was read, its signers come where
	/// they may and its outputs have values ([`Registers::transaction`]):
	/// so only its head, its inputs and its operations on names can be
	/// refused. The block is to fit the room of one leaf.
	pub fn transaction(&mut self, signed: &Signed, ways: &mut impl Ways) -> Result<(), Broken> {
		self.gather(signed, ways, None)
	}

	/// The same, in parts: where the leaf being gathered hasn't room for the
	/// next item, even within a transaction, it's closed and given to
	/// `full`, and the next part is opened, of a room of the parts'.
	pub fn transaction_in_parts(
		&mut self,
		signed: &Signed,
		ways: &mut impl Ways,
		full: Full,
	) -> Result<(), Broken> {
		self.gather(signed, ways, Some(full))
	}

	fn gather(
		&mut self,
		signed: &Signed,
		ways: &mut impl Ways,
		mut full: Option<Full>,
	) -> Result<(), Broken> {
		let transaction = signed.transaction();
		let id = transaction.commitment(&self.network);
		self.fit(Kind::Head, 1, &mut full);
		self.items.head(&mut self.registers, &id)?;
		let signers = transaction.signers().zip(transaction.signatures());
		let mut updates = transaction.updates().peekable();
		for ((key, inputs), signature) in signers {
			self.fit(Kind::Signer, 1, &mut full);
			let (key, message) = self
				.items
				.signer(&mut self.registers, key, &mut self.asked)
				.expect("a signer after a head or an input");
			let asked = Asked {
				compressions: &mut self.asked,
				keys: &mut self.keys,
				climbs: &mut self.climbs,
			};
			// A signature that isn't makes a row that doesn't hold: as a
			// transaction is signed, it's of no matter here.
			self.signatures.push(&key, &message, signature, asked);
			let count = inputs.len();
			for (at, input) in inputs.iter().enumerate() {
				self.fit(Kind::Input, count - at, &mut full);
				let input = crate::transaction::Input::from_bytes(input);
				let change = self
					.items
					.input(&mut self.registers, &input, &mut self.asked)?;
				self.change(&change, ways);
			}
			while let Some((_, op)) = updates.next_if(|(owner, _)| **owner == key) {
				let Op::Update { record } = op else {
					unreachable!("an update")
				};
				self.fit(Kind::Update, 1, &mut full);
				let was = ways.record(record.name.place()).ok_or(Broken::NotOwned)?;
				let named =
					(self.items).update(&mut self.registers, &record, &was, &mut self.asked)?;
				self.named(&named, ways);
			}
		}
		let count = transaction.outputs().len();
		for (at, output) in transaction.outputs().iter().enumerate() {
			self.fit(Kind::Output, count - at, &mut full);
			let change = self
				.items
				.output(&mut self.registers, output, &mut self.asked)
				.expect("an output with a value");
			self.change(&change, ways);
		}
		for op in transaction.named().iter() {
			match op {
				Op::Commit { commitment } => {
					self.fit(Kind::Commit, 1, &mut full);
					let named =
						(self.items).commit(&mut self.registers, &commitment, &mut self.asked)?;
					self.named(&named, ways);
				}
				Op::Reveal {
					record,
					salt,
					height,
				} => {
					self.fit(Kind::Reveal, 1, &mut full);
					let shown = (&record, &salt, height);
					let named = (self.items).reveal(&mut self.registers, shown, &mut self.asked)?;
					for named in named {
						self.named(&named, ways);
					}
				}
				Op::Update { .. } => unreachable!("the updates are the signers'"),
			}
		}
		Ok(())
	}

	/// Makes room for an item of `kind`, `left` of them to come in a run:
	/// if the leaf hasn't room, it's closed and given to `full`, and the
	/// next part opened.
	fn fit(&mut self, kind: Kind, left: usize, full: &mut Option<Full>) {
		if self.items.len(kind) < self.room.of(kind) {
			return;
		}
		let full = full
			.as_mut()
			.expect("more items of a kind than there's room for");
		self.close(false);
		full(self);
		let part = self.choose(kind, left);
		self.open(Leaf::Part(part), part + 1);
	}

	/// Which part's room to go on in, for `left` items of `kind` to come:
	/// the first part's, unless they're more than it has room for, and
	/// another has more. Any is held to: which is the prover's to say.
	fn choose(&self, kind: Kind, left: usize) -> usize {
		choose(&self.rooms[1..], kind, left)
	}

	fn change(&mut self, change: &Change, ways: &mut impl Ways) {
		let path = ways.output(change);
		let trees = &mut self.trees;
		let [before, after] = (self.changes).push(change, trees.changes, &path, &mut self.asked);
		assert!(before == trees.outputs, "a path that isn't of the state");
		(trees.changes, trees.outputs) = (trees.changes + 1, after);
	}

	/// A change of the names or of the slots.
	fn named(&mut self, named: &Named, ways: &mut impl Ways) {
		let trees = &mut self.trees;
		let (changes, count, root) = match named.of {
			Tree::Names => (&mut self.names, &mut trees.named, &mut trees.names),
			Tree::Slots => (&mut self.slots, &mut trees.slotted, &mut trees.slots),
		};
		let mut path = [EMPTY; name::HEIGHT as usize];
		let path = &mut path[..changes.levels()];
		ways.named(named, path);
		let leaves = [named.before, named.after];
		let [before, after] = changes.push_at(named.place, leaves, *count, path, &mut self.asked);
		assert!(before == *root, "a path that isn't of the state");
		(*count, *root) = (*count + 1, after);
	}

	/// Closes the leaf, the block ending with it if `closes`: its row is
	/// made, and how far the block has come after it.
	fn close(&mut self, closes: bool) {
		let last = (self.items.number(), &self.registers);
		match self.leaf {
			Leaf::Root => {
				let given = Given {
					came: &self.came,
					header: &self.header,
					mixed: (self.mixed.0, &self.mixed.1),
					last,
					trees: &self.began,
					kept: &self.kept,
					changed: &self.trees,
					closes,
				};
				self.root = block::root(&self.params, &given, &mut self.asked);
				let tip = &self.root.free[block::at::AFTER + 11..][..8];
				self.within = Within {
					number: last.0,
					registers: *last.1,
					trees: self.trees,
					tip: std::array::from_fn(|at| tip[at / 4].to_le_bytes()[at % 4]),
				};
			}
			Leaf::Part(_) => {
				let given = part::Given {
					came: &self.within,
					last,
					changed: &self.trees,
					closes,
				};
				self.part = part::part(&given, &mut self.asked);
				self.within = part::within_after(&given);
			}
		}
	}

	/// Ends the block, with its last leaf: how far the chain has come with
	/// it, as the proof states.
	pub fn end(&mut self) -> Result<Reach, Broken> {
		let next = self.registers.end()?;
		self.close(true);
		Ok(Reach {
			height: self.within.height(),
			next,
			state: self.trees.state(),
			tip: self.within.tip,
		})
	}

	/// The words of every table of the leaf, of `circuits`, made: divided
	/// among the prover's threads. And the tables: the root's leaf's, or a
	/// part's ([`PART_TABLES`]). After [`Proving::end`], or given to
	/// [`Full`]. Each table is of the most rows a leaf of the room has
	/// ([`Proving::most`]), the rows a leaf doesn't use idle: so the proof
	/// of every leaf of a room is of one shape.
	pub fn tables<'a>(&'a mut self, circuits: &'a Circuits) -> Tables<'a> {
		let most = self.most;
		let leaf = self.leaf;
		let root = leaf == Leaf::Root;
		self.asked.at_least(most[table::COMPRESSION]);
		self.climbs.at_least(most[table::CLIMB]);
		self.keys.at_least(most[table::WOTS]);
		self.signatures.at_least(most[table::SIGNED]);
		for (at, kind) in KINDS.into_iter().enumerate() {
			self.items.at_least(kind, most[table::ITEMS + at]);
		}
		for (at, kind) in items::NAMED_KINDS.into_iter().enumerate() {
			self.items.at_least(kind, most[table::NAMED + at]);
		}
		self.changes.at_least(most[table::CHANGE]);
		self.slots.at_least(most[table::SLOTS]);
		self.names.at_least(most[table::NAMES]);
		let all = &circuits.circuits;
		let first = match root {
			true => &all[table::ROOT],
			false => &circuits.part,
		};
		// A table not of the leaf has none: nor room for any.
		let own = tables_of(leaf);
		let rows = |log_rows: fn(&Self) -> usize, table: usize| match own.contains(&table) {
			true => (1 << all[table].log_cols) << log_rows(self),
			false => 0,
		};
		let mut sizes = [
			1 << first.log_cols,
			rows(|it| it.asked.log_rows(), table::COMPRESSION),
			rows(|it| it.climbs.log_rows(), table::CLIMB),
			rows(|it| it.keys.log_rows(), table::WOTS),
			rows(|it| it.signatures.log_rows(), table::SIGNED),
			rows(|it| it.items.log_rows(Kind::Head), table::ITEMS),
			rows(|it| it.items.log_rows(Kind::Signer), table::ITEMS + 1),
			rows(|it| it.items.log_rows(Kind::Input), table::ITEMS + 2),
			rows(|it| it.items.log_rows(Kind::Output), table::ITEMS + 3),
			rows(|it| it.changes.log_rows(), table::CHANGE),
			rows(|it| it.slots.log_rows(), table::SLOTS),
			usize::from(root) * TEXT_ROW * WINDOWS,
			(usize::from(root) * TEXT_ROW) << self.params.log_cache,
			rows(|it| it.work.log_rows(Of::Items), table::WORK_ITEMS),
			rows(|it| it.work.log_rows(Of::Steps), table::STEPS),
			rows(|it| it.work.log_rows(Of::Mixing), table::MIXING),
			rows(|it| it.items.log_rows(Kind::Commit), table::NAMED),
			rows(|it| it.items.log_rows(Kind::Reveal), table::NAMED + 1),
			rows(|it| it.items.log_rows(Kind::Update), table::NAMED + 2),
			rows(|it| it.names.log_rows(), table::NAMES),
		];
		for (at, (words, size)) in self.words.iter_mut().zip(&mut sizes).enumerate() {
			let cols = match at {
				table::ROOT => first.log_cols,
				_ => all[at].log_cols,
			};
			assert!(
				!own.contains(&at) || *size == (1 << cols) << most[at],
				"more rows than there's room for"
			);
			assert!(*size <= words.capacity(), "more rows than there's room for");
			words.clear();
			words.resize(*size, 0);
		}
		let [
			row,
			asked,
			climbs,
			keys,
			signatures,
			head,
			signer,
			input,
			output,
			changes,
			slots,
			text,
			cache,
			work_items,
			steps,
			mixing,
			commit,
			reveal,
			update,
			names,
		] = &mut self.words;
		match root {
			true => block::rows(&self.root, &self.params, first, row),
			false => part::rows(&self.part, first, row),
		}
		self.asked.rows(&all[table::COMPRESSION], asked);
		self.climbs.rows(&all[table::CLIMB], climbs);
		self.keys.rows(&all[table::WOTS], keys);
		self.signatures.rows(&all[table::SIGNED], signatures);
		for (at, (kind, words)) in KINDS
			.into_iter()
			.zip([head, signer, input, output])
			.enumerate()
		{
			self.items.rows(kind, &all[table::ITEMS + at], words);
		}
		self.changes.rows(&all[table::CHANGE], changes);
		self.slots.rows(&all[table::SLOTS], slots);
		if root {
			self.work.text(text);
			self.work.cache(cache);
			self.work
				.rows(Of::Items, &all[table::WORK_ITEMS], work_items);
			self.work.rows(Of::Steps, &all[table::STEPS], steps);
			self.work.rows(Of::Mixing, &all[table::MIXING], mixing);
		} else {
			for (at, (kind, words)) in items::NAMED_KINDS
				.into_iter()
				.zip([commit, reveal, update])
				.enumerate()
			{
				self.items.rows(kind, &all[table::NAMED + at], words);
			}
			self.names.rows(&all[table::NAMES], names);
		}
		let words = &self.words;
		let public = match root {
			true => &self.root.public,
			false => &self.part.public,
		};
		let table = |at: usize| Table {
			circuit: match at {
				table::ROOT => first,
				_ => &all[at],
			},
			words: &words[at],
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
		output(address, value, &[9; 4])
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
	/// names; and what each slot keeps.
	pub(crate) struct State {
		outputs: Sparse,
		names: Sparse,
		slots: Sparse,
		records: BTreeMap<u128, Record>,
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

		/// With slot `slot` keeping `commitment`, of `height`.
		pub(crate) fn keep(&mut self, commitment: &Hash, height: u32) {
			let leaf = crate::logic::slot_leaf(commitment, height);
			self.slots.leaves.insert(name::slot(height).into(), leaf);
		}

		/// What gives each change its path, and makes it.
		pub(crate) fn paths(&mut self) -> &mut Self {
			self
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

		fn kept(&mut self, slot: u32) -> Hash {
			let kept = self.slots.leaves.get(&u128::from(slot));
			kept.copied().unwrap_or(EMPTY)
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

	const ROOM: Room = Room {
		transactions: 3,
		signers: 3,
		inputs: 3,
		outputs: 4,
		commits: 0,
		reveals: 0,
		updates: 0,
	};

	/// The block of `drafts` after `came`, gathered: how far it comes, and
	/// the state's root after it.
	fn gathered(
		proving: &mut Proving,
		came: &Reach,
		drafts: &[Draft],
		header: &Header,
	) -> (Result<Reach, Broken>, Hash) {
		let mut state = State::of(&unspent());
		proving
			.begin(came, header, &state.trees(), state.paths())
			.unwrap();
		for draft in drafts {
			proving.transaction(&signed(draft), state.paths()).unwrap();
		}
		(proving.end(), state.root())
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
		assert_eq!(proving.trees.changes, 7);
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
				signers: 0,
				inputs: 0,
				outputs: 1,
				commits: 0,
				reveals: 0,
				updates: 0,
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
		// A reward of two outputs the same, bytes and all: each has its
		// place, and one is spent while the other is left.
		let came = came();
		let twin = paid(&A, 750 * COIN);
		let reward = Draft::new(&[], &[twin, twin]).unwrap();
		let mut state = State::of(&unspent());
		let mut proving = Proving::with_room(&DEV, circuits(), ROOM);
		proving
			.begin(&came, &header(&came, &SMALL), &state.trees(), state.paths())
			.unwrap();
		proving
			.transaction(&signed(&reward), state.paths())
			.unwrap();
		let after = proving.end().unwrap();
		assert_eq!(after.next, 22);
		assert!(holds_but(&proving.tables(circuits()), &[]));
		let leaf = domain::hash(Domain::Output, &[&twin]);
		let at = |position: u128| state.outputs.leaves.get(&position).copied();
		assert_eq!((at(20), at(21)), (Some(leaf), Some(leaf)));
		// The next block spends the one at 21.
		let spends = Draft::new(&[(A, Input::of(21, &twin))], &[paid(&B, 750 * COIN)]).unwrap();
		let reward = Draft::new(&[], &[paid(&A, 1500 * COIN)]).unwrap();
		proving
			.begin(
				&after,
				&header(&after, &SMALL),
				&state.trees(),
				state.paths(),
			)
			.unwrap();
		for draft in [&spends, &reward] {
			proving.transaction(&signed(draft), state.paths()).unwrap();
		}
		let later = proving.end().unwrap();
		assert_eq!(later.state, state.root());
		assert!(holds_but_signatures(&proving.tables(circuits())));
		let at = |position: u128| state.outputs.leaves.get(&position).copied();
		assert_eq!((at(20), at(21)), (Some(leaf), None));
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
		let mut state = State::of(&unspent());
		proving
			.begin(&came, &header(&came, &SMALL), &state.trees(), state.paths())
			.unwrap();
		proving
			.transaction(&signed(&reward), state.paths())
			.unwrap();
		proving.end().unwrap();
		assert!(holds_but(&proving.tables(circuits()), &[]));
	}

	#[test]
	fn a_block_of_another_header_isnt_the_chains() {
		// The header before is to state how far the chain had come, and go
		// on from its tip: one that doesn't, which the root opens as though
		// it did, has another id than its own.
		let came = came();
		let header = header(&came, &SMALL);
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
			let mut proving = Proving::with_room(&DEV, circuits(), ROOM);
			let (after, _) = gathered(&mut proving, &came, &drafts(&came), &other);
			assert_ne!(after.unwrap().tip, other.id());
		}
		// And one whose mix is another has another id too.
		let other = Header {
			nonce: [8; 32],
			..header
		};
		let mut proving = Proving::with_room(&DEV, circuits(), ROOM);
		let (after, _) = gathered(&mut proving, &came, &drafts(&came), &other);
		assert_ne!(after.unwrap().tip, other.id());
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
		let mut state = State::of(&unspent());
		proving
			.begin(&came, &header, &state.trees(), state.paths())
			.unwrap();
		let later = Input::of(20, &paid(&A, 1));
		let late = Draft::new(&[(A, later)], &[paid(&B, 1)]).unwrap();
		assert_eq!(
			proving.transaction(&signed(&late), state.paths()),
			Err(Broken::NotEarlier)
		);
		// And after that, it isn't whole: another is refused.
		assert_eq!(
			proving.transaction(&signed(&late), state.paths()),
			Err(Broken::NotWhole)
		);
	}

	#[test]
	fn nothing_allocates() {
		let came = came();
		let header = header(&came, &SMALL);
		let drafts = drafts(&came);
		let signed: Vec<Signed> = drafts.iter().map(signed).collect();
		let mut proving = Proving::with_room(&DEV, circuits(), ROOM);
		// The paths, found before.
		let mut state = State::of(&unspent());
		let trees = state.trees();
		let mut paths = Vec::new();
		proving.begin(&came, &header, &trees, &mut none).unwrap();
		for transaction in &signed {
			proving
				.transaction(transaction, &mut |change: &Change| {
					let path = state.changed(change);
					paths.push(path);
					path
				})
				.unwrap();
		}
		proving.end().unwrap();
		proving.tables(circuits());
		let n = allocations_during(|| {
			let mut paths = paths.iter();
			proving.begin(&came, &header, &trees, &mut none).unwrap();
			for transaction in &signed {
				proving
					.transaction(transaction, &mut |_: &Change| *paths.next().unwrap())
					.unwrap();
			}
			proving.end().unwrap();
			proving.tables(circuits());
		});
		assert_eq!(n, 0);
	}

	/// Rooms so small a block is cut into parts: of one of each thing for
	/// the root's leaf, and parts of one of each but two outputs, or of four
	/// outputs alone.
	pub(crate) const LITTLE: Room = Room {
		transactions: 1,
		signers: 1,
		inputs: 1,
		outputs: 1,
		commits: 0,
		reveals: 0,
		updates: 0,
	};
	pub(crate) const PARTS: [Room; 2] = [
		Room {
			outputs: 2,
			commits: 1,
			reveals: 1,
			updates: 1,
			..LITTLE
		},
		Room {
			transactions: 1,
			signers: 0,
			inputs: 0,
			outputs: 4,
			commits: 0,
			reveals: 0,
			updates: 0,
		},
	];

	/// What each leaf of a block states, and which it is.
	type Leaves = Vec<(Leaf, [u32; block::PUBLIC])>;

	/// Takes a leaf's tables: that each table is of its most rows, and all
	/// holds but the signatures. What it states.
	pub(crate) fn leafed(proving: &mut Proving) -> (Leaf, [u32; block::PUBLIC]) {
		let (leaf, most) = (proving.leaf(), proving.most());
		assert_eq!(proving.most_of(leaf), most);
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
		let rows: Vec<usize> = tables.iter().map(Table::rows).collect();
		assert_eq!(
			rows,
			most[..count]
				.iter()
				.map(|most| 1 << most)
				.collect::<Vec<_>>()
		);
		assert!(holds_but_signatures(&tables));
		(leaf, tables[table::ROOT].public.try_into().unwrap())
	}

	/// The block of `drafts` after `came`, gathered in parts: how far it
	/// comes, and each leaf.
	fn in_parts(proving: &mut Proving, came: &Reach, drafts: &[Draft]) -> (Reach, Leaves) {
		let mut state = State::of(&unspent());
		let mut leaves = Vec::new();
		proving
			.begin(came, &header(came, &SMALL), &state.trees(), state.paths())
			.unwrap();
		for draft in drafts {
			let mut full = |proving: &mut Proving| leaves.push(leafed(proving));
			proving
				.transaction_in_parts(&signed(draft), state.paths(), &mut full)
				.unwrap();
		}
		let after = proving.end().unwrap();
		assert_eq!(after.state, state.root());
		leaves.push(leafed(proving));
		(after, leaves)
	}

	/// The hash a leaf states it begins from, and ends with.
	fn ends(public: &[u32; block::PUBLIC]) -> [Hash; 2] {
		let bytes = |words: &[u32]| -> Hash {
			std::array::from_fn(|at| words[at / 4].to_le_bytes()[at % 4])
		};
		[bytes(&public[..8]), bytes(&public[8..])]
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
	/// third is its owner's and the second's commitment is kept.
	pub(crate) fn naming(came: &Reach) -> (Vec<Draft>, State) {
		let unspent = unspent();
		let mut state = State::of(&unspent);
		let salt = [8; 32];
		let alice = record("alice", A);
		state.keep(&alice.commit(&salt), came.height - 5);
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
		// Of more than one leaf: the root's has no room for them. Each leaf
		// holds and the leaves chain; the block comes to the state its
		// changes leave, the names' and the slots' with the outputs'.
		let (drafts, mut state) = naming(&came());
		let came = Reach {
			state: state.root(),
			..came()
		};
		let mut proving = Proving::with_rooms(&DEV, circuits(), ROOM, &PARTS);
		let mut leaves = Vec::new();
		let trees = state.trees();
		let header = header(&came, &SMALL);
		proving.begin(&came, &header, &trees, &mut state).unwrap();
		for draft in &drafts {
			let mut full = |proving: &mut Proving| leaves.push(leafed(proving));
			proving
				.transaction_in_parts(&signed(draft), &mut state, &mut full)
				.unwrap();
		}
		let after = proving.end().unwrap();
		leaves.push(leafed(&mut proving));
		assert_eq!(after.state, state.root());
		assert_ne!(state.trees().names, trees.names);
		assert_ne!(state.trees().slots, trees.slots);
		let kinds: Vec<Leaf> = leaves.iter().map(|(leaf, _)| *leaf).collect();
		assert_eq!(kinds[0], Leaf::Root);
		assert!(kinds.len() > 1);
		let hashes: Vec<[Hash; 2]> = leaves.iter().map(|(_, public)| ends(public)).collect();
		assert_eq!(hashes[0][0], came.hash());
		for pair in hashes.windows(2) {
			assert_eq!(pair[0][1], pair[1][0]);
		}
		assert_eq!(hashes.last().unwrap()[1], after.hash());
		// Counted as they're cut.
		let mut counted = super::Leaves::new(ROOM, &PARTS);
		for draft in &drafts {
			counted.add(&signed(draft).transaction());
		}
		assert_eq!(counted.count(), leaves.len());
	}

	#[test]
	fn a_block_in_parts() {
		// Cut where a leaf is full, within a transaction too: the first's
		// second signer is in a part, with the second's head; the second's
		// signer in the last, with the reward. Each leaf holds, and begins from what
		// the one before ends with, how far the block has come; the first
		// from how far the chain had come, the last ending with how far it
		// has, as the block in one leaf does.
		let came = came();
		let mut proving = Proving::with_rooms(&DEV, circuits(), LITTLE, &PARTS);
		let (after, leaves) = in_parts(&mut proving, &came, &drafts(&came));
		let mut whole = Proving::with_room(&DEV, circuits(), ROOM);
		let header = header(&came, &SMALL);
		let (expected, _) = gathered(&mut whole, &came, &drafts(&came), &header);
		assert_eq!(after, expected.unwrap());
		let kinds: Vec<Leaf> = leaves.iter().map(|(leaf, _)| *leaf).collect();
		assert_eq!(kinds, [Leaf::Root, Leaf::Part(0), Leaf::Part(0)]);
		// Counted as they're cut.
		let mut counted = super::Leaves::new(LITTLE, &PARTS);
		for draft in drafts(&came) {
			counted.add(&signed(&draft).transaction());
		}
		assert_eq!(counted.count(), leaves.len());
		let hashes: Vec<[Hash; 2]> = leaves.iter().map(|(_, public)| ends(public)).collect();
		assert_eq!(hashes[0][0], came.hash());
		for pair in hashes.windows(2) {
			assert_eq!(pair[0][1], pair[1][0]);
		}
		assert_eq!(hashes[2][1], after.hash());
		// The first ends part way: with how far the block has come, the
		// registers after its first signer's input.
		let mut registers = Registers::begin(15, came.next).unwrap();
		let mut items = Items::with_room(&DEV, [1, 1, 1, 1, 0, 0, 0]);
		let paying = drafts(&came);
		let transaction = signed(&paying[0]);
		let transaction = transaction.transaction();
		let id = transaction.commitment(&DEV);
		items.head(&mut registers, &id).unwrap();
		let (key, inputs) = transaction.signers().next().unwrap();
		let mut asked = Compressions::with_room(8);
		items.signer(&mut registers, key, &mut asked).unwrap();
		let input = Input::from_bytes(&inputs[0]);
		let change = items.input(&mut registers, &input, &mut asked).unwrap();
		let mut state = State::of(&unspent());
		state.changed(&change);
		// Its trees: one change of the outputs, and the block's slot emptied.
		let first = Within {
			number: 3,
			registers,
			trees: Trees {
				changes: 1,
				slotted: 1,
				..state.trees()
			},
			tip: header.id(),
		};
		assert_eq!(hashes[0][1], first.hash());
		// Another block, gathered with the same rooms: a reward alone, in
		// one leaf, which ends the block.
		let coins = new_coins(came.height + 1).unwrap();
		let reward = Draft::new(&[], &[paid(&A, coins)]).unwrap();
		let (alone, leaves) = in_parts(&mut proving, &came, &[reward]);
		assert_eq!(leaves.len(), 1);
		assert_eq!(ends(&leaves[0].1)[1], alone.hash());
	}

	#[test]
	fn a_run_of_outputs_has_a_part_of_its_own() {
		// A reward of seven outputs: the first in the root's leaf, then six
		// to come, more than the first part has room for; four in the part
		// of outputs alone, and the last two in a part of the first room.
		let came = came();
		let coins = new_coins(came.height + 1).unwrap();
		let outputs: Vec<Output> = (0..7)
			.map(|at| paid(&A, if at == 0 { coins - 6 } else { 1 }))
			.collect();
		let reward = Draft::new(&[], &outputs).unwrap();
		let mut proving = Proving::with_rooms(&DEV, circuits(), LITTLE, &PARTS);
		let (after, leaves) = in_parts(&mut proving, &came, &[reward]);
		assert_eq!(after.next, came.next + 7);
		let kinds: Vec<Leaf> = leaves.iter().map(|(leaf, _)| *leaf).collect();
		assert_eq!(kinds, [Leaf::Root, Leaf::Part(1), Leaf::Part(0)]);
		assert_eq!(ends(&leaves[2].1)[1], after.hash());
	}

	#[test]
	#[should_panic(expected = "more items of a kind than there's room for")]
	fn a_block_too_big_for_one_leaf() {
		let came = came();
		let mut proving = Proving::with_room(&DEV, circuits(), LITTLE);
		let _ = gathered(&mut proving, &came, &drafts(&came), &header(&came, &SMALL));
	}

	#[test]
	#[should_panic(expected = "a first part without room for every kind")]
	fn a_first_part_without_room_for_every_kind() {
		Proving::with_rooms(&DEV, circuits(), LITTLE, &PARTS[1..]);
	}

	#[test]
	fn nothing_allocates_in_parts() {
		let came = came();
		let header = header(&came, &SMALL);
		let drafts = drafts(&came);
		let signed: Vec<Signed> = drafts.iter().map(signed).collect();
		let mut proving = Proving::with_rooms(&DEV, circuits(), LITTLE, &PARTS);
		let mut state = State::of(&unspent());
		let trees = state.trees();
		let mut paths = Vec::new();
		let mut full = |proving: &mut Proving| {
			proving.tables(circuits());
		};
		proving.begin(&came, &header, &trees, &mut none).unwrap();
		for transaction in &signed {
			let mut path = |change: &Change| {
				let path = state.changed(change);
				paths.push(path);
				path
			};
			proving
				.transaction_in_parts(transaction, &mut path, &mut full)
				.unwrap();
		}
		proving.end().unwrap();
		proving.tables(circuits());
		let mut leaves = 0;
		let n = allocations_during(|| {
			let mut paths = paths.iter();
			let mut full = |proving: &mut Proving| {
				proving.tables(circuits());
				leaves += 1;
			};
			proving.begin(&came, &header, &trees, &mut none).unwrap();
			for transaction in &signed {
				proving
					.transaction_in_parts(
						transaction,
						&mut |_: &Change| *paths.next().unwrap(),
						&mut full,
					)
					.unwrap();
			}
			proving.end().unwrap();
			proving.tables(circuits());
		});
		assert_eq!((n, leaves), (0, 2));
	}

	#[test]
	#[should_panic(expected = "a path that isn't of the state")]
	fn a_path_that_isnt_of_the_state() {
		let came = came();
		let mut proving = Proving::with_room(&DEV, circuits(), ROOM);
		let trees = State::of(&unspent()).trees();
		proving
			.begin(&came, &header(&came, &SMALL), &trees, &mut none)
			.unwrap();
		let drafts = drafts(&came);
		let _ = proving.transaction(&signed(&drafts[0]), &mut |_: &Change| [[1; 32]; LEVELS]);
	}

	#[test]
	fn the_steps_are_more_than_the_programs() {
		// The main network's: 2^20 words of text and 2^23 of cache.
		let main = Circuits {
			params: Params::MAIN,
			circuits: Circuits::new(&DEV, SMALL).circuits,
			part: part::circuit(),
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
			commits: 0,
			reveals: 0,
			updates: 0,
		};
		let circuits = Circuits::new(&DEV, Params::MAIN);
		let mut proving = Proving::with_room(&DEV, &circuits, room);
		let header = header(&came, &Params::MAIN);
		let mut state = State::of(&unspent);
		proving
			.begin(&came, &header, &state.trees(), state.paths())
			.unwrap();
		for draft in &drafts {
			let signed = Transaction::read(draft.as_bytes())
				.unwrap()
				.verify(&DEV)
				.unwrap();
			proving.transaction(&signed, state.paths()).unwrap();
		}
		let after = proving.end().unwrap();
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
}
