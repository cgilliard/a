//! The hash table: a table whose every row is one use of BLAKE3's
//! compression function. It's what a verifier's hashing is made rows of,
//! when a proof is checked inside another: the steps of its transcript, and
//! the leaves and the ways up of the trees it's shown ([`crate::alg`],
//! [`crate::machine`]). The reference's.
//!
//! # A row
//!
//! One compression ([`crate::circuit::compress`]), of a chaining value and a
//! block of sixteen words. What a row is for is its program's to say
//! ([`Plan`]), by a few words that are all ones or nothing:
//!
//! | | set, it says |
//! |---|---|
//! | `chain` | the chaining value is what the row before gave: the next block of something longer than a block. Clear, a hash begins here, from the key of its domain, which the program holds |
//! | `left` | the first half of the block is what the row before gave: a step of a transcript, which begins with the state |
//! | `node` | the block is two hashes, of which one is what the row before gave: a step up a tree |
//!
//! With them the program says how long the block is, the flags BLAKE3 has
//! for it, and which words of the block are beyond the end of what's
//! hashed, and so are nothing.
//!
//! # A place among the leaves
//!
//! A row has a word, its **place**: for a leaf's rows, which leaf; for each
//! row up the tree from it, that place less its lowest bit, which said on
//! which side of the block the hash from below lies. The place comes off
//! the bus at a leaf's first row and is held the same through its other
//! rows. Its highest bit is never set, so what's cut off the bottom is all
//! that changes.
//!
//! # What a row puts on the bus
//!
//! What the arithmetic computes with is in these rows, and goes to it on
//! the bus under addresses the program names, each a number and an
//! element:
//!
//! | | |
//! |---|---|
//! | the four elements of the block | what a transcript's step took in; the entries of a leaf |
//! | the two halves of what the row gives | a challenge; the root a way up comes to |
//! | the low bits of what the row gives | a place the transcript chose |
//! | the place, twice | once for the arithmetic, and once for the row that next begins from it |
//!
//! Each is sent or not as the program says, and what isn't sent is
//! nothing: an element by a product with a bit of the program, a word by a
//! mask.
//!
//! # What this holds a prover to
//!
//! Every step of a transcript takes the state the step before left. Every
//! leaf is hashed in the domain of leaves and climbed from by its place in
//! the domain of nodes. The program is committed to, so which row does
//! which, and what it sends where, isn't the prover's to choose. That the
//! top of a way up is the root that was taken in, and that a place is the
//! one chosen, is for whoever reads what the rows send to say: the
//! arithmetic.
//!
//! # Memory
//!
//! The rows of a proof's checking are gathered into room taken once
//! ([`Trace::with_room`]), each with what its compression gave; so they're
//! made into the caller's memory divided among the prover's threads
//! ([`crate::par`]), each row from its own entry and the one before. After
//! setup nothing allocates.

use crate::blake3::{self, CHUNK_END, CHUNK_START, KEYED_HASH, ROOT};
use crate::circuit::{Circuit, Concrete, Ctx, Source, Sum, Symbolic, compress};
use crate::domain::{Domain, Hash};
use crate::par;

/// How many words of the program there are for a row.
pub const PROGRAM: usize = 64;
/// How many words a row has, as a power of two.
pub const LOG_COLS: usize = 9;

/// Where the parts of a row are that the row after reads: the block is its
/// first sixteen words, and the place the next.
mod row {
	pub const INDEX: usize = 16;
}

/// Where the parts of a row's program are. Each is a word.
mod program {
	pub const TAG: usize = 0;
	pub const CHAIN: usize = 1;
	pub const LEFT: usize = 2;
	pub const NODE: usize = 3;
	/// All but the lowest bit, where the place is the one before less its
	/// lowest bit.
	pub const SHIFT: usize = 4;
	pub const KEEP: usize = 5;
	pub const FIRST: usize = 6;
	/// The bits of what the row gives that are a place chosen.
	pub const PICK: usize = 7;
	/// All ones where the place is passed to a row, and where it's shown to
	/// the arithmetic.
	pub const PASS: usize = 8;
	pub const SHOW: usize = 9;
	/// The bits of the last two words given that are to be nothing: a
	/// challenge that's worked for.
	pub const GRIND: usize = 10;
	pub const LEN: usize = 12;
	pub const FLAGS: usize = 13;
	/// For each word of the block, all ones where it's beyond the end.
	pub const PAD: usize = 14;
	/// The addresses: of the block's four elements, of the two halves
	/// given, where the place is taken from, passed to and shown, and where
	/// a place chosen is sent.
	pub const SENDS: usize = 30;
	pub const OUTS: usize = 34;
	pub const TAKE: usize = 36;
	pub const PASSES: usize = 37;
	pub const SHOWS: usize = 38;
	pub const PICKS: usize = 39;
	/// Whether each of the block's elements and of the halves given is
	/// sent: one, or nothing.
	pub const GATES: usize = 40;
}

/// How many words a row's prover gives: the block, the place, the side,
/// what's taken for the place, and the six elements sent, each itself or
/// nothing.
const FREE: usize = 16 + 3 + 6 * 4;

/// What a row computes, as it's run: the parts the rest of the circuit
/// names.
struct Row<V> {
	block: [V; 16],
	taken: V,
	picked: V,
	passed: V,
	shown: V,
	/// The block's four elements and the two halves given, each itself or
	/// nothing: four words each.
	gated: [[V; 4]; 6],
}

/// A row, written once: `kept` is where the row keeps the sixteen words it
/// ends its compression with, which the row after reads.
fn row<C: Ctx>(c: &mut C, kept: usize) -> Row<C::V> {
	let of = |c: &mut C, at| c.of(Source::Program, at);
	let block: [C::V; 16] = std::array::from_fn(|_| c.free());
	let (index, dir, taken) = (c.free(), c.free(), c.free());
	// What the row before gave: its first eight words.
	let before: [C::V; 8] = std::array::from_fn(|i| {
		let (low, high) = (
			c.of(Source::Before, kept + i),
			c.of(Source::Before, kept + 8 + i),
		);
		c.xor(&low, &high)
	});
	let before_index = c.of(Source::Before, row::INDEX);

	// The chaining value: the key of the domain, or what the row before
	// gave. The key is the domain's number and seven words of nothing.
	let (tag, chain) = (of(c, program::TAG), of(c, program::CHAIN));
	let cv: [C::V; 8] = std::array::from_fn(|i| match i {
		0 => {
			let differs = c.xor(&before[0], &tag);
			let taken = c.and(&differs, &chain);
			c.xor(&tag, &taken)
		}
		_ => c.and(&before[i], &chain),
	});

	// The half of the block that's what the row before gave: the first, in
	// a step of a transcript; and up a tree, the first or the second as the
	// lowest bit of the place before says.
	let (left, node) = (of(c, program::LEFT), of(c, program::NODE));
	let right = c.and(&node, &dir);
	let first = c.xor(&left, &node);
	let first = c.xor(&first, &right);
	for i in 0..8 {
		let differs = c.xor(&block[i], &before[i]);
		c.disjoint(&differs, &first);
		let differs = c.xor(&block[8 + i], &before[i]);
		c.disjoint(&differs, &right);
	}
	// The side is one bit, in every place of its word.
	let turned = c.rotr(&dir, 1);
	let uneven = c.xor(&dir, &turned);
	c.zero(&uneven);
	let one = c.constant(1);
	let differs = c.xor(&dir, &before_index);
	c.disjoint(&differs, &one);

	// The place: never with its highest bit; the one before less its lowest
	// bit, up a tree; the one before, within a leaf; and what was taken off
	// the bus, where a leaf begins.
	let top = c.constant(1 << 31);
	c.disjoint(&index, &top);
	let moved = c.up(&index);
	let differs = c.xor(&moved, &before_index);
	let mask = of(c, program::SHIFT);
	c.disjoint(&differs, &mask);
	let differs = c.xor(&index, &before_index);
	let mask = of(c, program::KEEP);
	c.disjoint(&differs, &mask);
	let differs = c.xor(&taken, &index);
	let mask = of(c, program::FIRST);
	c.disjoint(&differs, &mask);

	// What's beyond the end of what's hashed is nothing.
	for (at, word) in block.iter().enumerate() {
		let mask = of(c, program::PAD + at);
		c.disjoint(word, &mask);
	}

	let nothing = c.constant(0);
	let (len, flags) = (of(c, program::LEN), of(c, program::FLAGS));
	let out = compress(c, &cv, &block, &[nothing.clone(), nothing, len, flags]);

	// A challenge that's worked for ends in zeros: they're the highest bits
	// of the last words given.
	for (word, at) in [(6, program::GRIND), (7, program::GRIND + 1)] {
		let mask = of(c, at);
		c.disjoint(&out[word], &mask);
	}
	let mask = of(c, program::PICK);
	let picked = c.and(&out[0], &mask);
	let mask = of(c, program::PASS);
	let passed = c.and(&index, &mask);
	let mask = of(c, program::SHOW);
	let shown = c.and(&index, &mask);
	let gated = std::array::from_fn(|_| std::array::from_fn(|_| c.free()));
	Row {
		block,
		taken,
		picked,
		passed,
		shown,
		gated,
	}
}

/// Where a row keeps the sixteen words its compression's rounds end with:
/// as [`kept`] finds it.
const KEPT: usize = 16 + 3 + 9 + 6 * 64 + 48;

/// Where a row keeps the sixteen words its compression's rounds end with:
/// found by running it.
#[cfg(test)]
fn kept() -> usize {
	// What the compression gives first is two of those words, of which one
	// is the first of them.
	let mut probe = Symbolic::new();
	let cv: [_; 8] = std::array::from_fn(|_| probe.free());
	let block: [_; 16] = std::array::from_fn(|_| probe.free());
	let tail: [_; 4] = std::array::from_fn(|_| probe.free());
	let ends = compress(&mut probe, &cv, &block, &tail)[0].terms[0].word;
	// The row has, before its compression, what that had and no more: the
	// block, the place and two with it, and nine words of the chaining
	// value and the side.
	ends - (8 + 16 + 4) + (16 + 3 + 9)
}

/// The hash table's circuit.
pub fn circuit() -> Circuit {
	let kept = KEPT;
	let mut symbolic = Symbolic::new();
	let made = row(&mut symbolic, kept);
	let word = |at| Sum::of(Source::Program, at, 1);
	// What's sent of the block and of what the row gives is itself or
	// nothing, by a bit of the program. What the row gives is two of the
	// words it keeps, added: so is each half of it.
	let halves = [0, 4].map(|at| {
		let low = Sum::of(Source::Row, kept + at, 4);
		low.plus(&Sum::of(Source::Row, kept + 8 + at, 4))
	});
	let elements = [0, 4, 8, 12].map(|at| Sum::of(Source::Row, symbolic.place(&made.block[at]), 4));
	let whole = elements.into_iter().chain(halves);
	let mut sent = Vec::with_capacity(6);
	for (at, (whole, gated)) in whole.zip(&made.gated).enumerate() {
		let gated = Sum::of(Source::Row, symbolic.place(&gated[0]), 4);
		symbolic.mul(whole, word(program::GATES + at), gated.clone());
		sent.push(gated);
	}
	for (at, sent) in sent.into_iter().enumerate() {
		symbolic.send(vec![word(program::SENDS + at), sent]);
	}
	let one = |symbolic: &Symbolic, value| Sum::of(Source::Row, symbolic.place(value), 1);
	symbolic.send(vec![word(program::PASSES), one(&symbolic, &made.passed)]);
	symbolic.send(vec![word(program::SHOWS), one(&symbolic, &made.shown)]);
	symbolic.send(vec![word(program::PICKS), one(&symbolic, &made.picked)]);
	symbolic.receive(vec![word(program::TAKE), one(&symbolic, &made.taken)]);
	symbolic.finish(PROGRAM, 0)
}

/// What a row is for: its program.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Plan {
	/// The number of the domain a hash that begins here is in.
	pub tag: u32,
	pub chain: bool,
	pub left: bool,
	pub node: bool,
	/// The place is the one before: the next row of a leaf.
	pub keep: bool,
	/// The place is taken off the bus, at the address `take`: a leaf
	/// begins.
	pub first: bool,
	/// How many bytes of the block are hashed, and BLAKE3's flags.
	pub len: u32,
	pub flags: u32,
	/// How many of the lowest bits given are a place chosen, sent at the
	/// address `picks`.
	pub pick: u32,
	/// How many zero bits what's given must end in.
	pub grind: u32,
	/// The addresses: nothing is sent, or taken, at an address of nothing.
	pub sends: [u32; 4],
	pub outs: [u32; 2],
	pub take: u32,
	pub pass: u32,
	pub show: u32,
	pub picks: u32,
}

impl Plan {
	/// The words of the program for the row.
	fn words(&self) -> [u32; PROGRAM] {
		let mask = |set: bool| if set { !0 } else { 0 };
		let mut words = [0; PROGRAM];
		words[program::TAG] = self.tag;
		words[program::CHAIN] = mask(self.chain);
		words[program::LEFT] = mask(self.left);
		words[program::NODE] = mask(self.node);
		words[program::SHIFT] = mask(self.node) & !1;
		words[program::KEEP] = mask(self.keep);
		words[program::FIRST] = mask(self.first);
		words[program::PICK] = 1u32.checked_shl(self.pick).map_or(!0, |bit| bit - 1);
		words[program::PASS] = mask(self.pass != 0);
		words[program::SHOW] = mask(self.show != 0);
		// The zeros are at the end of the last eight bytes given: the
		// highest bits of the last word, and then of the one before.
		let zeros = !(u64::MAX.checked_shr(self.grind).unwrap_or(0));
		words[program::GRIND] = zeros as u32;
		words[program::GRIND + 1] = (zeros >> 32) as u32;
		words[program::LEN] = self.len;
		words[program::FLAGS] = self.flags;
		let pads = words[program::PAD..program::PAD + 16].iter_mut();
		for (at, word) in pads.enumerate() {
			*word = mask(4 * at as u32 >= self.len);
		}
		words[program::SENDS..program::SENDS + 4].copy_from_slice(&self.sends);
		words[program::OUTS..program::OUTS + 2].copy_from_slice(&self.outs);
		words[program::TAKE] = self.take;
		words[program::PASSES] = self.pass;
		words[program::SHOWS] = self.show;
		words[program::PICKS] = self.picks;
		let sent = self.sends.iter().chain(&self.outs);
		for (at, address) in sent.enumerate() {
			words[program::GATES + at] = u32::from(*address != 0);
		}
		words
	}
}

/// What's sent of a transcript's step, by address: nothing where the
/// address is nothing.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Sent<'a> {
	/// For the two halves of the state the step begins from, when it doesn't
	/// take it from the row before.
	pub state: [u32; 2],
	/// For each whole element of what the step takes in.
	pub data: &'a [u32],
	/// For the two halves of the state the step leaves: the first is the
	/// challenge.
	pub out: [u32; 2],
	/// For a place chosen: how many bits of it, and its address.
	pub pick: (u32, u32),
	/// How many zero bits the state that's left must end in.
	pub grind: u32,
}

/// What's sent and taken of a leaf and the way up from it, by address.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Opened<'a> {
	/// Where the leaf's place is taken from.
	pub take: u32,
	/// Whether the place is taken from nowhere: it's then whichever the rows
	/// have, and nothing says which. So it's found that some leaf of a tree
	/// is this one, and not which.
	pub anywhere: bool,
	/// For each entry of the leaf.
	pub entries: &'a [u32],
	/// For the place, with so many of its lowest bits cut off, as the
	/// arithmetic is shown it: the number of bits, and the address.
	pub shows: &'a [(usize, u32)],
	/// The same, as a row that begins another leaf takes it.
	pub passes: &'a [(usize, u32)],
	/// For the two halves of the root the way up comes to.
	pub root: [u32; 2],
}

/// A row, as it's gathered: its program, its block, its place, and the
/// state its compression's rounds ended with.
#[derive(Clone, Copy, Debug, Default)]
struct Gathered {
	plan: Plan,
	block: [u32; 16],
	index: u32,
	state: [u32; 16],
}

impl Gathered {
	fn new(plan: Plan, block: [u32; 16], index: u32, cv: &[u32; 8]) -> Self {
		// What's given is the state's halves added, and its second half with
		// the chaining value: so the state is had back from it.
		let out = blake3::compress(cv, &block, 0, plan.len, plan.flags);
		let mut state = [0; 16];
		for i in 0..8 {
			state[8 + i] = out[8 + i] ^ cv[i];
			state[i] = out[i] ^ state[8 + i];
		}
		Self {
			plan,
			block,
			index,
			state,
		}
	}

	/// What it gives: its first eight words.
	fn gave(&self) -> [u32; 8] {
		std::array::from_fn(|i| self.state[i] ^ self.state[8 + i])
	}

	/// A row that does nothing: a block of nothing and the place nothing,
	/// a compression all the same.
	fn idle() -> Self {
		Self::new(Plan::default(), [0; 16], 0, &[0; 8])
	}
}

/// The rows of a hash table, as they're gathered.
#[derive(Clone, Debug)]
pub struct Trace {
	rows: Vec<Gathered>,
	/// The programs of the rows, when they're fixed beforehand
	/// ([`Trace::fix`]): each row added is of its own, whatever it's said
	/// to be of.
	plans: Vec<Plan>,
	/// What the last row gave: its first eight words.
	last: [u32; 8],
	/// The fewest rows the table is to have, as a power of two.
	least: usize,
}

/// The words of `bytes`, four bytes to a word, the lowest first, into the
/// first of `words`.
fn words_of(bytes: &[u8], words: &mut [u32]) {
	for (word, four) in words.iter_mut().zip(bytes.as_chunks::<4>().0) {
		*word = u32::from_le_bytes(*four);
	}
}

/// The bytes of `words`.
fn hash_of(words: &[u32; 8]) -> Hash {
	std::array::from_fn(|at| words[at / 4].to_le_bytes()[at % 4])
}

impl Trace {
	/// Room for `rows` rows. Allocates: made once.
	pub fn with_room(rows: usize) -> Self {
		Self {
			rows: Vec::with_capacity(rows),
			plans: Vec::new(),
			last: [0; 8],
			least: 0,
		}
	}

	/// Fixes the programs of the rows to be those they are now: each row
	/// added after the table is cleared is of the program of the row it
	/// stands for, and no more rows are added than there are now. So what a
	/// row sends where is known once, and the rows of each time are added
	/// with none of it. Allocates: made once.
	pub fn fix(&mut self) {
		self.plans = self.rows.iter().map(|gathered| gathered.plan).collect();
	}

	/// None: the room, the fewest rows and the programs fixed are kept.
	pub fn clear(&mut self) {
		self.rows.clear();
		self.last = [0; 8];
	}

	/// Whether there are as many rows as there are programs fixed: so each
	/// has its own.
	pub fn whole(&self) -> bool {
		self.rows.len() == self.plans.len()
	}

	/// How many rows there are.
	pub fn len(&self) -> usize {
		self.rows.len()
	}

	/// Whether there are none.
	pub fn is_empty(&self) -> bool {
		self.rows.is_empty()
	}

	/// Adds a row, of the program `plan`, the block `block` and the place
	/// `index`: what it gives is given, its first eight words.
	fn push(&mut self, plan: Plan, block: [u32; 16], index: u32) -> [u32; 8] {
		assert!(
			self.rows.len() < self.rows.capacity(),
			"more rows than there's room for"
		);
		let plan = match (self.plans.is_empty(), self.plans.get(self.rows.len())) {
			(true, _) => plan,
			(false, None) => panic!("more rows than their programs"),
			(false, Some(fixed)) => {
				let hashing = |plan: &Plan| (plan.tag, plan.chain, plan.len, plan.flags);
				assert!(
					hashing(fixed) == hashing(&plan),
					"a row that hashes otherwise than its program"
				);
				*fixed
			}
		};
		let mut cv = [0; 8];
		match plan.chain {
			true => cv = self.last,
			false => cv[0] = plan.tag,
		}
		let gathered = Gathered::new(plan, block, index, &cv);
		self.last = gathered.gave();
		self.rows.push(gathered);
		self.last
	}

	/// A step of a transcript, in `domain`: the state gives way to the hash
	/// of itself and `data`. The state is the one the row before left,
	/// unless `fresh` is one to begin from: which nothing here holds to be
	/// any state in particular, and whoever reads what's sent of it must.
	/// The state that's left is given.
	pub fn step(&mut self, domain: Domain, fresh: Option<&Hash>, data: &[u8], sent: &Sent) -> Hash {
		assert!(
			data.len().is_multiple_of(4) && data.len() <= 1024 - 32,
			"no such step"
		);
		let state = fresh.copied().unwrap_or(hash_of(&self.last));
		let mut input = [0u8; 1024];
		input[..32].copy_from_slice(&state);
		input[32..32 + data.len()].copy_from_slice(data);
		let input = &input[..32 + data.len()];
		let blocks = input.len().div_ceil(64);
		for (at, bytes) in input.chunks(64).enumerate() {
			let mut block = [0u32; 16];
			words_of(bytes, &mut block);
			let last = at + 1 == blocks;
			let mut plan = Plan {
				tag: domain as u32,
				chain: at > 0,
				left: at == 0 && fresh.is_none(),
				len: bytes.len() as u32,
				flags: KEYED_HASH,
				..Plan::default()
			};
			if at == 0 {
				plan.flags |= CHUNK_START;
			}
			if last {
				plan.flags |= CHUNK_END | ROOT;
				plan.outs = sent.out;
				(plan.pick, plan.picks) = sent.pick;
				plan.grind = sent.grind;
			}
			// The elements of this block: the first two of the first are the
			// state, and the rest are what's taken in.
			for (element, address) in plan.sends.iter_mut().enumerate() {
				let whole = 4 * at + element;
				*address = match whole {
					0 | 1 if fresh.is_some() => sent.state[whole],
					0 | 1 => 0,
					_ => sent.data.get(whole - 2).copied().unwrap_or(0),
				};
			}
			self.push(plan, block, 0);
		}
		hash_of(&self.last)
	}

	/// A leaf and the way up from it: the leaf's entries are the words
	/// `entries`, four to an entry; its place is `index`; and `siblings` are
	/// the hashes beside the way up, the lowest first. The root it comes to
	/// is given.
	pub fn opening(
		&mut self,
		entries: &[u32],
		index: u32,
		siblings: &[Hash],
		opened: &Opened,
	) -> Hash {
		assert!(
			!entries.is_empty() && entries.len().is_multiple_of(4),
			"no such leaf"
		);
		assert!(
			index.checked_shr(siblings.len() as u32).unwrap_or(0) == 0,
			"a place the tree hasn't"
		);
		let at_level = |pairs: &[(usize, u32)], level: usize| {
			let found = pairs.iter().find(|(bits, _)| *bits == level);
			found.map_or(0, |(_, address)| *address)
		};
		let blocks = entries.len().div_ceil(16);
		for (at, words) in entries.chunks(16).enumerate() {
			let mut block = [0u32; 16];
			block[..words.len()].copy_from_slice(words);
			let mut plan = Plan {
				tag: Domain::Leaf as u32,
				chain: at > 0,
				keep: at > 0,
				first: at == 0 && !opened.anywhere,
				len: 4 * words.len() as u32,
				flags: KEYED_HASH,
				..Plan::default()
			};
			if at == 0 {
				plan.flags |= CHUNK_START;
				plan.take = opened.take;
				plan.show = at_level(opened.shows, 0);
				plan.pass = at_level(opened.passes, 0);
			}
			if at + 1 == blocks {
				plan.flags |= CHUNK_END | ROOT;
				if siblings.is_empty() {
					plan.outs = opened.root;
				}
			}
			for (element, address) in plan.sends.iter_mut().enumerate() {
				*address = opened.entries.get(4 * at + element).copied().unwrap_or(0);
			}
			self.push(plan, block, index);
		}
		for (level, sibling) in siblings.iter().enumerate() {
			// The hash from below is on the side the lowest bit of the place
			// below says.
			let below = hash_of(&self.last);
			let (first, second) = match index >> level & 1 {
				0 => (below, *sibling),
				_ => (*sibling, below),
			};
			let mut block = [0u32; 16];
			words_of(&first, &mut block[..8]);
			words_of(&second, &mut block[8..]);
			let mut plan = Plan {
				tag: Domain::MerkleNode as u32,
				node: true,
				len: 64,
				flags: KEYED_HASH | CHUNK_START | CHUNK_END | ROOT,
				show: at_level(opened.shows, level + 1),
				pass: at_level(opened.passes, level + 1),
				..Plan::default()
			};
			if level + 1 == siblings.len() {
				plan.outs = opened.root;
			}
			self.push(plan, block, index >> (level + 1));
		}
		hash_of(&self.last)
	}

	/// How many rows the table has, as a power of two: with rows that do
	/// nothing to fill it out.
	pub fn log_rows(&self) -> usize {
		let needed = self.rows.len().next_power_of_two().trailing_zeros() as usize;
		needed.max(self.least)
	}

	/// Has the table be of `2^log_rows` rows at the least.
	pub fn at_least(&mut self, log_rows: usize) {
		self.least = log_rows;
	}

	/// The table's program: it goes by what each row is for, and by nothing
	/// a row hashes. Allocates: made once.
	pub fn program(&self) -> Vec<u32> {
		let mut words = vec![0u32; PROGRAM << self.log_rows()];
		let (rows, _) = words.as_chunks_mut::<PROGRAM>();
		for (gathered, words) in self.rows.iter().zip(rows) {
			*words = gathered.plan.words();
		}
		words
	}

	/// Into `out`, the table's rows, of the circuit `circuit` is.
	pub fn rows(&self, circuit: &Circuit, out: &mut [u32]) {
		let cols = 1usize << circuit.log_cols;
		let count = 1usize << self.log_rows();
		assert!(out.len() == cols * count, "rows of another number");
		let kept = KEPT;
		let idle = Gathered::idle();
		let at = |row: usize| self.rows.get(row).unwrap_or(&idle);
		par::chunks(out, cols, cols << 4, |from, part| {
			for (place, words) in part.chunks_exact_mut(cols).enumerate() {
				let number = from / cols + place;
				// The row before the first is the last: of which the first
				// reads only the place, for the side it doesn't use.
				let before = at((number + count - 1) % count);
				let mut held = [0u32; 1 << LOG_COLS];
				held[kept..kept + 16].copy_from_slice(&before.state);
				held[row::INDEX] = before.index;
				let this = at(number);
				let mut free = [0u32; FREE];
				free[..16].copy_from_slice(&this.block);
				// The side is the lowest bit of the place before, in every
				// place of its word: and what's taken off the bus is the
				// place, where a leaf begins.
				let dir = if before.index & 1 == 1 { !0 } else { 0 };
				let taken = if this.plan.first { this.index } else { 0 };
				free[16..19].copy_from_slice(&[this.index, dir, taken]);
				// The block's four elements, and the two halves of what the row
				// gave, each itself if it's sent.
				let gave = this.gave();
				let gated = free[19..].as_chunks_mut::<4>().0.iter_mut();
				for (element, to) in gated.enumerate() {
					let (address, words) = match element {
						0..4 => (this.plan.sends[element], &this.block[4 * element..]),
						_ => (this.plan.outs[element - 4], &gave[4 * (element - 4)..]),
					};
					if address != 0 {
						to.copy_from_slice(&words[..4]);
					}
				}
				let program = this.plan.words();
				let mut concrete = Concrete::new(words, &free, &held, &program, &[]);
				row(&mut concrete, kept);
				concrete.finish();
			}
		});
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::circuit::Table;
	use crate::field::{F, some_elements};
	use crate::merkle::{self, Tree};
	use crate::test_support::allocations_during;
	use crate::transcript::Transcript;
	use std::sync::OnceLock;

	/// The circuit, made once for all the tests.
	fn shared() -> &'static Circuit {
		static CIRCUIT: OnceLock<Circuit> = OnceLock::new();
		CIRCUIT.get_or_init(circuit)
	}

	/// The rows of `trace`, and its program.
	fn made(trace: &Trace) -> (Vec<u32>, Vec<u32>) {
		let mut words = vec![0; (1 << LOG_COLS) << trace.log_rows()];
		trace.rows(shared(), &mut words);
		(words, trace.program())
	}

	fn table<'a>(words: &'a [u32], program: &'a [u32]) -> Table<'a> {
		Table {
			circuit: shared(),
			words,
			program,
			public: &[],
		}
	}

	/// Whether the rows `words` satisfy the circuit, with `program`.
	fn holds(words: &[u32], program: &[u32]) -> bool {
		table(words, program).broken().is_none()
	}

	type Said = Vec<(u32, F)>;

	/// What the rows put on the bus, and what they take off it: each a
	/// number and an element.
	fn traffic(words: &[u32], program: &[u32]) -> (Said, Said) {
		let pairs = |lists: Vec<Vec<F>>| {
			lists
				.into_iter()
				.map(|list| (list[0].0 as u32, list[1]))
				.collect()
		};
		let (sent, received) = table(words, program).traffic();
		(pairs(sent), pairs(received))
	}

	/// The bytes of `sent`, as they're taken into a transcript.
	fn bytes(sent: &[F]) -> Vec<u8> {
		sent.iter().flat_map(|e| e.to_bytes()).collect()
	}

	/// The two halves of `hash`, as elements.
	fn halves(hash: &Hash) -> [F; 2] {
		let half = |at: usize| F(u128::from_le_bytes(hash[at..at + 16].try_into().unwrap()));
		[half(0), half(16)]
	}

	fn trace() -> Trace {
		Trace::with_room(64)
	}

	#[test]
	fn the_circuit() {
		let circuit = shared();
		// A row is one compression and what goes with it: it fits the 512
		// words and 512 constraints of a row.
		assert_eq!(
			(circuit.log_cols, circuit.program_cols),
			(LOG_COLS, PROGRAM)
		);
		assert_eq!(circuit.constraints.len(), 448 + 52);
		assert_eq!(circuit.muls.len(), 6);
		assert_eq!((circuit.sends.len(), circuit.receives.len()), (9, 1));
		// The words a row is left with are where the row after looks for
		// them.
		let mut probe = Symbolic::new();
		let made = row(&mut probe, kept());
		assert_eq!(probe.place(&made.block[0]), 0);
		assert_eq!(
			probe.place(&made.gated[5][3]),
			16 + 3 + 9 + 448 + 3 + 24 - 1
		);
		assert_eq!(kept(), KEPT);
		assert_eq!(probe.place(&made.picked), kept() + 16);
	}

	#[test]
	fn a_transcript() {
		// The steps of a transcript, as rows: each state is the transcript's
		// own, and what's sent is what was taken in and the challenges
		// given.
		let mut native = Transcript::new(b"hashes");
		let begun = native.state();
		let mut trace = trace();
		let sent = some_elements(1, 12);

		// Two elements: one block, with the state.
		native.absorb_elements(&sent[..2]);
		let first = Sent {
			state: [900, 901],
			data: &[1, 2],
			..Sent::default()
		};
		let state = trace.step(Domain::Absorb, Some(&begun), &bytes(&sent[..2]), &first);
		assert_eq!(state, native.state());
		// A challenge: nothing is taken in.
		let challenge = native.challenge();
		let second = Sent {
			out: [3, 0],
			..Sent::default()
		};
		let state = trace.step(Domain::Challenge, None, &[], &second);
		assert_eq!((state, halves(&state)[0]), (native.state(), challenge));
		// Seven elements: three blocks, of which the last isn't full.
		native.absorb_elements(&sent[2..9]);
		let third = Sent {
			data: &[4, 5, 6, 0, 7, 8, 9],
			..Sent::default()
		};
		let state = trace.step(Domain::Absorb, None, &bytes(&sent[2..9]), &third);
		assert_eq!(state, native.state());
		// A hash, as a root is taken in: and a place chosen.
		native.absorb(&[0x5a; 32]);
		let state = trace.step(Domain::Absorb, None, &[0x5a; 32], &Sent::default());
		assert_eq!(state, native.state());
		let place = native.index(13);
		let fourth = Sent {
			pick: (13, 10),
			..Sent::default()
		};
		assert_eq!(
			trace.step(Domain::Challenge, None, &[], &fourth),
			native.state()
		);
		// A challenge that's worked for: the number goes in with it.
		let (nonce, worked) = native.grind(9);
		let fifth = Sent {
			out: [11, 12],
			grind: 9,
			..Sent::default()
		};
		let state = trace.step(Domain::Ground, None, &nonce.to_le_bytes(), &fifth);
		assert_eq!((state, halves(&state)[0]), (native.state(), worked));
		assert_eq!(trace.len(), 1 + 1 + 3 + 1 + 1 + 1);
		assert!(!trace.is_empty() && self::trace().is_empty());

		let (words, program) = made(&trace);
		assert!(holds(&words, &program));
		let (put, taken) = traffic(&words, &program);
		let state = halves(&begun);
		let expected = vec![
			(900, state[0]),
			(901, state[1]),
			(1, sent[0]),
			(2, sent[1]),
			(3, challenge),
			(4, sent[2]),
			(5, sent[3]),
			(6, sent[4]),
			(7, sent[6]),
			(8, sent[7]),
			(9, sent[8]),
			(10, F(u128::from(place))),
			(11, worked),
			(12, halves(&native.state())[1]),
		];
		assert_eq!(put, expected);
		assert!(taken.is_empty());
		// Cleared, the room is kept, and the rows are as new.
		trace.clear();
		assert!(trace.is_empty() && trace.rows.capacity() == 64);
		assert!(trace.whole());
	}

	#[test]
	fn what_a_row_is_held_to_have() {
		// What a row's after reads of it is what it has: the state its
		// compression's rounds ended with, and its place.
		let (_, words, siblings) = tree(3, 8, 5);
		let mut trace = trace();
		trace.step(Domain::Absorb, Some(&[7; 32]), &[1; 100], &Sent::default());
		trace.opening(&words, 5, &siblings, &Opened::default());
		let (rows, _) = made(&trace);
		for (at, gathered) in trace.rows.iter().enumerate() {
			let row = &rows[512 * at..512 * (at + 1)];
			assert_eq!(&row[KEPT..KEPT + 16], &gathered.state, "row {at}");
			assert_eq!(row[row::INDEX], gathered.index, "row {at}");
		}
	}

	#[test]
	fn a_step_takes_the_state_before() {
		// A step takes the state the step before left: one that begins from
		// another is rows that don't hold, for the program that says it
		// follows.
		let begun = Transcript::new(b"bound").state();
		let data = bytes(&some_elements(2, 3));
		let mut trace = trace();
		trace.step(Domain::Absorb, Some(&begun), &data, &Sent::default());
		trace.step(Domain::Challenge, None, &[], &Sent::default());
		let (words, program) = made(&trace);
		assert!(holds(&words, &program));
		let mut other = self::trace();
		other.step(Domain::Absorb, Some(&begun), &data, &Sent::default());
		other.step(Domain::Challenge, Some(&[7; 32]), &[], &Sent::default());
		let (rows, own) = made(&other);
		assert!(holds(&rows, &own));
		assert!(!holds(&rows, &program));

		// And it hashes nothing beyond what it takes in: a block with
		// something after its end is rows that don't hold.
		let plan = Plan {
			tag: Domain::Absorb as u32,
			len: 16,
			flags: KEYED_HASH | CHUNK_START | CHUNK_END | ROOT,
			..Plan::default()
		};
		let mut block = [0u32; 16];
		block[..4].copy_from_slice(&[1, 2, 3, 4]);
		for (beyond, good) in [(None, true), (Some(4), false), (Some(15), false)] {
			let mut block = block;
			if let Some(at) = beyond {
				block[at] = 9;
			}
			let mut trace = self::trace();
			trace.push(plan, block, 0);
			let (rows, program) = made(&trace);
			assert_eq!(holds(&rows, &program), good, "{beyond:?}");
		}
	}

	#[test]
	fn a_challenge_worked_for() {
		// A number that doesn't do the work leaves rows that don't satisfy
		// the circuit.
		let native = Transcript::new(b"work");
		let (nonce, _) = native.clone().grind(7);
		let wrong = (0..)
			.find(|n| native.clone().ground(7, *n).is_none())
			.unwrap();
		let ground = Sent {
			grind: 7,
			..Sent::default()
		};
		for (number, good) in [(nonce, true), (wrong, false)] {
			let mut trace = trace();
			trace.step(
				Domain::Ground,
				Some(&native.state()),
				&number.to_le_bytes(),
				&ground,
			);
			let (words, program) = made(&trace);
			assert_eq!(holds(&words, &program), good);
		}
	}

	/// A tree of `2^height` leaves of `entries` entries each, a leaf of it,
	/// and what shows the leaf to be of it.
	fn tree(height: usize, entries: usize, index: usize) -> (Hash, Vec<u32>, Vec<Hash>) {
		let word = some_elements(height as u64, entries << height);
		let mut tree = Tree::with_room(height);
		tree.build(&word, entries);
		let leaf = &word[entries * index..entries * (index + 1)];
		let words = leaf
			.iter()
			.flat_map(|e| (0..4).map(move |i| (e.0 >> (32 * i)) as u32));
		let mut siblings = Vec::new();
		tree.open(&[index], &mut [0], &mut siblings);
		(tree.root(), words.collect(), siblings)
	}

	#[test]
	fn a_leaf_and_its_way_up() {
		// A leaf and the way up from it, as rows: it comes to the tree's
		// root, and what's sent is the leaf's entries, its place as often as
		// asked, and the root.
		for (height, entries, index) in [(5, 16, 19), (3, 1, 6), (0, 4, 0), (4, 5, 0), (2, 64, 3)] {
			let (top, words, siblings) = tree(height, entries, index);
			let addresses: Vec<u32> = (100..100 + entries as u32).collect();
			let shows: Vec<(usize, u32)> =
				(0..=height).map(|bits| (bits, 200 + bits as u32)).collect();
			let opened = Opened {
				take: 50,
				anywhere: false,
				entries: &addresses,
				shows: &shows,
				passes: &[(height / 2, 300)],
				root: [400, 401],
			};
			let mut trace = trace();
			let root = trace.opening(&words, index as u32, &siblings, &opened);
			assert_eq!(root, top, "height {height}");
			assert_eq!(trace.len(), entries.div_ceil(4) + height);
			let (made, program) = made(&trace);
			assert!(holds(&made, &program));
			let (put, taken) = traffic(&made, &program);
			assert_eq!(taken, [(50, F(index as u128))]);
			// Each entry of the leaf, at its address.
			for (at, entry) in words.chunks(4).enumerate() {
				let entry = F(entry.iter().rev().fold(0, |e, w| e << 32 | u128::from(*w)));
				assert!(put.contains(&(100 + at as u32, entry)), "entry {at}");
			}
			// The place, less so many of its lowest bits: a place of nothing
			// too, as its address is in the list.
			for bits in 0..=height {
				let shown = (200 + bits as u32, F((index >> bits) as u128));
				assert!(put.contains(&shown), "{bits} bits");
			}
			assert!(put.contains(&(300, F((index >> (height / 2)) as u128))));
			let top = halves(&root);
			assert!(put.contains(&(400, top[0])) && put.contains(&(401, top[1])));
			assert_eq!(put.len(), entries + height + 1 + 1 + 2);
		}
	}

	#[test]
	fn nothing_of_a_way_up_is_the_provers() {
		// Nothing of a way up is the prover's to choose but the hashes beside
		// it: not the side each is on, nor the place.
		let (top, words, siblings) = tree(4, 8, 11);
		let mut trace = trace();
		let opened = Opened {
			take: 1,
			root: [2, 3],
			..Opened::default()
		};
		trace.opening(&words, 11, &siblings, &opened);
		let (made, program) = made(&trace);
		assert!(holds(&made, &program));
		let root = halves(&top);
		assert!(traffic(&made, &program).0.contains(&(2, root[0])));
		// Another hash beside the way: the rows hold, and come to another
		// root.
		let mut other = siblings.clone();
		other[2][0] ^= 1;
		let mut trace = self::trace();
		let reached = trace.opening(&words, 11, &other, &opened);
		assert_ne!(reached, top);
		let (rows, _) = self::made(&trace);
		assert!(holds(&rows, &program));
		assert!(!traffic(&rows, &program).0.contains(&(2, root[0])));
		// The place, at any row, or the side, or what was taken for the
		// place: the rows don't hold.
		for row in 0..6 {
			for word in [16, 17] {
				for bit in [1, 4] {
					let mut altered = made.clone();
					altered[512 * row + word] ^= bit;
					assert!(!holds(&altered, &program), "row {row} word {word}");
				}
			}
		}
		let mut altered = made.clone();
		altered[18] ^= 1;
		assert!(!holds(&altered, &program));
		// The leaf shown at another place than it's climbed from: its first
		// row's place, and what was taken for it, alike. The row after it
		// in the leaf holds it to the same.
		let mut altered = made.clone();
		altered[16] ^= 1 << 2;
		altered[18] ^= 1 << 2;
		assert!(!holds(&altered, &program));
		// The same leaf and the same hashes beside the way, from the place
		// beside it: the rows hold, and come to another root.
		let mut trace = self::trace();
		assert_ne!(trace.opening(&words, 10, &siblings, &opened), top);
		// And a place with its highest bit.
		let mut altered = made.clone();
		altered[16] ^= 1 << 31;
		altered[18] ^= 1 << 31;
		assert!(!holds(&altered, &program));
	}

	#[test]
	fn a_way_up_from_anywhere() {
		// A way up from a place taken from nowhere: the rows hold for
		// whichever place the leaf is at, with one program, and take nothing
		// off the bus.
		let opened = Opened {
			anywhere: true,
			entries: &[5, 6],
			root: [2, 3],
			..Opened::default()
		};
		let mut programs = Vec::new();
		for index in [0usize, 11, 15] {
			let (top, words, siblings) = tree(4, 2, index);
			let mut trace = trace();
			assert_eq!(trace.opening(&words, index as u32, &siblings, &opened), top);
			let (made, program) = made(&trace);
			assert!(holds(&made, &program));
			let (put, taken) = traffic(&made, &program);
			assert!(taken.is_empty());
			let root = halves(&top);
			assert!(put.contains(&(2, root[0])) && put.contains(&(3, root[1])));
			// The side each hash is on still goes by the place.
			let mut altered = made.clone();
			altered[512 + 17] ^= !0;
			assert!(!holds(&altered, &program));
			programs.push(program);
		}
		assert!(programs.windows(2).all(|two| two[0] == two[1]));
		// From another place the same hashes come to another root.
		let (top, words, siblings) = tree(4, 2, 11);
		let mut trace = trace();
		assert_ne!(trace.opening(&words, 10, &siblings, &opened), top);
	}

	#[test]
	fn more_rows_than_used() {
		// A table that's to have more rows than it has a use for: the rest do
		// nothing, and all hold.
		let mut trace = trace();
		trace.step(Domain::Absorb, Some(&[7; 32]), &[1; 64], &Sent::default());
		assert_eq!(trace.log_rows(), 1);
		trace.at_least(3);
		assert_eq!(trace.log_rows(), 3);
		let (made, program) = made(&trace);
		assert_eq!((made.len(), program.len()), (8 * 512, 8 * PROGRAM));
		assert!(holds(&made, &program));
		trace.at_least(0);
		assert_eq!(trace.log_rows(), 1);
	}

	#[test]
	fn the_program_is_of_what_rows_are_for() {
		// The program goes by what the rows are for, and by nothing they
		// hash: another transcript of the same steps, and another leaf at
		// another place, have the same.
		let build = |seed: u8, index: u32| {
			let begun = Transcript::new(&[seed]).state();
			let mut trace = trace();
			let data = bytes(&some_elements(seed.into(), 5));
			trace.step(Domain::Absorb, Some(&begun), &data, &Sent::default());
			let pick = Sent {
				pick: (4, 77),
				..Sent::default()
			};
			trace.step(Domain::Challenge, None, &[], &pick);
			let (_, words, siblings) = tree(4, 4, index as usize);
			trace.opening(&words, index, &siblings, &Opened::default());
			trace.program()
		};
		assert_eq!(build(1, 3), build(2, 12));
		assert_eq!(build(1, 3).len(), PROGRAM * 8);
	}

	#[test]
	fn a_leaf_is_hashed_as_the_trees_are() {
		let entries = some_elements(9, 4);
		let words: Vec<u32> = entries
			.iter()
			.flat_map(|e| (0..4).map(move |i| (e.0 >> (32 * i)) as u32))
			.collect();
		let mut trace = trace();
		assert_eq!(
			trace.opening(&words, 0, &[], &Opened::default()),
			merkle::leaf(&entries)
		);
	}

	#[test]
	fn nothing_allocates() {
		let (_, words, siblings) = tree(4, 8, 11);
		let mut trace = trace();
		let mut rows = vec![0; 512 * 8];
		// (Made when it's first asked for.)
		shared();
		let n = allocations_during(|| {
			trace.step(Domain::Absorb, Some(&[7; 32]), &[1; 64], &Sent::default());
			trace.opening(&words, 11, &siblings, &Opened::default());
			trace.rows(shared(), &mut rows);
			trace.clear();
		});
		assert_eq!(n, 0);
	}

	#[test]
	fn rows_of_programs_fixed() {
		// With the programs fixed, the rows of another time are added with
		// no address known, and are as they'd be with every one.
		let (top, words, siblings) = tree(4, 8, 11);
		let begun = Transcript::new(b"fixed").state();
		let fill = |trace: &mut Trace, data: &[u8], index: u32, sent: &Sent, opened: &Opened| {
			trace.step(Domain::Absorb, Some(&begun), data, sent);
			trace.step(Domain::Challenge, None, &[], sent);
			trace.opening(&words, index, &siblings, opened);
		};
		let sent = Sent {
			state: [1, 2],
			out: [3, 0],
			..Sent::default()
		};
		let opened = Opened {
			take: 4,
			root: [5, 6],
			..Opened::default()
		};
		let mut fixed = trace();
		fill(&mut fixed, &[1; 64], 11, &sent, &opened);
		fixed.at_least(4);
		fixed.fix();
		let program = fixed.program();
		// Another time, of other values.
		let mut other = trace();
		fill(&mut other, &[2; 64], 11, &sent, &opened);
		other.at_least(4);
		fixed.clear();
		assert!(!fixed.whole());
		fill(
			&mut fixed,
			&[2; 64],
			11,
			&Sent::default(),
			&Opened::default(),
		);
		assert!(fixed.whole() && fixed.log_rows() == 4);
		assert_eq!(fixed.program(), program);
		assert_eq!(made(&fixed), made(&other));
		assert_eq!(hash_of(&fixed.last), top);
	}

	#[test]
	#[should_panic(expected = "a row that hashes otherwise than its program")]
	fn a_row_of_another_program() {
		let mut trace = trace();
		trace.step(Domain::Absorb, Some(&[7; 32]), &[1; 8], &Sent::default());
		trace.fix();
		trace.clear();
		trace.step(Domain::Absorb, Some(&[7; 32]), &[1; 12], &Sent::default());
	}

	#[test]
	#[should_panic(expected = "more rows than their programs")]
	fn more_rows_than_programs() {
		let mut trace = trace();
		trace.step(Domain::Absorb, Some(&[7; 32]), &[1; 8], &Sent::default());
		trace.fix();
		trace.clear();
		trace.step(Domain::Absorb, Some(&[7; 32]), &[1; 8], &Sent::default());
		trace.step(Domain::Absorb, None, &[1; 8], &Sent::default());
	}

	#[test]
	#[should_panic(expected = "no such step")]
	fn a_step_too_long() {
		trace().step(Domain::Absorb, None, &[0; 996], &Sent::default());
	}

	#[test]
	#[should_panic(expected = "no such step")]
	fn a_step_of_part_of_a_word() {
		trace().step(Domain::Absorb, None, &[0; 6], &Sent::default());
	}

	#[test]
	#[should_panic(expected = "no such leaf")]
	fn no_leaf() {
		trace().opening(&[], 0, &[], &Opened::default());
	}

	#[test]
	#[should_panic(expected = "a place the tree hasn't")]
	fn no_such_place() {
		trace().opening(&[0; 4], 2, &[[0; 32]], &Opened::default());
	}

	#[test]
	#[should_panic(expected = "more rows than there's room for")]
	fn more_rows_than_room() {
		Trace::with_room(0).step(Domain::Absorb, Some(&[7; 32]), &[], &Sent::default());
	}

	#[test]
	#[should_panic(expected = "rows of another number")]
	fn rows_of_another_number() {
		trace().rows(shared(), &mut [0; 8]);
	}
}
