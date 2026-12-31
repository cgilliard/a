//! The items of a block, as tables: a transaction's head, a signer, an
//! input and an output, the operations on names, and policies
//! ([`policies`]), each kind a table and each item a row of it. The rules
//! are the logic's ([`crate::logic`]), and a row is one of its steps.
//!
//! # The thread
//!
//! A row receives the registers as the item before left them, and sends
//! them as it leaves them, each as a list on the bus ([`crate::ask::LOGIC`]):
//! with the item's number, which goes up by one, and what the item before
//! was. So the items of a block are a thread through the tables, in the
//! block's own order, with nothing that says which table comes next: the
//! row that receives a list is the one it was sent to. Whatever begins the
//! block sends the first list, numbered nothing, and whatever ends it
//! receives the last.
//!
//! The registers an item doesn't change are the same words in what it
//! receives and what it sends. Those it changes it has twice, the second
//! held to how it's made from the first: which is the item's rule.
//!
//! # What a row asks for
//!
//! Every hash is the compression table's ([`crate::compression`]), each
//! one compression of BLAKE3 keyed by its domain: the row has what's hashed
//! and what it's given as, and sends the list that says so. A head asks for
//! none: what a transaction's parts are hashed from is the hash of the
//! network's nonce, a constant of the network's circuits. A signer asks that
//! its key signed the ID ([`crate::signed`]). An input and an output each
//! ask for their change of the state ([`crate::change`]): the leaf of the
//! output an input spends, taken away from its position, and an output's
//! leaf put at the next.
//!
//! # A row that's not in use
//!
//! It says it's not, and then it's nothing: what it would ask for or say is
//! nothing too.
//!
//! # Memory
//!
//! The circuits are made once, as the node starts. The rows a proof needs
//! are gathered into room taken once ([`Items::with_room`]), and made into
//! the caller's memory, divided among the prover's threads ([`crate::par`]).
//! A row is written once, for its constraints and for its words: its lists
//! are gathered only for its constraints, so making rows allocates nothing.

use crate::ask::{CHANGE, COIN_CLIMB, COMPRESSION, ENTRY, LOGIC, SIGNED};
use crate::blake3::{CHUNK_END, CHUNK_START, KEYED_HASH, ROOT};
use crate::block::{FIRST, LAST};
use crate::bus::{Bus, Gathered, Part, Silent};
use crate::circuit::{Circuit, Concrete, Ctx, Symbolic};
use crate::compression::{Call, Compressions};
use crate::domain::{self, Domain, Hash};
use crate::field::F;
use crate::list;
use crate::logic::{Broken, Change, Last, Named, Registers};
use crate::name::Record;
use crate::network::Network;
use crate::par;
use crate::state_tree::{OUTPUT, Output};
use crate::transaction::{Address, INPUT, Input, MEMO};

pub mod policies;

/// The flags of a hash of one block that's all there is.
const ALONE: u32 = KEYED_HASH | CHUNK_START | CHUNK_END | ROOT;

/// The kinds of item, each a table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
	Head,
	Signer,
	Input,
	Output,
	Commit,
	Reveal,
	Update,
	Policy,
	Covered,
}

/// Where what the items do goes: a head, an input and an output have a circuit
/// for either. A signer does nothing; and what the operations on names and
/// policies do goes only onto a list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum To {
	/// To the state. The proof knows the block, and its table makes the
	/// changes ([`crate::shared`]).
	State,
	/// Onto a list, for whoever knows the block to do ([`crate::list`]).
	List,
}

/// How many words the registers are, with the item's number.
pub const REGISTERS: usize = reg::WORDS;
/// Which of them is the count.
pub(crate) const COUNT: usize = reg::COUNT;

/// The kinds every leaf of a block's proof has; those of the operations on
/// names, which only some parts have; and those of policies, which others do
/// ([`crate::block_proof`]).
pub const KINDS: [Kind; 4] = [Kind::Head, Kind::Signer, Kind::Input, Kind::Output];
pub const NAMED_KINDS: [Kind; 3] = [Kind::Commit, Kind::Reveal, Kind::Update];
pub const POLICY_KINDS: [Kind; 2] = [Kind::Policy, Kind::Covered];
/// How many kinds there are; and all of them, in order.
pub const ALL: usize = 9;
pub const EVERY: [Kind; ALL] = [
	Kind::Head,
	Kind::Signer,
	Kind::Input,
	Kind::Output,
	Kind::Commit,
	Kind::Reveal,
	Kind::Update,
	Kind::Policy,
	Kind::Covered,
];

/// What the item before was, as a word: a bit each.
pub(crate) const fn code(last: Last) -> u32 {
	match last {
		Last::Head => 1,
		Last::Signer => 2,
		Last::Output => 4,
		Last::Covered => 8,
	}
}

/// Where the registers' words are, as a row holds them and a list says
/// them: one after another.
mod reg {
	/// The item's number, and what the item before was.
	pub const NUMBER: usize = 0;
	pub const LAST: usize = 1;
	/// Eight words each: the ID, the body, the signer's key.
	pub const ID: usize = 2;
	pub const BODY: usize = 10;
	pub const KEY: usize = 18;
	/// The block's first position (two words, the lower first) and its
	/// height, as a slot's leaf has them; and how many reveals it has had, or
	/// how many blocks the list has: four words, as one part.
	pub const FIRST: usize = 26;
	pub const HEIGHT: usize = 28;
	pub const COUNT: usize = 29;
	/// Two words each, as one part: what the signer in hand spends is below
	/// the first, and the next output's is the second.
	pub const BELOW: usize = 30;
	pub const NEXT: usize = 32;
	/// Four words each: what's spent and what's made.
	pub const SPENT: usize = 34;
	pub const MADE: usize = 38;
	pub const WORDS: usize = 42;
}

/// Where the words are that the prover gives, at the start of a row: what
/// every kind has, and then each kind's own.
mod at {
	use super::reg;
	/// A mask: whether the row is in use.
	pub const ON: usize = 0;
	/// The registers received.
	pub const IN: usize = 1;
	/// The number and what this item is, as sent.
	pub const AFTER: usize = IN + reg::WORDS;
	pub const OWN: usize = AFTER + 2;

	/// A head's: the ID it says.
	pub mod head {
		use super::OWN;
		pub const ID: usize = OWN;
		pub const FREE: usize = OWN + 8;
	}

	/// A signer's: their key, and the body after it.
	pub mod signer {
		use super::OWN;
		pub const KEY: usize = OWN;
		pub const BODY: usize = OWN + 8;
		pub const FREE: usize = OWN + 16;
	}

	/// An input's: its position, value and memo; what the position is
	/// short of the one it's below by, less one; the leaf it spends; the body after
	/// it; what's spent then; and a mask of whether the coin's lowest levels are
	/// climbed ([`crate::coin_climb`]), which only what goes on a list may be.
	pub mod input {
		use super::OWN;
		pub const POSITION: usize = OWN;
		pub const VALUE: usize = OWN + 2;
		pub const MEMO: usize = OWN + 4;
		pub const BELOW: usize = OWN + 8;
		pub const LEAF: usize = OWN + 10;
		pub const BODY: usize = OWN + 18;
		pub const SPENT: usize = OWN + 26;
		pub const CLIMBS: usize = OWN + 30;
		pub const FREE: usize = OWN + 31;
	}

	/// An output's: its address, value and memo (the four words after the
	/// value's two); one less than its value; its leaf; the body after it;
	/// the next position then; and what's made then.
	pub mod output {
		use super::OWN;
		pub const ADDRESS: usize = OWN;
		pub const VALUE: usize = OWN + 8;
		pub const LESS: usize = OWN + 14;
		pub const LEAF: usize = OWN + 16;
		pub const BODY: usize = OWN + 24;
		pub const NEXT: usize = OWN + 32;
		pub const MADE: usize = OWN + 34;
		pub const FREE: usize = OWN + 38;
	}

	/// A commit's: the commitment, and the body after it.
	pub mod commit {
		use super::OWN;
		pub const COMMITMENT: usize = OWN;
		pub const BODY: usize = OWN + 8;
		pub const FREE: usize = OWN + 16;
	}

	/// A reveal's: the record (the name's characters, the owner, the value
	/// and the data) and the salt; the height of the block with its commitment;
	/// the name's hash, the record's (and its first block's) and the
	/// commitment; and the body after it (and its first block's).
	pub mod reveal {
		use super::OWN;
		pub const NAME: usize = OWN;
		pub const OWNER: usize = OWN + 8;
		pub const VALUE: usize = OWN + 16;
		pub const DATA: usize = OWN + 24;
		pub const SALT: usize = OWN + 32;
		pub const AT: usize = OWN + 40;
		pub const NAMED: usize = OWN + 41;
		pub const HALF: usize = OWN + 49;
		pub const RECORD: usize = OWN + 57;
		pub const COMMITMENT: usize = OWN + 65;
		pub const BODY_HALF: usize = OWN + 73;
		pub const BODY: usize = OWN + 81;
		pub const FREE: usize = OWN + 89;
	}

	/// An update's: the record it's to be (as a reveal's); the value and
	/// the data of the one that was, whose owner is the signer; the name's
	/// hash, the record's (and its first block's), the one that was's
	/// (likewise), and the body after it.
	pub mod update {
		use super::OWN;
		pub const NAME: usize = OWN;
		pub const OWNER: usize = OWN + 8;
		pub const VALUE: usize = OWN + 16;
		pub const DATA: usize = OWN + 24;
		pub const WAS_VALUE: usize = OWN + 32;
		pub const WAS_DATA: usize = OWN + 40;
		pub const NAMED: usize = OWN + 48;
		pub const HALF: usize = OWN + 56;
		pub const RECORD: usize = OWN + 64;
		pub const WAS_HALF: usize = OWN + 72;
		pub const WAS: usize = OWN + 80;
		pub const BODY: usize = OWN + 88;
		pub const FREE: usize = OWN + 96;
	}

	/// The most a kind has.
	pub const MOST: usize = super::policies::at::FREE;
}

/// How many words the prover gives a row of `kind`.
fn free_of(kind: Kind) -> usize {
	match kind {
		Kind::Head => at::head::FREE,
		Kind::Signer => at::signer::FREE,
		Kind::Input => at::input::FREE,
		Kind::Output => at::output::FREE,
		Kind::Commit => at::commit::FREE,
		Kind::Reveal => at::reveal::FREE,
		Kind::Update => at::update::FREE,
		Kind::Policy => policies::at::FREE,
		Kind::Covered => policies::covered_at::FREE,
	}
}

/// What every row has: whether it's in use, and one.
struct Common<V> {
	on: V,
	one: V,
}

/// That `word` is `to_be` where `mask` is set.
pub(crate) fn held<C: Ctx>(c: &mut C, word: &C::V, to_be: &C::V, mask: &C::V) {
	let differs = c.xor(word, to_be);
	c.disjoint(&differs, mask);
}

/// The constant `value`, or nothing in a row not in use.
pub(crate) fn gated<C: Ctx>(c: &mut C, on: &C::V, value: u32) -> C::V {
	let value = c.constant(value);
	c.and(on, &value)
}

/// `a + b`, of numbers of more than a word, the lowest word first: `b` may
/// be the shorter. Nothing is carried out of the top.
pub(crate) fn sum<C: Ctx, const N: usize>(c: &mut C, a: &[C::V], b: &[C::V]) -> [C::V; N] {
	let one = c.constant(1);
	let mut carry = c.constant(0);
	let sum = std::array::from_fn(|at| {
		// A word is its own, the other's and what was carried, nothing into
		// the lowest: of the two additions, one at most carries out.
		let mut value = a[at].clone();
		let mut out = c.constant(0);
		for more in [b.get(at), (at > 0).then_some(&carry)]
			.into_iter()
			.flatten()
		{
			let (added, carries) = c.carried(&value, more);
			value = added;
			out = c.xor(&out, &carries);
		}
		let top = c.rotr(&out, 31);
		carry = c.and(&top, &one);
		value
	});
	c.zero(&carry);
	sum
}

/// That `mask` is one bit in every place.
fn mask<C: Ctx>(c: &mut C, mask: &C::V) {
	let turned = c.rotr(mask, 1);
	let uneven = c.xor(mask, &turned);
	c.zero(&uneven);
}

/// That each word of `a` is the word of `b` at its place, where `mask` is
/// set.
pub(crate) fn all_held<C: Ctx>(c: &mut C, a: &[C::V], b: &[C::V], mask: &C::V) {
	for (a, b) in a.iter().zip(b) {
		held(c, a, b, mask);
	}
}

/// Asks for a compression, keyed by `domain`, of `block` of which `len`
/// bytes are hashed, given as `given`.
pub(crate) fn hash<C: Ctx, B: Bus<C::V>>(
	c: &mut C,
	bus: &mut B,
	on: &C::V,
	(domain, len): (Domain, u32),
	block: [Part<C::V>; 4],
	given: &[C::V],
) {
	let head = [
		gated(c, on, COMPRESSION),
		gated(c, on, len),
		gated(c, on, ALONE),
	];
	let key = [gated(c, on, domain as u32)];
	let [a, b, d, e] = block;
	let (low, high) = given.split_at(4);
	bus.send(&[
		Some(&head),
		Some(&key),
		None,
		a,
		b,
		d,
		e,
		Some(low),
		Some(high),
	]);
}

/// The registers as a list says them, of `regs`: the number and what the
/// item before was, then the ID, the body and the key, two parts each, the
/// block's first position, height and count, the positions below which and
/// next, what's spent and what's made.
fn parts<V>(regs: &[V]) -> [&[V]; 11] {
	let words = |from: usize, count: usize| &regs[from..from + count];
	[
		words(reg::NUMBER, 2),
		words(reg::ID, 4),
		words(reg::ID + 4, 4),
		words(reg::BODY, 4),
		words(reg::BODY + 4, 4),
		words(reg::KEY, 4),
		words(reg::KEY + 4, 4),
		words(reg::FIRST, 4),
		words(reg::BELOW, 4),
		words(reg::SPENT, 4),
		words(reg::MADE, 4),
	]
}

/// The registers an item leaves: those it received, but for what it
/// changes.
struct Left<'a, V> {
	id: &'a [V],
	body: &'a [V],
	key: &'a [V],
	/// The first position, the height and the count.
	first: &'a [V],
	/// The positions below which and next.
	below: &'a [V],
	/// Nothing, once they're on a list.
	spent: Part<'a, V>,
	made: Part<'a, V>,
}

impl<'a, V> Left<'a, V> {
	fn kept(regs: &'a [V]) -> Self {
		let words = |from: usize, count: usize| &regs[from..from + count];
		Self {
			id: words(reg::ID, 8),
			body: words(reg::BODY, 8),
			key: words(reg::KEY, 8),
			first: words(reg::FIRST, 4),
			below: words(reg::BELOW, 4),
			spent: Some(words(reg::SPENT, 4)),
			made: Some(words(reg::MADE, 4)),
		}
	}
}

/// What every row begins with: each mask one bit in every place, a row not
/// in use nothing, and the registers received; the number one more, and
/// what this item is, as they're sent. The kind of the thread's lists.
fn begun<C: Ctx, B: Bus<C::V>>(
	c: &mut C,
	bus: &mut B,
	free: &[C::V],
	this: Last,
) -> (Common<C::V>, C::V) {
	let (common, kind) = begun_as(c, bus, free);
	let this = c.constant(code(this));
	held(c, &free[at::AFTER + 1], &this, &common.on);
	(common, kind)
}

/// The same, of an item that isn't always one thing: what it is is for the
/// row to say.
fn begun_as<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B, free: &[C::V]) -> (Common<C::V>, C::V) {
	let on = free[at::ON].clone();
	mask(c, &on);
	let (one, ones) = (c.constant(1), c.constant(!0));
	let off = c.xor(&on, &ones);
	for word in &free[1..] {
		c.disjoint(word, &off);
	}
	let regs = &free[at::IN..at::IN + reg::WORDS];
	let next = c.add(&regs[reg::NUMBER], &one);
	held(c, &free[at::AFTER], &next, &on);
	let kind = [gated(c, &on, LOGIC)];
	let [head, rest @ ..] = parts(regs);
	let [a, b, d, e, f, g, h, i, j, k] = rest;
	let list = [&kind[..], head, a, b, d, e, f, g, h, i, j, k].map(Some);
	bus.receive(&list);
	(Common { on, one }, kind[0].clone())
}

/// What every row ends with: the registers it leaves, sent.
fn ended<B: Bus<V>, V: Clone>(bus: &mut B, kind: &V, free: &[V], left: Left<V>) {
	let after = &free[at::AFTER..at::AFTER + 2];
	let kind = [kind.clone()];
	let (id, body, key) = (
		left.id.split_at(4),
		left.body.split_at(4),
		left.key.split_at(4),
	);
	bus.send(&[
		Some(&kind[..]),
		Some(after),
		Some(id.0),
		Some(id.1),
		Some(body.0),
		Some(body.1),
		Some(key.0),
		Some(key.1),
		Some(left.first),
		Some(left.below),
		left.spent,
		left.made,
	]);
}

/// Puts a block on the list where `mask` is set ([`crate::list`]): `block`, of
/// the number `count`.
fn put_on_list<C: Ctx, B: Bus<C::V>>(
	c: &mut C,
	bus: &mut B,
	mask: &C::V,
	count: &C::V,
	block: [Part<C::V>; 4],
) {
	let head = [gated(c, mask, ENTRY), c.and(mask, count)];
	let [a, b, d, e] = block;
	bus.send(&[Some(&head), a, b, d, e]);
}

/// The number of the block after the one of the number `count`, where `mask` is
/// set: or the same.
fn after_it<C: Ctx>(c: &mut C, k: &Common<C::V>, mask: &C::V, count: &C::V) -> C::V {
	let one = c.and(mask, &k.one);
	c.add(count, &one)
}

/// The registers' part that has the count, with `count`: the rest of it as
/// `regs` has it.
fn counted<C: Ctx>(c: &mut C, regs: &[C::V], count: &C::V) -> [C::V; 4] {
	let own = [&regs[reg::FIRST], &regs[reg::FIRST + 1], &regs[reg::HEIGHT]];
	let [low, high, height] = own.map(|word| c.checkpoint(word));
	[low, high, height, c.checkpoint(count)]
}

/// That the item before leaves no outputs to come that a policy binds.
fn not_covered<C: Ctx>(c: &mut C, regs: &[C::V]) {
	let covered = c.constant(code(Last::Covered));
	c.disjoint(&regs[reg::LAST], &covered);
}

/// A head ([`Registers::head`]): the transaction before is whole, and the
/// ID is what it says; the body is from the start, `start`. Onto a list it
/// puts the end of the one before, with what that spent and made, and leaves
/// nothing spent or made.
fn head<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B, to: To, start: &[u32; 8]) {
	let free: [C::V; at::head::FREE] = std::array::from_fn(|_| c.free());
	let (k, kind) = begun(c, bus, &free, Last::Head);
	let regs = &free[at::IN..at::IN + reg::WORDS];
	not_covered(c, regs);
	all_held(
		c,
		&regs[reg::BODY..reg::BODY + 8],
		&regs[reg::ID..reg::ID + 8],
		&k.on,
	);
	let body: [C::V; 8] = std::array::from_fn(|word| gated(c, &k.on, start[word]));
	let mut left = Left::kept(regs);
	(left.id, left.body) = (&free[at::head::ID..at::head::ID + 8], &body);
	if to == To::State {
		return ended(bus, &kind, &free, left);
	}
	let (end, count) = ([gated(c, &k.on, list::kind::END)], &regs[reg::COUNT]);
	let block = [Some(&end[..]), left.spent, left.made, None];
	put_on_list(c, bus, &k.on, count, block);
	let count = after_it(c, &k, &k.on, count);
	let first = counted(c, regs, &count);
	(left.first, left.spent, left.made) = (&first, None, None);
	ended(bus, &kind, &free, left);
}

/// A signer ([`Registers::signer`]): not after an output, nor before one that
/// a policy binds. Their key is taken into the body, and asked to have signed
/// the ID; and what they spend is below the block's first position.
fn signer<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
	let free: [C::V; at::signer::FREE] = std::array::from_fn(|_| c.free());
	let (k, kind) = begun(c, bus, &free, Last::Signer);
	let regs = &free[at::IN..at::IN + reg::WORDS];
	let output = c.constant(code(Last::Output) | code(Last::Covered));
	c.disjoint(&regs[reg::LAST], &output);
	let (key, body) = (
		&free[at::signer::KEY..at::signer::KEY + 8],
		&free[at::signer::BODY..at::signer::BODY + 8],
	);
	let before = regs[reg::BODY..reg::BODY + 8].split_at(4);
	let block = [
		Some(before.0),
		Some(before.1),
		Some(&key[..4]),
		Some(&key[4..]),
	];
	hash(c, bus, &k.on, (Domain::Signer, 64), block, body);
	let signed = [gated(c, &k.on, SIGNED)];
	let id = regs[reg::ID..reg::ID + 8].split_at(4);
	bus.send(&[
		Some(&signed),
		Some(&key[..4]),
		Some(&key[4..]),
		Some(id.0),
		Some(id.1),
	]);
	let mut left = Left::kept(regs);
	// (A list's part is of words side by side.)
	let below = [reg::FIRST, reg::FIRST + 1, reg::NEXT, reg::NEXT + 1];
	let below = below.map(|at| c.checkpoint(&regs[at]));
	(left.key, left.body, left.below) = (key, body, &below);
	ended(bus, &kind, &free, left);
}

/// An input ([`Registers::input`]): after its signer, of a position below
/// the one what they spend is below. Its value is added to what's spent; its
/// position, value and memo are taken into the body; and the leaf of the
/// output it spends, of the signer's key, is asked to be taken away from its
/// position, or goes on the list.
fn input<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B, to: To) {
	use at::input::*;
	let free: [C::V; FREE] = std::array::from_fn(|_| c.free());
	let (k, kind) = begun(c, bus, &free, Last::Signer);
	let regs = &free[at::IN..at::IN + reg::WORDS];
	let signer = c.constant(code(Last::Signer));
	held(c, &regs[reg::LAST], &signer, &k.on);
	let words = |from: usize, count: usize| &free[from..from + count];
	// Its position, what it's short by and one are what it's below.
	let position = words(POSITION, 2);
	let part: [C::V; 2] = sum(c, position, words(BELOW, 2));
	let whole: [C::V; 2] = sum(c, &part, std::slice::from_ref(&k.one));
	all_held(c, &whole, &regs[reg::BELOW..reg::BELOW + 2], &k.on);
	let spent = Spent {
		position,
		paid: words(VALUE, PAID),
		leaf: words(LEAF, 8),
		body: words(BODY, 8),
		spent: words(SPENT, 4),
		climbs: &free[CLIMBS],
	};
	let (key, body) = (words(at::IN + reg::KEY, 8), words(at::IN + reg::BODY, 8));
	spend(c, bus, (&k, to), regs, [key, body], &spent);
	let mut left = Left::kept(regs);
	(left.body, left.spent) = (spent.body, Some(spent.spent));
	if to == To::State {
		c.zero(spent.climbs);
		return ended(bus, &kind, &free, left);
	}
	let count = after_spent(c, &k, spent.climbs, &regs[reg::COUNT]);
	let first = counted(c, regs, &count);
	left.first = &first;
	ended(bus, &kind, &free, left);
}

/// How many words an output's value and memo are.
pub(crate) const PAID: usize = 2 + MEMO / 4;

/// The words of what an item spends: its position, its value and memo, its
/// leaf, the body after it, and what's spent then; and whether its lowest levels
/// are climbed.
struct Spent<'a, V> {
	position: &'a [V],
	paid: &'a [V],
	leaf: &'a [V],
	body: &'a [V],
	spent: &'a [V],
	climbs: &'a V,
}

/// How many blocks a list of `count` has after a coin spent: one more, and
/// another if its lowest levels are climbed, which `climbs` says.
fn after_spent<C: Ctx>(c: &mut C, k: &Common<C::V>, climbs: &C::V, count: &C::V) -> C::V {
	let count = after_it(c, k, &k.on, count);
	after_it(c, k, climbs, &count)
}

/// What spending an output takes, of the key given and with the body before
/// it: its value added, its position, value and memo taken into the body, and
/// its leaf asked to be taken away, or put on the list as spent. If its lowest
/// levels are climbed, it's said to whoever does that in place of the list, on
/// which they put it.
fn spend<C: Ctx, B: Bus<C::V>>(
	c: &mut C,
	bus: &mut B,
	(k, to): (&Common<C::V>, To),
	regs: &[C::V],
	[key, before]: [&[C::V]; 2],
	it: &Spent<C::V>,
) {
	// Six bytes of position: which the bytes taken into the body rest on. (It
	// follows already from what it's below, a place of the state's tree,
	// which has fewer.)
	let short = c.constant(!0xffff);
	c.disjoint(&it.position[1], &short);
	let spent: [C::V; 4] = sum(c, &regs[reg::SPENT..reg::SPENT + 4], &it.paid[..2]);
	all_held(c, it.spent, &spent, &k.on);
	// The leaf: the key, the value and the memo.
	let [k0, k1] = halves(Some(key));
	let block = [k0, k1, Some(&it.paid[..4]), Some(&it.paid[4..])];
	hash(
		c,
		bus,
		&k.on,
		(Domain::Output, OUTPUT as u32),
		block,
		it.leaf,
	);
	// What's taken into the body: the position's six bytes, the value and
	// the memo, two bytes on in each word from where they are.
	let low_half = c.constant(0xffff);
	let turned: [(C::V, C::V); PAID] = std::array::from_fn(|at| {
		let turned = c.rotr(&it.paid[at], 16);
		let low = c.and(&turned, &low_half);
		(c.xor(&turned, &low), low)
	});
	let taken: [C::V; PAID + 2] = std::array::from_fn(|at| {
		let word = match at {
			0 => it.position[0].clone(),
			1 => c.xor(&it.position[1], &turned[0].0),
			_ if at == PAID + 1 => turned[PAID - 1].1.clone(),
			_ => c.xor(&turned[at - 2].1, &turned[at - 1].0),
		};
		c.checkpoint(&word)
	});
	let [b0, b1] = halves(Some(before));
	let block = [b0, b1, Some(&taken[..4]), Some(&taken[4..])];
	hash(
		c,
		bus,
		&k.on,
		(Domain::Input, 32 + INPUT as u32),
		block,
		it.body,
	);
	let kind = match to {
		To::State => CHANGE,
		To::List => list::kind::SPENT,
	};
	let head = [
		gated(c, &k.on, kind),
		c.and(&k.on, &it.position[0]),
		c.and(&k.on, &it.position[1]),
	];
	let [l0, l1] = halves(Some(it.leaf));
	match to {
		To::State => bus.send(&[Some(&head), None, l0, l1, None, None]),
		To::List => {
			mask(c, it.climbs);
			let (list, other) = (c.constant(ENTRY), c.constant(ENTRY ^ COIN_CLIMB));
			let turned = c.and(it.climbs, &other);
			let kind = c.xor(&list, &turned);
			let number = [c.and(&k.on, &kind), c.and(&k.on, &regs[reg::COUNT])];
			bus.send(&[Some(&number), Some(&head), l0, l1, None]);
		}
	}
}

/// An output ([`Registers::output`]): it has a value, which is added to
/// what's made; its leaf is taken into the body, and asked to be put at the
/// next position, which is then one more. Or its leaf is put on the list, with
/// no position.
fn output<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B, to: To) {
	use at::output::*;
	let free: [C::V; FREE] = std::array::from_fn(|_| c.free());
	let (k, kind) = begun(c, bus, &free, Last::Output);
	let regs = &free[at::IN..at::IN + reg::WORDS];
	not_covered(c, regs);
	let (below, first) = put(c, bus, (&k, to), &free);
	let words = |from: usize, count: usize| &free[from..from + count];
	let mut left = Left::kept(regs);
	(left.body, left.below, left.made) = (words(BODY, 8), &below, Some(words(MADE, 4)));
	if let Some(first) = &first {
		left.first = first;
	}
	ended(bus, &kind, &free, left);
}

/// The registers' part that has the positions below which and next, and the
/// one that has the count, if that changes: as an output leaves them.
type Put<V> = ([V; 4], Option<[V; 4]>);

/// What making an output takes, its words where [`at::output`] has them: a
/// value, added to what's made; its leaf, taken into the body and asked to be
/// put at the next position, or put on the list; and that position one more.
fn put<C: Ctx, B: Bus<C::V>>(
	c: &mut C,
	bus: &mut B,
	(k, to): (&Common<C::V>, To),
	free: &[C::V],
) -> Put<C::V> {
	use at::output::*;
	let regs = &free[at::IN..at::IN + reg::WORDS];
	let words = |from: usize, count: usize| &free[from..from + count];
	let one = [k.one.clone()];
	// A value: one less than it, and one, are it.
	let value: [C::V; 2] = sum(c, words(LESS, 2), &one);
	all_held(c, words(VALUE, 2), &value, &k.on);
	let made: [C::V; 4] = sum(c, &regs[reg::MADE..reg::MADE + 4], words(VALUE, 2));
	all_held(c, words(MADE, 4), &made, &k.on);
	let next: [C::V; 2] = sum(c, &regs[reg::NEXT..reg::NEXT + 2], &one);
	all_held(c, words(NEXT, 2), &next, &k.on);
	// The leaf, and the body after it.
	let (leaf, body) = (words(LEAF, 8), words(BODY, 8));
	let address = words(ADDRESS, 8).split_at(4);
	let block = [
		Some(address.0),
		Some(address.1),
		Some(words(VALUE, 4)),
		Some(words(VALUE + 4, PAID - 4)),
	];
	hash(c, bus, &k.on, (Domain::Output, OUTPUT as u32), block, leaf);
	let before = regs[reg::BODY..reg::BODY + 8].split_at(4);
	let block = [
		Some(before.0),
		Some(before.1),
		Some(&leaf[..4]),
		Some(&leaf[4..]),
	];
	hash(c, bus, &k.on, (Domain::NewOutput, 64), block, body);
	let [l0, l1] = halves(Some(leaf));
	let first = match to {
		To::State => {
			let position = &regs[reg::NEXT..reg::NEXT + 2];
			let head = [
				gated(c, &k.on, CHANGE),
				c.and(&k.on, &position[0]),
				c.and(&k.on, &position[1]),
			];
			bus.send(&[Some(&head), None, None, None, l0, l1]);
			None
		}
		To::List => {
			let (made, count) = ([gated(c, &k.on, list::kind::MADE)], &regs[reg::COUNT]);
			put_on_list(c, bus, &k.on, count, [Some(&made), l0, l1, None]);
			let count = after_it(c, k, &k.on, count);
			Some(counted(c, regs, &count))
		}
	};
	let below = [
		&regs[reg::BELOW],
		&regs[reg::BELOW + 1],
		&free[NEXT],
		&free[NEXT + 1],
	];
	(below.map(|word| c.checkpoint(word)), first)
}

/// Asks for the two compressions of a hash, keyed by `domain`, of 64 bytes
/// and then `len` more: of `first`, given as `half`, and then of `second`
/// from that, given as `given`.
fn hash_two<C: Ctx, B: Bus<C::V>>(
	c: &mut C,
	bus: &mut B,
	on: &C::V,
	(domain, len): (Domain, u32),
	[first, second]: [[Part<C::V>; 4]; 2],
	[half, given]: [&[C::V]; 2],
) {
	let head = [
		gated(c, on, COMPRESSION),
		gated(c, on, 64),
		gated(c, on, FIRST),
	];
	let key = [gated(c, on, domain as u32)];
	let [a, b, d, e] = first;
	let (low, high) = half.split_at(4);
	bus.send(&[
		Some(&head),
		Some(&key),
		None,
		a,
		b,
		d,
		e,
		Some(low),
		Some(high),
	]);
	let head = [
		gated(c, on, COMPRESSION),
		gated(c, on, len),
		gated(c, on, LAST),
	];
	let [a, b, d, e] = second;
	let (given_low, given_high) = given.split_at(4);
	bus.send(&[
		Some(&head),
		Some(low),
		Some(high),
		a,
		b,
		d,
		e,
		Some(given_low),
		Some(given_high),
	]);
}

/// That `a + b` is `sum`, with nothing carried out of the top.
pub(crate) fn added<C: Ctx>(c: &mut C, a: &C::V, b: &C::V, sum: &C::V) {
	let (made, carries) = c.carried(a, b);
	let differs = c.xor(&made, sum);
	c.zero(&differs);
	let (top, one) = (c.rotr(&carries, 31), c.constant(1));
	let out = c.and(&top, &one);
	c.zero(&out);
}

/// The hash of a name's characters, `name`, given as `named`; and the hash
/// of its record, of `owner`, `value` and `data` and that, given as `record`
/// (its first block's as `half`).
fn record<C: Ctx, B: Bus<C::V>>(
	c: &mut C,
	bus: &mut B,
	on: &C::V,
	named: &[C::V],
	[owner, value, data]: [&[C::V]; 3],
	[half, record]: [&[C::V]; 2],
) {
	let fours = |of| halves(Some(of));
	let ([n0, n1], [o0, o1]) = (fours(named), fours(owner));
	let ([v0, v1], [d0, d1]) = (fours(value), fours(data));
	hash_two(
		c,
		bus,
		on,
		(Domain::Record, 64),
		[[n0, n1, o0, o1], [v0, v1, d0, d1]],
		[half, record],
	);
}

/// A hash's eight words as two parts, or nothing.
pub(crate) fn halves<V>(hash: Option<&[V]>) -> [Part<'_, V>; 2] {
	match hash {
		Some(hash) => [Some(&hash[..4]), Some(&hash[4..])],
		None => [None, None],
	}
}

/// A commit ([`Registers::committing`]): its commitment is taken into the
/// body, and put on the list. Whether it's the block's first is for whoever
/// knows the block.
fn commit<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
	use at::commit::*;
	let free: [C::V; FREE] = std::array::from_fn(|_| c.free());
	let (k, kind) = begun(c, bus, &free, Last::Output);
	let regs = &free[at::IN..at::IN + reg::WORDS];
	not_covered(c, regs);
	let words = |from: usize, count: usize| &free[from..from + count];
	let (commitment, body) = (words(COMMITMENT, 8), words(BODY, 8));
	let ([b0, b1], [c0, c1]) = (
		halves(Some(&regs[reg::BODY..reg::BODY + 8])),
		halves(Some(commitment)),
	);
	hash(
		c,
		bus,
		&k.on,
		(Domain::Committed, 64),
		[b0, b1, c0, c1],
		body,
	);
	let mut left = Left::kept(regs);
	left.body = body;
	let (kind_of, count) = ([gated(c, &k.on, list::kind::COMMITTED)], &regs[reg::COUNT]);
	put_on_list(c, bus, &k.on, count, [Some(&kind_of), c0, c1, None]);
	let count = after_it(c, &k, &k.on, count);
	let first = counted(c, regs, &count);
	left.first = &first;
	ended(bus, &kind, &free, left);
}

/// A reveal ([`Registers::revealing`]): the commitment, of the record and the
/// salt, is taken into the body with its height; and it, its height and the
/// record are put on the list. That it's of a block from six to 288 before,
/// whose slot keeps it, and one of the block's first five, is for whoever
/// knows the block.
fn reveal<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
	use at::reveal::*;
	let free: [C::V; FREE] = std::array::from_fn(|_| c.free());
	let (k, kind) = begun(c, bus, &free, Last::Output);
	let regs = &free[at::IN..at::IN + reg::WORDS];
	not_covered(c, regs);
	let words = |from: usize, count: usize| &free[from..from + count];
	let w = |at: usize| &free[at];
	// The record and the commitment.
	let (name, named) = (words(NAME, 8), words(NAMED, 8));
	let block = [Some(&name[..4]), Some(&name[4..]), None, None];
	hash(c, bus, &k.on, (Domain::Name, 32), block, named);
	let fields = [words(OWNER, 8), words(VALUE, 8), words(DATA, 8)];
	let record_hash = words(RECORD, 8);
	record(c, bus, &k.on, named, fields, [words(HALF, 8), record_hash]);
	let (salt, commitment) = (words(SALT, 8), words(COMMITMENT, 8));
	let block = [
		Some(&salt[..4]),
		Some(&salt[4..]),
		Some(&record_hash[..4]),
		Some(&record_hash[4..]),
	];
	hash(c, bus, &k.on, (Domain::NameCommit, 64), block, commitment);
	// The body.
	let before = regs[reg::BODY..reg::BODY + 8].split_at(4);
	let body = words(BODY, 8);
	hash_two(
		c,
		bus,
		&k.on,
		(Domain::Revealed, 4),
		[
			[
				Some(before.0),
				Some(before.1),
				Some(&commitment[..4]),
				Some(&commitment[4..]),
			],
			[Some(words(AT, 1)), None, None, None],
		],
		[words(BODY_HALF, 8), body],
	);
	// What it changes.
	let head = [gated(c, &k.on, list::kind::REVEALED), c.checkpoint(w(AT))];
	let first = put_named(c, bus, &k, regs, &head, named, [record_hash, commitment]);
	let mut left = Left::kept(regs);
	(left.body, left.first) = (body, &first);
	ended(bus, &kind, &free, left);
}

/// An update ([`Registers::update`]): after a signer, or an input or update
/// of theirs. The record that was, of the same name, is the signer's: its
/// owner is their key. The new record is taken into the body, and both are put
/// on the list.
fn update<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
	use at::update::*;
	let free: [C::V; FREE] = std::array::from_fn(|_| c.free());
	let (k, kind) = begun(c, bus, &free, Last::Signer);
	let regs = &free[at::IN..at::IN + reg::WORDS];
	let words = |from: usize, count: usize| &free[from..from + count];
	let signer = c.constant(code(Last::Signer));
	held(c, &regs[reg::LAST], &signer, &k.on);
	let (name, named) = (words(NAME, 8), words(NAMED, 8));
	let block = [Some(&name[..4]), Some(&name[4..]), None, None];
	hash(c, bus, &k.on, (Domain::Name, 32), block, named);
	let fields = [words(OWNER, 8), words(VALUE, 8), words(DATA, 8)];
	let record_hash = words(RECORD, 8);
	record(c, bus, &k.on, named, fields, [words(HALF, 8), record_hash]);
	let key = &regs[reg::KEY..reg::KEY + 8];
	let was_fields = [key, words(WAS_VALUE, 8), words(WAS_DATA, 8)];
	let was = words(WAS, 8);
	record(c, bus, &k.on, named, was_fields, [words(WAS_HALF, 8), was]);
	let before = regs[reg::BODY..reg::BODY + 8].split_at(4);
	let body = words(BODY, 8);
	let block = [
		Some(before.0),
		Some(before.1),
		Some(&record_hash[..4]),
		Some(&record_hash[4..]),
	];
	hash(c, bus, &k.on, (Domain::Updated, 64), block, body);
	let mut left = Left::kept(regs);
	left.body = body;
	let head = [gated(c, &k.on, list::kind::UPDATED)];
	let first = put_named(c, bus, &k, regs, &head, named, [record_hash, was]);
	left.first = &first;
	ended(bus, &kind, &free, left);
}

/// Puts on the list the two blocks of a name's record put at its place: the
/// first with `head`, the place, of the name whose hash is `named`, and the
/// record; the second with what's taken for it, the record there was or a
/// commitment. The registers' part that has the count, as it's left.
fn put_named<C: Ctx, B: Bus<C::V>>(
	c: &mut C,
	bus: &mut B,
	k: &Common<C::V>,
	regs: &[C::V],
	head: &[C::V],
	named: &[C::V],
	[record, was]: [&[C::V]; 2],
) -> [C::V; 4] {
	// (All but the hash's top bit is the place.)
	let top = c.constant(!0 >> 1);
	let highest = c.and(&named[3], &top);
	let place = [&named[0], &named[1], &named[2], &highest];
	let place = place.map(|word| c.checkpoint(word));
	let ([r0, r1], [w0, w1]) = (halves(Some(record)), halves(Some(was)));
	let count = &regs[reg::COUNT];
	put_on_list(c, bus, &k.on, count, [Some(head), Some(&place), r0, r1]);
	let count = after_it(c, k, &k.on, count);
	let second = [gated(c, &k.on, list::kind::WAS)];
	put_on_list(c, bus, &k.on, &count, [Some(&second), w0, w1, None]);
	let count = after_it(c, k, &k.on, &count);
	counted(c, regs, &count)
}

/// A row of `kind`, written once.
fn row<C: Ctx, B: Bus<C::V>>((kind, to): (Kind, To), c: &mut C, bus: &mut B, start: &[u32; 8]) {
	match kind {
		Kind::Head => head(c, bus, to, start),
		Kind::Signer => signer(c, bus),
		Kind::Input => input(c, bus, to),
		Kind::Output => output(c, bus, to),
		Kind::Commit => commit(c, bus),
		Kind::Reveal => reveal(c, bus),
		Kind::Update => update(c, bus),
		Kind::Policy => policies::policy(c, bus, start),
		Kind::Covered => policies::covered(c, bus),
	}
}

/// The words of `network`'s start: what a transaction's parts are hashed
/// from.
fn start(network: &Network) -> [u32; 8] {
	words(&domain::hash(Domain::Transaction, &[&network.nonce]))
}

/// The circuit of the table of `kind`, on `network`, what its items do going
/// `to` one or the other. Allocates: made once.
pub fn circuit(kind: Kind, to: To, network: &Network) -> Circuit {
	let mut symbolic = Symbolic::new();
	let mut bus = Gathered::default();
	row((kind, to), &mut symbolic, &mut bus, &start(network));
	bus.put(&mut symbolic);
	symbolic.finish(0, 0)
}

/// A hash as eight words, the lowest byte of each first.
fn words(hash: &Hash) -> [u32; 8] {
	std::array::from_fn(|at| u32::from_le_bytes(std::array::from_fn(|i| hash[4 * at + i])))
}

/// `value` as `N` words, the lowest first.
pub(crate) fn wide<const N: usize>(value: u128) -> [u32; N] {
	std::array::from_fn(|at| (value >> (32 * at)) as u32)
}

/// `bytes` as words, the lowest byte of each first, with nothing after
/// them.
pub(crate) fn block_of(bytes: &[u8]) -> [u32; 16] {
	let mut block = [0u8; 64];
	block[..bytes.len()].copy_from_slice(bytes);
	std::array::from_fn(|at| u32::from_le_bytes(std::array::from_fn(|i| block[4 * at + i])))
}

/// The registers' words, with the item's `number`.
pub(crate) fn register_words(number: u32, registers: &Registers) -> [u32; reg::WORDS] {
	let mut regs = [0; reg::WORDS];
	regs[reg::NUMBER] = number;
	regs[reg::LAST] = code(registers.last);
	regs[reg::ID..][..8].copy_from_slice(&words(&registers.id));
	regs[reg::BODY..][..8].copy_from_slice(&words(&registers.body));
	regs[reg::KEY..][..8].copy_from_slice(&words(&registers.key));
	regs[reg::FIRST..][..2].copy_from_slice(&wide::<2>(registers.first.into()));
	regs[reg::HEIGHT] = registers.height;
	regs[reg::COUNT] = registers.count;
	regs[reg::BELOW..][..2].copy_from_slice(&wide::<2>(registers.below.into()));
	regs[reg::NEXT..][..2].copy_from_slice(&wide::<2>(registers.next.into()));
	regs[reg::SPENT..][..4].copy_from_slice(&wide::<4>(registers.spent));
	regs[reg::MADE..][..4].copy_from_slice(&wide::<4>(registers.made));
	regs
}

fn element(words: &[u32]) -> F {
	let whole = words.iter().rev();
	F(whole.fold(0, |whole, word| whole << 32 | u128::from(*word)))
}

/// The list that says `registers` are as the item numbered `number` finds
/// them, as it is on the bus: for whatever begins and ends a block's items.
pub fn said(number: u32, registers: &Registers) -> [F; 12] {
	let regs = register_words(number, registers);
	let mut list = [element(&[LOGIC]); 12];
	for (own, part) in list[1..].iter_mut().zip(parts(&regs)) {
		*own = element(part);
	}
	list
}

/// A compression of `block`, keyed by `domain`, `len` bytes of it hashed.
pub(crate) fn call(domain: Domain, block: [u32; 16], len: usize) -> Call {
	let mut cv = [0; 8];
	cv[0] = domain as u32;
	Call {
		cv,
		block,
		len: len as u32,
		flags: ALONE,
		counter: 0,
	}
}

/// A row of `kind`, of the item numbered `number`, found with `before`: the
/// words every kind has.
fn begin(kind: Kind, number: u32, before: &Registers) -> [u32; at::MOST] {
	let mut free = [0; at::MOST];
	free[at::ON] = !0;
	free[at::IN..][..reg::WORDS].copy_from_slice(&register_words(number, before));
	let this = match kind {
		Kind::Head => Last::Head,
		Kind::Signer | Kind::Input | Kind::Update | Kind::Policy => Last::Signer,
		Kind::Output | Kind::Commit | Kind::Reveal | Kind::Covered => Last::Output,
	};
	free[at::AFTER] = number.wrapping_add(1);
	free[at::AFTER + 1] = code(this);
	free
}

/// The rows of a block's items, as they're gathered: a table for each kind.
#[derive(Clone, Debug)]
pub struct Items {
	network: Network,
	start: [u32; 8],
	/// Where what they do goes.
	to: To,
	/// The items so far, of all kinds: the next one's number.
	number: u32,
	/// For each kind, the words the prover gives of each row.
	rows: [Vec<[u32; at::MOST]>; ALL],
	/// For each kind, the fewest rows the table is to have, as a power of
	/// two.
	least: [usize; ALL],
}

impl Items {
	/// Room for `room` items of each kind, by [`Kind`]'s order, on
	/// `network`. Allocates: made once.
	pub fn with_room(network: &Network, room: [usize; ALL]) -> Self {
		Self {
			network: *network,
			start: start(network),
			to: To::State,
			number: 0,
			rows: room.map(Vec::with_capacity),
			least: [0; ALL],
		}
	}

	/// None, and no fewest rows: the room is kept.
	pub fn clear(&mut self) {
		self.clear_from(self.to, 0);
	}

	/// The same, the next item numbered `number`: for a part of a block,
	/// after the items of those before. What they do goes `to` the state or
	/// onto a list.
	pub fn clear_from(&mut self, to: To, number: u32) {
		(self.to, self.number) = (to, number);
		for rows in &mut self.rows {
			rows.clear();
		}
		self.least = [0; ALL];
	}

	/// How many items there have been: the next one's number.
	pub fn number(&self) -> u32 {
		self.number
	}

	/// How many rows of `kind` are in use.
	pub fn len(&self, kind: Kind) -> usize {
		self.rows[kind as usize].len()
	}

	/// Whether there are no items.
	pub fn is_empty(&self) -> bool {
		self.rows.iter().all(Vec::is_empty)
	}

	/// Puts `row` with those of `kind`, and the item's number is taken.
	fn put(&mut self, kind: Kind, row: [u32; at::MOST]) {
		self.rows[kind as usize].push(row);
		self.number += 1;
	}

	fn room(&self, kind: Kind) {
		let either = KINDS.contains(&kind);
		assert!(
			either || self.to == To::List,
			"what goes only onto a list, to the state"
		);
		let rows = &self.rows[kind as usize];
		assert!(
			rows.len() < rows.capacity(),
			"more items of a kind than there's room for"
		);
	}

	/// A head, which says the ID is `id`, from `registers`, which it leaves
	/// as it does ([`Registers::head`]). If it's refused, nothing changes.
	pub fn head(&mut self, registers: &mut Registers, id: &Hash) -> Result<(), Broken> {
		self.room(Kind::Head);
		let before = *registers;
		registers.head(&self.network, id)?;
		let row = head_row(self.number, &before, id);
		self.put(Kind::Head, row);
		Ok(())
	}

	/// A signer with `key`. What's to be signed for it, as
	/// [`Registers::signer`].
	pub fn signer(
		&mut self,
		registers: &mut Registers,
		key: &Address,
		asked: &mut Compressions,
	) -> Result<(Address, Hash), Broken> {
		self.room(Kind::Signer);
		let before = *registers;
		let signed = registers.signer(key)?;
		let row = signer_row(self.number, &before, key, asked);
		self.put(Kind::Signer, row);
		Ok(signed)
	}

	/// An input, as [`Registers::input`].
	pub fn input(
		&mut self,
		registers: &mut Registers,
		input: &Input,
		asked: &mut Compressions,
	) -> Result<Change, Broken> {
		self.room(Kind::Input);
		let before = *registers;
		let change = registers.input(input)?;
		let row = input_row(self.number, &before, input, asked);
		self.put(Kind::Input, row);
		Ok(change)
	}

	/// An output, as [`Registers::output`].
	pub fn output(
		&mut self,
		registers: &mut Registers,
		output: &Output,
		asked: &mut Compressions,
	) -> Result<Change, Broken> {
		self.room(Kind::Output);
		let before = *registers;
		let change = registers.output(output)?;
		let row = output_row(self.number, &before, output, asked);
		self.put(Kind::Output, row);
		Ok(change)
	}

	/// A commit, as [`Registers::committing`].
	pub fn committing(
		&mut self,
		registers: &mut Registers,
		commitment: &Hash,
		asked: &mut Compressions,
	) -> Result<(), Broken> {
		self.room(Kind::Commit);
		let before = *registers;
		registers.committing(commitment)?;
		let row = commit_row(self.number, &before, commitment, asked);
		self.put(Kind::Commit, row);
		Ok(())
	}

	/// A reveal of the commitment of the block at `height`, as
	/// [`Registers::revealing`].
	pub fn revealing(
		&mut self,
		registers: &mut Registers,
		(record, salt, height): (&Record, &Hash, u32),
		asked: &mut Compressions,
	) -> Result<Named, Broken> {
		self.room(Kind::Reveal);
		let before = *registers;
		let named = registers.revealing(record, salt, height)?;
		let row = reveal_row(self.number, &before, (record, salt, height), asked);
		self.put(Kind::Reveal, row);
		Ok(named)
	}

	/// An update, as [`Registers::update`].
	pub fn update(
		&mut self,
		registers: &mut Registers,
		record: &Record,
		was: &Record,
		asked: &mut Compressions,
	) -> Result<Named, Broken> {
		self.room(Kind::Update);
		let before = *registers;
		let named = registers.update(record, was)?;
		let row = update_row(self.number, &before, record, was, asked);
		self.put(Kind::Update, row);
		Ok(named)
	}

	/// Has the coin that the last item of `kind` spends, an input or a policy, be
	/// climbed from ([`crate::coin_climb`]): so its list has a block more.
	pub fn climbs(&mut self, kind: Kind) {
		let at = match kind {
			Kind::Input => at::input::CLIMBS,
			Kind::Policy => policies::at::CLIMBS,
			_ => unreachable!("an item that spends nothing"),
		};
		let row = self.rows[kind as usize].last_mut();
		row.expect("an item of the kind")[at] = !0;
	}

	/// Has the table of `kind` be of `2^log_rows` rows at the least.
	pub fn at_least(&mut self, kind: Kind, log_rows: usize) {
		self.least[kind as usize] = log_rows;
	}

	/// How many rows the table of `kind` has, as a power of two: with rows
	/// that aren't in use to fill it out.
	pub fn log_rows(&self, kind: Kind) -> usize {
		let rows = self.rows[kind as usize].len();
		let needed = rows.next_power_of_two().trailing_zeros() as usize;
		needed.max(self.least[kind as usize])
	}

	/// Into `out`, the rows of the table of `kind`, of the circuit
	/// `circuit` is ([`circuit`]): of `2^log_rows` rows.
	pub fn rows(&self, kind: Kind, circuit: &Circuit, out: &mut [u32]) {
		let cols = 1usize << circuit.log_cols;
		let count = 1usize << self.log_rows(kind);
		assert!(out.len() == cols * count, "rows of another number");
		let (rows, free) = (&self.rows[kind as usize], free_of(kind));
		let idle = [0; at::MOST];
		par::chunks(out, cols, cols << 4, |from, part| {
			for (at, place) in part.chunks_exact_mut(cols).enumerate() {
				let own = rows.get(from / cols + at).unwrap_or(&idle);
				let mut concrete = Concrete::new(place, &own[..free], &idle, &[], &[]);
				row((kind, self.to), &mut concrete, &mut Silent, &self.start);
				concrete.finish();
			}
		});
	}
}

/// A head's row, as its circuit has it, whether or not it keeps the rules.
fn head_row(number: u32, before: &Registers, id: &Hash) -> [u32; at::MOST] {
	let mut free = begin(Kind::Head, number, before);
	free[at::head::ID..][..8].copy_from_slice(&words(id));
	free
}

/// A signer's.
fn signer_row(
	number: u32,
	before: &Registers,
	key: &Address,
	asked: &mut Compressions,
) -> [u32; at::MOST] {
	use at::signer::*;
	let mut free = begin(Kind::Signer, number, before);
	let mut bytes = [0; 64];
	bytes[..32].copy_from_slice(&before.body);
	bytes[32..].copy_from_slice(key);
	let body = asked.push(call(Domain::Signer, block_of(&bytes), 64));
	free[KEY..][..8].copy_from_slice(&words(key));
	free[BODY..][..8].copy_from_slice(&body);
	free
}

/// An input's.
fn input_row(
	number: u32,
	before: &Registers,
	input: &Input,
	asked: &mut Compressions,
) -> [u32; at::MOST] {
	use at::input::*;
	let mut free = begin(Kind::Input, number, before);
	let below = before.below.wrapping_sub(input.position).wrapping_sub(1);
	free[POSITION..][..2].copy_from_slice(&wide::<2>(input.position.into()));
	free[VALUE..][..2].copy_from_slice(&wide::<2>(input.value.into()));
	free[MEMO..][..4].copy_from_slice(&memo_words(input));
	free[BELOW..][..2].copy_from_slice(&wide::<2>(below.into()));
	let from = (&before.key, &before.body, before.spent);
	spent_words(&mut free, [LEAF, BODY, SPENT], from, input, asked);
	free
}

/// The words of the memo of what `input` spends.
fn memo_words(input: &Input) -> [u32; MEMO / 4] {
	let (words, _) = input.memo.as_chunks();
	std::array::from_fn(|at| u32::from_le_bytes(words[at]))
}

/// Into `free`, what spending `input` comes to, of `key`, after `body` and so
/// much spent: its leaf, the body after it and what's spent then, each at its
/// place of the three.
fn spent_words(
	free: &mut [u32; at::MOST],
	[leaf_at, body_at, spent_at]: [usize; 3],
	(key, body, spent): (&Address, &Hash, u128),
	input: &Input,
	asked: &mut Compressions,
) {
	let output = crate::transaction::output(key, input.value, &input.memo);
	let leaf = asked.push(call(Domain::Output, block_of(&output), OUTPUT));
	let mut bytes = [0; 32 + INPUT];
	bytes[..32].copy_from_slice(body);
	bytes[32..].copy_from_slice(&input.to_bytes());
	let body = asked.push(call(Domain::Input, block_of(&bytes), bytes.len()));
	free[leaf_at..][..8].copy_from_slice(&leaf);
	free[body_at..][..8].copy_from_slice(&body);
	let spent = spent.wrapping_add(input.value.into());
	free[spent_at..][..4].copy_from_slice(&wide::<4>(spent));
}

/// An output's.
fn output_row(
	number: u32,
	before: &Registers,
	output: &Output,
	asked: &mut Compressions,
) -> [u32; at::MOST] {
	let mut free = begin(Kind::Output, number, before);
	put_words(&mut free, before, output, asked);
	free
}

/// Into `free`, the words of `output`, made after `before`, where
/// [`at::output`] has them.
fn put_words(
	free: &mut [u32; at::MOST],
	before: &Registers,
	output: &Output,
	asked: &mut Compressions,
) {
	use at::output::*;
	let leaf = asked.push(call(Domain::Output, block_of(output), OUTPUT));
	let mut bytes = [0; 64];
	bytes[..32].copy_from_slice(&before.body);
	bytes[32..].copy_from_slice(&bytes_of(&leaf));
	let body = asked.push(call(Domain::NewOutput, block_of(&bytes), 64));
	let value = crate::transaction::value(output);
	let block = block_of(output);
	free[ADDRESS..][..8 + PAID].copy_from_slice(&block[..8 + PAID]);
	free[LESS..][..2].copy_from_slice(&wide::<2>(value.wrapping_sub(1).into()));
	free[LEAF..][..8].copy_from_slice(&leaf);
	free[BODY..][..8].copy_from_slice(&body);
	free[NEXT..][..2].copy_from_slice(&wide::<2>(before.next.wrapping_add(1).into()));
	let made = before.made.wrapping_add(value.into());
	free[MADE..][..4].copy_from_slice(&wide::<4>(made));
}

/// A hash as bytes.
pub(crate) fn bytes_of(words: &[u32; 8]) -> Hash {
	std::array::from_fn(|at| words[at / 4].to_le_bytes()[at % 4])
}

/// The two compressions of a hash keyed by `domain` of `bytes`, of more
/// than 64 and at most 128: the first's given, and the hash.
fn two(asked: &mut Compressions, domain: Domain, bytes: &[u8]) -> [[u32; 8]; 2] {
	let mut cv = [0; 8];
	cv[0] = domain as u32;
	let (first, second) = bytes.split_at(64);
	let half = asked.push(Call {
		cv,
		block: block_of(first),
		len: 64,
		flags: FIRST,
		counter: 0,
	});
	let whole = asked.push(Call {
		cv: half,
		block: block_of(second),
		len: second.len() as u32,
		flags: LAST,
		counter: 0,
	});
	[half, whole]
}

/// The words of `record` a row has, and the hashes of it it asks for:
/// the name's, the record's first block's and the record's.
fn record_words(record: &Record, asked: &mut Compressions) -> ([u32; 32], [[u32; 8]; 3]) {
	let named = asked.push(call(Domain::Name, block_of(record.name.bytes()), 32));
	of_named(record, &named, asked)
}

/// The same, of the name's hash `named`, had already.
fn of_named(
	record: &Record,
	named: &[u32; 8],
	asked: &mut Compressions,
) -> ([u32; 32], [[u32; 8]; 3]) {
	let bytes = record.to_bytes();
	let mut fields = [0; 32];
	for (word, four) in fields.iter_mut().zip(bytes.as_chunks::<4>().0) {
		*word = u32::from_le_bytes(*four);
	}
	let named = *named;
	let mut hashed = [0; 128];
	hashed[..32].copy_from_slice(&bytes_of(&named));
	hashed[32..].copy_from_slice(&bytes[32..]);
	let [half, whole] = two(asked, Domain::Record, &hashed);
	(fields, [named, half, whole])
}

/// A commit's.
fn commit_row(
	number: u32,
	before: &Registers,
	commitment: &Hash,
	asked: &mut Compressions,
) -> [u32; at::MOST] {
	use at::commit::*;
	let mut free = begin(Kind::Commit, number, before);
	let mut bytes = [0; 64];
	bytes[..32].copy_from_slice(&before.body);
	bytes[32..].copy_from_slice(commitment);
	let body = asked.push(call(Domain::Committed, block_of(&bytes), 64));
	free[COMMITMENT..][..8].copy_from_slice(&words(commitment));
	free[BODY..][..8].copy_from_slice(&body);
	free
}

/// A reveal's, of the commitment of the block at `at`.
fn reveal_row(
	number: u32,
	before: &Registers,
	(record, salt, at): (&Record, &Hash, u32),
	asked: &mut Compressions,
) -> [u32; at::MOST] {
	use at::reveal::*;
	let mut free = begin(Kind::Reveal, number, before);
	let (fields, [named, half, whole]) = record_words(record, asked);
	let mut bytes = [0; 64];
	bytes[..32].copy_from_slice(salt);
	bytes[32..].copy_from_slice(&bytes_of(&whole));
	let commitment = asked.push(call(Domain::NameCommit, block_of(&bytes), 64));
	let mut hashed = [0; 68];
	hashed[..32].copy_from_slice(&before.body);
	hashed[32..64].copy_from_slice(&bytes_of(&commitment));
	hashed[64..].copy_from_slice(&at.to_le_bytes());
	let [body_half, body] = two(asked, Domain::Revealed, &hashed);
	free[NAME..][..32].copy_from_slice(&fields);
	free[SALT..][..8].copy_from_slice(&words(salt));
	free[AT] = at;
	for (place, hash) in [
		(NAMED, named),
		(HALF, half),
		(RECORD, whole),
		(COMMITMENT, commitment),
		(BODY_HALF, body_half),
		(BODY, body),
	] {
		free[place..][..8].copy_from_slice(&hash);
	}
	free
}

/// An update's.
fn update_row(
	number: u32,
	before: &Registers,
	record: &Record,
	was: &Record,
	asked: &mut Compressions,
) -> [u32; at::MOST] {
	use at::update::*;
	let mut free = begin(Kind::Update, number, before);
	let (fields, [named, half, whole]) = record_words(record, asked);
	let was = Record {
		name: record.name,
		owner: before.key,
		..*was
	};
	// Of the same name: its hash is had.
	let (was_fields, [_, was_half, was_whole]) = of_named(&was, &named, asked);
	let mut bytes = [0; 64];
	bytes[..32].copy_from_slice(&before.body);
	bytes[32..].copy_from_slice(&bytes_of(&whole));
	let body = asked.push(call(Domain::Updated, block_of(&bytes), 64));
	free[NAME..][..32].copy_from_slice(&fields);
	free[WAS_VALUE..][..16].copy_from_slice(&was_fields[16..]);
	for (place, hash) in [
		(NAMED, named),
		(HALF, half),
		(RECORD, whole),
		(WAS_HALF, was_half),
		(WAS, was_whole),
		(BODY, body),
	] {
		free[place..][..8].copy_from_slice(&hash);
	}
	free
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::argument::{Proof, Prover, Stated, Verifier};
	use crate::circuit::{Source, Sum, Table, balanced};
	use crate::coins::COIN;
	use crate::commit::Params;
	use crate::compression;
	use crate::name;
	use crate::network::DEV;
	use crate::test_support::{FuzzRng, allocations_during};
	use crate::transaction::{Draft, Signed, Transaction, output};
	use crate::transcript::Transcript;
	use std::collections::BTreeMap;
	use std::sync::OnceLock;

	/// The tables' circuits, by kind, what they do going to the state if it can;
	/// and the compression table's.
	fn circuits() -> &'static [Circuit; ALL + 1] {
		static CIRCUITS: OnceLock<[Circuit; ALL + 1]> = OnceLock::new();
		CIRCUITS.get_or_init(|| {
			let kinds = KINDS.iter().chain(&NAMED_KINDS).chain(&POLICY_KINDS);
			let mut all: Vec<Circuit> = kinds.map(|kind| circuit(*kind, To::State, &DEV)).collect();
			all.push(compression::circuit());
			all.try_into().unwrap()
		})
	}

	/// The compression table's.
	fn hashing() -> &'static Circuit {
		&circuits()[ALL]
	}

	fn of(kind: Kind) -> &'static Circuit {
		&circuits()[kind as usize]
	}

	fn table<'a>(circuit: &'a Circuit, words: &'a [u32]) -> Table<'a> {
		Table {
			circuit,
			words,
			program: &[],
			public: &[],
		}
	}

	// Keys whose halves differ, as a real key's do.
	const A: Address = *b"one key, its halves not the same";
	const B: Address = *b"and another key, of other halves";

	type Unspent = BTreeMap<u64, Output>;

	fn paid(address: &Address, value: u64) -> Output {
		output(address, value, &[9; 16])
	}

	fn unspent() -> Unspent {
		[(3, paid(&A, 100)), (5, paid(&A, 200)), (8, paid(&B, 300))].into()
	}

	fn spend(unspent: &Unspent, positions: &[u64], outputs: &[Output]) -> Draft {
		let inputs: Vec<_> = positions
			.iter()
			.map(|p| {
				(
					*crate::transaction::address(&unspent[p]),
					Input::of(*p, &unspent[p]),
				)
			})
			.collect();
		Draft::new(&inputs, outputs).unwrap()
	}

	fn signed(draft: &Draft) -> Signed<'_> {
		Signed::without_checking(Transaction::read(draft.as_bytes()).unwrap())
	}

	/// Two payments, one with two signers, and the reward: a block at the
	/// height one.
	fn block() -> Vec<Draft> {
		let unspent = unspent();
		let first = spend(&unspent, &[3, 8], &[paid(&B, 50), paid(&A, 240)]);
		let second = spend(&unspent, &[5], &[paid(&B, 195)]);
		let reward = Draft::new(&[], &[paid(&A, 115 + 1500 * COIN)]).unwrap();
		vec![first, second, reward]
	}

	/// A block's items, gathered: what they asked, and the registers each
	/// found and left.
	struct Run {
		items: Items,
		asked: Compressions,
		signed: Vec<(Address, Hash)>,
		changes: Vec<Change>,
		steps: Vec<(Kind, Registers, Registers)>,
		begin: Registers,
		end: Registers,
	}

	fn run(drafts: &[Draft]) -> Run {
		let begin = Registers::begin(1, 20).unwrap();
		let mut run = Run {
			items: Items::with_room(&DEV, [8, 8, 16, 64, 0, 0, 0, 0, 0]),
			asked: Compressions::with_room(256),
			signed: Vec::new(),
			changes: Vec::new(),
			steps: Vec::new(),
			begin,
			end: begin,
		};
		let mut registers = begin;
		for draft in drafts {
			let transaction = signed(draft).transaction();
			let before = registers;
			let id = transaction.commitment(&DEV);
			run.items.head(&mut registers, &id).unwrap();
			run.steps.push((Kind::Head, before, registers));
			for (key, inputs) in transaction.signers() {
				let before = registers;
				let signed = run.items.signer(&mut registers, key, &mut run.asked);
				run.signed.push(signed.unwrap());
				run.steps.push((Kind::Signer, before, registers));
				for input in inputs {
					let before = registers;
					let input = Input::from_bytes(input);
					let change = run.items.input(&mut registers, &input, &mut run.asked);
					run.changes.push(change.unwrap());
					run.steps.push((Kind::Input, before, registers));
				}
			}
			for output in transaction.outputs() {
				let before = registers;
				let change = run.items.output(&mut registers, output, &mut run.asked);
				run.changes.push(change.unwrap());
				run.steps.push((Kind::Output, before, registers));
			}
		}
		run.end = registers;
		run
	}

	fn rows_of(items: &Items, kind: Kind) -> Vec<u32> {
		let mut words = vec![0; (1 << of(kind).log_cols) << items.log_rows(kind)];
		items.rows(kind, of(kind), &mut words);
		words
	}

	fn hashed(asked: &Compressions) -> Vec<u32> {
		let hashing = hashing();
		let mut words = vec![0; (1 << hashing.log_cols) << asked.log_rows()];
		asked.rows(hashing, &mut words);
		words
	}

	/// A row's words, made alone into a table of one row.
	fn made(kind: Kind, free: &[u32; at::MOST]) -> Vec<u32> {
		let mut words = vec![0; 1 << of(kind).log_cols];
		let mut concrete =
			Concrete::new(&mut words, &free[..free_of(kind)], &[0; at::MOST], &[], &[]);
		row((kind, To::State), &mut concrete, &mut Silent, &start(&DEV));
		concrete.finish();
		words
	}

	/// The lists row `row` sends and receives, all zeros or not.
	fn lists(table: &Table, row: usize) -> Vec<Vec<F>> {
		let word = table.at(row);
		let circuit = table.circuit;
		let all = circuit.sends.iter().chain(&circuit.receives);
		all.map(|list| list.iter().map(|sum| sum.value(word)).collect())
			.collect()
	}

	const LOGIC_PARTS: [usize; 12] = [1, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4];
	const SIGNED_PARTS: [usize; 5] = [1, 4, 4, 4, 4];
	const CHANGE_PARTS: [usize; 6] = [3, 0, 4, 4, 4, 4];

	/// A table that begins and ends the items, and stands for the tables of
	/// signatures and changes: its first row sends the first registers and
	/// receives the last, and each row receives a signer's list and a
	/// change's.
	fn ends() -> Circuit {
		let mut symbolic = Symbolic::new();
		let first = symbolic.free();
		for _ in 1..122 {
			symbolic.free();
		}
		let mut at = symbolic.place(&first);
		let mut layout = |sizes: &[usize]| -> Vec<Sum> {
			let list = sizes.iter().map(|count| {
				if *count == 0 {
					return Sum::constant(F::ZERO);
				}
				let sum = Sum::of(Source::Row, at, *count);
				at += count;
				sum
			});
			list.collect()
		};
		let (begins, ends) = (layout(&LOGIC_PARTS), layout(&LOGIC_PARTS));
		let (signed, changed) = (layout(&SIGNED_PARTS), layout(&CHANGE_PARTS));
		symbolic.send(begins);
		symbolic.receive(ends);
		symbolic.receive(signed);
		symbolic.receive(changed);
		symbolic.finish(0, 0)
	}

	/// Its rows: the registers from `begin` to `end`, with the number the
	/// last has; and those signed and changed.
	fn ending(
		begin: &Registers,
		(number, end): (u32, &Registers),
		signed: &[(Address, Hash)],
		changes: &[Change],
	) -> Vec<u32> {
		let cols = 1usize << ends().log_cols;
		let count = signed.len().max(changes.len()).next_power_of_two();
		let mut words = vec![0u32; cols * count];
		words[0] = LOGIC;
		words[1..43].copy_from_slice(&register_words(0, begin));
		words[43] = LOGIC;
		words[44..86].copy_from_slice(&register_words(number, end));
		for (row, (key, id)) in words.chunks_exact_mut(cols).zip(signed) {
			row[86] = SIGNED;
			row[87..95].copy_from_slice(&words_of(key));
			row[95..103].copy_from_slice(&words_of(id));
		}
		for (row, change) in words.chunks_exact_mut(cols).zip(changes) {
			let position = wide::<2>(change.position.into());
			row[103..106].copy_from_slice(&[CHANGE, position[0], position[1]]);
			row[106..114].copy_from_slice(&words_of(&change.before));
			row[114..122].copy_from_slice(&words_of(&change.after));
		}
		words
	}

	fn words_of(hash: &Hash) -> [u32; 8] {
		super::words(hash)
	}

	#[test]
	fn the_circuits() {
		let shapes = KINDS.map(|kind| {
			let circuit = of(kind);
			assert!(circuit.muls.is_empty() && circuit.public_sends.is_empty());
			assert_eq!(circuit.program_cols, 0);
			(
				circuit.log_cols,
				circuit.constraints.len(),
				circuit.sends.len(),
				circuit.receives.len(),
			)
		});
		assert_eq!(
			shapes,
			[(6, 74, 1, 1), (7, 75, 3, 1), (7, 135, 4, 1), (7, 131, 4, 1)]
		);
	}

	#[test]
	fn the_rows_are_the_logics_steps() {
		// A block's items gathered come to what its logic does, and each
		// row holds: it receives the registers as the item before left them
		// and sends them as it leaves them.
		let drafts = block();
		let run = run(&drafts);
		let mut logic = Registers::begin(1, 20).unwrap();
		for draft in &drafts {
			logic.paying(&DEV, &signed(draft), |_| ()).unwrap();
		}
		assert_eq!(run.end, logic);
		assert_eq!(run.end.end(), Ok(24));
		assert_eq!(run.items.number() as usize, run.steps.len());
		let thread = super::element(&[LOGIC]);
		for kind in KINDS {
			let words = rows_of(&run.items, kind);
			let table = table(of(kind), &words);
			assert_eq!(table.broken(), None, "{kind:?}");
			let (sent, received) = table.traffic();
			let logic = |lists: Vec<Vec<F>>| -> Vec<Vec<F>> {
				lists.into_iter().filter(|list| list[0] == thread).collect()
			};
			let steps = run
				.steps
				.iter()
				.enumerate()
				.filter(|(_, step)| step.0 == kind);
			let (before, after): (Vec<_>, Vec<_>) = steps
				.map(|(number, (_, before, after))| {
					let number = number as u32;
					(
						said(number, before).to_vec(),
						said(number + 1, after).to_vec(),
					)
				})
				.unzip();
			assert_eq!(logic(received), before, "{kind:?}");
			assert_eq!(logic(sent), after, "{kind:?}");
			assert_eq!(run.items.len(kind), before.len());
		}
	}

	#[test]
	fn asked_and_asking() {
		// With whatever begins and ends the items, asks for its changes and
		// finds its signers, and the table that hashes: what's sent is what's
		// received. And not with the last registers as another item's, a
		// signer other than they are, a change other than it is, the first
		// position or the next another, or a hash said to give what it doesn't.
		let run = run(&block());
		let ends = ends();
		let number = run.items.number();
		let rows: Vec<Vec<u32>> = KINDS
			.iter()
			.map(|kind| rows_of(&run.items, *kind))
			.collect();
		let tables = |ending: &[u32], done: &[u32]| {
			let mut all = vec![table(&ends, ending), table(hashing(), done)];
			all.extend(
				KINDS
					.iter()
					.zip(&rows)
					.map(|(kind, words)| table(of(*kind), words)),
			);
			balanced(&all)
		};
		let done = hashed(&run.asked);
		let ending = ending(&run.begin, (number, &run.end), &run.signed, &run.changes);
		assert!(tables(&ending, &done));
		let short = super::tests::ending(
			&run.begin,
			(number - 1, &run.end),
			&run.signed,
			&run.changes,
		);
		assert!(!tables(&short, &done));
		let mut signed = run.signed.clone();
		signed[1].0[0] ^= 1;
		let other = super::tests::ending(&run.begin, (number, &run.end), &signed, &run.changes);
		assert!(!tables(&other, &done));
		let mut changes = run.changes.clone();
		changes[2].after[5] ^= 1;
		let other = super::tests::ending(&run.begin, (number, &run.end), &run.signed, &changes);
		assert!(!tables(&other, &done));
		for of in [
			(|r: &mut Registers| &mut r.first) as fn(&mut Registers) -> &mut u64,
			|r| &mut r.next,
			|r| &mut r.below,
		] {
			let mut begin = run.begin;
			*of(&mut begin) += 1;
			let other = super::tests::ending(&begin, (number, &run.end), &run.signed, &run.changes);
			assert!(!tables(&other, &done));
		}
		let mut calls = run.asked.calls().to_vec();
		calls[3].block[2] ^= 1;
		let mut wrong = Compressions::with_room(calls.len());
		for call in calls {
			wrong.push(call);
		}
		assert!(!tables(&ending, &hashed(&wrong)));
	}

	#[test]
	fn numbers_of_more_than_a_word() {
		// What's carried from one word to the next: values whose lower words
		// carry out of their highest bit, positions past a word.
		let first = (1 << 32) + 5;
		let mut items = Items::with_room(&DEV, [1, 1, 1, 3, 0, 0, 0, 0, 0]);
		let mut asked = Compressions::with_room(9);
		let mut registers = Registers::begin(1, first).unwrap();
		items.head(&mut registers, &[7; 32]).unwrap();
		items.signer(&mut registers, &A, &mut asked).unwrap();
		let input = Input {
			position: 0xffff_ffff,
			value: 0xffff_ffff_8000_0000,
			memo: [4; 16],
		};
		items.input(&mut registers, &input, &mut asked).unwrap();
		for value in [0x8000_0000, 0x8000_0000, 1 << 32] {
			items
				.output(&mut registers, &paid(&B, value), &mut asked)
				.unwrap();
		}
		assert_eq!((registers.made, registers.next), (2 << 32, first + 3));
		for kind in KINDS {
			let words = rows_of(&items, kind);
			assert_eq!(table(of(kind), &words).broken(), None, "{kind:?}");
		}
	}

	/// The next position crosses a word as outputs are made: 2^32 - 2, then
	/// three outputs. Its low word carries into its high one, and so do the
	/// positions of the leaves the outputs are put at. (At full blocks
	/// that's about 120 years in; the chain's last block is near 2^41.)
	#[test]
	fn a_next_position_crossing_a_word() {
		let first = (1 << 32) - 2;
		let mut items = Items::with_room(&DEV, [1, 1, 1, 3, 0, 0, 0, 0, 0]);
		let mut asked = Compressions::with_room(9);
		let mut registers = Registers::begin(1, first).unwrap();
		items.head(&mut registers, &[7; 32]).unwrap();
		items.signer(&mut registers, &A, &mut asked).unwrap();
		let input = Input {
			position: first - 1,
			value: 3,
			memo: [4; 16],
		};
		items.input(&mut registers, &input, &mut asked).unwrap();
		for _ in 0..3 {
			items
				.output(&mut registers, &paid(&B, 1), &mut asked)
				.unwrap();
		}
		assert_eq!(registers.next, (1 << 32) + 1);
		for kind in KINDS {
			let words = rows_of(&items, kind);
			assert_eq!(table(of(kind), &words).broken(), None, "{kind:?}");
		}
	}

	#[test]
	fn what_is_refused_changes_nothing() {
		let mut items = Items::with_room(&DEV, [2, 2, 2, 2, 0, 0, 0, 0, 0]);
		let mut asked = Compressions::with_room(8);
		let mut registers = Registers::begin(1, 20).unwrap();
		let input = Input {
			position: 3,
			value: 1,
			memo: [4; 16],
		};
		let unchanged =
			|items: &mut Items, registers: &mut Registers, broken: Result<(), Broken>| {
				let was = (
					*registers,
					items.number(),
					KINDS.map(|kind| items.len(kind)),
				);
				assert!(broken.is_err());
				assert_eq!(
					was,
					(
						*registers,
						items.number(),
						KINDS.map(|kind| items.len(kind))
					)
				);
			};
		let broken = items.input(&mut registers, &input, &mut asked).map(|_| ());
		unchanged(&mut items, &mut registers, broken);
		let broken = items.signer(&mut registers, &A, &mut asked).map(|_| ());
		unchanged(&mut items, &mut registers, broken);
		items.head(&mut registers, &[7; 32]).unwrap();
		let broken = items.input(&mut registers, &input, &mut asked).map(|_| ());
		unchanged(&mut items, &mut registers, broken);
		let broken = items
			.output(&mut registers, &paid(&A, 0), &mut asked)
			.map(|_| ());
		unchanged(&mut items, &mut registers, broken);
		items.signer(&mut registers, &A, &mut asked).unwrap();
		let far = Input {
			position: 20,
			..input
		};
		let broken = items.input(&mut registers, &far, &mut asked).map(|_| ());
		unchanged(&mut items, &mut registers, broken);
		let broken = items.head(&mut registers, &[0; 32]);
		unchanged(&mut items, &mut registers, broken);
		assert_eq!(asked.len(), 1);
		assert!(!items.is_empty());
	}

	#[test]
	fn a_row_that_breaks_a_rule_doesnt_hold() {
		// Rows made as the circuit has them, of items the logic refuses.
		let mut asked = Compressions::with_room(64);
		let begin = Registers::begin(1, 20).unwrap();
		let mut registers = begin;
		registers.head(&DEV, &[7; 32]).unwrap();
		let after_head = registers;
		registers.signer(&A).unwrap();
		let after_signer = registers;
		registers.output(&paid(&A, 5)).unwrap();
		let after_output = registers;
		let input = |position| Input {
			position,
			value: 5,
			memo: [4; 16],
		};
		let holds =
			|kind, free: &[u32; at::MOST]| table(of(kind), &made(kind, free)).broken().is_none();
		// As they're allowed.
		assert!(holds(Kind::Head, &head_row(0, &begin, &[7; 32])));
		assert!(holds(
			Kind::Signer,
			&signer_row(1, &after_head, &A, &mut asked)
		));
		assert!(holds(
			Kind::Input,
			&input_row(2, &after_signer, &input(19), &mut asked)
		));
		assert!(holds(
			Kind::Output,
			&output_row(3, &after_output, &paid(&B, 1), &mut asked)
		));
		// And not.
		assert!(!holds(Kind::Head, &head_row(0, &after_head, &[7; 32])));
		assert!(!holds(
			Kind::Signer,
			&signer_row(1, &after_output, &A, &mut asked)
		));
		assert!(!holds(
			Kind::Input,
			&input_row(2, &after_head, &input(3), &mut asked)
		));
		assert!(!holds(
			Kind::Input,
			&input_row(2, &after_output, &input(3), &mut asked)
		));
		for position in [20, 21, 1 << 47] {
			assert!(!holds(
				Kind::Input,
				&input_row(2, &after_signer, &input(position), &mut asked)
			));
		}
		assert!(!holds(
			Kind::Output,
			&output_row(3, &after_output, &paid(&B, 0), &mut asked)
		));
	}

	fn record(name: &str, owner: Address) -> Record {
		Record {
			name: name::Name::new(name).unwrap(),
			owner,
			value: [5; 32],
			data: [6; 32],
		}
	}

	/// The registers of a block at the height 300 after a signer, `B`; and
	/// after their output.
	fn naming() -> [Registers; 2] {
		let mut registers = Registers::begin(300, 20).unwrap();
		registers.head(&DEV, &[7; 32]).unwrap();
		registers.signer(&B).unwrap();
		let signed = registers;
		registers.output(&paid(&A, 5)).unwrap();
		[signed, registers]
	}

	/// Nothing comes after a policy but the outputs it binds, while there are
	/// some to come: no other item's row holds then.
	#[test]
	fn no_item_comes_before_the_outputs_a_policy_binds() {
		let mut asked = Compressions::with_room(256);
		let [mut signed, mut paid] = naming();
		// (Its parts so far are of the ID it's said to have.)
		for registers in [&mut signed, &mut paid] {
			registers.id = registers.body;
			registers.last = Last::Covered;
		}
		let input = Input {
			position: 3,
			value: 5,
			memo: [4; 16],
		};
		let (was, now) = (record("bob", B), record("bob", A));
		let shown = (&record("alice", A), &[8; 32], 200);
		let asked = &mut asked;
		let rows = [
			(Kind::Head, head_row(4, &paid, &[7; 32])),
			(Kind::Signer, signer_row(4, &paid, &A, asked)),
			(Kind::Input, input_row(4, &signed, &input, asked)),
			(
				Kind::Output,
				output_row(4, &paid, &self::paid(&B, 1), asked),
			),
			(Kind::Commit, commit_row(4, &paid, &[7; 32], asked)),
			(Kind::Reveal, reveal_row(4, &paid, shown, asked)),
			(Kind::Update, update_row(4, &signed, &now, &was, asked)),
		];
		for (kind, free) in rows {
			let words = made(kind, &free);
			assert!(table(of(kind), &words).broken().is_some(), "{kind:?}");
			// With the item before another, it'd hold.
			let mut free = free;
			free[at::IN + reg::LAST] = match kind {
				Kind::Signer => 1,
				Kind::Input | Kind::Update => 2,
				_ => 4,
			};
			let words = made(kind, &free);
			assert_eq!(table(of(kind), &words).broken(), None, "{kind:?}");
		}
	}

	/// An input is held to be below the position that what's spent is to be
	/// below, and a signer puts that back to the block's first.
	#[test]
	fn an_input_is_below_the_position_in_hand() {
		let mut asked = Compressions::with_room(64);
		let mut registers = Registers::begin(1, 20).unwrap();
		registers.head(&DEV, &[7; 32]).unwrap();
		let after_head = Registers {
			below: 10,
			..registers
		};
		registers.signer(&A).unwrap();
		let aged = Registers {
			below: 10,
			..registers
		};
		for (position, held) in [(9, true), (10, false), (19, false)] {
			let input = Input {
				position,
				value: 5,
				memo: [4; 16],
			};
			let words = made(Kind::Input, &input_row(2, &aged, &input, &mut asked));
			let done = table(of(Kind::Input), &words).broken().is_none();
			assert_eq!(done, held, "{position}");
		}
		// What the signer's row leaves is the logic's.
		let mut signed = after_head;
		signed.signer(&A).unwrap();
		assert_eq!(signed.below, 20);
		let words = made(Kind::Signer, &signer_row(1, &after_head, &A, &mut asked));
		let table = table(of(Kind::Signer), &words);
		assert_eq!(table.broken(), None);
		assert!(table.traffic().0.contains(&said(2, &signed).to_vec()));
	}

	/// Whether a row that sends and receives `now` asks and is given the same
	/// as one of `before`, whatever it tells the item after it. If both hold,
	/// what it tells isn't held to what it is: it could be anything.
	pub(super) fn asks_the_same(before: &Traffic, now: &Traffic) -> bool {
		let asks = |(sent, _): &Traffic| -> Vec<Vec<F>> {
			let after = |list: &&Vec<F>| list[0] != element(&[LOGIC]);
			sent.iter().filter(after).cloned().collect()
		};
		before.1 == now.1 && asks(before) == asks(now)
	}

	/// The lists a row sends, and those it receives.
	pub(super) type Traffic = (Vec<Vec<F>>, Vec<Vec<F>>);

	#[test]
	fn nothing_of_a_row_can_be_changed() {
		// A bit of any word the prover gives, changed: the row doesn't hold,
		// or what it asks isn't what it was. So what it leaves for the next
		// is what comes of what it was given: but a head's ID, which is what
		// the prover says until the transaction is whole.
		let run = run(&block());
		let mut rng = FuzzRng::new(5);
		for kind in KINDS {
			let free = run.items.rows[kind as usize][1];
			let words = made(kind, &free);
			let before = table(of(kind), &words).traffic();
			for word in 0..free_of(kind) {
				let mut changed = free;
				changed[word] ^= 1 << rng.below(32);
				let words = made(kind, &changed);
				let changed = table(of(kind), &words);
				let held = changed.broken().is_none();
				let same = held && asks_the_same(&before, &changed.traffic());
				let id = kind == Kind::Head && (at::OWN..at::OWN + 8).contains(&word);
				assert_eq!(same, id, "{kind:?} word {word}");
			}
		}
	}

	#[test]
	fn a_row_not_in_use_says_nothing() {
		let mut run = run(&block());
		for kind in KINDS {
			let used = run.items.len(kind);
			run.items.at_least(kind, run.items.log_rows(kind) + 1);
			let words = rows_of(&run.items, kind);
			let table = table(of(kind), &words);
			assert_eq!(table.broken(), None);
			for row in used..table.rows() {
				assert!(lists(&table, row).iter().flatten().all(|e| *e == F::ZERO));
			}
		}
	}

	#[test]
	fn on_threads_the_rows_are_made() {
		// Rows enough to be divided among the threads: each as made alone.
		crate::par::tests::started();
		let outputs: Vec<Output> = (1..=40).map(|value| paid(&A, value)).collect();
		let run = run(&[Draft::new(&[], &outputs).unwrap()]);
		let words = rows_of(&run.items, Kind::Output);
		let cols = 1 << of(Kind::Output).log_cols;
		for (at, free) in run.items.rows[Kind::Output as usize].iter().enumerate() {
			assert!(words[cols * at..][..cols] == made(Kind::Output, free)[..]);
		}
		assert_eq!(table(of(Kind::Output), &words).broken(), None);
	}

	#[test]
	fn nothing_allocates() {
		let mut items = Items::with_room(&DEV, [1, 1, 1, 1, 0, 0, 0, 0, 0]);
		let mut asked = Compressions::with_room(5);
		let mut words: Vec<Vec<u32>> = KINDS.map(|kind| vec![0; 1 << of(kind).log_cols]).to_vec();
		let input = Input {
			position: 3,
			value: 1,
			memo: [4; 16],
		};
		let n = allocations_during(|| {
			let mut registers = Registers::begin(1, 20).unwrap();
			items.head(&mut registers, &[7; 32]).unwrap();
			items.signer(&mut registers, &A, &mut asked).unwrap();
			items.input(&mut registers, &input, &mut asked).unwrap();
			items
				.output(&mut registers, &paid(&B, 1), &mut asked)
				.unwrap();
			for (kind, words) in KINDS.iter().zip(&mut words) {
				items.rows(*kind, of(*kind), words);
			}
			items.clear();
			asked.clear();
		});
		assert_eq!(n, 0);
		assert!(items.is_empty() && asked.is_empty());
		for (kind, words) in KINDS.iter().zip(&words) {
			assert_eq!(table(of(*kind), words).broken(), None);
		}
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_proven_with_whoever_asks() {
		let run = run(&block());
		let ends = ends();
		let ending = ending(
			&run.begin,
			(run.items.number(), &run.end),
			&run.signed,
			&run.changes,
		);
		let rows: Vec<Vec<u32>> = KINDS
			.iter()
			.map(|kind| rows_of(&run.items, *kind))
			.collect();
		let template = Params {
			variables: 0,
			log_rate: 1,
			arity: 2,
			last: 1,
			join: None,
			queries: 4,
			query_bits: 0,
			round_bits: 0,
		};
		let proven = |done: &[u32]| {
			let mut tables = vec![table(&ends, &ending), table(hashing(), done)];
			tables.extend(
				KINDS
					.iter()
					.zip(&rows)
					.map(|(kind, words)| table(of(*kind), words)),
			);
			let stated: Vec<Stated> = tables.iter().map(Stated::of).collect();
			let mut proof = Proof::shaped(&template, &stated);
			let mut transcript = Transcript::new(b"items");
			Prover::new(&template, &stated).prove(&tables, None, &mut transcript, &mut proof);
			let mut transcript = Transcript::new(b"items");
			Verifier::new(&template, &stated).verify(&stated, None, &proof, &mut transcript)
		};
		let done = hashed(&run.asked);
		assert!(proven(&done));
		let mut wrong = done.clone();
		let cols = 1 << hashing().log_cols;
		let given = hashing().receives[0][7].elements[0].word;
		wrong[cols * (run.asked.len() - 1) + given] ^= 1;
		assert!(!proven(&wrong));
	}

	#[test]
	#[should_panic(expected = "more items of a kind than there's room for")]
	fn more_than_there_is_room_for() {
		let mut items = Items::with_room(&DEV, [1, 0, 0, 0, 0, 0, 0, 0, 0]);
		let mut registers = Registers::begin(1, 20).unwrap();
		items.head(&mut registers, &[1; 32]).unwrap();
		items.head(&mut registers, &[0; 32]).unwrap();
	}

	#[test]
	#[should_panic(expected = "rows of another number")]
	fn rows_of_another_number() {
		let run = run(&block());
		run.items.rows(Kind::Head, of(Kind::Head), &mut [0; 8]);
	}

	/// Ahead of a block: what the rows put on a list, where the payments' would
	/// ask changes of the state.
	mod ahead {
		use super::*;
		use crate::ask::COIN_CLIMB;
		use crate::list::{Climbed, Entry};

		const OF: [Kind; 6] = [
			Kind::Head,
			Kind::Input,
			Kind::Output,
			Kind::Commit,
			Kind::Reveal,
			Kind::Update,
		];

		fn own(kind: Kind) -> &'static Circuit {
			static MADE: OnceLock<[Circuit; ALL]> = OnceLock::new();
			let all = MADE.get_or_init(|| EVERY.map(|kind| circuit(kind, To::List, &DEV)));
			&all[kind as usize]
		}

		fn made(kind: Kind, free: &[u32; at::MOST]) -> Vec<u32> {
			let mut words = vec![0; 1 << own(kind).log_cols];
			let free = &free[..free_of(kind)];
			let mut concrete = Concrete::new(&mut words, free, &[0; at::MOST], &[], &[]);
			row((kind, To::List), &mut concrete, &mut Silent, &start(&DEV));
			concrete.finish();
			words
		}

		fn holds(kind: Kind, free: &[u32; at::MOST]) -> bool {
			table(own(kind), &made(kind, free)).broken().is_none()
		}

		/// A row, the number and the registers it's found with, and those it
		/// leaves; and what it puts on the list.
		struct Of {
			kind: Kind,
			free: [u32; at::MOST],
			before: (u32, Registers),
			after: Registers,
			puts: Entry,
		}

		/// The registers where the transaction before is whole; after a signer,
		/// `B`; and after an output of theirs: ahead of a block, as if in one at
		/// the height 300, with nine blocks on the list.
		fn registers() -> [Registers; 3] {
			let mut whole = Registers::ahead(300, (1 << 32) + 5);
			whole.head(&DEV, &[7; 32]).unwrap();
			(whole.count, whole.spent, whole.made) = (9, (1 << 100) + 3, 1 << 64);
			let mut signed = whole;
			signed.signer(&B).unwrap();
			let mut paid = signed;
			paid.output(&super::paid(&A, 5)).unwrap();
			whole.id = whole.body;
			[whole, signed, paid]
		}

		/// The same, with an input whose lowest levels are climbed.
		fn every_way(asked: &mut Compressions) -> Vec<Of> {
			let mut rows = every(asked);
			// (Which asks for the same hashes again.)
			let mut of = every(&mut Compressions::with_room(64)).remove(1);
			let Entry::Spent { climbed, .. } = &mut of.puts else {
				unreachable!()
			};
			*climbed = Some(Climbed {
				levels: 5,
				nodes: [[0x71; 32], [0x72; 32]],
			});
			of.after.count += 1;
			let mut items = Items::with_room(&DEV, [1; ALL]);
			items.rows[of.kind as usize].push(of.free);
			items.climbs(of.kind);
			of.free = items.rows[of.kind as usize][0];
			rows.push(of);
			rows
		}

		/// A row of each kind that does something, and what it does.
		fn every(asked: &mut Compressions) -> Vec<Of> {
			let [whole, signed, paid] = registers();
			OF.map(|kind| {
				let mut items = Items::with_room(&DEV, [1; ALL]);
				items.clear_from(To::List, 4);
				let before = match kind {
					Kind::Head => whole,
					Kind::Input | Kind::Update => signed,
					_ => paid,
				};
				let mut after = before;
				let registers = &mut after;
				let puts = match kind {
					Kind::Head => {
						items.head(registers, &[8; 32]).unwrap();
						let (spent, made) = registers.settled();
						Entry::End { spent, made }
					}
					Kind::Input => {
						let input = Input {
							position: (1 << 32) + 4,
							value: u64::MAX,
							memo: std::array::from_fn(|at| 16 - at as u8),
						};
						let change = items.input(registers, &input, asked).unwrap();
						assert_eq!(change.position, input.position);
						Entry::Spent {
							position: change.position,
							coin: change.before,
							climbed: None,
						}
					}
					Kind::Output => {
						let output = super::paid(&A, 6);
						let coin = items.output(registers, &output, asked).unwrap().after;
						Entry::Made { coin }
					}
					Kind::Commit => {
						let commitment = *b"what is to be a name, or not yet";
						items.committing(registers, &commitment, asked).unwrap();
						Entry::Committed { commitment }
					}
					Kind::Reveal => {
						let (alice, salt) = (record("alice", A), [8; 32]);
						let shown = (&alice, &salt, 299);
						let named = items.revealing(registers, shown, asked).unwrap();
						Entry::Revealed {
							height: 299,
							commitment: alice.commit(&salt),
							place: named.place,
							record: named.after,
						}
					}
					_ => {
						let (bob, was) = (record("bob", A), record("bob", B));
						let named = items.update(registers, &bob, &was, asked).unwrap();
						Entry::Updated {
							place: named.place,
							was: was.hash(),
							record: bob.hash(),
						}
					}
				};
				after.count += puts.blocks().1 as u32;
				Of {
					kind,
					free: items.rows[kind as usize][0],
					before: (4, before),
					after,
					puts,
				}
			})
			.into_iter()
			.collect()
		}

		/// The lists that say `entry`, the first of its blocks numbered `count`. (Of
		/// a coin that's climbed from, whoever climbs is told, of it alone.)
		fn entered(count: u32, entry: &Entry) -> Vec<Vec<F>> {
			let (mut entry, mut says) = (*entry, ENTRY);
			if let Entry::Spent { climbed, .. } = &mut entry
				&& climbed.take().is_some()
			{
				says = COIN_CLIMB;
			}
			let (blocks, blocks_of) = entry.blocks();
			(count..)
				.zip(&blocks[..blocks_of])
				.map(|(count, block)| {
					let head = std::iter::once(element(&[says, count]));
					let parts = block.as_chunks::<4>().0;
					head.chain(parts.iter().map(|part| element(part))).collect()
				})
				.collect()
		}

		#[test]
		fn the_circuits() {
			let shapes = EVERY.map(|kind| own(kind).log_cols);
			assert_eq!(shapes, [7, 7, 8, 7, 7, 8, 8, 9, 8]);
			// A signer does nothing: theirs is the same.
			let same = |a: &Circuit, b: &Circuit| {
				(a.constraints.len(), a.sends.len(), a.log_cols)
					== (b.constraints.len(), b.sends.len(), b.log_cols)
			};
			assert!(same(own(Kind::Signer), of(Kind::Signer)));
		}

		#[test]
		fn what_an_item_does_goes_on_the_list() {
			// The step is the logic's, and what it changes is put on the list,
			// which the registers it leaves count: nothing is asked of the state.
			let mut asked = Compressions::with_room(64);
			let rows = every_way(&mut asked);
			let done = hashed(&asked);
			let (_, given) = table(hashing(), &done).traffic();
			let mut all = 0;
			for (at, of) in rows.iter().enumerate() {
				let kind = of.kind;
				let words = made(kind, &of.free);
				let table = table(own(kind), &words);
				assert_eq!(table.broken(), None, "{kind:?}");
				let (sent, received) = table.traffic();
				let (number, before) = &of.before;
				assert_eq!(received, [said(*number, before).to_vec()], "{kind:?}");
				let hash = |list: &Vec<F>| list[0].0 as u32 == COMPRESSION;
				let (hashes, rest): (Vec<_>, Vec<_>) = sent.into_iter().partition(hash);
				assert!(hashes.iter().all(|list| given.contains(list)), "{kind:?}");
				all += if at < OF.len() { hashes.len() } else { 0 };
				let mut expected = entered(before.count, &of.puts);
				expected.push(said(number + 1, &of.after).to_vec());
				assert_eq!(rest, expected, "{kind:?}");
			}
			assert_eq!(asked.len(), all);
		}

		#[test]
		fn nothing_of_a_row_can_be_changed() {
			// But for the ID a head says, which is for what comes after it to come
			// to.
			let idle = |kind: Kind, word: usize| {
				kind == Kind::Head && (at::head::ID..at::head::FREE).contains(&word)
			};
			let mut asked = Compressions::with_room(64);
			let mut rng = FuzzRng::new(62);
			for Of { kind, free, .. } in every_way(&mut asked) {
				let words = made(kind, &free);
				let before = table(own(kind), &words).traffic();
				for word in (0..free_of(kind)).filter(|word| !idle(kind, *word)) {
					for _ in 0..4 {
						let mut changed = free;
						changed[word] ^= 1 << rng.below(32);
						let words = made(kind, &changed);
						let changed = table(own(kind), &words);
						let held = changed.broken().is_none();
						let same = held && asks_the_same(&before, &changed.traffic());
						assert!(!same, "{kind:?} word {word}");
					}
				}
				// And one not in use says nothing.
				let words = made(kind, &[0; at::MOST]);
				let idle = table(own(kind), &words);
				assert_eq!((idle.broken(), idle.traffic()), (None, Default::default()));
			}
		}

		#[test]
		fn the_rules_of_a_transaction_are_the_same() {
			let mut asked = Compressions::with_room(64);
			let [whole, signed, paid] = registers();
			let head = |before: &Registers| head_row(4, before, &[8; 32]);
			assert!(holds(Kind::Head, &head(&whole)));
			// A head after a transaction that isn't whole, or with outputs to
			// come that a policy binds.
			assert!(!holds(Kind::Head, &head(&paid)));
			let open = Registers {
				last: Last::Covered,
				..whole
			};
			assert!(!holds(Kind::Head, &head(&open)));
			// An input at the block's first position or past it, or after an
			// output; an output of no value.
			let mut input = |before: &Registers, position| {
				let input = Input {
					position,
					value: 5,
					memo: [4; 16],
				};
				holds(Kind::Input, &input_row(4, before, &input, &mut asked))
			};
			assert!(input(&signed, signed.first - 1));
			assert!(!input(&signed, signed.first) && !input(&signed, 1 << 40));
			assert!(!input(&paid, 3));
			let nothing = output_row(4, &paid, &super::paid(&A, 0), &mut asked);
			assert!(!holds(Kind::Output, &nothing));
			// A commit, a reveal or an output where one that a policy binds has to
			// come; and an update of what isn't the signer's to update.
			let open = Registers {
				last: Last::Covered,
				..paid
			};
			let mut items = Items::with_room(&DEV, [1; ALL]);
			items.clear_from(To::List, 4);
			let mut registers = open;
			let commit = items.committing(&mut registers, &[1; 32], &mut asked);
			assert_eq!(commit, Err(Broken::OutOfPlace));
			let (alice, salt) = (record("alice", A), [8; 32]);
			let shown = (&alice, &salt, 299);
			let reveal = items.revealing(&mut registers, shown, &mut asked);
			assert_eq!(reveal, Err(Broken::OutOfPlace));
			assert_eq!(registers, open);
			let row = commit_row(4, &open, &[1; 32], &mut asked);
			assert!(!holds(Kind::Commit, &row));
			let row = reveal_row(4, &open, shown, &mut asked);
			assert!(!holds(Kind::Reveal, &row));
			assert!(!holds(
				Kind::Output,
				&output_row(4, &open, &super::paid(&A, 1), &mut asked)
			));
			let (bob, was) = (record("bob", A), record("bob", B));
			assert!(!holds(
				Kind::Update,
				&update_row(4, &paid, &bob, &was, &mut asked)
			));
		}

		#[test]
		fn a_reveal_of_any_height_and_any_number_goes_on_the_list() {
			// Its window and how many a block has are for when the block's known.
			let mut asked = Compressions::with_room(64);
			let [_, _, paid] = registers();
			let (alice, salt) = (record("alice", A), [8; 32]);
			for at in [0, 299, 300, u32::MAX] {
				let mut items = Items::with_room(&DEV, [1; ALL]);
				items.clear_from(To::List, 4);
				let mut registers = paid;
				let shown = (&alice, &salt, at);
				items.revealing(&mut registers, shown, &mut asked).unwrap();
				assert!(holds(Kind::Reveal, &items.rows[Kind::Reveal as usize][0]));
			}
		}
	}
}
