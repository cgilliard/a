//! The items of a block, as tables: a transaction's head, a signer, an
//! input and an output, each kind a table and each item a row of it. The
//! rules are the logic's ([`crate::logic`]), and a row is one of its steps.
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

use crate::ask::{CHANGE, COMPRESSION, LOGIC, SIGNED};
use crate::blake3::{CHUNK_END, CHUNK_START, KEYED_HASH, ROOT};
use crate::bus::{Bus, Gathered, Part, Silent};
use crate::circuit::{Circuit, Concrete, Ctx, Symbolic};
use crate::compression::{Call, Compressions};
use crate::domain::{self, Domain, Hash};
use crate::field::F;
use crate::logic::{Broken, Change, Last, Registers};
use crate::network::Network;
use crate::par;
use crate::state_tree::{OUTPUT, Output};
use crate::transaction::{Address, INPUT, Input};

/// The flags of a hash of one block that's all there is.
const ALONE: u32 = KEYED_HASH | CHUNK_START | CHUNK_END | ROOT;

/// The kinds of item, each a table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
	Head,
	Signer,
	Input,
	Output,
}

pub const KINDS: [Kind; 4] = [Kind::Head, Kind::Signer, Kind::Input, Kind::Output];

/// What the item before was, as a word: a bit each.
fn code(last: Last) -> u32 {
	match last {
		Last::Head => 1,
		Last::Signer => 2,
		Last::Output => 4,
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
	/// Two words each, the lower first: the block's first position, and
	/// the next.
	pub const FIRST: usize = 26;
	pub const NEXT: usize = 28;
	/// Four words each: what's spent and what's made.
	pub const SPENT: usize = 30;
	pub const MADE: usize = 34;
	pub const WORDS: usize = 38;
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
	/// short of the first by, less one; the leaf it spends; the body after
	/// it; and what's spent then.
	pub mod input {
		use super::OWN;
		pub const POSITION: usize = OWN;
		pub const VALUE: usize = OWN + 2;
		pub const MEMO: usize = OWN + 4;
		pub const BELOW: usize = OWN + 8;
		pub const LEAF: usize = OWN + 10;
		pub const BODY: usize = OWN + 18;
		pub const SPENT: usize = OWN + 26;
		pub const FREE: usize = OWN + 30;
	}

	/// An output's: its address, value and memo; one less than its
	/// value; its leaf; the body after it; the next position then; and
	/// what's made then.
	pub mod output {
		use super::OWN;
		pub const ADDRESS: usize = OWN;
		pub const VALUE: usize = OWN + 8;
		pub const MEMO: usize = OWN + 10;
		pub const LESS: usize = OWN + 14;
		pub const LEAF: usize = OWN + 16;
		pub const BODY: usize = OWN + 24;
		pub const NEXT: usize = OWN + 32;
		pub const MADE: usize = OWN + 34;
		pub const FREE: usize = OWN + 38;
	}

	/// The most a kind has.
	pub const MOST: usize = output::FREE;
}

/// How many words the prover gives a row of `kind`.
fn free_of(kind: Kind) -> usize {
	match kind {
		Kind::Head => at::head::FREE,
		Kind::Signer => at::signer::FREE,
		Kind::Input => at::input::FREE,
		Kind::Output => at::output::FREE,
	}
}

/// What every row has: whether it's in use, and one.
struct Common<V> {
	on: V,
	one: V,
}

/// That `word` is `to_be` where `mask` is set.
fn held<C: Ctx>(c: &mut C, word: &C::V, to_be: &C::V, mask: &C::V) {
	let differs = c.xor(word, to_be);
	c.disjoint(&differs, mask);
}

/// The constant `value`, or nothing in a row not in use.
fn gated<C: Ctx>(c: &mut C, on: &C::V, value: u32) -> C::V {
	let value = c.constant(value);
	c.and(on, &value)
}

/// `a + b`, of numbers of more than a word, the lowest word first: `b` may
/// be the shorter. Nothing is carried out of the top.
fn sum<C: Ctx, const N: usize>(c: &mut C, a: &[C::V], b: &[C::V]) -> [C::V; N] {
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

/// That each word of `a` is the word of `b` at its place, where `mask` is
/// set.
fn all_held<C: Ctx>(c: &mut C, a: &[C::V], b: &[C::V], mask: &C::V) {
	for (a, b) in a.iter().zip(b) {
		held(c, a, b, mask);
	}
}

/// Asks for a compression, keyed by `domain`, of `block` of which `len`
/// bytes are hashed, given as `given`.
fn hash<C: Ctx, B: Bus<C::V>>(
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
/// first position, the next, what's spent and what's made.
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
		words(reg::FIRST, 2),
		words(reg::NEXT, 2),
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
	next: &'a [V],
	spent: &'a [V],
	made: &'a [V],
}

impl<'a, V> Left<'a, V> {
	fn kept(regs: &'a [V]) -> Self {
		let words = |from: usize, count: usize| &regs[from..from + count];
		Self {
			id: words(reg::ID, 8),
			body: words(reg::BODY, 8),
			key: words(reg::KEY, 8),
			next: words(reg::NEXT, 2),
			spent: words(reg::SPENT, 4),
			made: words(reg::MADE, 4),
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
	let on = free[at::ON].clone();
	let turned = c.rotr(&on, 1);
	let uneven = c.xor(&on, &turned);
	c.zero(&uneven);
	let (one, ones) = (c.constant(1), c.constant(!0));
	let off = c.xor(&on, &ones);
	for word in &free[1..] {
		c.disjoint(word, &off);
	}
	let regs = &free[at::IN..at::IN + reg::WORDS];
	let next = c.add(&regs[reg::NUMBER], &one);
	held(c, &free[at::AFTER], &next, &on);
	let this = c.constant(code(this));
	held(c, &free[at::AFTER + 1], &this, &on);
	let kind = [gated(c, &on, LOGIC)];
	let [head, rest @ ..] = parts(regs);
	let [a, b, d, e, f, g, h, i, j, k] = rest;
	let list = [&kind[..], head, a, b, d, e, f, g, h, i, j, k].map(Some);
	bus.receive(&list);
	(Common { on, one }, kind[0].clone())
}

/// What every row ends with: the registers it leaves, sent.
fn ended<B: Bus<V>, V: Clone>(bus: &mut B, kind: &V, free: &[V], left: Left<V>) {
	let regs = &free[at::IN..at::IN + reg::WORDS];
	let after = &free[at::AFTER..at::AFTER + 2];
	let kind = [kind.clone()];
	let (id, body, key) = (
		left.id.split_at(4),
		left.body.split_at(4),
		left.key.split_at(4),
	);
	let list = [
		&kind[..],
		after,
		id.0,
		id.1,
		body.0,
		body.1,
		key.0,
		key.1,
		&regs[reg::FIRST..reg::FIRST + 2],
		left.next,
		left.spent,
		left.made,
	];
	bus.send(&list.map(Some));
}

/// A head ([`Registers::head`]): the transaction before is whole, and the
/// ID is what it says; the body is from the start, `start`.
fn head<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B, start: &[u32; 8]) {
	let free: [C::V; at::head::FREE] = std::array::from_fn(|_| c.free());
	let (k, kind) = begun(c, bus, &free, Last::Head);
	let regs = &free[at::IN..at::IN + reg::WORDS];
	all_held(
		c,
		&regs[reg::BODY..reg::BODY + 8],
		&regs[reg::ID..reg::ID + 8],
		&k.on,
	);
	let body: [C::V; 8] = std::array::from_fn(|word| gated(c, &k.on, start[word]));
	let mut left = Left::kept(regs);
	(left.id, left.body) = (&free[at::head::ID..at::head::ID + 8], &body);
	ended(bus, &kind, &free, left);
}

/// A signer ([`Registers::signer`]): not after an output. Their key is
/// taken into the body, and asked to have signed the ID.
fn signer<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
	let free: [C::V; at::signer::FREE] = std::array::from_fn(|_| c.free());
	let (k, kind) = begun(c, bus, &free, Last::Signer);
	let regs = &free[at::IN..at::IN + reg::WORDS];
	let output = c.constant(code(Last::Output));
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
	(left.key, left.body) = (key, body);
	ended(bus, &kind, &free, left);
}

/// An input ([`Registers::input`]): after its signer, of a position below
/// the block's first. Its value is added to what's spent; its position,
/// value and memo are taken into the body; and the leaf of the output it
/// spends, of the signer's key, is asked to be taken away from its
/// position.
fn input<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
	use at::input::*;
	let free: [C::V; FREE] = std::array::from_fn(|_| c.free());
	let (k, kind) = begun(c, bus, &free, Last::Signer);
	let regs = &free[at::IN..at::IN + reg::WORDS];
	let signer = c.constant(code(Last::Signer));
	held(c, &regs[reg::LAST], &signer, &k.on);
	let words = |from: usize, count: usize| &free[from..from + count];
	let (position, below) = (words(POSITION, 2), words(BELOW, 2));
	// Six bytes of position: which the bytes taken into the body rest on. (It
	// follows already from what comes next, as the first is a place of the
	// state's tree, which has fewer.) And the position, what it's short by
	// and one are the first.
	let short = c.constant(!0xffff);
	c.disjoint(&position[1], &short);
	let part: [C::V; 2] = sum(c, position, below);
	let whole: [C::V; 2] = sum(c, &part, std::slice::from_ref(&k.one));
	all_held(c, &whole, &regs[reg::FIRST..reg::FIRST + 2], &k.on);
	let spent: [C::V; 4] = sum(c, &regs[reg::SPENT..reg::SPENT + 4], words(VALUE, 2));
	all_held(c, words(SPENT, 4), &spent, &k.on);
	// The leaf: the key, the value and the memo.
	let leaf = words(LEAF, 8);
	let key = regs[reg::KEY..reg::KEY + 8].split_at(4);
	let block = [
		Some(key.0),
		Some(key.1),
		Some(words(VALUE, 4)),
		Some(words(MEMO + 2, 2)),
	];
	hash(c, bus, &k.on, (Domain::Output, OUTPUT as u32), block, leaf);
	// What's taken into the body: the position's six bytes, the value and
	// the memo, two bytes on in each word from where they are.
	let low_half = c.constant(0xffff);
	let halves: [(C::V, C::V); 6] = std::array::from_fn(|at| {
		let turned = c.rotr(&free[VALUE + at], 16);
		let low = c.and(&turned, &low_half);
		(c.xor(&turned, &low), low)
	});
	let taken: [C::V; 8] = std::array::from_fn(|at| {
		let word = match at {
			0 => position[0].clone(),
			1 => c.xor(&position[1], &halves[0].0),
			7 => halves[5].1.clone(),
			_ => c.xor(&halves[at - 2].1, &halves[at - 1].0),
		};
		c.checkpoint(&word)
	});
	let body = words(BODY, 8);
	let before = regs[reg::BODY..reg::BODY + 8].split_at(4);
	let block = [
		Some(before.0),
		Some(before.1),
		Some(&taken[..4]),
		Some(&taken[4..]),
	];
	hash(
		c,
		bus,
		&k.on,
		(Domain::Input, 32 + INPUT as u32),
		block,
		body,
	);
	let head = [
		gated(c, &k.on, CHANGE),
		c.and(&k.on, &position[0]),
		c.and(&k.on, &position[1]),
	];
	bus.send(&[Some(&head), Some(&leaf[..4]), Some(&leaf[4..]), None, None]);
	let mut left = Left::kept(regs);
	(left.body, left.spent) = (body, words(SPENT, 4));
	ended(bus, &kind, &free, left);
}

/// An output ([`Registers::output`]): it has a value, which is added to
/// what's made; its leaf is taken into the body, and asked to be put at the
/// next position, which is then one more.
fn output<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
	use at::output::*;
	let free: [C::V; FREE] = std::array::from_fn(|_| c.free());
	let (k, kind) = begun(c, bus, &free, Last::Output);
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
		Some(words(MEMO + 2, 2)),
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
	let position = &regs[reg::NEXT..reg::NEXT + 2];
	let head = [
		gated(c, &k.on, CHANGE),
		c.and(&k.on, &position[0]),
		c.and(&k.on, &position[1]),
	];
	bus.send(&[Some(&head), None, None, Some(&leaf[..4]), Some(&leaf[4..])]);
	let mut left = Left::kept(regs);
	(left.body, left.next, left.made) = (body, words(NEXT, 2), words(MADE, 4));
	ended(bus, &kind, &free, left);
}

/// A row of `kind`, written once.
fn row<C: Ctx, B: Bus<C::V>>(kind: Kind, c: &mut C, bus: &mut B, start: &[u32; 8]) {
	match kind {
		Kind::Head => head(c, bus, start),
		Kind::Signer => signer(c, bus),
		Kind::Input => input(c, bus),
		Kind::Output => output(c, bus),
	}
}

/// The words of `network`'s start: what a transaction's parts are hashed
/// from.
fn start(network: &Network) -> [u32; 8] {
	words(&domain::hash(Domain::Transaction, &[&network.nonce]))
}

/// The circuit of the table of `kind`, on `network`. Allocates: made once.
pub fn circuit(kind: Kind, network: &Network) -> Circuit {
	let mut symbolic = Symbolic::new();
	let mut bus = Gathered::default();
	row(kind, &mut symbolic, &mut bus, &start(network));
	bus.put(&mut symbolic);
	symbolic.finish(0, 0)
}

/// A hash as eight words, the lowest byte of each first.
fn words(hash: &Hash) -> [u32; 8] {
	std::array::from_fn(|at| u32::from_le_bytes(std::array::from_fn(|i| hash[4 * at + i])))
}

/// `value` as `N` words, the lowest first.
fn wide<const N: usize>(value: u128) -> [u32; N] {
	std::array::from_fn(|at| (value >> (32 * at)) as u32)
}

/// `bytes` as words, the lowest byte of each first, with nothing after
/// them.
fn block_of(bytes: &[u8]) -> [u32; 16] {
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
fn call(domain: Domain, block: [u32; 16], len: usize) -> Call {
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
		Kind::Signer | Kind::Input => Last::Signer,
		Kind::Output => Last::Output,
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
	/// The items so far, of all kinds: the next one's number.
	number: u32,
	/// For each kind, the words the prover gives of each row.
	rows: [Vec<[u32; at::MOST]>; 4],
	/// For each kind, the fewest rows the table is to have, as a power of
	/// two.
	least: [usize; 4],
}

impl Items {
	/// Room for `room` items of each kind, by [`KINDS`], on `network`.
	/// Allocates: made once.
	pub fn with_room(network: &Network, room: [usize; 4]) -> Self {
		Self {
			network: *network,
			start: start(network),
			number: 0,
			rows: room.map(Vec::with_capacity),
			least: [0; 4],
		}
	}

	/// None, and no fewest rows: the room is kept.
	pub fn clear(&mut self) {
		self.clear_from(0);
	}

	/// The same, the next item numbered `number`: for a part of a block,
	/// after the items of those before.
	pub fn clear_from(&mut self, number: u32) {
		self.number = number;
		for rows in &mut self.rows {
			rows.clear();
		}
		self.least = [0; 4];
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
				row(kind, &mut concrete, &mut Silent, &self.start);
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
	let output = crate::transaction::output(&before.key, input.value, &input.memo);
	let leaf = asked.push(call(Domain::Output, block_of(&output), OUTPUT));
	let mut bytes = [0; 32 + INPUT];
	bytes[..32].copy_from_slice(&before.body);
	bytes[32..].copy_from_slice(&input.to_bytes());
	let body = asked.push(call(Domain::Input, block_of(&bytes), bytes.len()));
	let below = before.first.wrapping_sub(input.position).wrapping_sub(1);
	free[POSITION..][..2].copy_from_slice(&wide::<2>(input.position.into()));
	free[VALUE..][..2].copy_from_slice(&wide::<2>(input.value.into()));
	free[MEMO..][..4].copy_from_slice(&block_of(&input.memo)[..4]);
	free[BELOW..][..2].copy_from_slice(&wide::<2>(below.into()));
	free[LEAF..][..8].copy_from_slice(&leaf);
	free[BODY..][..8].copy_from_slice(&body);
	let spent = before.spent.wrapping_add(input.value.into());
	free[SPENT..][..4].copy_from_slice(&wide::<4>(spent));
	free
}

/// An output's.
fn output_row(
	number: u32,
	before: &Registers,
	output: &Output,
	asked: &mut Compressions,
) -> [u32; at::MOST] {
	use at::output::*;
	let mut free = begin(Kind::Output, number, before);
	let leaf = asked.push(call(Domain::Output, block_of(output), OUTPUT));
	let mut bytes = [0; 64];
	bytes[..32].copy_from_slice(&before.body);
	for (four, word) in bytes[32..].as_chunks_mut::<4>().0.iter_mut().zip(leaf) {
		*four = word.to_le_bytes();
	}
	let body = asked.push(call(Domain::NewOutput, block_of(&bytes), 64));
	let value = crate::transaction::value(output);
	let block = block_of(output);
	free[ADDRESS..][..14].copy_from_slice(&block[..14]);
	free[LESS..][..2].copy_from_slice(&wide::<2>(value.wrapping_sub(1).into()));
	free[LEAF..][..8].copy_from_slice(&leaf);
	free[BODY..][..8].copy_from_slice(&body);
	free[NEXT..][..2].copy_from_slice(&wide::<2>(before.next.wrapping_add(1).into()));
	let made = before.made.wrapping_add(value.into());
	free[MADE..][..4].copy_from_slice(&wide::<4>(made));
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
	use crate::network::DEV;
	use crate::test_support::{FuzzRng, allocations_during};
	use crate::transaction::{Draft, Signed, Transaction, output};
	use crate::transcript::Transcript;
	use std::collections::BTreeMap;
	use std::sync::OnceLock;

	/// The tables' circuits, by kind, and the compression table's.
	fn circuits() -> &'static [Circuit; 5] {
		static CIRCUITS: OnceLock<[Circuit; 5]> = OnceLock::new();
		CIRCUITS.get_or_init(|| {
			let [a, b, c, d] = KINDS.map(|kind| circuit(kind, &DEV));
			[a, b, c, d, compression::circuit()]
		})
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
			items: Items::with_room(&DEV, [8, 8, 16, 64]),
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
		let hashing = &circuits()[4];
		let mut words = vec![0; (1 << hashing.log_cols) << asked.log_rows()];
		asked.rows(hashing, &mut words);
		words
	}

	/// A row's words, made alone into a table of one row.
	fn made(kind: Kind, free: &[u32; at::MOST]) -> Vec<u32> {
		let mut words = vec![0; 1 << of(kind).log_cols];
		let mut concrete =
			Concrete::new(&mut words, &free[..free_of(kind)], &[0; at::MOST], &[], &[]);
		row(kind, &mut concrete, &mut Silent, &start(&DEV));
		concrete.finish();
		words
	}

	/// The lists row `row` sends and receives, all zeros or not.
	fn lists(table: &Table, row: usize) -> Vec<Vec<F>> {
		let word = table.at(row);
		let circuit = table.circuit;
		let all = circuit.sends.iter().chain(&circuit.receives);
		all.map(|list| list.iter().map(|sum| sum.value(&word)).collect())
			.collect()
	}

	const LOGIC_PARTS: [usize; 12] = [1, 2, 4, 4, 4, 4, 4, 4, 2, 2, 4, 4];
	const SIGNED_PARTS: [usize; 5] = [1, 4, 4, 4, 4];
	const CHANGE_PARTS: [usize; 5] = [3, 4, 4, 4, 4];

	/// A table that begins and ends the items, and stands for the tables of
	/// signatures and changes: its first row sends the first registers and
	/// receives the last, and each row receives a signer's list and a
	/// change's.
	fn ends() -> Circuit {
		let mut symbolic = Symbolic::new();
		let first = symbolic.free();
		for _ in 1..114 {
			symbolic.free();
		}
		let mut at = symbolic.place(&first);
		let mut layout = |sizes: &[usize]| -> Vec<Sum> {
			let list = sizes.iter().map(|count| {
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
		words[1..39].copy_from_slice(&register_words(0, begin));
		words[39] = LOGIC;
		words[40..78].copy_from_slice(&register_words(number, end));
		for (row, (key, id)) in words.chunks_exact_mut(cols).zip(signed) {
			row[78] = SIGNED;
			row[79..87].copy_from_slice(&words_of(key));
			row[87..95].copy_from_slice(&words_of(id));
		}
		for (row, change) in words.chunks_exact_mut(cols).zip(changes) {
			let position = wide::<2>(change.position.into());
			row[95..98].copy_from_slice(&[CHANGE, position[0], position[1]]);
			row[98..106].copy_from_slice(&words_of(&change.before));
			row[106..114].copy_from_slice(&words_of(&change.after));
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
			[(6, 69, 1, 1), (6, 67, 3, 1), (7, 129, 4, 1), (7, 122, 4, 1)]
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
			logic.transaction(&DEV, &signed(draft), |_| ()).unwrap();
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
		// position another, or a hash said to give what it doesn't.
		let run = run(&block());
		let ends = ends();
		let number = run.items.number();
		let rows: Vec<Vec<u32>> = KINDS
			.iter()
			.map(|kind| rows_of(&run.items, *kind))
			.collect();
		let tables = |ending: &[u32], done: &[u32]| {
			let mut all = vec![table(&ends, ending), table(&circuits()[4], done)];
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
		let mut begin = run.begin;
		begin.first += 1;
		let other = super::tests::ending(&begin, (number, &run.end), &run.signed, &run.changes);
		assert!(!tables(&other, &done));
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
		let mut items = Items::with_room(&DEV, [1, 1, 1, 3]);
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

	#[test]
	fn what_is_refused_changes_nothing() {
		let mut items = Items::with_room(&DEV, [2, 2, 2, 2]);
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

	#[test]
	fn nothing_of_a_row_can_be_changed() {
		// A bit of any word the prover gives, changed: the row doesn't hold,
		// or what it asks or says isn't what it was.
		let run = run(&block());
		let mut rng = FuzzRng::new(5);
		for kind in KINDS {
			let free = run.items.rows[kind as usize][1];
			let words = made(kind, &free);
			let before = lists(&table(of(kind), &words), 0);
			for word in 0..free_of(kind) {
				let mut changed = free;
				changed[word] ^= 1 << rng.below(32);
				let words = made(kind, &changed);
				let changed = table(of(kind), &words);
				let held = changed.broken().is_none();
				assert!(
					!(held && lists(&changed, 0) == before),
					"{kind:?} word {word}"
				);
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
		let mut items = Items::with_room(&DEV, [1, 1, 1, 1]);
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
			let mut tables = vec![table(&ends, &ending), table(&circuits()[4], done)];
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
		let cols = 1 << circuits()[4].log_cols;
		let given = circuits()[4].receives[0][7].elements[0].word;
		wrong[cols * (run.asked.len() - 1) + given] ^= 1;
		assert!(!proven(&wrong));
	}

	#[test]
	#[should_panic(expected = "more items of a kind than there's room for")]
	fn more_than_there_is_room_for() {
		let mut items = Items::with_room(&DEV, [1, 0, 0, 0]);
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
}
