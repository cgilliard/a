//! The row a part of a block's proof begins with, in place of the root
//! ([`crate::block`]): for a block of more than its first part holds, each
//! part after the first. It does to the state what transactions proven ahead
//! put on a list (`docs/proof.md`, "Proving transactions before the block is
//! known").
//!
//! From how far the block had come ([`Within`]), and how far the run of those
//! transactions had come when the list was begun and when it was ended
//! ([`Ahead`]), all of which the prover gives and three of the four hashes
//! stated are of:
//!
//! - **the list** is of the hash the run had, and has: the row begins the
//!   thread of its hash, and receives where it ends ([`crate::list`]). So its
//!   blocks are those that the run put on it, all of them.
//! - **what's done** goes on from what the block had come to: the row begins
//!   that thread too, and receives where it ends ([`crate::doing`]).
//! - **the state** goes on from the roots it had: the row receives the one
//!   change of the outputs' root ([`crate::shared`]), and begins the threads
//!   of the names and the slots ([`crate::change`]) and receives where they
//!   end.
//!
//! That a proof was made of the run isn't for the row to say: it states the
//! two hashes of how far it had come, and what ties the two checks both
//! ([`crate::node`]).
//!
//! # The block is no earlier
//!
//! The run was held to its rules as if in a block of some height that begins
//! at some position ([`crate::ahead`]). The row sees that the block's own are
//! no less.
//!
//! # Part way through a transaction
//!
//! A list may begin or end part way through a transaction. One that the block
//! has done some of must be done to its end: so if the last list ended within
//! it, the hash of how far the block has come has the hash of how far that
//! list's run had ([`Within::open`]), and the next list has to begin there.
//! Of a transaction that the block hasn't, a list may have any part, all left
//! out: so if a list begins within a transaction, and it isn't one that the
//! block has begun, its rest is left out.
//!
//! # The reward
//!
//! A part may pay the miner: one output more, of any value but nothing, made
//! after the list's. It's of no transaction that's signed, so there's nothing
//! to prove of it but that.
//!
//! # Where the block ends
//!
//! Is the prover's to say, as the root's is: if it ends here, no transaction
//! is part way through, as much is made as spent and given, and the second
//! hash stated is of how far the chain has come. If not, it's of how far the
//! block has come.
//!
//! [`ASKS`] compressions, asked of the hashing table. The row allocates
//! nothing.

use crate::ahead::{self, Ahead};
use crate::ask::{CHANGE, COMPRESSION, DOING, LIST, NAMES, REACH, SLOTS};
use crate::block::{
	self, ALONE, ALONE_64, FIRST_64, HEADS, LAST_12, LAST_32, Laid, MIDDLE_64, compress, fix, mask,
	reg, said, same, same_if, state_of, trees_hashed, within, within_hashed, words_of,
};
use crate::bus::{Bus, Gathered, Part, Silent};
use crate::circuit::{Circuit, Concrete, Ctx, Source, Sum, Symbolic};
use crate::compression::{Call, Compressions};
use crate::doing::{self, Registers, said_as};
use crate::domain::{Domain, Hash};
use crate::field::F;
use crate::items::{COUNT, PAID, REGISTERS, added, block_of, gated, held, sum, wide};
use crate::name::REVEALS;
use crate::reach::{self, Trees, WITHIN, Within};
use crate::state_tree::{OUTPUT, Output};
use crate::transaction;

/// The heads of the compressions the row asks for: the root's, and that of
/// the last of how far a run has come.
const OWN_HEADS: [(u32, u32); 7] = [
	HEADS[FIRST_64],
	HEADS[MIDDLE_64],
	HEADS[LAST_32],
	HEADS[LAST_12],
	HEADS[ALONE_64],
	(OUTPUT as u32, ALONE),
	ahead::HEADS[2],
];
const _: () = assert!(
	ahead::HEADS[0].0 == OWN_HEADS[0].0
		&& ahead::HEADS[0].1 == OWN_HEADS[0].1
		&& ahead::HEADS[1].0 == OWN_HEADS[1].0
		&& ahead::HEADS[1].1 == OWN_HEADS[1].1
);

/// The domains the row hashes in.
const KEYS: [Domain; 6] = [
	Domain::Within,
	Domain::Reach,
	Domain::NamesState,
	Domain::State,
	Domain::Ahead,
	Domain::Output,
];

/// How many compressions the row asks for.
pub const ASKS: usize = 21;

/// How many words a part states: the hashes of how far the block had come and
/// of how far it or the chain has, and of how far the run had come and has.
pub const PUBLIC: usize = 32;

/// Where the words of the row are: all of them the prover's to give.
pub mod at {
	use crate::ahead::{CALLS, WORDS as AHEAD};
	use crate::reach::WORDS;

	/// How far the block had come; the chaining values between, and the
	/// hash.
	pub const CAME: usize = 0;
	pub const BEGIN_CVS: usize = CAME + crate::reach::WITHIN;
	pub const BEGIN: usize = BEGIN_CVS + 24;
	/// How far the run had come where the list begins, and where it ends:
	/// likewise.
	pub const FROM: usize = BEGIN + 8;
	pub const FROM_CVS: usize = FROM + AHEAD;
	pub const FROM_HASH: usize = FROM_CVS + 8 * (CALLS - 1);
	pub const TO: usize = FROM_HASH + 8;
	pub const TO_CVS: usize = TO + AHEAD;
	pub const TO_HASH: usize = TO_CVS + 8 * (CALLS - 1);
	/// Masks: whether the block is part way through a transaction, that the
	/// list goes on with; and whether the run is between two transactions
	/// where the list begins, and where it ends.
	pub const OPENS: usize = TO_HASH + 8;
	pub const FROM_BETWEEN: usize = OPENS + 1;
	pub const TO_BETWEEN: usize = OPENS + 2;
	/// How far the block's height is above the one the run is as if of, and
	/// its first position above that one's.
	pub const HIGHER: usize = OPENS + 3;
	pub const FURTHER: usize = HIGHER + 1;
	/// The thread of the list's hash, where it begins and where it ends: its
	/// kind, and how many blocks there are.
	pub const LIST_BEGINS: usize = FURTHER + 2;
	pub const LIST_ENDS: usize = LIST_BEGINS + 2;
	/// The thread of what's done: its kind; what of it changes, as it begins
	/// ([`crate::doing::Registers`]: the count, whether what comes is done, and
	/// how many reveals); and as it ends, with the next position and what's
	/// spent and made. How far the reveals are from the most.
	pub const DOING_KIND: usize = LIST_ENDS + 2;
	pub const FIRST: usize = DOING_KIND + 1;
	pub const LAST: usize = FIRST + 3;
	pub const LAST_NEXT: usize = LAST + 3;
	pub const SPENT: usize = LAST_NEXT + 2;
	pub const LAST_MADE: usize = SPENT + 4;
	pub const LEFT: usize = LAST_MADE + 4;
	/// Whether the part pays the miner: all ones, or nothing. Then the output:
	/// its address, value and memo; one less than the value; and its leaf.
	pub const PAYS: usize = LEFT + 1;
	pub const ADDRESS: usize = PAYS + 1;
	pub const VALUE: usize = ADDRESS + 8;
	pub const LESS: usize = VALUE + super::PAID;
	pub const LEAF: usize = LESS + 2;
	/// What says the change of the outputs' root ([`crate::shared::head`]).
	pub const CHANGED: usize = LEAF + 8;
	/// The threads of the names and the slots: each one's kind and nothing,
	/// where it begins; and its kind and how many changes there were, where it
	/// ends. The roots the trees end with, one after another.
	pub const BEGINS: usize = CHANGED + 4;
	pub const ENDS: usize = BEGINS + 4;
	pub const TREES: usize = ENDS + 4;
	/// The names' part of the state they're of.
	pub const NAMED: usize = TREES + 24;
	/// How far the chain has come, if the block ends here; its hash, and its
	/// first block's.
	pub const AFTER: usize = NAMED + 8;
	pub const END_HALF: usize = AFTER + WORDS;
	pub const END: usize = END_HALF + 8;
	/// Whether the block ends here: all ones, or nothing. How far the block
	/// has come: the words of it that are nowhere else, and its hash. The
	/// second hash stated.
	pub const CLOSES: usize = END + 8;
	pub const AFTER_FIRST: usize = CLOSES + 1;
	pub const MADE: usize = AFTER_FIRST + 4;
	pub const OPEN: usize = MADE + 4;
	pub const WITHIN_CVS: usize = OPEN + 8;
	pub const WITHIN: usize = WITHIN_CVS + 24;
	pub const SAID: usize = WITHIN + 8;
	/// The kind of what the row asks of itself.
	pub const REACH_KIND: usize = SAID + 8;
	/// The compressions' heads, three words each, and the keys' first words.
	pub const HEADS: usize = REACH_KIND + 1;
	pub const KEYS: usize = HEADS + 3 * super::OWN_HEADS.len();
	pub const FREE: usize = KEYS + super::KEYS.len();
}

/// The kinds of the threads of the names and the slots, in the order the row
/// has them.
const THREADS: [u32; 2] = [NAMES, SLOTS];

/// The words of what's fixed in the row: the kinds of its lists, and the
/// heads and keys of its hashes.
fn fixed() -> impl Iterator<Item = (usize, u32)> {
	let heads = OWN_HEADS.iter().enumerate().flat_map(|(at, (len, flags))| {
		[COMPRESSION, *len, *flags]
			.into_iter()
			.enumerate()
			.map(move |(word, value)| (at::HEADS + 3 * at + word, value))
	});
	let keys = KEYS
		.iter()
		.enumerate()
		.map(|(at, domain)| (at::KEYS + at, *domain as u32));
	let threads = THREADS.into_iter().enumerate().flat_map(|(tree, kind)| {
		[
			(at::BEGINS + 2 * tree, kind),
			(at::BEGINS + 2 * tree + 1, 0),
			(at::ENDS + 2 * tree, kind),
		]
	});
	let changed = block::ROOT_CHANGED.into_iter().enumerate();
	let changed = changed.map(|(at, word)| (at::CHANGED + at, word));
	// (The two words after the registers, of either run, are nothing.)
	let nothing = [at::FROM, at::TO]
		.into_iter()
		.flat_map(|from| (REGISTERS..ahead::LISTED).map(move |at| (from + at, 0)));
	let kinds = [
		(at::LIST_BEGINS, LIST),
		(at::LIST_ENDS, LIST),
		(at::DOING_KIND, DOING),
		(at::REACH_KIND, REACH),
	];
	let lists = kinds.into_iter().chain(changed).chain(threads);
	lists.chain(nothing).chain(heads).chain(keys)
}

/// Where the row has how far the block had come, and has.
const CAME: Laid = Laid {
	first: at::CAME + reach::within::FIRST,
	next: at::CAME + reach::within::NEXT,
	spent: at::CAME + reach::within::SPENT,
	made: at::CAME + reach::within::MADE,
	outputs: at::CAME + reach::within::OUTPUTS,
	tip: at::CAME + reach::within::TIP,
	names: at::CAME + reach::within::NAMES,
	open: Some(at::CAME + reach::within::OPEN),
	cvs: at::BEGIN_CVS,
	hash: at::BEGIN,
};
const AFTER: Laid = Laid {
	first: at::AFTER_FIRST,
	next: at::AFTER + 1,
	spent: at::SPENT,
	made: at::MADE,
	outputs: at::TREES,
	tip: CAME.tip,
	names: at::TREES + 8,
	open: Some(at::OPEN),
	cvs: at::WITHIN_CVS,
	hash: at::WITHIN,
};

/// Where it has how far the run had come, and has.
const FROM: ahead::Laid = (at::FROM, at::FROM_CVS, at::FROM_HASH);
const TO: ahead::Laid = (at::TO, at::TO_CVS, at::TO_HASH);

/// The row: its constraints and its lists.
fn row<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
	let w: [C::V; at::FREE] = std::array::from_fn(|_| c.free());
	for (at, value) in fixed() {
		fix(c, &w, at, value);
	}
	let words = |at: usize, count: usize| -> &[C::V] { &w[at..at + count] };
	let head = |which: usize| words(at::HEADS + 3 * which, 3);
	let key = |which: usize| -> [Part<C::V>; 2] { [Some(words(at::KEYS + which, 1)), None] };
	let halves = |at: usize| -> [Part<C::V>; 2] { [Some(words(at, 4)), Some(words(at + 4, 4))] };
	let fours = |at: usize| -> [Part<C::V>; 4] {
		std::array::from_fn(|four| Some(words(at + 4 * four, 4)))
	};
	let ones = c.constant(!0);
	let heads = (head(0), head(1), head(2));
	// How far the block had come, hashed; and the run, where the list begins and
	// where it ends.
	within(bus, &w, CAME, (key(0), heads.0, heads.1, heads.2));
	for laid in [FROM, TO] {
		let hashing = (words(at::KEYS + 4, 1), [head(0), head(1), head(6)]);
		ahead::hashed(bus, &w, laid, hashing);
	}

	// The block is no earlier than the one the run is as if in.
	let (first, height) = (words(CAME.first, 2), &w[CAME.first + 2]);
	let theirs = &w[at::FROM + reg::HEIGHT];
	added(c, theirs, &w[at::HIGHER], height);
	let theirs = words(at::FROM + reg::FIRST, 2);
	let further: [C::V; 2] = sum(c, theirs, words(at::FURTHER, 2));
	same(c, &further, first);

	// The list, from the hash it had to the one it has.
	for (sends, thread, run) in [
		(true, at::LIST_BEGINS, at::FROM),
		(false, at::LIST_ENDS, at::TO),
	] {
		same(c, words(thread + 1, 1), words(run + COUNT, 1));
		let [low, high] = halves(run + ahead::LISTED);
		let list = [Some(words(thread, 2)), low, high];
		match sends {
			true => bus.send(&list),
			false => bus.receive(&list),
		}
	}

	// Whether the transaction in hand is done, where the list begins. It is, if
	// the block is part way through one: and then the list begins where the one
	// before ended. If not, and the list begins part way through one, it isn't.
	let (does, opens) = (&w[at::FIRST + doing::reg::DOES], &w[at::OPENS]);
	mask(c, does);
	mask(c, opens);
	let closed = c.xor(opens, &ones);
	let open = words(CAME.open.unwrap(), 8);
	for word in open {
		c.disjoint(word, &closed);
	}
	same_if(c, opens, words(at::FROM_HASH, 8), open);
	held(c, does, &ones, opens);
	let [from, to] = [(at::FROM, at::FROM_BETWEEN), (at::TO, at::TO_BETWEEN)].map(|(run, is)| {
		let between = &w[is];
		mask(c, between);
		ahead::is_between(c, &w, run, between);
		c.xor(between, &ones)
	});
	let begun = c.and(does, &closed);
	c.disjoint(&begun, &from);
	// And where it ends: if one's done that it ends part way through, the next
	// has to begin there.
	let goes_on = c.and(&w[at::LAST + doing::reg::DOES], &to);
	for (hash, open) in words(at::TO_HASH, 8).iter().zip(words(at::OPEN, 8)) {
		c.anded(&goes_on, hash, open);
	}

	// What's done: from what the block had come to, to the last.
	same(c, words(at::FIRST, 1), words(at::FROM + COUNT, 1));
	let reveals = &w[CAME.first + reach::within::REVEALS];
	let begun = &w[at::FIRST + doing::reg::REVEALS];
	same(
		c,
		std::slice::from_ref(begun),
		std::slice::from_ref(reveals),
	);
	let kind = words(at::DOING_KIND, 1);
	bus.send(&said_as(
		kind,
		[
			words(at::FIRST, 3),
			words(CAME.first, 3),
			words(CAME.next, 2),
			words(CAME.spent, 4),
			words(CAME.made, 4),
		],
	));
	bus.receive(&said_as(
		kind,
		[
			words(at::LAST, 3),
			words(CAME.first, 3),
			words(at::LAST_NEXT, 2),
			words(at::SPENT, 4),
			words(at::LAST_MADE, 4),
		],
	));
	let reveals = &w[at::LAST + doing::reg::REVEALS];
	let most = c.constant(REVEALS as u32);
	added(c, reveals, &w[at::LEFT], &most);

	// The miner's reward, if it's paid here: worth something, and at the next
	// position. (If it isn't, the hash of an output of no value is asked, which
	// is put nowhere.)
	let pays = &w[at::PAYS];
	mask(c, pays);
	let unpaid = c.xor(pays, &ones);
	for word in words(at::VALUE, 2) {
		c.disjoint(word, &unpaid);
	}
	let one = [gated(c, pays, 1)];
	let value: [C::V; 2] = sum(c, words(at::LESS, 2), &one);
	same(c, words(at::VALUE, 2), &value);
	let [a0, a1] = halves(at::ADDRESS);
	let output = [
		a0,
		a1,
		Some(words(at::VALUE, 4)),
		Some(words(at::VALUE + 4, PAID - 4)),
	];
	compress(bus, head(5), key(5), output, words(at::LEAF, 8));
	let position = words(at::LAST_NEXT, 2);
	let put = [
		gated(c, pays, CHANGE),
		c.and(pays, &position[0]),
		c.and(pays, &position[1]),
	];
	let leaf: [C::V; 8] = std::array::from_fn(|at| c.and(pays, &w[at::LEAF + at]));
	bus.send(&[
		Some(&put),
		None,
		None,
		None,
		Some(&leaf[..4]),
		Some(&leaf[4..]),
	]);
	let made: [C::V; 4] = sum(c, words(at::LAST_MADE, 4), words(at::VALUE, 2));
	same(c, words(at::MADE, 4), &made);
	let next: [C::V; 2] = sum(c, position, &one);
	same(c, words(at::AFTER + 1, 2), &next);

	// The trees: from the roots they had to the last.
	block::changed(bus, &w, at::CHANGED, (CAME.outputs, at::TREES));
	for tree in 0..THREADS.len() {
		let begins = (at::BEGINS + 2 * tree, CAME.names + 8 * tree);
		let ends = (at::ENDS + 2 * tree, at::TREES + 8 * (tree + 1));
		block::thread(bus, &w, begins, ends);
	}
	let laid = (at::TREES, at::NAMED, at::AFTER + 3);
	state_of(bus, &w, laid, ([key(2), key(3)], head(4)));

	// Where the block ends, if it does here: with no transaction part way
	// through, and as much made as spent and given.
	let closes = &w[at::CLOSES];
	mask(c, closes);
	for word in words(at::OPEN, 8) {
		c.disjoint(word, closes);
	}
	same_if(c, closes, words(at::MADE, 4), words(at::SPENT, 4));
	// How far the chain has come then: the height the block is of, the next
	// position, the state, the tip.
	same(c, words(at::AFTER, 1), std::slice::from_ref(height));
	same(c, words(at::AFTER + 11, 8), words(CAME.tip, 8));
	compress(
		bus,
		heads.0,
		key(1),
		fours(at::AFTER),
		words(at::END_HALF, 8),
	);
	let rest = [Some(words(at::AFTER + 16, 3)), None, None, None];
	compress(bus, head(3), halves(at::END_HALF), rest, words(at::END, 8));
	// Or how far the block has come: and which of the two is stated.
	same(c, words(at::AFTER_FIRST, 3), words(CAME.first, 3));
	let after = &w[at::AFTER_FIRST + reach::within::REVEALS];
	same(
		c,
		std::slice::from_ref(after),
		std::slice::from_ref(reveals),
	);
	within(bus, &w, AFTER, (key(0), heads.0, heads.1, heads.2));
	said(c, &w, (at::END, at::WITHIN, at::SAID), closes);
	let stated = [at::BEGIN, at::SAID, at::FROM_HASH, at::TO_HASH].map(halves);
	let [[a, b], [d, e], [f, g], [h, i]] = stated;
	let reach = Some(words(at::REACH_KIND, 1));
	bus.receive(&[reach, a, b, d, e, f, g, h, i]);
}

/// The circuit of the row.
pub fn circuit() -> Circuit {
	let mut symbolic = Symbolic::new();
	let mut gathered = Gathered::default();
	row(&mut symbolic, &mut gathered);
	gathered.put(&mut symbolic);
	let public = (0..PUBLIC / 4).map(|at| Sum::of(Source::Public, 4 * at, 4));
	let list = std::iter::once(Sum::constant(F(REACH.into()))).chain(public);
	symbolic.send_public(list.collect());
	symbolic.finish(0, PUBLIC)
}

/// What a part's row is given.
#[derive(Clone, Copy)]
pub struct Given<'a> {
	/// How far the block had come.
	pub came: &'a Within,
	/// How far the run had come where the list begins, and where it ends.
	pub run: [&'a Ahead; 2],
	/// What was done before the list, and with it.
	pub doing: [&'a Registers; 2],
	/// The trees after the changes; and how many the names had, and the slots.
	pub changed: &'a Trees,
	pub counts: [u32; 2],
	/// What the miner is paid, if it's paid here.
	pub reward: Option<&'a Output>,
	/// Whether the block ends here.
	pub closes: bool,
}

/// The part's row, made: the words the prover gives, and the hashes stated.
#[derive(Clone, Copy, Debug)]
pub struct Row {
	pub free: [u32; at::FREE],
	pub public: [u32; PUBLIC],
}

impl Default for Row {
	fn default() -> Self {
		Self {
			free: [0; at::FREE],
			public: [0; PUBLIC],
		}
	}
}

/// What's done as a part begins: after `came`, with the run at `from`. The
/// transaction in hand is done if the block is part way through it, or none
/// is; otherwise the list begins part way through one that's left out.
pub fn begun(came: &Within, from: &Ahead) -> Registers {
	Registers {
		count: from.registers.count,
		does: came.open != [0; 32] || from.is_between(),
		reveals: came.reveals,
		first: came.first,
		height: came.height,
		next: came.next,
		spent: came.spent,
		made: came.made,
	}
}

/// How far the block has come with the part, of what its row is `given`.
pub fn within_after(given: &Given) -> Within {
	let ([_, done], [_, to]) = (given.doing, given.run);
	let paid = given.reward.map_or(0, transaction::value);
	let goes_on = done.does && !to.is_between();
	Within {
		reveals: done.reveals,
		next: done.next.wrapping_add(given.reward.is_some().into()),
		spent: done.spent,
		made: done.made.wrapping_add(paid.into()),
		trees: *given.changed,
		open: if goes_on { to.hash() } else { [0; 32] },
		..*given.came
	}
}

/// The part's row, of what it's `given`: its hashes asked of `asked`.
/// However wrong what it's given, a row is made: it then doesn't hold.
pub fn part(given: &Given, asked: &mut Compressions) -> Row {
	let mut w = [0; at::FREE];
	for (at, value) in fixed() {
		w[at] = value;
	}
	let set = |on: bool| if on { !0 } else { 0 };
	let ([from, to], [first, last]) = (given.run, given.doing);
	// How far the run had come, and has.
	let from_hash = ahead::put(&mut w, FROM, from, asked);
	let to_hash = ahead::put(&mut w, TO, to, asked);
	let mut hashed = |w: &mut [u32; at::FREE],
	                  cv: [u32; 8],
	                  block: [u32; 16],
	                  (len, flags): (u32, u32),
	                  at: usize| {
		let given = asked.push(Call {
			cv,
			block,
			len,
			flags,
			counter: 0,
		});
		w[at..at + 8].copy_from_slice(&given);
		given
	};
	let key = |domain: Domain| -> [u32; 8] {
		std::array::from_fn(|at| if at == 0 { domain as u32 } else { 0 })
	};
	// How far the block had come.
	let came = given.came;
	w[at::CAME..at::CAME + WITHIN].copy_from_slice(&came.words());
	let begin = within_hashed(&mut w, came, CAME, &mut hashed);
	w[at::OPENS] = set(came.open != [0; 32]);
	w[at::FROM_BETWEEN] = set(from.is_between());
	w[at::TO_BETWEEN] = set(to.is_between());
	w[at::HIGHER] = came.height.wrapping_sub(from.registers.height);
	let further = came.first.wrapping_sub(from.registers.first);
	w[at::FURTHER..][..2].copy_from_slice(&wide::<2>(further.into()));
	// The list, and what's done.
	w[at::LIST_BEGINS + 1] = from.registers.count;
	w[at::LIST_ENDS + 1] = to.registers.count;
	let (first, last) = (first.words(), last.words());
	w[at::FIRST..][..3].copy_from_slice(&first[..3]);
	w[at::LAST..][..3].copy_from_slice(&last[..3]);
	w[at::LAST_NEXT..][..2].copy_from_slice(&last[doing::reg::NEXT..][..2]);
	w[at::SPENT..][..4].copy_from_slice(&last[doing::reg::SPENT..][..4]);
	w[at::LAST_MADE..][..4].copy_from_slice(&last[doing::reg::MADE..][..4]);
	w[at::LEFT] = (REVEALS as u32).wrapping_sub(last[doing::reg::REVEALS]);
	// The reward.
	let nothing = [0; OUTPUT];
	let output = given.reward.unwrap_or(&nothing);
	let less = transaction::value(output).wrapping_sub(given.reward.is_some().into());
	w[at::PAYS] = set(given.reward.is_some());
	w[at::LESS..][..2].copy_from_slice(&wide::<2>(less.into()));
	let block = block_of(output);
	w[at::ADDRESS..][..8 + PAID].copy_from_slice(&block[..8 + PAID]);
	hashed(&mut w, key(Domain::Output), block, OWN_HEADS[5], at::LEAF);
	// The trees.
	for (tree, count) in given.counts.into_iter().enumerate() {
		w[at::ENDS + 2 * tree + 1] = count;
	}
	let state = trees_hashed(&mut w, given.changed, (at::TREES, at::NAMED), &mut hashed);
	// How far the chain has come, if the block ends here.
	let within = within_after(given);
	let mut after = [0; reach::WORDS];
	after[0] = came.height;
	after[1..3].copy_from_slice(&wide::<2>(within.next.into()));
	after[3..11].copy_from_slice(&state);
	after[11..].copy_from_slice(&words_of(&came.tip));
	w[at::AFTER..at::AFTER + reach::WORDS].copy_from_slice(&after);
	let mut block = [0; 16];
	block.copy_from_slice(&after[..16]);
	let half = hashed(
		&mut w,
		key(Domain::Reach),
		block,
		OWN_HEADS[0],
		at::END_HALF,
	);
	let mut rest = [0; 16];
	rest[..3].copy_from_slice(&after[16..]);
	let end = hashed(&mut w, half, rest, OWN_HEADS[3], at::END);
	// Or how far the block has come.
	let words = within.words();
	w[at::AFTER_FIRST..][..4].copy_from_slice(&words[reach::within::FIRST..][..4]);
	w[at::MADE..][..4].copy_from_slice(&words[reach::within::MADE..][..4]);
	w[at::OPEN..][..8].copy_from_slice(&words[reach::within::OPEN..][..8]);
	let hash = within_hashed(&mut w, &within, AFTER, &mut hashed);
	let said = if given.closes { end } else { hash };
	w[at::CLOSES] = set(given.closes);
	w[at::SAID..at::SAID + 8].copy_from_slice(&said);
	let mut public = [0; PUBLIC];
	for (at, hash) in [begin, said, from_hash, to_hash].iter().enumerate() {
		public[8 * at..][..8].copy_from_slice(hash);
	}
	Row { free: w, public }
}

/// Into `out`, the part's table, of the circuit `circuit` is: one row.
pub fn rows(row: &Row, circuit: &Circuit, out: &mut [u32]) {
	assert!(out.len() == 1 << circuit.log_cols, "rows of another number");
	let mut concrete = Concrete::new(out, &row.free, &[], &[], &row.public);
	self::row(&mut concrete, &mut Silent);
	concrete.finish();
}

/// The words a part states: of the hashes of how far the block had come, and
/// how far the block or the chain has; and of how far the run had come, and
/// has.
pub fn stated([before, after]: [&Hash; 2], [from, to]: [&Hash; 2]) -> [u32; PUBLIC] {
	let mut public = [0; PUBLIC];
	for (at, hash) in [before, after, from, to].into_iter().enumerate() {
		public[8 * at..][..8].copy_from_slice(&words_of(hash));
	}
	public
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::block::tests::{root_changed, tree_thread};
	use crate::circuit::Table;
	use crate::compression;
	use crate::list;
	use crate::logic::Last;
	use crate::reach::Reach;
	use crate::test_support::{FuzzRng, allocations_during};
	use crate::transaction::output;
	use std::sync::OnceLock;

	/// The row's circuit, and the hashing's.
	fn circuits() -> &'static [Circuit; 2] {
		static MADE: OnceLock<[Circuit; 2]> = OnceLock::new();
		MADE.get_or_init(|| [circuit(), compression::circuit()])
	}

	const A: [u8; 32] = *b"one key, its halves not the same";

	/// The block's height and its first position.
	const HEIGHT: u32 = 1000;
	const FIRST: u64 = (5 << 32) + 3;

	/// How far a run ahead has come: as if in a block a little before, with
	/// `count` blocks on its list; between two transactions, or in one.
	fn run(count: u32, between: bool) -> Ahead {
		let mut registers = Ahead::begin(HEIGHT - 3, FIRST - (1 << 32) - 9).registers;
		registers.count = count;
		if !between {
			(registers.id, registers.last) = ([4; 32], Last::Signer);
		}
		Ahead {
			number: 2 * count,
			registers,
			list: [count as u8; 32],
		}
	}

	/// A part, and all that its row is given.
	#[derive(Clone)]
	struct Of {
		came: Within,
		run: [Ahead; 2],
		doing: [Registers; 2],
		changed: Trees,
		counts: [u32; 2],
		reward: Option<Output>,
		closes: bool,
	}

	impl Of {
		/// A part that ends a block and pays the miner: of a list from one
		/// transaction's end to another's.
		fn last() -> Self {
			let trees = Trees::of(&[3; 32], &[10; 32], &[11; 32]);
			let came = Within {
				first: FIRST,
				height: HEIGHT,
				reveals: 2,
				next: FIRST + 6,
				spent: (1 << 100) + 90,
				made: (1 << 100) + 20,
				trees,
				tip: std::array::from_fn(|at| at as u8),
				open: [0; 32],
			};
			let run = [run(7, true), run(40, true)];
			let first = begun(&came, &run[0]);
			let last = Registers {
				count: 40,
				reveals: 5,
				next: first.next + u64::from(u32::MAX) - 4,
				spent: first.spent + 10,
				made: first.made + 30,
				..first
			};
			Self {
				came,
				run,
				doing: [first, last],
				changed: Trees::of(&[8; 32], &[9; 32], &[12; 32]),
				counts: [4, 9],
				reward: Some(output(&A, 50, &[1; 16])),
				closes: true,
			}
		}

		/// One that goes on with a transaction and ends within another.
		fn within() -> Self {
			let mut of = Self::last();
			of.run = [run(7, false), run(40, false)];
			of.came.open = of.run[0].hash();
			(of.reward, of.closes) = (None, false);
			of
		}

		fn given(&self) -> Given<'_> {
			Given {
				came: &self.came,
				run: [&self.run[0], &self.run[1]],
				doing: [&self.doing[0], &self.doing[1]],
				changed: &self.changed,
				counts: self.counts,
				reward: self.reward.as_ref(),
				closes: self.closes,
			}
		}

		/// What it's to state.
		fn stated(&self) -> [u32; PUBLIC] {
			let within = within_after(&self.given());
			let after = match self.closes {
				true => Reach {
					height: within.height,
					next: within.next,
					state: self.changed.state(),
					tip: within.tip,
				}
				.hash(),
				false => within.hash(),
			};
			let [from, to] = self.run.map(|run| run.hash());
			stated([&self.came.hash(), &after], [&from, &to])
		}

		/// What the rest of a part's tables send and receive, for its row.
		fn others(&self) -> [Vec<Vec<F>>; 2] {
			let [from, to] = &self.run;
			let said = |run: &Ahead| list::said(run.registers.count, &run.list).to_vec();
			let elements = |words: &[u32], sizes: &[usize]| -> Vec<F> {
				let mut words = words;
				let mut element = |size: &usize| {
					let (part, rest) = words.split_at(*size);
					words = rest;
					let whole = part.iter().rev();
					F(whole.fold(0, |whole, word| whole << 32 | u128::from(*word)))
				};
				sizes.iter().map(&mut element).collect()
			};
			let (came, changed) = (&self.came.trees, &self.changed);
			let root = elements(&root_changed(came, changed), &[4, 0, 4, 4, 4, 4]);
			let mut sent = vec![said(to), self.doing[1].said().to_vec(), root];
			let mut received = vec![said(from), self.doing[0].said().to_vec()];
			let trees = [
				(NAMES, &came.names, &changed.names, self.counts[0]),
				(SLOTS, &came.slots, &changed.slots, self.counts[1]),
			];
			for (kind, came, changed, count) in trees {
				let words = tree_thread(kind, came, changed, count);
				received.push(elements(&words[..10], &[2, 4, 4]));
				sent.push(elements(&words[10..], &[2, 4, 4]));
			}
			if let Some(reward) = &self.reward {
				let next = self.doing[1].next;
				let mut words = vec![CHANGE, next as u32, (next >> 32) as u32];
				words.extend([0; 8]);
				words.extend(words_of(&crate::domain::hash(Domain::Output, &[reward])));
				received.push(elements(&words, &[3, 0, 4, 4, 4, 4]));
			}
			[sent, received]
		}

		fn row(&self) -> (Row, Compressions) {
			let mut asked = Compressions::with_room(ASKS);
			let row = part(&self.given(), &mut asked);
			assert_eq!(asked.len(), ASKS);
			(row, asked)
		}

		/// Whether `row` holds, and is balanced with the hashes asked and with
		/// `others`.
		fn holds(row: &Row, asked: &Compressions, others: [Vec<Vec<F>>; 2]) -> bool {
			let words = made(row);
			let hashing = &circuits()[1];
			let mut done = vec![0; (1 << hashing.log_cols) << asked.log_rows()];
			asked.rows(hashing, &mut done);
			let [mut sent, mut received] = others;
			let own = table(&circuits()[0], &words, &row.public);
			for table in [&own, &table(hashing, &done, &[])] {
				let (sends, receives) = table.traffic();
				sent.extend(sends);
				received.extend(receives);
			}
			let key = |list: &Vec<F>| list.iter().map(|e| e.0).collect::<Vec<_>>();
			sent.sort_by_key(key);
			received.sort_by_key(key);
			own.broken().is_none() && sent == received
		}

		/// Whether its row does, stating what it's to.
		fn is_right(&self) -> bool {
			let (row, asked) = self.row();
			row.public == self.stated() && Self::holds(&row, &asked, self.others())
		}

		/// Whether its row holds, with `change` made to its words.
		fn forced(&self, change: impl Fn(&mut [u32; at::FREE])) -> bool {
			let (mut row, _) = self.row();
			change(&mut row.free);
			let words = made(&row);
			table(&circuits()[0], &words, &row.public)
				.broken()
				.is_none()
		}
	}

	fn table<'a>(circuit: &'a Circuit, words: &'a [u32], public: &'a [u32]) -> Table<'a> {
		Table {
			circuit,
			words,
			program: &[],
			public,
		}
	}

	fn made(row: &Row) -> Vec<u32> {
		let mut words = vec![0; 1 << circuits()[0].log_cols];
		rows(row, &circuits()[0], &mut words);
		words
	}

	#[test]
	fn the_circuit() {
		let circuit = &circuits()[0];
		let lens = |lists: &[Vec<Sum>]| lists.iter().map(Vec::len).collect::<Vec<_>>();
		assert_eq!(circuit.log_cols, 10);
		assert_eq!(
			(circuit.sends.len(), lens(&circuit.receives)),
			(ASKS + 5, vec![3, 6, 6, 3, 3, 9])
		);
		assert_eq!((circuit.public_words, circuit.program_cols), (PUBLIC, 0));
		assert_eq!(lens(&circuit.public_sends), [9]);
		assert!(circuit.muls.is_empty());
	}

	#[test]
	fn a_part_that_ends_the_block() {
		let of = Of::last();
		assert!(of.is_right());
		// The miner's output is the last, at the position after the list's.
		let after = within_after(&of.given());
		assert_eq!(after.next, of.doing[1].next + 1);
		assert_eq!(
			(after.made, after.spent),
			(of.came.made + 80, of.came.spent + 10)
		);
		assert_eq!(after.made, after.spent);
		// Said not to end it, it states how far the block has come: and so it does
		// if the miner's paid in another, which that's then left to.
		let mut open = of.clone();
		open.closes = false;
		assert!(open.is_right());
		assert_ne!(open.stated()[8..16], of.stated()[8..16]);
		open.reward = None;
		assert!(open.is_right());
		// And one that ends it may pay nobody, if as much was made without.
		let mut even = of.clone();
		(even.reward, even.doing[1].made) = (None, even.doing[1].spent);
		assert!(even.is_right());
		// Stating anything else, it isn't balanced.
		let (row, asked) = of.row();
		for at in [0, 7, 8, 15, 16, 23, 24, 31] {
			let mut other = row;
			other.public[at] ^= 1;
			assert!(!Of::holds(&other, &asked, of.others()));
		}
		// Nor with the rest of the part other than it is: the list, what's done or
		// the trees, as they begin or end, or the miner's coin.
		for (side, lists) in of.others().iter().enumerate() {
			for (which, list) in lists.iter().enumerate() {
				for at in 0..list.len() {
					let mut others = of.others();
					others[side][which][at].0 ^= 1;
					assert!(!Of::holds(&row, &asked, others), "{side} {which} {at}");
				}
			}
		}
	}

	#[test]
	fn a_part_within_a_transaction() {
		// It goes on with the one that the block had begun, and the next has to go
		// on with the one that it ends in.
		let of = Of::within();
		assert!(of.is_right());
		let after = within_after(&of.given());
		assert_eq!(after.open, of.run[1].hash());
		// One that's left out where it ends leaves nothing to go on with; and so
		// does one that ends between two.
		let mut out = of.clone();
		out.doing[1].does = false;
		assert!(out.is_right());
		assert_eq!(within_after(&out.given()).open, [0; 32]);
		let mut ends = of.clone();
		ends.run[1] = run(40, true);
		assert!(ends.is_right());
		assert_eq!(within_after(&ends.given()).open, [0; 32]);
		// A list that begins within one that the block hasn't, has the rest of it
		// left out.
		let mut other = of.clone();
		other.came.open = [0; 32];
		other.doing[0] = begun(&other.came, &other.run[0]);
		assert!(!other.doing[0].does && other.is_right());
		// Between two, what comes may be done or left out.
		for does in [true, false] {
			let mut between = Of::last();
			between.doing[0].does = does;
			assert!(between.is_right());
		}
	}

	#[test]
	fn a_transaction_is_done_to_its_end() {
		let holds = |of: &Of| of.forced(|_| {});
		// The rest of one that the block hasn't begun, done.
		let mut of = Of::within();
		of.came.open = [0; 32];
		assert!(of.doing[0].does && !holds(&of));
		// The rest of one that it has, left out.
		let mut of = Of::within();
		of.doing[0].does = false;
		assert!(!holds(&of));
		// Or another list gone on with: one that ends in another, or between two,
		// or that isn't as far.
		for other in [run(6, false), run(7, true)] {
			let mut of = Of::within();
			of.run[0] = other;
			of.doing[0].count = other.registers.count;
			assert!(!holds(&of));
		}
		let mut of = Of::within();
		of.run[0].list[31] ^= 1;
		assert!(!holds(&of));
		// Said to have begun none, so that the next list may leave the rest out, or
		// begin with another: which a block that hasn't may do.
		for between in [false, true] {
			let mut of = Of::within();
			of.run[0] = run(7, between);
			of.doing[0].does = between;
			assert!(!of.forced(|w| w[at::OPENS] = 0));
			of.came.open = [0; 32];
			assert!(of.forced(|w| w[at::OPENS] = 0));
		}
		// The block ended in one; said to be open where it isn't, or not where it
		// is.
		let mut of = Of::within();
		(of.doing[1].made, of.closes) = (of.doing[1].spent, true);
		assert!(!holds(&of));
		of.run[1] = run(40, true);
		assert!(holds(&of));
		for at in [at::OPENS, at::FROM_BETWEEN, at::TO_BETWEEN] {
			assert!(!Of::within().forced(|w| w[at] ^= !0), "word {at}");
			assert!(!Of::within().forced(|w| w[at] ^= 1), "word {at}");
			assert!(!Of::last().forced(|w| w[at] ^= !0) || at == at::OPENS);
		}
		assert!(!Of::within().forced(|w| w[at::OPEN + 7] ^= 1));
		assert!(!Of::last().forced(|w| w[at::OPEN + 7] ^= 1));
	}

	#[test]
	fn the_block_is_no_earlier_than_the_run() {
		// The run was as if in a block of this height, or this first position, or
		// less of either: no more.
		let as_if = |height: u32, first: u64| {
			let mut of = Of::last();
			for run in &mut of.run {
				(run.registers.height, run.registers.first) = (height, first);
			}
			of
		};
		for (height, first, holds) in [
			(HEIGHT, FIRST, true),
			(1, 0, true),
			(HEIGHT + 1, FIRST, false),
			(HEIGHT, FIRST + 1, false),
			(HEIGHT, FIRST + (1 << 32), false),
			(u32::MAX, 0, false),
			(1, u64::MAX, false),
		] {
			let of = as_if(height, first);
			assert_eq!(of.forced(|_| {}), holds, "{height} {first}");
		}
	}

	#[test]
	fn what_a_block_ends_with() {
		// As much made as spent, by the miner's too: no more and no less.
		for value in [49, 51] {
			let mut of = Of::last();
			of.reward = Some(output(&A, value, &[1; 16]));
			assert!(!of.forced(|_| {}));
			of.closes = false;
			assert!(of.forced(|_| {}));
		}
		// The miner's of no value, in either; or a value that's paid to nobody.
		let mut of = Of::last();
		of.reward = Some(output(&A, 0, &[1; 16]));
		of.closes = false;
		assert!(!of.forced(|_| {}));
		of.reward = None;
		assert!(of.forced(|_| {}));
		assert!(!of.forced(|w| w[at::VALUE] = 1));
		assert!(!of.forced(|w| {
			// (All that follows from it made to agree.)
			(w[at::VALUE], w[at::LESS]) = (1, 1);
			w[at::MADE] += 1;
		}));
		assert!(!of.forced(|w| w[at::PAYS] = !0));
		assert!(!of.forced(|w| w[at::PAYS] = 1));
		// Five reveals in all, and no more.
		assert_eq!(REVEALS, 5);
		let mut of = Of::last();
		of.doing[1].reveals = 6;
		assert!(!of.forced(|_| {}));
	}

	#[test]
	fn a_row_that_breaks_a_rule_doesnt_hold() {
		for of in [Of::last(), Of::within()] {
			assert!(of.forced(|_| {}));
			// What's done begun from other than what the block had come to, or at
			// another number than the list; the list from another number than the
			// run's; a tree's thread begun after other than no change; the chain
			// after of another height, next position or tip; what the block has come
			// to of another first position, height or number of reveals.
			for at in [
				at::FIRST,
				at::FIRST + 1,
				at::FIRST + 2,
				at::LIST_BEGINS + 1,
				at::LIST_ENDS + 1,
				at::BEGINS + 1,
				at::BEGINS + 3,
				at::HIGHER,
				at::FURTHER,
				at::FURTHER + 1,
				at::LEFT,
				at::LESS,
				at::AFTER,
				at::AFTER + 2,
				at::AFTER + 11,
				at::AFTER + 18,
				at::AFTER_FIRST,
				at::AFTER_FIRST + 1,
				at::AFTER_FIRST + 2,
				at::AFTER_FIRST + 3,
				at::MADE,
				at::SAID,
				at::SAID + 7,
			] {
				assert!(!of.forced(|w| w[at] ^= 1), "word {at}");
			}
			// Said to end the block neither or both ways, or the other.
			for closes in [1, 1 << 31, !1] {
				assert!(!of.forced(|w| w[at::CLOSES] = closes));
			}
			assert!(!of.forced(|w| w[at::CLOSES] ^= !0));
			// A kind of list, a head or a key of a hash, that isn't what it is.
			for (at, _) in fixed() {
				assert!(!of.forced(|w| w[at] ^= 1), "word {at}");
			}
		}
	}

	#[test]
	fn nothing_of_the_row_can_be_changed() {
		// A bit of any word the prover gives, changed: the row doesn't hold, or
		// what it says isn't what it was. (But for two after the next position,
		// which are in no hash or list.)
		let idle = at::CAME + reach::within::NEXT + 2..at::CAME + reach::within::SPENT;
		let mut rng = FuzzRng::new(71);
		let own = &circuits()[0];
		for of in [Of::last(), Of::within()] {
			let (row, _) = of.row();
			let words = made(&row);
			let before = table(own, &words, &row.public);
			assert_eq!(before.broken(), None);
			let before = before.traffic();
			for word in (0..at::FREE).filter(|word| !idle.contains(word)) {
				for _ in 0..2 {
					let mut changed = row;
					changed.free[word] ^= 1 << rng.below(32);
					let words = made(&changed);
					let table = table(own, &words, &row.public);
					let held = table.broken().is_none();
					assert!(!held || table.traffic() != before, "word {word}");
				}
			}
		}
	}

	#[test]
	fn nothing_allocates() {
		let of = Of::last();
		let mut asked = Compressions::with_room(ASKS);
		let mut words = vec![0; 1 << circuits()[0].log_cols];
		let given = of.given();
		let during = allocations_during(|| {
			let row = part(&given, &mut asked);
			rows(&row, &circuits()[0], &mut words);
			std::hint::black_box(within_after(&given).hash());
		});
		assert_eq!(during, 0);
	}

	#[test]
	#[should_panic(expected = "rows of another number")]
	fn rows_of_another_number() {
		let (row, _) = Of::last().row();
		rows(&row, &circuits()[0], &mut [0; 8]);
	}
}
