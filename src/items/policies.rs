//! The items of policies, as tables: a policy that's spent from
//! ([`crate::policy`]), with its first input, and an output that one binds;
//! and the keys of a policy's way, a row each. As the other items are, each
//! row is one of the logic's steps ([`Registers::policy`],
//! [`Registers::covered`]).
//!
//! # A policy's row
//!
//! It has the way that's shown, hashes it, and climbs from it to the root of
//! the policy's tree, by the four pairs of hashes on the path: the root is
//! the address of the output that's spent. Then what the way asks, a
//! condition at a time, each under a mask that says whether the way has it.
//! The masks are in what the way hashes to, so which conditions there are
//! isn't the prover's to say.
//!
//! - **After:** the height isn't below it.
//! - **Older:** what's spent is below the first position of the block so many
//!   before. The row says what that position is, and puts it on the list with
//!   the block's height: whoever knows the block looks at that block's slot.
//! - **A secret:** the table of locks is asked what it comes to
//!   ([`crate::locks`]), which is the way's lock; and it's put on the list, for
//!   the block's own slot.
//! - **Outputs:** those the way has the hash of, or a channel's: then the
//!   keys sign the state of it with those outputs, whose number is above the
//!   way's.
//! - **Keys:** a thread through the table of keys ([`Keys`]), from none, with
//!   so many still to sign, to all that the way lists, with none to sign.
//!
//! A policy that binds outputs leaves their hash in place of a key, and is
//! followed by them.
//!
//! # Onto the list
//!
//! No block is known here ([`To::List`]): the row puts on the list what it
//! spends, then the first position of the block it has been held to, if the
//! way asks how old that is, and then the secret, if it shows one. All that a
//! way asks still holds in a later block: the height is no less, and nor is the
//! first position of a block so far before.
//!
//! # A key's row
//!
//! It takes the thread from the key before, hashes its key into the keys so
//! far, and leaves it for the next. If it says it signs, there's one fewer
//! still to, and it's asked to have signed what the policy's keys sign. The
//! thread also has how many more keys there may be, which is no less than
//! none: so a way lists 32 at the most.

use super::*;
use crate::ask::{self, WAY_KEYS};
use crate::locks::Locks;
use crate::logic::Spending;
use crate::policy::{self, KEYS, LEVELS, Outputs, Shown};
use crate::slots::{NOTHING, Slot};

/// Where a policy's words are, after those every item has.
pub(super) mod at {
	use super::super::at::OWN;
	/// Masks, each all ones or nothing: whether the way has outputs of its
	/// own, is a channel's, has a lock, asks how old what's spent is, and has
	/// keys that sign.
	pub const THESE: usize = OWN;
	pub const CHANNEL: usize = OWN + 1;
	pub const LOCKED: usize = OWN + 2;
	pub const AGED: usize = OWN + 3;
	pub const SIGNS: usize = OWN + 4;
	/// The way's numbers, as it's hashed: how many keys have to sign, the
	/// least height, the least age, the number the state's is above, and what
	/// it has.
	pub const NEED: usize = OWN + 5;
	pub const AFTER: usize = OWN + 6;
	pub const OLDER: usize = OWN + 7;
	pub const ABOVE: usize = OWN + 8;
	pub const HAS: usize = OWN + 9;
	/// The hash of its keys; its lock; its outputs' hash, or its channel; and
	/// its own hash, with its first block's before it.
	pub const LISTED: usize = OWN + 10;
	pub const LOCK: usize = OWN + 18;
	pub const OF: usize = OWN + 26;
	pub const HALF: usize = OWN + 34;
	pub const WAY: usize = OWN + 42;
	/// The climb: at each level, whether the hash from below is the second of
	/// the two; the two; and what they come to, the last of which is the
	/// policy's address.
	pub const SIDES: usize = OWN + 50;
	pub const PAIRS: usize = OWN + 54;
	pub const NODES: usize = OWN + 118;
	pub const ADDRESS: usize = NODES + 24;
	/// The block that what's spent was made before: its first position, and
	/// its height.
	pub const THEIRS: usize = OWN + 150;
	pub const THEN: usize = OWN + 152;
	/// The secret.
	pub const SECRET: usize = OWN + 153;
	/// The state's number, and the hash of the outputs it binds, or nothing if
	/// the way's no channel's; what the channel's hashed to, and its state; and
	/// what the keys sign.
	pub const STATE: usize = OWN + 161;
	pub const COVER: usize = OWN + 162;
	pub const BEGUN: usize = OWN + 170;
	pub const SIGNED: usize = OWN + 178;
	pub const MESSAGE: usize = OWN + 186;
	/// How many more keys the way could list.
	pub const ROOM: usize = OWN + 194;
	/// The position that what's spent is below. Then the first input, as an
	/// input's: its position, value and memo, and its leaf; the body with the
	/// address, with the way, and with the input; and what's spent then.
	pub const BELOW: usize = OWN + 195;
	pub const POSITION: usize = OWN + 197;
	pub const VALUE: usize = OWN + 199;
	pub const MEMO: usize = OWN + 201;
	pub const LEAF: usize = OWN + 205;
	pub const BODIES: usize = OWN + 213;
	pub const BODY: usize = BODIES + 16;
	pub const SPENT: usize = OWN + 237;
	/// The key it leaves: its address, or the hash of the outputs it binds.
	pub const KEY: usize = OWN + 241;
	/// A mask: whether the lowest levels of the first input are climbed.
	pub const CLIMBS: usize = OWN + 249;
	pub const FREE: usize = OWN + 250;
}

/// Where the words are of an output that a policy binds: those of an output,
/// then the hash of the outputs after it, and a mask of whether there are
/// any.
pub(super) mod covered_at {
	use super::super::at::output;
	pub const REST: usize = output::FREE;
	pub const MORE: usize = output::FREE + 8;
	pub const FREE: usize = output::FREE + 9;
}

/// One, if `a` is above `b`, and nothing if it isn't: numbers of as many
/// words, the lowest first. It's what `a` and what `b` is short of the
/// highest carry out of the top.
fn above<C: Ctx>(c: &mut C, a: &[C::V], b: &[C::V]) -> C::V {
	let (ones, one) = (c.constant(!0), c.constant(1));
	let mut carry = c.constant(0);
	for (at, (a, b)) in a.iter().zip(b).enumerate() {
		let short = c.xor(b, &ones);
		let (sum, mut carries) = c.carried(a, &short);
		if at > 0 {
			// Of the two additions, one at most carries out.
			let (_, more) = c.carried(&sum, &carry);
			carries = c.xor(&carries, &more);
		}
		let top = c.rotr(&carries, 31);
		carry = c.and(&top, &one);
	}
	carry
}

/// Each word of `word` is `one`'s, or where `mask` is set `other`'s.
fn chosen<C: Ctx>(c: &mut C, word: &[C::V], mask: &C::V, [one, other]: [&[C::V]; 2]) {
	for (word, (one, other)) in word.iter().zip(one.iter().zip(other)) {
		let differs = c.xor(one, other);
		let changed = c.xor(one, word);
		c.anded(&differs, mask, &changed);
	}
}

/// Asks for a hash of 64 bytes, keyed by `domain` and `number`
/// ([`domain::hash_numbered`]).
fn hash_numbered<C: Ctx, B: Bus<C::V>>(
	c: &mut C,
	bus: &mut B,
	on: &C::V,
	(domain, number): (Domain, &C::V),
	block: [Part<C::V>; 4],
	given: &[C::V],
) {
	let head = [
		gated(c, on, COMPRESSION),
		gated(c, on, 64),
		gated(c, on, ALONE),
	];
	let key = [gated(c, on, domain as u32), c.and(on, number)];
	let [a, b, d, e] = block;
	let [low, high] = halves(Some(given));
	bus.send(&[Some(&head), Some(&key), None, a, b, d, e, low, high]);
}

/// A policy ([`Registers::policy`]): after a head, or a signer and what's
/// theirs.
pub(super) fn policy<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B, start: &[u32; 8]) {
	use at::*;
	let free: [C::V; FREE] = std::array::from_fn(|_| c.free());
	let (k, kind) = begun_as(c, bus, &free);
	let on = &k.on;
	let regs = &free[super::at::IN..super::at::IN + reg::WORDS];
	let words = |from: usize, count: usize| &free[from..from + count];
	let w = |at: usize| &free[at];
	let late = c.constant(code(Last::Output) | code(Last::Covered));
	c.disjoint(&regs[reg::LAST], &late);

	// What the way has, each a mask: and so that it hasn't.
	let masks = [THESE, CHANNEL, LOCKED, AGED, SIGNS].map(w);
	for each in masks {
		mask(c, each);
	}
	let [these, channel, locked, aged, signs] = masks;
	let [stateless, unlocked, unaged, unsigned] =
		[channel, locked, aged, signs].map(|mask| c.xor(mask, on));
	c.disjoint(these, channel);
	let binds = c.xor(these, channel);
	let open = c.xor(&binds, on);
	let zero = c.constant(0);
	let has = [
		(these, policy::THESE),
		(channel, policy::CHANNEL),
		(locked, policy::LOCKED),
	];
	let has = has.into_iter().fold(zero.clone(), |has, (mask, bit)| {
		let bit = gated(c, mask, bit.into());
		c.xor(&has, &bit)
	});
	let differs = c.xor(w(HAS), &has);
	c.zero(&differs);

	// The way's hash, and the way up from it to the policy's address.
	let ([k0, k1], [l0, l1]) = (halves(Some(words(LISTED, 8))), halves(Some(words(LOCK, 8))));
	let [o0, o1] = halves(Some(words(OF, 8)));
	hash_two(
		c,
		bus,
		on,
		(Domain::Way, 52),
		[
			[k0, k1, l0, l1],
			[o0, o1, Some(words(NEED, 4)), Some(words(HAS, 1))],
		],
		[words(HALF, 8), words(WAY, 8)],
	);
	for level in 0..LEVELS {
		let side = w(SIDES + level);
		mask(c, side);
		let below = match level {
			0 => words(WAY, 8),
			_ => words(NODES + 8 * (level - 1), 8),
		};
		let (left, right) = (
			words(PAIRS + 16 * level, 8),
			words(PAIRS + 16 * level + 8, 8),
		);
		chosen(c, below, side, [left, right]);
		let ([a, b], [d, e]) = (halves(Some(left)), halves(Some(right)));
		let above = words(NODES + 8 * level, 8);
		hash(c, bus, on, (Domain::WayNode, 64), [a, b, d, e], above);
	}
	let address = words(ADDRESS, 8);

	// After: the block isn't below the height.
	let height = &regs[reg::HEIGHT..reg::HEIGHT + 1];
	let early = above(c, words(AFTER, 1), height);
	c.zero(&early);

	// Older: what's spent is below the first position of the block whose
	// height and the age are one more than this block's, which its slot has,
	// for whoever takes the list to see; or if no age is asked (nor by one,
	// which is the same), this block's.
	let low = c.and(w(OLDER), &k.one);
	let more = c.xor(w(OLDER), &low);
	c.disjoint(&more, &unaged);
	let most = c.constant(!0xffff);
	c.disjoint(w(OLDER), &most);
	let both = c.add(w(THEN), w(OLDER));
	let next = c.add(&height[0], &k.one);
	held(c, &both, &next, aged);
	let first = &regs[reg::FIRST..reg::FIRST + 2];
	chosen(c, words(BELOW, 2), aged, [first, words(THEIRS, 2)]);
	let below = above(c, words(BELOW, 2), words(POSITION, 2));
	held(c, &below, &k.one, on);

	// A secret: it comes to the lock.
	for word in words(LOCK, 8) {
		c.disjoint(word, &unlocked);
	}
	let secret = halves(Some(words(SECRET, 8)));
	for (kind, [low, high]) in [(ask::SECRET, secret), (ask::LOCK, [l0, l1])] {
		let head = [gated(c, locked, kind), c.and(locked, &regs[reg::NUMBER])];
		bus.send(&[Some(&head), low, high]);
	}
	// The outputs it binds: the way's own, or those of a state of its
	// channel, of a number above the way's. One that isn't a channel's has no
	// state; and one that binds none has no hash of any.
	let (of, cover) = (words(OF, 8), words(COVER, 8));
	for word in cover {
		c.disjoint(word, &stateless);
	}
	for word in of {
		c.disjoint(word, &open);
	}
	// The channel, if it's one; and what's bound: of the way's own and the
	// state's, the one that isn't a channel's name.
	let own: [C::V; 8] = std::array::from_fn(|at| c.and(channel, &of[at]));
	let bound: [C::V; 8] = std::array::from_fn(|at| {
		let these = c.xor(&of[at], &own[at]);
		c.xor(&these, &cover[at])
	});
	for number in [w(STATE), w(ABOVE)] {
		c.disjoint(number, &stateless);
	}
	let newer = above(c, words(STATE, 1), words(ABOVE, 1));
	held(c, &newer, &k.one, channel);
	let network: [C::V; 8] = std::array::from_fn(|at| gated(c, channel, start[at]));
	let ([a, b], [o0, o1]) = (halves(Some(&network)), halves(Some(&own)));
	let begun = words(BEGUN, 8);
	hash(
		c,
		bus,
		channel,
		(Domain::Channel, 64),
		[a, b, o0, o1],
		begun,
	);
	let ([a, b], [d, e]) = (halves(Some(begun)), halves(Some(cover)));
	let state = (Domain::ChannelState, w(STATE));
	hash_numbered(c, bus, channel, state, [a, b, d, e], words(SIGNED, 8));

	// Its keys: some of them sign, or there are none. What they sign is the
	// transaction's ID, or a channel's its state, which is signed by some.
	for word in words(LISTED, 8).iter().chain([w(NEED), channel]) {
		c.disjoint(word, &unsigned);
	}
	let some = above(c, words(NEED, 1), std::slice::from_ref(&zero));
	held(c, &some, &k.one, signs);
	let (id, message) = (&regs[reg::ID..reg::ID + 8], words(MESSAGE, 8));
	chosen(c, message, channel, [id, words(SIGNED, 8)]);
	let [m0, m1] = halves(Some(message));
	let thread = [
		gated(c, on, WAY_KEYS),
		c.checkpoint(w(NEED)),
		gated(c, on, KEYS as u32),
	];
	bus.send(&[Some(&thread), m0, m1, None, None, k0, k1]);
	let thread = [
		gated(c, on, WAY_KEYS),
		c.checkpoint(&zero),
		c.checkpoint(w(ROOM)),
	];
	bus.receive(&[Some(&thread), m0, m1, k0, k1, k0, k1]);

	// What's signed of it: its address, and the way with the state's number.
	// Then its input.
	let bodies: [&[C::V]; 2] = std::array::from_fn(|at| words(BODIES + 8 * at, 8));
	let [b0, b1] = halves(Some(&regs[reg::BODY..reg::BODY + 8]));
	let [a0, a1] = halves(Some(address));
	hash(
		c,
		bus,
		on,
		(Domain::Policy, 64),
		[b0, b1, a0, a1],
		bodies[0],
	);
	let ([b0, b1], [w0, w1]) = (halves(Some(bodies[0])), halves(Some(words(WAY, 8))));
	let shown = (Domain::WayShown, w(STATE));
	hash_numbered(c, bus, on, shown, [b0, b1, w0, w1], bodies[1]);
	let spent = Spent {
		position: words(POSITION, 2),
		paid: words(VALUE, PAID),
		leaf: words(LEAF, 8),
		body: words(BODY, 8),
		spent: words(SPENT, 4),
		climbs: w(CLIMBS),
	};
	spend(c, bus, (&k, To::List), regs, [address, bodies[1]], &spent);

	// What it leaves: itself as a signer in hand, or the outputs to come.
	let signer = gated(c, on, code(Last::Signer));
	let either = c.constant(code(Last::Signer) | code(Last::Covered));
	let covered = c.xor(&signer, &either);
	let left = &free[super::at::AFTER + 1..super::at::AFTER + 2];
	chosen(c, left, &binds, [&[signer], &[covered]]);
	chosen(c, words(KEY, 8), &binds, [address, &bound]);
	let below = [
		w(BELOW),
		w(BELOW + 1),
		&regs[reg::NEXT],
		&regs[reg::NEXT + 1],
	];
	let below = below.map(|word| c.checkpoint(word));
	let mut left = Left::kept(regs);
	(left.key, left.body) = (words(KEY, 8), spent.body);
	(left.below, left.spent) = (&below, Some(spent.spent));
	// What it puts on the list after what's spent.
	let count = after_spent(c, &k, spent.climbs, &regs[reg::COUNT]);
	// (Said of a way that asks no age, they're nothing: or a list is sent that
	// nobody receives.)
	let first = [
		gated(c, aged, list::kind::AGED),
		c.checkpoint(w(THEN)),
		c.checkpoint(w(THEIRS)),
		c.checkpoint(w(THEIRS + 1)),
	];
	put_on_list(c, bus, aged, &count, [Some(&first), None, None, None]);
	let count = after_it(c, &k, aged, &count);
	let shown = [gated(c, locked, list::kind::SHOWN)];
	put_on_list(
		c,
		bus,
		locked,
		&count,
		[Some(&shown), secret[0], secret[1], None],
	);
	let count = after_it(c, &k, locked, &count);
	let first = counted(c, regs, &count);
	left.first = &first;
	ended(bus, &kind, &free, left);
}

/// An output that a policy binds ([`Registers::covered`]): the first of those
/// whose hash is in hand, which then is of those after it.
pub(super) fn covered<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
	use super::at::output::{BODY, LEAF, MADE};
	use covered_at::*;
	let free: [C::V; FREE] = std::array::from_fn(|_| c.free());
	let (k, kind) = begun_as(c, bus, &free);
	let regs = &free[super::at::IN..super::at::IN + reg::WORDS];
	let words = |from: usize, count: usize| &free[from..from + count];
	let bound = c.constant(code(Last::Covered));
	held(c, &regs[reg::LAST], &bound, &k.on);
	let (below, first) = put(c, bus, (&k, To::List), &free);
	let (rest, more) = (words(REST, 8), &free[MORE]);
	let ([l0, l1], [r0, r1]) = (halves(Some(words(LEAF, 8))), halves(Some(rest)));
	let key = &regs[reg::KEY..reg::KEY + 8];
	hash(c, bus, &k.on, (Domain::Covered, 64), [l0, l1, r0, r1], key);
	// It's the last if there's no hash of any after it.
	mask(c, more);
	let last = c.xor(more, &k.on);
	for word in rest {
		c.disjoint(word, &last);
	}
	let output = gated(c, &k.on, code(Last::Output));
	let either = c.constant(code(Last::Output) | code(Last::Covered));
	let covered = c.xor(&output, &either);
	let left = &free[super::at::AFTER + 1..super::at::AFTER + 2];
	chosen(c, left, more, [&[output], &[covered]]);
	let mut left = Left::kept(regs);
	(left.key, left.body) = (rest, words(BODY, 8));
	(left.below, left.made) = (&below, Some(words(MADE, 4)));
	if let Some(first) = &first {
		left.first = first;
	}
	ended(bus, &kind, &free, left);
}

/// What a policy's row is made of, whether or not it keeps the rules: what's
/// shown, its first input, and the slot of the block that what it spends was
/// made before, if its way asks how old that is.
pub(super) struct Given<'a> {
	pub shown: &'a Shown<'a>,
	pub input: &'a Input,
	pub aged: Option<Slot>,
}

/// A policy's row, on a network of the start `start` ([`start`]).
pub(super) fn policy_row(
	number: u32,
	before: &Registers,
	start: &[u32; 8],
	given: &Given,
	asked: &mut Compressions,
) -> [u32; super::at::MOST] {
	use at::*;
	let Given { shown, input, aged } = given;
	let way = &shown.way;
	let mut free = begin(Kind::Policy, number, before);
	let set = |on: bool| if on { !0 } else { 0 };
	let (has, of, above) = match way.outputs {
		Outputs::Any => (0, NOTHING, 0),
		Outputs::These(cover) => (policy::THESE, cover, 0),
		Outputs::Channel { channel, above } => (policy::CHANNEL, channel, above),
	};
	let is_channel = has == policy::CHANNEL;
	let locked = way.lock.is_some();
	free[THESE] = set(has == policy::THESE);
	free[CHANNEL] = set(is_channel);
	free[LOCKED] = set(locked);
	free[AGED] = set(aged.is_some());
	free[SIGNS] = set(way.need > 0);
	let has = has | if locked { policy::LOCKED } else { 0 };
	let numbers = [
		way.need.into(),
		way.after,
		way.older.into(),
		above,
		has.into(),
	];
	free[NEED..][..5].copy_from_slice(&numbers);
	// The way's hash, and the way up.
	let listed = policy::listed(way.keys);
	let mut bytes = [0; 116];
	bytes[..32].copy_from_slice(&listed);
	bytes[32..64].copy_from_slice(&way.lock.unwrap_or(NOTHING));
	bytes[64..96].copy_from_slice(&of);
	bytes[96..].copy_from_slice(numbers.map(u32::to_le_bytes).as_flattened());
	let [half, whole] = two(asked, Domain::Way, &bytes);
	for (place, hash) in [
		(LISTED, &listed),
		(LOCK, &way.lock.unwrap_or(NOTHING)),
		(OF, &of),
	] {
		free[place..][..8].copy_from_slice(&words(hash));
	}
	free[HALF..][..8].copy_from_slice(&half);
	free[WAY..][..8].copy_from_slice(&whole);
	let mut node = whole;
	for (level, beside) in shown.beside.iter().enumerate() {
		let side = shown.index >> level & 1 == 1;
		let beside = words(beside);
		let (left, right) = if side { (beside, node) } else { (node, beside) };
		let pair = &mut free[PAIRS + 16 * level..][..16];
		pair[..8].copy_from_slice(&left);
		pair[8..].copy_from_slice(&right);
		node = pair_hashed(asked, (Domain::WayNode, 0), &left, &right);
		free[SIDES + level] = set(side);
		free[NODES + 8 * level..][..8].copy_from_slice(&node);
	}
	let address = bytes_of(&node);
	// How old what's spent is.
	let mut below = before.first;
	if let Some(slot) = aged {
		below = slot.first;
		free[THEIRS..][..2].copy_from_slice(&wide::<2>(slot.first.into()));
		free[THEN] = slot.height;
	}
	free[BELOW..][..2].copy_from_slice(&wide::<2>(below.into()));
	// The secret.
	if let Some(secret) = &shown.secret {
		free[SECRET..][..8].copy_from_slice(&words(secret));
	}
	// What its keys sign.
	let cover = words(&shown.cover);
	free[STATE] = shown.state;
	free[COVER..][..8].copy_from_slice(&cover);
	if !is_channel {
		// Nothing, if what's shown is the way's own.
		let own = words(&of);
		free[COVER..][..8]
			.copy_from_slice(&std::array::from_fn::<_, 8, _>(|at| cover[at] ^ own[at]));
	}
	let mut message = words(&before.id);
	if is_channel {
		let begun = pair_hashed(asked, (Domain::Channel, 0), start, &words(&of));
		message = pair_hashed(asked, (Domain::ChannelState, shown.state), &begun, &cover);
		free[BEGUN..][..8].copy_from_slice(&begun);
		free[SIGNED..][..8].copy_from_slice(&message);
	}
	free[MESSAGE..][..8].copy_from_slice(&message);
	free[ROOM] = (KEYS as u32).wrapping_sub(way.keys.len() as u32);
	// What's signed of it, and its input.
	let bodies = {
		let first = pair_hashed(asked, (Domain::Policy, 0), &words(&before.body), &node);
		let second = pair_hashed(asked, (Domain::WayShown, shown.state), &first, &whole);
		[first, second]
	};
	free[BODIES..][..8].copy_from_slice(&bodies[0]);
	free[BODIES + 8..][..8].copy_from_slice(&bodies[1]);
	let spent = [LEAF, BODY, SPENT];
	let (body, value) = (bytes_of(&bodies[1]), before.spent);
	spent_words(&mut free, spent, (&address, &body, value), input, asked);
	free[POSITION..][..2].copy_from_slice(&wide::<2>(input.position.into()));
	free[VALUE..][..2].copy_from_slice(&wide::<2>(input.value.into()));
	free[MEMO..][..4].copy_from_slice(&memo_words(input));
	// What it leaves.
	free[KEY..][..8].copy_from_slice(&node);
	if way.binds() {
		free[super::at::AFTER + 1] = code(Last::Covered);
		free[KEY..][..8].copy_from_slice(&cover);
	}
	free
}

/// The hash of `left` and `right`, asked for: keyed by a domain and a number.
fn pair_hashed(
	asked: &mut Compressions,
	(domain, number): (Domain, u32),
	left: &[u32; 8],
	right: &[u32; 8],
) -> [u32; 8] {
	let mut block = [0; 16];
	block[..8].copy_from_slice(left);
	block[8..].copy_from_slice(right);
	let mut call = call(domain, block, 64);
	call.cv[1] = number;
	asked.push(call)
}

/// The row of an output that a policy binds, `rest` the hash of those after
/// it.
pub(super) fn covered_row(
	number: u32,
	before: &Registers,
	(output, rest): (&Output, &Hash),
	asked: &mut Compressions,
) -> [u32; super::at::MOST] {
	use covered_at::*;
	let mut free = begin(Kind::Covered, number, before);
	put_words(&mut free, before, output, asked);
	let leaf: [u32; 8] = std::array::from_fn(|at| free[super::at::output::LEAF + at]);
	pair_hashed(asked, (Domain::Covered, 0), &leaf, &words(rest));
	free[REST..][..8].copy_from_slice(&words(rest));
	if *rest != NOTHING {
		free[MORE] = !0;
		free[super::at::AFTER + 1] = code(Last::Covered);
	}
	free
}

impl Items {
	/// A policy, as [`Registers::policy`]: with its keys put with `keys`, and
	/// its secret, if it shows one, with `locks`.
	pub fn policy(
		&mut self,
		registers: &mut Registers,
		(shown, input): (&Shown, &Input),
		slots: impl FnMut(u32) -> Option<Slot>,
		asked: &mut Compressions,
		(keys, locks): (&mut Keys, &mut Locks),
	) -> Result<Spending, Broken> {
		self.room(Kind::Policy);
		let before = *registers;
		let spending = registers.policy(&self.network, shown, input, slots)?;
		let given = Given {
			shown,
			input,
			aged: spending.aged.map(|slot| slot.before),
		};
		let row = policy_row(self.number, &before, &self.start, &given, asked);
		keys.push(&spending.message, shown, asked);
		if let Some(secret) = &shown.secret {
			locks.push(self.number, secret);
		}
		self.put(Kind::Policy, row);
		Ok(spending)
	}

	/// An output that a policy binds, as [`Registers::covered`].
	pub fn covered(
		&mut self,
		registers: &mut Registers,
		(output, rest): (&Output, &Hash),
		asked: &mut Compressions,
	) -> Result<Change, Broken> {
		self.room(Kind::Covered);
		let before = *registers;
		let change = registers.covered(output, rest)?;
		let row = covered_row(self.number, &before, (output, rest), asked);
		self.put(Kind::Covered, row);
		Ok(change)
	}
}

/// Where a key's words are.
mod key_at {
	/// A mask: whether the row is in use.
	pub const ON: usize = 0;
	/// The thread as it comes: how many keys are still to sign, and how many
	/// more there may be, this one in both; what they sign; what the keys
	/// before are hashed to, and what all of them are to be.
	pub const LEFT: usize = 1;
	pub const ROOM: usize = 2;
	pub const MESSAGE: usize = 3;
	pub const BEFORE: usize = 11;
	pub const LISTED: usize = 19;
	/// The key; a mask of whether it signs; and the thread as it goes on: how
	/// many are still to, and may be; and the keys, this one with them.
	pub const KEY: usize = 27;
	pub const SIGNS: usize = 35;
	pub const LEFT_THEN: usize = 36;
	pub const ROOM_THEN: usize = 37;
	pub const AFTER: usize = 38;
	pub const FREE: usize = 46;
}

/// A key's row, written once.
fn key<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
	use key_at::*;
	let free: [C::V; FREE] = std::array::from_fn(|_| c.free());
	let (on, signs) = (&free[ON], &free[SIGNS]);
	let ones = c.constant(!0);
	let off = c.xor(on, &ones);
	for word in &free[1..] {
		c.disjoint(word, &off);
	}
	mask(c, on);
	mask(c, signs);
	// One fewer may come; and if it signs, one fewer is still to.
	let (one, signed) = (gated(c, on, 1), gated(c, signs, 1));
	added(c, &free[ROOM_THEN], &one, &free[ROOM]);
	added(c, &free[LEFT_THEN], &signed, &free[LEFT]);
	let fours = |from: usize| halves(Some(&free[from..from + 8]));
	let ([m0, m1], [l0, l1], [k0, k1]) = (fours(MESSAGE), fours(LISTED), fours(KEY));
	let ([b0, b1], [a0, a1]) = (fours(BEFORE), fours(AFTER));
	hash(
		c,
		bus,
		on,
		(Domain::WayKeys, 64),
		[b0, b1, k0, k1],
		&free[AFTER..AFTER + 8],
	);
	let came = [
		gated(c, on, WAY_KEYS),
		c.checkpoint(&free[LEFT]),
		c.checkpoint(&free[ROOM]),
	];
	bus.receive(&[Some(&came), m0, m1, b0, b1, l0, l1]);
	let goes = [
		gated(c, on, WAY_KEYS),
		c.checkpoint(&free[LEFT_THEN]),
		c.checkpoint(&free[ROOM_THEN]),
	];
	bus.send(&[Some(&goes), m0, m1, a0, a1, l0, l1]);
	// What's asked to be signed, if it signs.
	let head = [gated(c, signs, SIGNED)];
	let said: [C::V; 16] = std::array::from_fn(|at| match at {
		0..8 => c.and(signs, &free[KEY + at]),
		_ => c.and(signs, &free[MESSAGE + at - 8]),
	});
	let [k0, k1] = halves(Some(&said[..8]));
	let [m0, m1] = halves(Some(&said[8..]));
	bus.send(&[Some(&head), k0, k1, m0, m1]);
}

/// The circuit of the table of keys. Allocates: made once.
pub fn keys_circuit() -> Circuit {
	let mut symbolic = Symbolic::new();
	let mut bus = Gathered::default();
	key(&mut symbolic, &mut bus);
	bus.put(&mut symbolic);
	symbolic.finish(0, 0)
}

/// The keys of the ways of a proof's policies, as they're gathered: a row
/// each.
#[derive(Clone, Debug)]
pub struct Keys {
	/// For each row, the words of it the prover gives.
	rows: Vec<[u32; key_at::FREE]>,
	/// The fewest rows the table is to have, as a power of two.
	least: usize,
}

impl Keys {
	/// Room for `keys` keys. Allocates: made once.
	pub fn with_room(keys: usize) -> Self {
		Self {
			rows: Vec::with_capacity(keys),
			least: 0,
		}
	}

	/// None, and no fewest rows: the room is kept.
	pub fn clear(&mut self) {
		self.rows.clear();
		self.least = 0;
	}

	/// How many keys there are.
	pub fn len(&self) -> usize {
		self.rows.len()
	}

	/// Whether there's none.
	pub fn is_empty(&self) -> bool {
		self.rows.is_empty()
	}

	/// The keys of the way that `shown` shows, those of them that sign having
	/// signed `message`.
	pub fn push(&mut self, message: &Hash, shown: &Shown, asked: &mut Compressions) {
		use key_at::*;
		let way = &shown.way;
		assert!(
			self.rows.len() + way.keys.len() <= self.rows.capacity(),
			"more keys than there's room for"
		);
		let listed = words(&policy::listed(way.keys));
		let (mut left, mut room) = (u32::from(way.need), KEYS as u32);
		let mut so_far = words(&NOTHING);
		for (at, key) in way.keys.iter().enumerate() {
			let signs = shown.signing.checked_shr(at as u32).unwrap_or(0) & 1;
			let key = words(key);
			let with = pair_hashed(asked, (Domain::WayKeys, 0), &so_far, &key);
			let mut free = [0; FREE];
			(free[ON], free[SIGNS]) = (!0, signs.wrapping_neg());
			(free[LEFT], free[ROOM]) = (left, room);
			(left, room) = (left.wrapping_sub(signs), room.wrapping_sub(1));
			(free[LEFT_THEN], free[ROOM_THEN]) = (left, room);
			for (place, hash) in [
				(MESSAGE, &words(message)),
				(BEFORE, &so_far),
				(LISTED, &listed),
				(KEY, &key),
				(AFTER, &with),
			] {
				free[place..][..8].copy_from_slice(hash);
			}
			self.rows.push(free);
			so_far = with;
		}
	}

	/// Has the table be of `2^log_rows` rows at the least.
	pub fn at_least(&mut self, log_rows: usize) {
		self.least = log_rows;
	}

	/// How many rows the table has, as a power of two: with rows that aren't
	/// in use to fill it out.
	pub fn log_rows(&self) -> usize {
		let needed = self.rows.len().next_power_of_two().trailing_zeros() as usize;
		needed.max(self.least)
	}

	/// Into `out`, the rows of the table, of the circuit `circuit` is
	/// ([`keys_circuit`]): of `2^log_rows` rows.
	pub fn rows(&self, circuit: &Circuit, out: &mut [u32]) {
		let cols = 1usize << circuit.log_cols;
		let count = 1usize << self.log_rows();
		assert!(out.len() == cols * count, "rows of another number");
		let idle = [0; key_at::FREE];
		par::chunks(out, cols, cols << 4, |from, part| {
			for (at, place) in part.chunks_exact_mut(cols).enumerate() {
				let free = self.rows.get(from / cols + at).unwrap_or(&idle);
				let mut concrete = Concrete::new(place, free, &idle, &[], &[]);
				key(&mut concrete, &mut Silent);
				concrete.finish();
			}
		});
	}
}

#[cfg(test)]
mod tests {
	use super::super::tests::asks_the_same;
	use super::*;
	use crate::circuit::{Table, balanced};
	use crate::list::Entry;
	use crate::network::DEV;
	use crate::policy::Way;
	use crate::test_support::{FuzzRng, allocations_during};
	use crate::transaction::output;
	use std::sync::OnceLock;

	type Free = [u32; super::super::at::MOST];

	/// The circuits: a policy's, an output's that one binds, a key's, the
	/// hashing's and the locks'.
	fn circuits() -> &'static [Circuit; 5] {
		static MADE: OnceLock<[Circuit; 5]> = OnceLock::new();
		MADE.get_or_init(|| {
			[
				circuit(Kind::Policy, To::List, &DEV),
				circuit(Kind::Covered, To::List, &DEV),
				keys_circuit(),
				crate::compression::circuit(),
				crate::locks::circuit(),
			]
		})
	}

	fn own(kind: Kind) -> &'static Circuit {
		match kind {
			Kind::Policy => &circuits()[0],
			Kind::Covered => &circuits()[1],
			_ => unreachable!("not a policy's"),
		}
	}

	fn table<'a>(circuit: &'a Circuit, words: &'a [u32]) -> Table<'a> {
		Table {
			circuit,
			words,
			program: &[],
			public: &[],
		}
	}

	const A: Address = *b"one key, its halves not the same";
	const B: Address = *b"and another key, of other halves";
	const C: Address = *b"the third of the keys, for three";

	/// What a block's slot keeps of a commitment, and the secrets before.
	const COMMITMENT: Hash = [0xc0; 32];
	const SECRETS: Hash = [0x5e; 32];

	/// The block's height, and the first position of each: a hundred a block.
	const HEIGHT: u32 = 300;

	fn first_of(height: u32) -> u64 {
		100 * u64::from(height)
	}

	fn slot(height: u32) -> Slot {
		Slot {
			first: first_of(height),
			height,
			commitment: COMMITMENT,
			secrets: SECRETS,
		}
	}

	/// After a transaction's head: as if in the block at that height, with five
	/// blocks on the list.
	fn begun() -> Registers {
		let mut registers = Registers::ahead(HEIGHT, first_of(HEIGHT));
		registers.head(&DEV, &[7; 32]).unwrap();
		registers.count = 5;
		registers
	}

	const BESIDE: [Hash; LEVELS] = [[1; 32], [2; 32], [3; 32], [4; 32]];

	/// What's shown of a policy of which `way` is the sixth, its first keys
	/// signing.
	fn show<'a>(way: Way<'a>) -> Shown<'a> {
		let cover = match way.outputs {
			Outputs::These(cover) => cover,
			_ => NOTHING,
		};
		Shown {
			way,
			index: 5,
			beside: &BESIDE,
			signing: ((1u64 << way.need) - 1) as u32,
			secret: None,
			state: 0,
			cover,
		}
	}

	fn input(position: u64) -> Input {
		Input {
			position,
			value: 1 << 40,
			memo: std::array::from_fn(|at| at as u8 + 1),
		}
	}

	/// A policy as the prover has it in tables, true or not: its row, with
	/// what the tables of keys, hashes and locks are given for it.
	struct Made {
		row: Free,
		keys: Keys,
		asked: Compressions,
		locks: Locks,
	}

	/// The number of the item that's looked at.
	const NUMBER: u32 = 4;

	fn made(before: &Registers, given: &Given) -> Made {
		made_with(before, given, given.shown)
	}

	/// The same, but for the keys, which are of the way that `keyed` shows.
	fn made_with(before: &Registers, given: &Given, keyed: &Shown) -> Made {
		let mut asked = Compressions::with_room(256);
		let mut keys = Keys::with_room(64);
		let mut locks = Locks::with_room(2);
		let row = policy_row(NUMBER, before, &start(&DEV), given, &mut asked);
		let message = given.shown.message(&DEV, &before.id);
		keys.push(&message, keyed, &mut asked);
		if let Some(secret) = &given.shown.secret {
			locks.push(NUMBER, secret);
		}
		Made {
			row,
			keys,
			asked,
			locks,
		}
	}

	/// A row of `kind`, made into a table of its own.
	fn row_words(kind: Kind, free: &Free) -> Vec<u32> {
		let mut words = vec![0; 1 << own(kind).log_cols];
		let idle = [0; super::super::at::MOST];
		let mut concrete = Concrete::new(&mut words, &free[..free_of(kind)], &idle, &[], &[]);
		row((kind, To::List), &mut concrete, &mut Silent, &start(&DEV));
		concrete.finish();
		words
	}

	/// Lists sent and lists received, of the ones that aren't both.
	type Lists = [Vec<Vec<F>>; 2];

	impl Made {
		/// What's said to the rest of the block, once what's between the
		/// tables here is let be: or nothing, if a row isn't true, or
		/// something here is asked and not done.
		fn said(&self) -> Option<Lists> {
			self.with_tables(|tables| said_by(tables, &TAKEN))
		}

		/// The same, of what differs only in the row `at` of the keys from one
		/// whose rows are all true: so but for that row and the one after it,
		/// which goes by it, all are here too.
		fn said_but_key(&self, at: usize) -> Option<Lists> {
			self.with_tables(|tables| {
				let keys = &tables[1];
				let near = [at, (at + 1) % keys.rows()];
				let held = near.iter().all(|row| keys.broken_at(*row).is_none());
				held.then(|| said_past(tables, &TAKEN)).flatten()
			})
		}

		/// `then` of its tables: the policy, the keys, what's asked and the
		/// locks.
		fn with_tables<R>(&self, then: impl FnOnce(&[Table]) -> R) -> R {
			let all = circuits();
			let policy = row_words(Kind::Policy, &self.row);
			let mut keys = vec![0; (1 << all[2].log_cols) << self.keys.log_rows()];
			self.keys.rows(&all[2], &mut keys);
			let mut hashes = vec![0; (1 << all[3].log_cols) << self.asked.log_rows()];
			self.asked.rows(&all[3], &mut hashes);
			let mut locks = vec![0; (1 << all[4].log_cols) << self.locks.log_rows()];
			self.locks.rows(&all[4], &mut locks);
			let tables = [
				table(&all[0], &policy),
				table(&all[2], &keys),
				table(&all[3], &hashes),
				table(&all[4], &locks),
			];
			then(&tables)
		}
	}

	/// The kinds of what the rest of a block takes from these tables.
	const TAKEN: [u32; 4] = [LOGIC, ENTRY, COIN_CLIMB, SIGNED];

	/// What `tables` say that isn't said between them, each of a kind of
	/// `known`, if they're true.
	fn said_by(tables: &[Table], known: &[u32]) -> Option<Lists> {
		let held = tables.iter().all(|table| table.broken().is_none());
		held.then(|| said_past(tables, known)).flatten()
	}

	/// The same of tables that are true.
	fn said_past(tables: &[Table], known: &[u32]) -> Option<Lists> {
		let (mut sent, mut received) = (Vec::new(), Vec::new());
		for table in tables {
			let (sends, receives) = table.traffic();
			sent.extend(sends);
			received.extend(receives);
		}
		received.retain(|list| match sent.iter().position(|other| other == list) {
			Some(at) => {
				sent.swap_remove(at);
				false
			}
			None => true,
		});
		let kind = |list: &Vec<F>| known.contains(&(list[0].0 as u32));
		let all = sent.iter().chain(&received).all(kind);
		let sorted = |mut lists: Vec<Vec<F>>| {
			lists.sort_by_key(|list| list.iter().map(|e| e.0).collect::<Vec<_>>());
			lists
		};
		all.then(|| [sorted(sent), sorted(received)])
	}

	fn hash_elements(hash: &Hash) -> [F; 2] {
		let words = words(hash);
		[element(&words[..4]), element(&words[4..])]
	}

	/// What's said of `entries`, put on a list where it has as many blocks as
	/// `registers` count: which then count them too.
	fn listed(registers: &mut Registers, entries: &[Entry]) -> Vec<Vec<F>> {
		let blocks = entries.iter().flat_map(|entry| {
			let (blocks, count) = entry.blocks();
			blocks.into_iter().take(count)
		});
		let lists = (registers.count..).zip(blocks).map(|(count, block)| {
			let block = block.as_chunks::<4>().0;
			let head = std::iter::once(element(&[ENTRY, count]));
			head.chain(block.iter().map(|part| element(part))).collect()
		});
		let lists: Vec<Vec<F>> = lists.collect();
		registers.count += lists.len() as u32;
		lists
	}

	/// What the logic has the policy say: what's put on the list;
	/// who's asked to have signed; and the registers as they were and are.
	fn expected(before: &Registers, given: &Given, slots: &dyn Fn(u32) -> Slot) -> Lists {
		expected_with(before, given, slots, false)
	}

	/// The same, of a coin whose lowest levels are climbed, or not: whoever climbs
	/// is told of it, and puts it on the list, and a block more.
	fn expected_with(
		before: &Registers,
		given: &Given,
		slots: &dyn Fn(u32) -> Slot,
		climbs: bool,
	) -> Lists {
		let mut after = *before;
		let spending = after
			.policy(&DEV, given.shown, given.input, |height| Some(slots(height)))
			.unwrap();
		let change = &spending.change;
		let coin = Entry::Spent {
			position: change.position,
			coin: change.before,
			climbed: None,
		};
		let mut sent = listed(&mut after, &[coin]);
		if climbs {
			sent[0][0] = element(&[COIN_CLIMB, before.count]);
			after.count += 1;
		}
		let mut entries = Vec::new();
		entries.extend(spending.aged.map(|aged| Entry::Aged {
			height: aged.before.height,
			first: aged.before.first,
		}));
		entries.extend(given.shown.secret.map(|secret| Entry::Shown { secret }));
		sent.extend(listed(&mut after, &entries));
		sent.push(said(NUMBER + 1, &after).to_vec());
		sent.extend(given.shown.signers().map(|key| {
			let ([k0, k1], [m0, m1]) = (hash_elements(key), hash_elements(&spending.message));
			vec![element(&[SIGNED]), k0, k1, m0, m1]
		}));
		sent.sort_by_key(|list| list.iter().map(|e| e.0).collect::<Vec<_>>());
		[sent, vec![said(NUMBER, before).to_vec()]]
	}

	/// What a policy is given as whoever keeps the rules gives it: the slot of
	/// the block it says the beginning of.
	fn honest<'a>(shown: &'a Shown<'a>, input: &'a Input) -> Given<'a> {
		let aged = policy::made_before(HEIGHT, shown.way.older).filter(|_| shown.way.older > 1);
		Given {
			shown,
			input,
			aged: aged.map(slot),
		}
	}

	/// Whether the tables say of the policy what the logic has it do.
	fn holds(before: &Registers, given: &Given) -> bool {
		let slots = |height| slot(height);
		made(before, given).said() == Some(expected(before, given, &slots))
	}

	#[test]
	fn the_circuits() {
		let shapes = circuits().each_ref().map(|circuit| {
			assert!(circuit.muls.is_empty() && circuit.public_sends.is_empty());
			(
				circuit.log_cols,
				circuit.constraints.len(),
				circuit.sends.len(),
				circuit.receives.len(),
			)
		});
		assert_eq!(
			shapes[..3],
			[(9, 558, 19, 2), (8, 160, 5, 1), (7, 84, 3, 1)]
		);
	}

	/// Ways with each condition, alone and together, and those with none.
	fn ways() -> Vec<(Way<'static>, Shown<'static>)> {
		const KEYS: [Address; 3] = [A, B, C];
		static MANY: [Address; policy::KEYS] = [A; policy::KEYS];
		let secret = [8; 32];
		let lock = Some(policy::lock(&secret));
		let (cover, channel) = ([9; 32], [0xc4; 32]);
		let signed = Way::signed(2, &KEYS);
		let state = Outputs::Channel { channel, above: 6 };
		let plain = [
			Way::OPEN,
			Way::signed(1, &KEYS[..1]),
			signed,
			Way::signed(policy::KEYS as u8, &MANY),
			Way {
				after: HEIGHT,
				..signed
			},
			Way { older: 1, ..signed },
			Way { older: 2, ..signed },
			Way {
				older: 200,
				after: 5,
				..signed
			},
			Way {
				outputs: Outputs::These(cover),
				..Way::OPEN
			},
			Way {
				outputs: Outputs::These(cover),
				older: 144,
				..signed
			},
		];
		let mut all: Vec<_> = plain.into_iter().map(|way| (way, show(way))).collect();
		for way in [
			Way { lock, ..Way::OPEN },
			Way {
				lock,
				older: 3,
				..signed
			},
		] {
			let shown = Shown {
				secret: Some(secret),
				..show(way)
			};
			all.push((way, shown));
		}
		for (number, lock) in [(7, None), (u32::MAX, None), (8, lock)] {
			let way = Way {
				outputs: state,
				lock,
				older: 9,
				..signed
			};
			let shown = Shown {
				state: number,
				cover,
				secret: lock.map(|_| secret),
				signing: 0b101,
				..show(way)
			};
			all.push((way, shown));
		}
		all
	}

	/// A policy's row, with its keys' and its secret's, is the logic's step:
	/// it leaves what the logic does, asks for the same changes and the same
	/// signatures, and everything else it asks is done.
	#[test]
	fn a_policy_is_the_logics_step() {
		for (way, shown) in ways() {
			let before = begun();
			let input = input(first_of(HEIGHT - 250) - 1);
			assert!(holds(&before, &honest(&shown, &input)), "{way:?}");
			// After a signer too, and whichever way of the policy it is.
			let mut signed = before;
			signed.signer(&C).unwrap();
			for index in [0, 3, 8, 15] {
				let shown = Shown { index, ..shown };
				assert!(holds(&signed, &honest(&shown, &input)), "{way:?} {index}");
			}
		}
	}

	/// Its coin may be climbed from ahead of its block: then it's said to whoever
	/// climbs, and what comes after it on the list is one block further on.
	#[test]
	fn a_policys_coin_may_be_climbed_from() {
		for (way, shown) in ways() {
			let (before, input) = (begun(), input(first_of(HEIGHT - 250) - 1));
			let given = honest(&shown, &input);
			let mut climbed = made(&before, &given);
			assert_eq!(climbed.row[at::CLIMBS], 0);
			climbed.row[at::CLIMBS] = !0;
			let expected = expected_with(&before, &given, &slot, true);
			assert_eq!(climbed.said(), Some(expected), "{way:?}");
			climbed.row[at::CLIMBS] = 1;
			assert_eq!(climbed.said(), None);
		}
	}

	/// The first of the inputs is below what the logic has it below: not the
	/// position itself, nor any past it, of the block's or the older one's.
	#[test]
	fn an_input_is_as_old_as_the_way_asks() {
		let keys = [A];
		for older in [0, 1, 2, 144, 300] {
			let way = Way {
				older,
				..Way::signed(1, &keys)
			};
			let shown = show(way);
			let then = policy::made_before(HEIGHT, older).unwrap();
			let below = first_of(then);
			for (position, kept) in [
				(0, true),
				(below - 1, true),
				(below, false),
				(below + 1, false),
				(first_of(HEIGHT), false),
				(below + (1 << 32), false),
				((1 << 48) - 1, false),
			] {
				let input = input(position);
				let given = honest(&shown, &input);
				assert_eq!(
					made(&begun(), &given).said().is_some(),
					kept,
					"{older} {position}"
				);
				if kept {
					assert!(holds(&begun(), &given));
				}
			}
			if older < 2 {
				continue;
			}
			// Another block's slot is no use, nor none; nor one said to be of
			// that block, which isn't what's there.
			let input = input(below);
			for given in [
				Given {
					aged: None,
					..honest(&shown, &input)
				},
				Given {
					aged: Some(slot(then + 1)),
					..honest(&shown, &input)
				},
			] {
				assert_eq!(made(&begun(), &given).said(), None, "{older}");
			}
			let false_slot = Slot {
				first: below + 1,
				..slot(then)
			};
			let given = Given {
				aged: Some(false_slot),
				..honest(&shown, &input)
			};
			// It's on the list, for whoever knows the block to refuse.
			let [sent, _] = made(&begun(), &given).said().unwrap();
			let aged = |first: u64| {
				let mut registers = Registers {
					count: 6,
					..begun()
				};
				let entry = Entry::Aged {
					height: then,
					first,
				};
				listed(&mut registers, &[entry]).remove(0)
			};
			assert!(sent.contains(&aged(below + 1)) && !sent.contains(&aged(below)));
		}
		// Older than the chain, or past what may be asked: no block to say so.
		let way = Way {
			older: 301,
			..Way::signed(1, &keys)
		};
		let (shown, input) = (show(way), input(3));
		for aged in [
			None,
			Some(slot(1)),
			Some(Slot {
				height: 0,
				..slot(1)
			}),
		] {
			let given = Given {
				shown: &shown,
				input: &input,
				aged,
			};
			let said = made(&begun(), &given).said();
			// (The genesis' has no slot: what's asked for isn't there.)
			let height = aged.map_or(1, |slot| slot.height);
			assert_eq!(said.is_some(), height == 0);
		}
	}

	/// The least age is 65,535 at the most, as the slots go round after: one
	/// more, and the slot is still there to be asked for.
	#[test]
	fn an_age_is_of_sixteen_bits() {
		let mut registers = begun();
		(registers.height, registers.first) = (70_000, first_of(70_000));
		let (way, input) = (
			Way {
				older: u16::MAX,
				..Way::OPEN
			},
			input(3),
		);
		let shown = show(way);
		let then = policy::made_before(70_000, u16::MAX).unwrap();
		let given = Given {
			shown: &shown,
			input: &input,
			aged: Some(slot(then)),
		};
		let mut made = made(&registers, &given);
		assert!(made.said().is_some());
		made.row[at::OLDER] += 1;
		made.row[at::THEN] -= 1;
		let words = row_words(Kind::Policy, &made.row);
		assert!(table(own(Kind::Policy), &words).broken().is_some());
	}

	/// Whatever a way asks that isn't so: a row that's made as if it were
	/// isn't true, or asks for what isn't done.
	#[test]
	fn what_a_way_asks_has_to_be_so() {
		let keys = [A, B, C];
		let signed = Way::signed(2, &keys);
		let input = input(3);
		let refused = |shown: &Shown| {
			let mut registers = begun();
			let refused = registers.policy(&DEV, shown, &input, |height| Some(slot(height)));
			assert!(refused.is_err(), "{shown:?}");
			assert_eq!(
				made(&begun(), &honest(shown, &input)).said(),
				None,
				"{shown:?}"
			);
			refused.unwrap_err()
		};
		// A block too early.
		let way = Way {
			after: HEIGHT + 1,
			..signed
		};
		assert_eq!(refused(&show(way)), Broken::TooEarly);
		assert_eq!(
			refused(&show(Way {
				after: u32::MAX,
				..signed
			})),
			Broken::TooEarly
		);
		// Another secret than the lock's; none; and one that no lock asks.
		let lock = Some(policy::lock(&[8; 32]));
		let locked = show(Way { lock, ..signed });
		let another = Shown {
			secret: Some([9; 32]),
			..locked
		};
		assert_eq!(refused(&another), Broken::Locked);
		assert_eq!(refused(&locked), Broken::Locked);
		// A state that isn't above the way's, or one of no channel.
		let outputs = Outputs::Channel {
			channel: [1; 32],
			above: 6,
		};
		let channel = show(Way { outputs, ..signed });
		for state in [0, 5, 6] {
			let shown = Shown {
				state,
				cover: [9; 32],
				..channel
			};
			assert_eq!(refused(&shown), Broken::OldState);
		}
		assert_eq!(
			refused(&Shown {
				state: 1,
				..show(signed)
			}),
			Broken::OldState
		);
		// Other outputs than the way's; and some, where it binds none.
		let these = show(Way {
			outputs: Outputs::These([9; 32]),
			..signed
		});
		for shown in [these, show(signed)] {
			assert_eq!(
				refused(&Shown {
					cover: [8; 32],
					..shown
				}),
				Broken::NotCovered
			);
		}
		// Too few signing, or too many, or one that isn't there.
		for signing in [0, 0b1, 0b100, 0b111] {
			assert_eq!(
				refused(&Shown {
					signing,
					..show(signed)
				}),
				Broken::Unsigned
			);
		}
		// A way that isn't one: of keys that none need sign, or more to sign
		// than there are, or a channel that nobody signs; or of too many keys.
		let many = [A; policy::KEYS + 1];
		for way in [
			Way::signed(0, &keys),
			Way::signed(4, &keys),
			Way::signed(1, &[]),
			Way {
				outputs,
				..Way::OPEN
			},
			Way::signed(1, &many),
		] {
			let shown = Shown {
				state: way.binds().into(),
				..show(way)
			};
			let shown = Shown {
				state: 7 * shown.state,
				..shown
			};
			assert_eq!(refused(&shown), Broken::Unsigned);
		}
		// After an output, or while there are outputs to come that another
		// binds.
		for last in [Last::Output, Last::Covered] {
			let registers = Registers { last, ..begun() };
			let shown = show(signed);
			assert_eq!(made(&registers, &honest(&shown, &input)).said(), None);
		}
	}

	/// What's shown can be changed only for another policy's, which isn't
	/// what's spent: the way's masks are held to what it's hashed as having,
	/// and what it has not is nothing.
	#[test]
	fn what_a_way_has_is_in_its_hash() {
		let spare: [(usize, u32); 5] = [
			(at::THESE, policy::THESE.into()),
			(at::CHANNEL, policy::CHANNEL.into()),
			(at::LOCKED, policy::LOCKED.into()),
			(at::AGED, 0),
			(at::SIGNS, 0),
		];
		let input = input(3);
		for (way, shown) in ways() {
			let whole = made(&begun(), &honest(&shown, &input));
			// A mask the other way about: the row isn't true, though what
			// it's hashed as having goes with it.
			for (mask, bit) in spare {
				let mut changed = whole.row;
				changed[mask] ^= !0;
				for has in [0, bit] {
					let mut changed = changed;
					changed[at::HAS] ^= has;
					let made = Made {
						row: changed,
						..clone(&whole)
					};
					assert_eq!(made.said(), None, "{way:?} {mask}");
				}
			}
		}
	}

	fn clone(made: &Made) -> Made {
		Made {
			row: made.row,
			keys: made.keys.clone(),
			asked: made.asked.clone(),
			locks: made.locks.clone(),
		}
	}

	/// A bit of any word of a policy's row, or of a key's, changed: a row
	/// isn't true, or something is asked that isn't done, or it isn't what
	/// the logic has.
	#[test]
	fn nothing_can_be_changed() {
		let mut rng = FuzzRng::new(8);
		let input = input(3);
		for (way, shown) in ways() {
			let whole = made(&begun(), &honest(&shown, &input));
			let said = whole.said();
			assert!(said.is_some());
			let circuit = own(Kind::Policy);
			let words = row_words(Kind::Policy, &whole.row);
			let lists = table(circuit, &words).traffic();
			for word in 0..at::FREE {
				let mut changed = whole.row;
				changed[word] ^= 1 << rng.below(32);
				let words = row_words(Kind::Policy, &changed);
				let table = table(circuit, &words);
				let held = table.broken().is_none();
				let same = held && asks_the_same(&lists, &table.traffic());
				assert!(!same, "{way:?} word {word}");
			}
			for at in 0..whole.keys.len().min(3) {
				for word in 0..key_at::FREE {
					let mut changed = clone(&whole);
					changed.keys.rows[at][word] ^= 1 << rng.below(32);
					let now = changed.said_but_key(at);
					assert_ne!(now, said, "{way:?} key {at} word {word}");
				}
			}
		}
	}

	/// All that follows in `row` from what it shows, made again after a rule
	/// of it is broken: each hash truly, and the climb from the way, if it
	/// `climbs`. So nothing but the rule itself can tell.
	fn follow(row: &mut Free, input: &Input, before: &Registers, climbs: bool) -> Compressions {
		use at::*;
		let mut asked = Compressions::with_room(256);
		let eight = |row: &Free, at: usize| -> [u32; 8] { std::array::from_fn(|i| row[at + i]) };
		let put = |row: &mut Free, at: usize, hash: [u32; 8]| {
			row[at..][..8].copy_from_slice(&hash);
		};
		let mut bytes = [0; 116];
		let said = row[LISTED..][..24].iter().chain(&row[NEED..][..5]);
		for (four, word) in bytes.as_chunks_mut::<4>().0.iter_mut().zip(said) {
			*four = word.to_le_bytes();
		}
		let [half, way] = two(&mut asked, Domain::Way, &bytes);
		put(row, HALF, half);
		put(row, WAY, way);
		let mut node = way;
		for level in 0..LEVELS {
			let pair = PAIRS + 16 * level;
			if climbs {
				let second = if row[SIDES + level] == 0 { 0 } else { 8 };
				put(row, pair + second, node);
			}
			let (left, right) = (eight(row, pair), eight(row, pair + 8));
			node = pair_hashed(&mut asked, (Domain::WayNode, 0), &left, &right);
			put(row, NODES + 8 * level, node);
		}
		let (of, cover) = (eight(row, OF), eight(row, COVER));
		let mut message = words(&before.id);
		let mut bound = std::array::from_fn(|at| of[at] ^ cover[at]);
		if row[CHANNEL] != 0 {
			let begun = pair_hashed(&mut asked, (Domain::Channel, 0), &start(&DEV), &of);
			message = pair_hashed(
				&mut asked,
				(Domain::ChannelState, row[STATE]),
				&begun,
				&cover,
			);
			put(row, BEGUN, begun);
			put(row, SIGNED, message);
			bound = cover;
		}
		put(row, MESSAGE, message);
		let first = pair_hashed(&mut asked, (Domain::Policy, 0), &words(&before.body), &node);
		let second = pair_hashed(&mut asked, (Domain::WayShown, row[STATE]), &first, &way);
		put(row, BODIES, first);
		put(row, BODIES + 8, second);
		let from = (&bytes_of(&node), &bytes_of(&second), before.spent);
		spent_words(row, [LEAF, BODY, SPENT], from, input, &mut asked);
		let binds = row[THESE] ^ row[CHANNEL] != 0;
		put(row, KEY, if binds { bound } else { node });
		let left = if binds { Last::Covered } else { Last::Signer };
		row[super::super::at::AFTER + 1] = code(left);
		asked
	}

	/// Someone who breaks a rule of a policy's row, and is right in all else:
	/// what's shown first; what's changed of it; and then what's said of what
	/// follows that doesn't.
	struct Cheat<'a> {
		given: Given<'a>,
		/// Whose keys sign, if they aren't the keys shown, and what.
		keyed: Option<(Shown<'a>, Hash)>,
		climbs: bool,
	}

	impl Cheat<'_> {
		fn made(&self, shows: impl Fn(&mut Free), says: impl Fn(&mut Free)) -> Made {
			let before = begun();
			let mut made = made(&before, &self.given);
			shows(&mut made.row);
			made.asked = follow(&mut made.row, self.given.input, &before, self.climbs);
			says(&mut made.row);
			made.keys.clear();
			let message = std::array::from_fn(|i| made.row[at::MESSAGE + i]);
			let (keyed, message) = self
				.keyed
				.unwrap_or((*self.given.shown, bytes_of(&message)));
			made.keys.push(&message, &keyed, &mut made.asked);
			made
		}
	}

	/// Someone who breaks nothing, given `given`.
	fn cheat<'a>(given: Given<'a>) -> Cheat<'a> {
		Cheat {
			given,
			keyed: None,
			climbs: true,
		}
	}

	fn same(_: &mut Free) {}

	/// `words` of a row, from `at` on.
	fn set(row: &mut Free, at: usize, words: &[u32]) {
		row[at..][..words.len()].copy_from_slice(words);
	}

	/// The way that a row shows, as it's hashed.
	fn way_of(made: &Made) -> Hash {
		bytes_of(&std::array::from_fn(|i| made.row[at::WAY + i]))
	}

	#[test]
	fn who_breaks_nothing_is_taken() {
		// So what's refused below is refused for the rule that's broken.
		let input = input(3);
		for (way, shown) in ways() {
			let whole = made(&begun(), &honest(&shown, &input));
			let cheated = cheat(honest(&shown, &input)).made(same, same);
			assert!(whole.row == cheated.row, "{way:?}");
			assert_eq!(cheated.said(), whole.said());
			assert!(cheated.said().is_some());
		}
	}

	#[test]
	fn a_way_that_isnt_the_policys_is_refused() {
		// One that anybody can spend by, with the way up of the policy's own:
		// the address is the policy's.
		let (keys, input) = ([A, B, C], input(3));
		let (own, open) = (show(Way::signed(2, &keys)), show(Way::OPEN));
		let theirs = made(&begun(), &honest(&own, &input)).row;
		for level in 0..LEVELS {
			let cheat = Cheat {
				climbs: false,
				..cheat(honest(&open, &input))
			};
			// From another way, or from another place on the way up.
			let made = cheat.made(
				|row| {
					let from = at::PAIRS + 16 * level;
					row[from..at::NODES].copy_from_slice(&theirs[from..at::NODES]);
				},
				same,
			);
			let address = std::array::from_fn(|i| made.row[at::ADDRESS + i]);
			assert_eq!(bytes_of(&address), own.address());
			assert_eq!(made.said(), None, "level {level}");
		}
	}

	#[test]
	fn a_side_is_one_or_the_other() {
		// The two of a pair differ in a bit of each word: so a side of that
		// bit alone would do as well.
		let input = input(3);
		let way = Way::OPEN;
		let mut beside = BESIDE;
		beside[0] = bytes_of(&words(&way.hash()).map(|word| word ^ 1));
		let shown = Shown {
			beside: &beside,
			..show(way)
		};
		let cheat = cheat(honest(&shown, &input));
		assert!(cheat.made(same, same).said().is_some());
		let made = cheat.made(|row| row[at::SIDES] = 1, same);
		assert_eq!(made.said(), None);
	}

	/// Ways that aren't: each of what no way of a policy has together, but
	/// which could be hashed, and paid to.
	#[test]
	fn a_way_of_no_kind_is_refused() {
		let (keys, input) = ([A, B, C], input(3));
		let (these, channel) = (u32::from(policy::THESE), u32::from(policy::CHANNEL));
		let locked = u32::from(policy::LOCKED);
		let signed = Way::signed(2, &keys);
		let cover = [9; 32];
		let bound = show(Way {
			outputs: Outputs::These(cover),
			..signed
		});
		let state = Shown {
			state: 7,
			cover,
			..show(Way {
				outputs: Outputs::Channel {
					channel: [0xc4; 32],
					above: 6,
				},
				..signed
			})
		};
		let signed = show(signed);
		let refused = |shown: &Shown, shows: &dyn Fn(&mut Free)| {
			let made = cheat(honest(shown, &input)).made(shows, same);
			assert_eq!(made.said(), None);
			way_of(&made)
		};
		// A channel's with outputs of its own too.
		refused(&state, &|row| {
			row[at::THESE] = !0;
			row[at::HAS] = these | channel;
			set(row, at::OF, &[0; 8]);
		});
		// A channel's, shown as one that binds the outputs whose hash is the
		// channel's name; and one of a lock that nothing comes to, with none.
		let way = refused(&bound, &|row| row[at::HAS] = channel);
		let outputs = Outputs::Channel {
			channel: cover,
			above: 0,
		};
		let own = Way {
			outputs,
			..Way::signed(2, &keys)
		};
		assert_eq!(way, own.hash());
		let way = refused(&signed, &|row| row[at::HAS] = locked);
		let own = Way {
			lock: Some(NOTHING),
			..Way::signed(2, &keys)
		};
		assert_eq!(way, own.hash());
		// A lock, or outputs, that it isn't said to have; and a number that a
		// state is above, with no channel.
		refused(&signed, &|row| set(row, at::LOCK, &[5; 8]));
		refused(&signed, &|row| set(row, at::OF, &[5; 8]));
		refused(&signed, &|row| row[at::ABOVE] = 1);
		// Keys, and none that has to sign.
		let shown = show(Way::signed(1, &keys[..1]));
		let none = Shown {
			way: Way::signed(0, &keys[..1]),
			signing: 0,
			..shown
		};
		let cheat = Cheat {
			keyed: Some((none, begun().id)),
			..cheat(honest(&shown, &input))
		};
		let made = cheat.made(|row| row[at::NEED] = 0, same);
		assert_eq!((made.said(), way_of(&made)), (None, none.way.hash()));
	}

	/// What a policy's row says to the items after it, or to its keys, and
	/// isn't so.
	#[test]
	fn what_follows_from_a_way_is_said() {
		let keys = [A, B, C];
		let signed = show(Way::signed(2, &keys));
		let bound = show(Way {
			outputs: Outputs::These([9; 32]),
			..signed.way
		});
		let state = Shown {
			state: 7,
			cover: [9; 32],
			..show(Way {
				outputs: Outputs::Channel {
					channel: [0xc4; 32],
					above: 6,
				},
				..signed.way
			})
		};
		let left = super::super::at::AFTER + 1;
		let low = input(3);
		let refused = |shown: &Shown, says: &dyn Fn(&mut Free)| {
			let made = cheat(honest(shown, &low)).made(same, says);
			assert_eq!(made.said(), None, "{shown:?}");
		};
		// That it binds none, or as if it did.
		refused(&bound, &|row| row[left] = code(Last::Signer));
		refused(&state, &|row| row[left] = code(Last::Signer));
		refused(&signed, &|row| row[left] = code(Last::Covered));
		for last in [0, code(Last::Head), code(Last::Output), 2 | 8] {
			refused(&signed, &|row| row[left] = last);
			refused(&bound, &|row| row[left] = last);
		}
		// Another's key in hand, whose outputs could be spent next; and other
		// outputs than those that are bound.
		for shown in [&signed, &bound, &state] {
			refused(shown, &|row| set(row, at::KEY, &words(&[6; 32])));
		}
		// Something else for the keys to sign: which they might have. The ID,
		// in place of a channel's state; and another's.
		refused(&state, &|row| set(row, at::MESSAGE, &words(&begun().id)));
		for shown in [&signed, &state] {
			refused(shown, &|row| set(row, at::MESSAGE, &[5; 8]));
		}
		// That what's spent is below what it's below: of a way that asks an
		// age, and of one that doesn't.
		for older in [0, 144] {
			let shown = show(Way {
				older,
				..signed.way
			});
			let position = first_of(policy::made_before(HEIGHT, older).unwrap());
			let input = input(position);
			let below = wide::<2>(u128::from(position) + 1);
			let cheat = cheat(honest(&shown, &input));
			let made = cheat.made(same, |row| set(row, at::BELOW, &below));
			assert_eq!(made.said(), None, "{older}");
		}
	}

	#[test]
	fn a_key_that_signs_is_counted_and_asked() {
		let input = input(3);
		// Two to sign, of which one does; and the count said to come out.
		let keys = [A, B, C];
		let shown = show(Way::signed(2, &keys));
		let one = Shown {
			signing: 0b1,
			..shown
		};
		let mut made = made(&begun(), &honest(&one, &input));
		assert_eq!(made.said(), None);
		made.keys.rows[2][key_at::LEFT_THEN] = 0;
		assert_eq!(made.said(), None);
		// One that's counted, and is said to sign in the lowest bit alone:
		// what it'd be asked is nothing, of a key and an ID of even words.
		let keys = [[2; 32], [4; 32]];
		let shown = show(Way::signed(2, &keys));
		let before = Registers {
			id: [8; 32],
			..begun()
		};
		let mut made = super::tests::made(&before, &honest(&shown, &input));
		assert!(made.said().is_some());
		made.keys.rows[1][key_at::SIGNS] = 1;
		assert_eq!(made.said(), None);
		// A row in use in some places alone.
		let mut keys = Keys::with_room(1);
		let mut row = [0; key_at::FREE];
		row[key_at::ON] = WAY_KEYS;
		keys.rows.push(row);
		let mut words = vec![0; 1 << circuits()[2].log_cols];
		keys.rows(&circuits()[2], &mut words);
		assert!(table(&circuits()[2], &words).broken().is_some());
	}

	/// The keys are a thread from none to all the way lists: none can be left
	/// out, put in, or said to sign and not be asked to.
	#[test]
	fn every_key_is_in_the_thread() {
		let keys = [A, B, C];
		let (shown, input) = (show(Way::signed(2, &keys)), input(3));
		let whole = made(&begun(), &honest(&shown, &input));
		assert!(whole.said().is_some());
		// Two keys said to have signed, of which one isn't said to.
		let mut changed = clone(&whole);
		changed.keys.rows[1][key_at::SIGNS] = 0;
		assert_eq!(changed.said(), None);
		// The keys of the list in another order; the first alone, twice; and
		// one that isn't of the list, in the place of one.
		for other in [[B, A, C], [A, A, C], [A, B, [3; 32]]] {
			let other = show(Way::signed(2, &other));
			let given = honest(&shown, &input);
			assert_eq!(made_with(&begun(), &given, &other).said(), None);
		}
		// One key left out, or one more.
		for rows in [vec![0, 1], vec![0, 1, 2, 2], vec![0, 2], vec![]] {
			let mut changed = clone(&whole);
			changed.keys.rows = rows.iter().map(|at| whole.keys.rows[*at]).collect();
			assert_eq!(changed.said(), None, "{rows:?}");
		}
	}

	/// A covered output's row, and the hashing it asks.
	fn covered_said(before: &Registers, given: (&Output, &Hash)) -> Option<Lists> {
		let mut asked = Compressions::with_room(8);
		let row = covered_row(NUMBER, before, given, &mut asked);
		covered_row_said(&row, &asked)
	}

	fn covered_row_said(row: &Free, asked: &Compressions) -> Option<Lists> {
		let all = circuits();
		let words = row_words(Kind::Covered, row);
		let mut hashes = vec![0; (1 << all[3].log_cols) << asked.log_rows()];
		asked.rows(&all[3], &mut hashes);
		let tables = [table(&all[1], &words), table(&all[3], &hashes)];
		said_by(&tables, &[LOGIC, ENTRY])
	}

	/// The outputs that a policy binds come after it, each in its turn, and
	/// then it's as after any output; and they go on the list, with no position.
	/// None else will do, nor the last of them as if there were more, nor the
	/// first as if there weren't.
	#[test]
	fn the_outputs_a_policy_binds_are_the_logics() {
		let outputs = [
			output(&A, 5, &[1; 16]),
			output(&B, 6, &[2; 16]),
			output(&C, 7, &[3; 16]),
		];
		let mut registers = Registers {
			key: policy::cover(&outputs),
			last: Last::Covered,
			..begun()
		};
		for (at, output) in outputs.iter().enumerate() {
			let rest = policy::cover(&outputs[at + 1..]);
			let mut after = registers;
			let coin = after.covered(output, &rest).unwrap().after;
			let mut sent = listed(&mut after, &[Entry::Made { coin }]);
			sent.push(said(NUMBER + 1, &after).to_vec());
			sent.sort_by_key(|list| list.iter().map(|e| e.0).collect::<Vec<_>>());
			let lists = [sent, vec![said(NUMBER, &registers).to_vec()]];
			assert_eq!(covered_said(&registers, (output, &rest)), Some(lists));
			// Another output, or the hash of others after it; after another
			// item; or of no value.
			let other = &outputs[(at + 1) % 3];
			assert_eq!(covered_said(&registers, (other, &rest)), None);
			assert_eq!(covered_said(&registers, (output, &[5; 32])), None);
			for last in [Last::Head, Last::Signer, Last::Output] {
				let registers = Registers { last, ..registers };
				assert_eq!(covered_said(&registers, (output, &rest)), None);
			}
			let nothing = crate::transaction::output(&A, 0, &[1; 16]);
			let bound = Registers {
				key: policy::cover(&[nothing]),
				..registers
			};
			assert_eq!(covered_said(&bound, (&nothing, &NOTHING)), None);
			// Said to be the last when it isn't. (To say there's more after
			// the last leaves the thread at a hash that no output has.)
			let mut asked = Compressions::with_room(8);
			let mut row = covered_row(NUMBER, &registers, (output, &rest), &mut asked);
			assert!(covered_row_said(&row, &asked).is_some());
			row[covered_at::MORE] ^= !0;
			row[super::super::at::AFTER + 1] ^= 4 | 8;
			let held = covered_row_said(&row, &asked).is_some();
			assert_eq!(held, rest == NOTHING);
			// Said to be after something else than it is; or more to come in
			// some places alone, which is after nothing at all.
			let left = super::super::at::AFTER + 1;
			let mut asked = Compressions::with_room(8);
			let row = covered_row(NUMBER, &registers, (output, &rest), &mut asked);
			for last in [0, code(Last::Head), code(Last::Signer), 4 | 8] {
				let mut row = row;
				row[left] = last;
				assert_eq!(covered_row_said(&row, &asked), None);
				row[covered_at::MORE] = (last ^ 4) & (4 | 8);
				assert_eq!(covered_row_said(&row, &asked), None);
			}
			registers = after;
		}
		assert_eq!((registers.count, registers.last), (8, Last::Output));
		// A policy binds nothing it could go on from, if it says it binds the
		// outputs whose hash is nothing.
		let bound = Registers {
			key: NOTHING,
			last: Last::Covered,
			..begun()
		};
		assert_eq!(covered_said(&bound, (&outputs[0], &NOTHING)), None);
	}

	#[test]
	fn nothing_of_a_bound_output_can_be_changed() {
		let mut rng = FuzzRng::new(9);
		let (output, rest) = (output(&A, 5, &[1; 16]), [6; 32]);
		let leaf = domain::hash(Domain::Output, &[&output]);
		let before = Registers {
			key: policy::covered(&leaf, &rest),
			last: Last::Covered,
			..begun()
		};
		let mut asked = Compressions::with_room(8);
		let row = covered_row(NUMBER, &before, (&output, &rest), &mut asked);
		assert!(covered_row_said(&row, &asked).is_some());
		let circuit = own(Kind::Covered);
		let words = row_words(Kind::Covered, &row);
		let before = table(circuit, &words).traffic();
		for word in 0..covered_at::FREE {
			let mut changed = row;
			changed[word] ^= 1 << rng.below(32);
			let words = row_words(Kind::Covered, &changed);
			let table = table(circuit, &words);
			let held = table.broken().is_none();
			let same = held && asks_the_same(&before, &table.traffic());
			assert!(!same, "word {word}");
		}
	}

	/// Policies at random, some of what they ask so and some not: the tables
	/// take those that the logic does, and none else.
	#[test]
	fn the_tables_take_what_the_logic_does() {
		let mut rng = FuzzRng::new(10);
		let all = [A, B, C, [4; 32], [5; 32]];
		let (mut taken, mut refused) = (0, 0);
		for round in 0..400 {
			let mut pick = |n: usize| rng.below(n);
			let count = pick(4);
			let from = pick(2);
			let keys = &all[from..from + count];
			let need = match pick(12) {
				0 => count as u8 + 1,
				1 => 0,
				_ => pick(count + 1) as u8,
			};
			let secret = [pick(2) as u8; 32];
			let cover = [pick(2) as u8; 32];
			let above = pick(3) as u32;
			let way = Way {
				need,
				keys,
				lock: (pick(3) == 0).then(|| policy::lock(&secret)),
				after: HEIGHT - 10 + pick(12) as u32,
				older: [0, 1, 2, 5, 300][pick(5)],
				outputs: match pick(3) {
					0 => Outputs::Any,
					1 => Outputs::These(cover),
					_ => Outputs::Channel {
						channel: [7; 32],
						above,
					},
				},
			};
			let is_channel = matches!(way.outputs, Outputs::Channel { .. });
			let shown = Shown {
				way,
				index: pick(16) as u8,
				beside: &BESIDE,
				signing: match pick(8) {
					0 => pick(1 << count) as u32,
					_ => (1 << need.min(31)) - 1,
				},
				secret: match pick(8) {
					0 => (pick(2) == 0).then_some([0; 32]),
					_ => way.lock.map(|_| secret),
				},
				state: match is_channel || pick(8) == 0 {
					true => above + pick(3) as u32,
					false => 0,
				},
				cover: match pick(8) == 0 || way.binds() {
					true => [pick(8).min(1) as u8; 32],
					false => NOTHING,
				},
			};
			let position = first_of(HEIGHT - 8) + pick(900) as u64;
			let input = input(position);
			let given = honest(&shown, &input);
			let mut registers = begun();
			let logic = registers.policy(&DEV, &shown, &input, |height| Some(slot(height)));
			// (A secret that no lock asks for has no row that could say so.)
			let stray = shown.secret.is_some() && way.lock.is_none();
			let said = made(&begun(), &given).said().filter(|_| !stray);
			match logic {
				Ok(_) => {
					taken += 1;
					assert!(holds(&begun(), &given), "{round}: {shown:?}");
				}
				Err(broken) => {
					refused += 1;
					assert_eq!(said, None, "{round}: {broken:?} {shown:?}");
				}
			}
		}
		assert!(taken > 60 && refused > 100, "{taken} {refused}");
	}

	/// Rows that aren't in use say nothing.
	#[test]
	fn a_row_not_in_use_says_nothing() {
		let keys = Keys::with_room(4);
		let mut words = vec![0; 1 << circuits()[2].log_cols];
		keys.rows(&circuits()[2], &mut words);
		let key = table(&circuits()[2], &words);
		assert_eq!((key.broken(), key.traffic()), (None, Default::default()));
		for kind in POLICY_KINDS {
			let words = row_words(kind, &[0; super::super::at::MOST]);
			let table = table(own(kind), &words);
			assert_eq!(
				(table.broken(), table.traffic()),
				(None, Default::default())
			);
			assert!(balanced(&[table]));
		}
	}

	#[test]
	fn nothing_allocates() {
		let mut items = Items::with_room(&DEV, [1, 1, 0, 0, 0, 0, 0, 1, 1]);
		items.clear_from(To::List, 0);
		let mut asked = Compressions::with_room(64);
		let (mut keys, mut locks) = (Keys::with_room(8), Locks::with_room(1));
		let listed = [A, B, C];
		let (cover, secret) = (output(&A, 5, &[1; 16]), [8; 32]);
		let way = Way {
			lock: Some(policy::lock(&secret)),
			outputs: Outputs::These(policy::cover(&[cover])),
			older: 7,
			..Way::signed(2, &listed)
		};
		let shown = Shown {
			secret: Some(secret),
			..show(way)
		};
		let input = input(3);
		let mut words: Vec<Vec<u32>> = [0, 1, 2]
			.map(|at| vec![0; 4 << circuits()[at].log_cols])
			.to_vec();
		let n = allocations_during(|| {
			let mut registers = begun();
			let put = (&mut keys, &mut locks);
			let slots = |height| Some(slot(height));
			(items.policy(&mut registers, (&shown, &input), slots, &mut asked, put)).unwrap();
			items
				.covered(&mut registers, (&cover, &NOTHING), &mut asked)
				.unwrap();
			for (at, kind) in POLICY_KINDS.into_iter().enumerate() {
				items.at_least(kind, 2);
				items.rows(kind, &circuits()[at], &mut words[at]);
			}
			keys.at_least(2);
			keys.rows(&circuits()[2], &mut words[2]);
		});
		assert_eq!(n, 0);
		assert_eq!((items.len(Kind::Policy), items.len(Kind::Covered)), (1, 1));
		assert_eq!((keys.len(), locks.len()), (3, 1));
		for (at, words) in words.iter().enumerate() {
			assert_eq!(table(&circuits()[at], words).broken(), None);
		}
		keys.clear();
		locks.clear();
		assert!(keys.is_empty() && locks.is_empty());
	}

	#[test]
	#[should_panic(expected = "more keys than there's room for")]
	fn more_keys_than_there_is_room_for() {
		let listed = [A, B, C];
		let shown = show(Way::signed(2, &listed));
		Keys::with_room(2).push(&[1; 32], &shown, &mut Compressions::with_room(8));
	}
}
