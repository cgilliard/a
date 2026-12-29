//! What a list says, done to the state (`docs/proof.md`, "Proving
//! transactions before the block is known").
//!
//! Transactions are proven ahead of their block, and what they do is put on a
//! list ([`crate::list`]). A part of a block takes such a list and does it:
//! each coin spent is taken out of the state, each coin made is given the next
//! position, and names and the blocks' slots are changed. It also sees to the
//! rules that nobody could who didn't know the block:
//!
//! - a commitment is the block's only one;
//! - a reveal is of a commitment that its block's slot keeps, of 6 to 288
//!   blocks before; and a block has five at the most;
//! - the block at a height began where the list says, if a policy was held to
//!   how old a coin is;
//! - and all that's spent and made is added up, for the block to balance.
//!
//! # The thread
//!
//! A row receives the registers ([`Registers`]) as the row before left them,
//! and sends them as it leaves them ([`crate::ask::DOING`]): the number of the
//! list's next block, whether the transaction in hand is done, what the block
//! has come to, and what of it doesn't change. Each row says the list's
//! blocks of its number ([`crate::ask::ENTRY`]), which the list's table takes
//! into the hash: so the rows go through the list in its order, and leave out
//! nothing. Whatever begins the part sends the first registers, and whatever
//! ends it receives the last ([`crate::part`]).
//!
//! # Left out
//!
//! A transaction may be left out, as one is that the block before had: its
//! blocks are gone through, and nothing's done. It's all of it or none.
//! Whether the transaction in hand is done changes only where one ends, and
//! what it changes to is the prover's to say.
//!
//! # A coin climbed from
//!
//! The list may have, of a coin spent, the node that its lowest levels come to,
//! with the coin and without it ([`crate::coin_climb`]). Then the prover may have
//! that node changed for the other, in place of taking the coin from its
//! position. The one is what the other does, as whoever climbed has proven: so
//! which is the prover's to say. It's to be the coin, where the state's node
//! isn't what it was, or another change is under it ([`Doing::climbed`]).
//!
//! # The tables
//!
//! - **Coins:** a row for a coin spent, with what was climbed from it if it was;
//!   a coin made; or a transaction's end. Or for any one block at all of a
//!   transaction that's left out.
//! - **Names and slots:** a row for an entry that does something to either: one
//!   block of the list, or two.
//!
//! What a row changes, it asks: of the coins, of the shared ways up
//! ([`crate::shared`]); of the names and the slots, of theirs
//! ([`crate::change`]). Nothing here says in what order the changes of a tree
//! are made: as there's one of a place, or each is of what the one before
//! left there, any order that can be comes to the same, but for the secrets
//! shown. Those are hashed in the order they're done in, which is the order the
//! block has them in, or its state isn't the one its header says.
//!
//! # Memory
//!
//! The circuits are made once, as the node starts; the rows are gathered into
//! room taken once ([`Doing::with_room`]), and made into the caller's memory.
//! After setup, nothing allocates.

use crate::ask::{CHANGE, DOING, ENTRY, NAME_CHANGE, SLOT_CHANGE};
use crate::block::words_of;
use crate::bus::{Bus, Gathered, Part, Silent};
use crate::circuit::{Circuit, Concrete, Ctx, Symbolic};
use crate::compression::Compressions;
use crate::domain::Domain;
use crate::field::F;
use crate::items::{
	added, all_held, block_of, bytes_of, call, gated, halves, hash, held, sum, wide,
};
use crate::list::{BLOCK, Block, Entry, kind};
use crate::logic::{Broken, Change, EMPTY, Named, Of, Slotted};
use crate::name::{self, REVEALS};
use crate::par;
use crate::slots::{NOTHING, SLOTS, Slot};

/// What each row leaves for the next.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Registers {
	/// The number of the list's next block.
	pub count: u32,
	/// Whether the transaction in hand is done, and not left out.
	pub does: bool,
	/// How many reveals the block has had.
	pub reveals: u32,
	/// The first position of the block's outputs, and its height: the same all
	/// through.
	pub first: u64,
	pub height: u32,
	/// The position the next coin made takes.
	pub next: u64,
	/// What has been spent, with the new coins; and what made.
	pub spent: u128,
	pub made: u128,
}

/// Where the registers' words are, as a row holds them and a list says them.
pub(crate) mod reg {
	pub const COUNT: usize = 0;
	pub const DOES: usize = 1;
	pub const REVEALS: usize = 2;
	pub const FIRST: usize = 3;
	pub const HEIGHT: usize = 5;
	pub const NEXT: usize = 6;
	pub const SPENT: usize = 8;
	pub const MADE: usize = 12;
	pub const WORDS: usize = 16;
}

/// How many elements the list of the thread is.
const PARTS: usize = 6;

/// The registers as a list says them, of the thread's `kind`: those that a row
/// may change, a part each, and those it doesn't.
pub(crate) fn said_as<'a, V>(
	kind: &'a [V],
	[count, first, next, spent, made]: [&'a [V]; PARTS - 1],
) -> [Part<'a, V>; PARTS] {
	[kind, count, first, next, spent, made].map(Some)
}

/// The parts of the registers' words `regs`.
fn parts<V>(regs: &[V]) -> [&[V]; PARTS - 1] {
	let words = |from: usize, count: usize| &regs[from..from + count];
	[
		words(reg::COUNT, 3),
		words(reg::FIRST, 3),
		words(reg::NEXT, 2),
		words(reg::SPENT, 4),
		words(reg::MADE, 4),
	]
}

impl Registers {
	/// Its words.
	pub(crate) fn words(&self) -> [u32; reg::WORDS] {
		let mut words = [0; reg::WORDS];
		words[reg::COUNT] = self.count;
		words[reg::DOES] = if self.does { !0 } else { 0 };
		words[reg::REVEALS] = self.reveals;
		words[reg::FIRST..][..2].copy_from_slice(&wide::<2>(self.first.into()));
		words[reg::HEIGHT] = self.height;
		words[reg::NEXT..][..2].copy_from_slice(&wide::<2>(self.next.into()));
		words[reg::SPENT..][..4].copy_from_slice(&wide::<4>(self.spent));
		words[reg::MADE..][..4].copy_from_slice(&wide::<4>(self.made));
		words
	}

	/// The list that says them, as it is on the bus.
	pub fn said(&self) -> [F; PARTS] {
		let words = self.words();
		let [count, first, next, spent, made] = parts(&words);
		[&[DOING], count, first, next, spent, made].map(element)
	}

	/// `entry`, the list's next, done or left out as the transaction in hand is:
	/// what it changes. `slots` gives the slot of the block at a height, if it's
	/// kept: this block's own, or one before. If it's refused, nothing's
	/// changed. After a transaction's end the next is done, until it's said to
	/// be left out.
	pub fn step(
		&mut self,
		entry: &Entry,
		mut slots: impl FnMut(u32) -> Option<Slot>,
	) -> Result<Does, Broken> {
		let (_, count) = entry.blocks();
		let mut after = *self;
		after.count = self.count.wrapping_add(count as u32);
		let mut does = Does::default();
		let named = |of, place, before, after| Named {
			of,
			place,
			before,
			after,
		};
		if !self.does {
			after.does = matches!(entry, Entry::End { .. });
			*self = after;
			return Ok(does);
		}
		match *entry {
			Entry::Spent { position, coin, .. } => {
				does.coin = Some(Change {
					position,
					before: coin,
					after: EMPTY,
				});
			}
			Entry::Made { coin } => {
				does.coin = Some(Change {
					position: self.next,
					before: EMPTY,
					after: coin,
				});
				after.next += 1;
			}
			Entry::End { spent, made } => {
				after.spent += spent;
				after.made += made;
			}
			Entry::Updated { place, was, record } => {
				does.named = Some(named(Of::Names, place, was, record));
			}
			Entry::Revealed {
				height,
				commitment,
				place,
				record,
			} => {
				if !name::in_time(height, self.height) {
					return Err(Broken::OutOfTime);
				}
				if self.reveals as usize >= REVEALS {
					return Err(Broken::TooMany);
				}
				let before = slots(height).filter(|slot| slot.commitment == commitment);
				let before = before.ok_or(Broken::NotCommitted)?;
				let after_it = before.revealed();
				does.slotted = Some(Slotted {
					before,
					after: after_it,
				});
				does.named = Some(named(Of::Names, place, EMPTY, record));
				after.reveals += 1;
			}
			Entry::Committed { commitment } => {
				let before = slots(self.height).expect("the block's own");
				if before.commitment != NOTHING {
					return Err(Broken::TooMany);
				}
				does.slotted = Some(Slotted {
					before,
					after: before.committed(&commitment),
				});
			}
			Entry::Shown { secret } => {
				let before = slots(self.height).expect("the block's own");
				does.slotted = Some(Slotted {
					before,
					after: before.showing(&secret),
				});
			}
			Entry::Aged { height, first } => {
				let slot = slots(height).filter(|slot| slot.first == first);
				let slot = slot.ok_or(Broken::TooYoung)?;
				does.slotted = Some(Slotted {
					before: slot,
					after: slot,
				});
			}
		}
		*self = after;
		Ok(does)
	}
}

/// What an entry changes: nothing, a coin, a slot, a name, or a slot and then
/// a name.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Does {
	pub coin: Option<Change>,
	pub slotted: Option<Slotted>,
	pub named: Option<Named>,
}

/// The two tables.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
	Coins,
	/// Names and slots.
	Named,
}

/// Where the words are that the prover gives: what both tables have, and then
/// each its own.
mod at {
	use super::{BLOCK, reg};
	/// A mask: whether the row is in use.
	pub const ON: usize = 0;
	/// The registers received; and the row's block of the list, or its first.
	pub const IN: usize = 1;
	pub const BLOCK_AT: usize = IN + reg::WORDS;
	/// The number after, whether what comes then is done, and the reveals.
	pub const COUNT: usize = BLOCK_AT + BLOCK;
	pub const OWN: usize = COUNT + 3;

	/// A coin's.
	pub mod coin {
		use super::OWN;
		use crate::list::BLOCK;
		/// Masks: whether a coin's spent, from its position; whether one is, from
		/// the node that was climbed to; whether one's made; and whether the block
		/// is a transaction's end, and whether it has a second, done or not.
		pub const SPENDS: usize = OWN;
		pub const CLIMBS: usize = OWN + 1;
		pub const MAKES: usize = OWN + 2;
		pub const ENDS: usize = OWN + 3;
		pub const TWO: usize = OWN + 4;
		/// The entry's second block, if it has two.
		pub const SECOND: usize = OWN + 5;
		/// The next position after it, and what's spent and made then.
		pub const NEXT: usize = SECOND + BLOCK;
		pub const SPENT: usize = NEXT + 2;
		pub const MADE: usize = NEXT + 6;
		pub const FREE: usize = NEXT + 10;
	}

	/// A name's or a slot's.
	pub mod named {
		use super::OWN;
		use crate::list::BLOCK;
		/// Masks, of which one is set: which entry it is.
		pub const UPDATES: usize = OWN;
		pub const REVEALS: usize = OWN + 1;
		pub const COMMITS: usize = OWN + 2;
		pub const SHOWS: usize = OWN + 3;
		pub const AGES: usize = OWN + 4;
		pub const MASKS: usize = 5;
		/// The entry's second block, if it has two.
		pub const SECOND: usize = OWN + MASKS;
		/// The slot: its block's first position and height; the commitment
		/// and the secrets it had, and has; and then of each, what the block
		/// did and the leaf.
		pub const FIRST: usize = SECOND + BLOCK;
		pub const HEIGHT: usize = FIRST + 2;
		pub const COMMITTED: usize = FIRST + 3;
		pub const SECRETS: usize = COMMITTED + 8;
		pub const COMMITTED_THEN: usize = SECRETS + 8;
		pub const SECRETS_THEN: usize = COMMITTED_THEN + 8;
		pub const WAS: usize = SECRETS_THEN + 8;
		pub const IS: usize = WAS + 16;
		/// How many blocks before the commitment is that's revealed, and how far
		/// that is from each end of its window.
		pub const AGO: usize = IS + 16;
		pub const FROM: usize = AGO + 1;
		pub const UNTIL: usize = AGO + 2;
		pub const FREE: usize = AGO + 3;
	}

	pub const MOST: usize = named::FREE;
}

/// How many words the prover gives a row of `kind`.
fn free_of(kind: Kind) -> usize {
	match kind {
		Kind::Coins => at::coin::FREE,
		Kind::Named => at::named::FREE,
	}
}

/// That `mask` is one bit in every place.
fn mask<C: Ctx>(c: &mut C, mask: &C::V) {
	let turned = c.rotr(mask, 1);
	let uneven = c.xor(mask, &turned);
	c.zero(&uneven);
}

/// What every row begins with: a row not in use is nothing, and one that is
/// receives the registers and says its block of the list. The mask of whether
/// it's in use, and the kind of the thread's lists.
fn begun<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B, free: &[C::V]) -> (C::V, [C::V; 1]) {
	let on = free[at::ON].clone();
	mask(c, &on);
	let ones = c.constant(!0);
	let off = c.xor(&on, &ones);
	for word in &free[1..] {
		c.disjoint(word, &off);
	}
	let kind = [gated(c, &on, DOING)];
	let regs = &free[at::IN..at::IN + reg::WORDS];
	bus.receive(&said_as(&kind, parts(regs)));
	says(
		c,
		bus,
		&on,
		&regs[reg::COUNT],
		&free[at::BLOCK_AT..][..BLOCK],
	);
	(on, kind)
}

/// Says that `block` is the list's of the number `count`, where `mask` is set.
/// (Where it isn't, `block` is nothing.)
fn says<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B, mask: &C::V, count: &C::V, block: &[C::V]) {
	let head = [gated(c, mask, ENTRY), c.and(mask, count)];
	let four = |at: usize| Some(&block[at..at + 4]);
	bus.send(&[Some(&head), four(0), four(4), four(8), four(12)]);
}

/// The words of whichever of `each` is the one whose mask is set; or nothing.
fn picked<C: Ctx, const N: usize>(c: &mut C, each: &[(&C::V, &[C::V])]) -> [C::V; N] {
	let nothing: [C::V; N] = std::array::from_fn(|_| c.constant(0));
	each.iter().fold(nothing, |picked, (mask, words)| {
		std::array::from_fn(|at| {
			let word = c.and(mask, &words[at]);
			c.xor(&picked[at], &word)
		})
	})
}

/// A coin's row: one of the list's blocks, or a coin spent and what was climbed
/// from it. If the transaction is done, it's a coin spent, a coin made or an end;
/// if it's left out it may be any, and nothing's done.
fn coin<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
	use at::coin::*;
	let free: [C::V; FREE] = std::array::from_fn(|_| c.free());
	let (on, kind_of) = begun(c, bus, &free);
	let words = |from: usize, count: usize| &free[from..from + count];
	let (regs, block) = (words(at::IN, reg::WORDS), words(at::BLOCK_AT, BLOCK));
	let does = &regs[reg::DOES];
	let masks = [SPENDS, CLIMBS, MAKES, ENDS, TWO].map(|at| &free[at]);
	for each in masks {
		mask(c, each);
	}
	let [spends, climbs, makes, ends, two] = masks;

	// Its second block, if it has one: of what's climbed, after a coin spent.
	let second = words(SECOND, BLOCK);
	let ones = c.constant(!0);
	let alone = c.xor(two, &ones);
	for word in second.iter().chain([climbs]) {
		c.disjoint(word, &alone);
	}
	let kinds = [(&block[0], kind::SPENT), (&second[0], kind::CLIMBED)];
	for (word, kind) in kinds {
		let kind = c.constant(kind);
		held(c, word, &kind, two);
	}
	let one = gated(c, &on, 1);
	let next = c.add(&regs[reg::COUNT], &one);
	says(c, bus, two, &next, second);

	// What kind of block it is: an end or not; and if it's done, spent, made or
	// an end, and nothing else.
	let end = c.constant(kind::END);
	held(c, &block[0], ends, &end);
	let adds = c.and(does, ends);
	let done = c.and(does, &block[0]);
	let which = [
		(spends, kind::SPENT),
		(climbs, kind::SPENT),
		(makes, kind::MADE),
		(&adds, kind::END),
	];
	let which = which.into_iter().fold(done, |left, (mask, bit)| {
		let bit = gated(c, mask, bit);
		c.xor(&left, &bit)
	});
	c.zero(&which);

	// So many more blocks; the reveals as they were; and what comes next is done
	// or not as this is, unless this is an end.
	let more = gated(c, two, 1);
	let count = c.add(&next, &more);
	held(c, &free[at::COUNT], &count, &on);
	let then = &free[at::COUNT + 1];
	mask(c, then);
	let goes_on = c.xor(&on, ends);
	held(c, then, does, &goes_on);
	held(c, &free[at::COUNT + 2], &regs[reg::REVEALS], &on);

	// The coin: taken from the position the list says, or put at the next. Or the
	// node that the list says, as high as it says, changed for the one without the
	// coin: whose first half is in the first block.
	let position = &regs[reg::NEXT..reg::NEXT + 2];
	let spent = c.xor(spends, climbs);
	let acts = c.xor(&spent, makes);
	let places = [
		(spends, &block[1..3]),
		(climbs, &second[1..3]),
		(makes, position),
	];
	let place: [C::V; 2] = picked(c, &places);
	let head = [
		gated(c, &acts, CHANGE),
		c.checkpoint(&place[0]),
		c.checkpoint(&place[1]),
		c.and(climbs, &second[3]),
	];
	let coin = &block[4..12];
	let with: [C::V; 8] = std::array::from_fn(|at| match at {
		0..4 => block[12 + at].clone(),
		_ => second[at].clone(),
	});
	let before: [C::V; 8] = picked(c, &[(spends, coin), (climbs, &with)]);
	let after: [C::V; 8] = picked(c, &[(makes, coin), (climbs, &second[8..])]);
	let [before, after] = [before, after].map(|of| of.map(|word| c.checkpoint(&word)));
	let ([b0, b1], [a0, a1]) = (halves(Some(&before)), halves(Some(&after)));
	bus.send(&[Some(&head), None, b0, b1, a0, a1]);
	let one = [gated(c, makes, 1)];
	let next: [C::V; 2] = sum(c, position, &one);
	all_held(c, words(NEXT, 2), &next, &on);

	// What a transaction spent and made, where it ends.
	for (total, at) in [(reg::SPENT, 4), (reg::MADE, 8)] {
		let more: [C::V; 4] = std::array::from_fn(|word| c.and(&adds, &block[at + word]));
		let after: [C::V; 4] = sum(c, &regs[total..total + 4], &more);
		let own = if total == reg::SPENT { SPENT } else { MADE };
		all_held(c, words(own, 4), &after, &on);
	}
	let left = [
		words(at::COUNT, 3),
		&regs[reg::FIRST..reg::FIRST + 3],
		words(NEXT, 2),
		words(SPENT, 4),
		words(MADE, 4),
	];
	bus.send(&said_as(&kind_of, left));
}

/// What asks a change of the tree of names, or of the slots: the kind,
/// and the place's words, each nothing where `on` isn't set; and the leaves
/// before and after, eight words each.
fn ask_change<C: Ctx, B: Bus<C::V>>(
	c: &mut C,
	bus: &mut B,
	(on, kind): (&C::V, u32),
	place: [&C::V; 4],
	[before, after]: [&[C::V]; 2],
) {
	let head = [
		gated(c, on, kind),
		c.and(on, place[0]),
		c.and(on, place[1]),
		c.and(on, place[2]),
	];
	let top = [c.and(on, place[3])];
	let ([b0, b1], [a0, a1]) = (halves(Some(before)), halves(Some(after)));
	bus.send(&[Some(&head), Some(&top), b0, b1, a0, a1]);
}

/// A name's or a slot's row: an entry of a transaction that's done.
fn named<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
	use at::named::*;
	let free: [C::V; FREE] = std::array::from_fn(|_| c.free());
	let (on, kind_of) = begun(c, bus, &free);
	let words = |from: usize, count: usize| &free[from..from + count];
	let regs = words(at::IN, reg::WORDS);
	let (block, second) = (words(at::BLOCK_AT, BLOCK), words(SECOND, BLOCK));
	let does = &regs[reg::DOES];
	held(c, does, &on, &on);

	// Which it is: the one mask that's set, by the block's kind.
	let masks = [UPDATES, REVEALS, COMMITS, SHOWS, AGES].map(|at| &free[at]);
	for each in masks {
		mask(c, each);
	}
	let [updates, reveals, commits, shows, ages] = masks;
	let bits = [
		kind::UPDATED,
		kind::REVEALED,
		kind::COMMITTED,
		kind::SHOWN,
		kind::AGED,
	];
	let mut left = [on.clone(), block[0].clone()];
	for (mask, bit) in masks.into_iter().zip(bits) {
		let bit = gated(c, mask, bit);
		left = [c.xor(&left[0], mask), c.xor(&left[1], &bit)];
	}
	for left in &left {
		c.zero(left);
	}

	// A name's record has a second block.
	let two = c.xor(updates, reveals);
	let ones = c.constant(!0);
	let alone = c.xor(&two, &ones);
	for word in second {
		c.disjoint(word, &alone);
	}
	let was = c.constant(kind::WAS);
	held(c, &second[0], &was, &two);
	let one = gated(c, &on, 1);
	let next = c.add(&regs[reg::COUNT], &one);
	says(c, bus, &two, &next, second);
	let more = gated(c, &two, 1);
	let count = c.add(&next, &more);
	held(c, &free[at::COUNT], &count, &on);
	held(c, &free[at::COUNT + 1], &on, &on);
	let one = gated(c, reveals, 1);
	let revealed = c.add(&regs[reg::REVEALS], &one);
	held(c, &free[at::COUNT + 2], &revealed, &on);

	// The name: its record is put in place of the one there was, or of none.
	let place = [&block[4], &block[5], &block[6], &block[7]];
	let before: [C::V; 8] = std::array::from_fn(|at| c.and(updates, &second[4 + at]));
	let after: [C::V; 8] = std::array::from_fn(|at| c.and(&two, &block[8 + at]));
	ask_change(c, bus, (&two, NAME_CHANGE), place, [&before, &after]);

	// The slot, of all but an update: the block's own, or of the block at the
	// height that the list says. It began where the list says, for an age; and
	// where a slot says that no list does, its leaf does.
	let slot = c.xor(&on, updates);
	for word in words(FIRST, AGO - FIRST) {
		c.disjoint(word, updates);
	}
	let own = c.xor(commits, shows);
	let other = c.xor(reveals, ages);
	all_held(c, words(FIRST, 3), &regs[reg::FIRST..reg::FIRST + 3], &own);
	held(c, &free[HEIGHT], &block[1], &other);
	all_held(c, words(FIRST, 2), &block[2..4], ages);
	// What it keeps: of a commitment, that it had none, and has the list's; of a
	// reveal, that it had the list's, and has none. The rest is as it was, but
	// for a secret shown, which is hashed with those before.
	let of_list = words(at::BLOCK_AT + 4, 8);
	let (had, has) = (words(COMMITTED, 8), words(COMMITTED_THEN, 8));
	for word in had {
		c.disjoint(word, commits);
	}
	all_held(c, has, of_list, commits);
	all_held(c, had, &second[4..12], reveals);
	for word in has {
		c.disjoint(word, reveals);
	}
	let same = c.xor(shows, ages);
	all_held(c, has, had, &same);
	let (secrets, then) = (words(SECRETS, 8), words(SECRETS_THEN, 8));
	let same = c.xor(&on, shows);
	all_held(c, then, secrets, &same);
	let shown: [[C::V; 8]; 3] =
		[secrets, of_list, then].map(|of| std::array::from_fn(|at| c.and(shows, &of[at])));
	let ([s0, s1], [n0, n1]) = (halves(Some(&shown[0])), halves(Some(&shown[1])));
	hash(
		c,
		bus,
		shows,
		(Domain::SecretShown, 64),
		[s0, s1, n0, n1],
		&shown[2],
	);
	// Its leaf, before and after ([`Slot::leaf`]), and the change of one for the
	// other: at the lowest 16 bits of the height ([`crate::slots::of`]).
	for (kept, given) in [(COMMITTED, WAS), (COMMITTED_THEN, IS)] {
		let ([c0, c1], [s0, s1]) = (
			halves(Some(words(kept, 8))),
			halves(Some(words(kept + 8, 8))),
		);
		let did = words(given, 8);
		hash(c, bus, &slot, (Domain::Did, 64), [c0, c1, s0, s1], did);
		let [d0, d1] = halves(Some(did));
		let block = [d0, d1, Some(words(FIRST, 3)), None];
		hash(
			c,
			bus,
			&slot,
			(Domain::Slot, 44),
			block,
			words(given + 8, 8),
		);
	}
	let (low, zero) = (c.constant(SLOTS - 1), c.constant(0));
	let index = c.and(&free[HEIGHT], &low);
	let place = [&index, &zero, &zero, &zero];
	let leaves = [words(WAS + 8, 8), words(IS + 8, 8)];
	ask_change(c, bus, (&slot, SLOT_CHANGE), place, leaves);

	// A reveal's window.
	let (then, now) = (
		c.and(reveals, &block[1]),
		c.and(reveals, &regs[reg::HEIGHT]),
	);
	added(c, &then, &free[AGO], &now);
	let from = gated(c, reveals, name::REVEAL_FROM);
	added(c, &from, &free[FROM], &free[AGO]);
	let until = gated(c, reveals, name::REVEAL_UNTIL);
	added(c, &free[AGO], &free[UNTIL], &until);

	let mut left = parts(regs);
	left[0] = words(at::COUNT, 3);
	bus.send(&said_as(&kind_of, left));
}

/// A row of `kind`, written once.
fn row<C: Ctx, B: Bus<C::V>>(kind: Kind, c: &mut C, bus: &mut B) {
	match kind {
		Kind::Coins => coin(c, bus),
		Kind::Named => named(c, bus),
	}
}

/// The circuit of the table of `kind`. Allocates: made once.
pub fn circuit(kind: Kind) -> Circuit {
	let mut symbolic = Symbolic::new();
	let mut bus = Gathered::default();
	row(kind, &mut symbolic, &mut bus);
	bus.put(&mut symbolic);
	symbolic.finish(0, 0)
}

fn element(words: &[u32]) -> F {
	let whole = words.iter().rev();
	F(whole.fold(0, |whole, word| whole << 32 | u128::from(*word)))
}

/// The hashes that a name's or a slot's row asks for, at the most.
pub const ASKS: usize = 5;

/// What a list does, as it's gathered: a proof's part of a block.
#[derive(Clone, Debug)]
pub struct Doing {
	registers: Registers,
	/// For each table, the words of each row that the prover gives.
	rows: [Vec<[u32; at::MOST]>; 2],
	/// The fewest rows each is to have, as a power of two.
	least: [usize; 2],
}

/// The words every row begins with: of the registers `before` and the block
/// `block`, leaving `after`.
fn begin(before: &Registers, block: &Block, after: &Registers) -> [u32; at::MOST] {
	let mut free = [0; at::MOST];
	free[at::ON] = !0;
	free[at::IN..][..reg::WORDS].copy_from_slice(&before.words());
	free[at::BLOCK_AT..][..BLOCK].copy_from_slice(block);
	free[at::COUNT..][..3].copy_from_slice(&after.words()[..3]);
	free
}

/// A mask's word.
fn set(on: bool) -> u32 {
	if on { !0 } else { 0 }
}

/// The row of a coin, of the block `block`, and the one after it if it's of two,
/// whether or not it keeps the rules. (A coin that's spent is, from its position.)
fn coin_row(
	before: &Registers,
	(block, second): (&Block, Option<&Block>),
	after: &Registers,
) -> [u32; at::MOST] {
	use at::coin::*;
	let mut free = begin(before, block, after);
	if let Some(second) = second {
		free[TWO] = !0;
		free[SECOND..][..BLOCK].copy_from_slice(second);
	}
	free[SPENDS] = set(before.does && block[0] == kind::SPENT);
	free[MAKES] = set(before.does && block[0] == kind::MADE);
	free[ENDS] = set(block[0] == kind::END);
	let after = after.words();
	free[NEXT..][..2].copy_from_slice(&after[reg::NEXT..][..2]);
	free[SPENT..][..8].copy_from_slice(&after[reg::SPENT..][..8]);
	free
}

/// The row of an entry of names and slots, likewise: of the slot's change, if
/// it has one.
fn named_row(
	before: &Registers,
	entry: &Entry,
	slotted: Option<&Slotted>,
	after: &Registers,
	asked: &mut Compressions,
) -> [u32; at::MOST] {
	use at::named::*;
	let ([block, second], _) = entry.blocks();
	let mut free = begin(before, &block, after);
	let which = match entry {
		Entry::Updated { .. } => UPDATES,
		Entry::Revealed { .. } => REVEALS,
		Entry::Committed { .. } => COMMITS,
		Entry::Shown { .. } => SHOWS,
		Entry::Aged { .. } => AGES,
		_ => unreachable!("a coin's"),
	};
	free[which] = !0;
	free[SECOND..][..BLOCK].copy_from_slice(&second);
	if let Some(slotted) = slotted {
		let (was, is) = (&slotted.before, &slotted.after);
		free[FIRST..][..2].copy_from_slice(&wide::<2>(was.first.into()));
		free[HEIGHT] = was.height;
		for (at, hash) in [
			(COMMITTED, &was.commitment),
			(SECRETS, &was.secrets),
			(COMMITTED_THEN, &is.commitment),
			(SECRETS_THEN, &is.secrets),
		] {
			free[at..][..8].copy_from_slice(&words_of(hash));
		}
		if let Entry::Shown { secret } = entry {
			let mut bytes = [0; 64];
			bytes[..32].copy_from_slice(&was.secrets);
			bytes[32..].copy_from_slice(secret);
			asked.push(call(Domain::SecretShown, block_of(&bytes), 64));
		}
		slot_words(was, &mut free[WAS..], asked);
		slot_words(is, &mut free[IS..], asked);
	}
	if let Entry::Revealed { height, .. } = entry {
		let ago = before.height.wrapping_sub(*height);
		free[AGO] = ago;
		free[FROM] = ago.wrapping_sub(name::REVEAL_FROM);
		free[UNTIL] = name::REVEAL_UNTIL.wrapping_sub(ago);
	}
	free
}

/// Into `given`, what the block of `slot` did, and its leaf.
fn slot_words(slot: &Slot, given: &mut [u32], asked: &mut Compressions) {
	let mut bytes = [0; 64];
	bytes[..32].copy_from_slice(&slot.commitment);
	bytes[32..].copy_from_slice(&slot.secrets);
	let did = asked.push(call(Domain::Did, block_of(&bytes), 64));
	let mut bytes = [0; 44];
	bytes[..32].copy_from_slice(&bytes_of(&did));
	bytes[32..40].copy_from_slice(&slot.first.to_le_bytes());
	bytes[40..].copy_from_slice(&slot.height.to_le_bytes());
	let leaf = asked.push(call(Domain::Slot, block_of(&bytes), bytes.len()));
	given[..8].copy_from_slice(&did);
	given[8..16].copy_from_slice(&leaf);
}

impl Doing {
	/// Room for `coins` rows of coins, and `named` of names and slots
	/// ([`Kind`]). Allocates: made once.
	pub fn with_room(coins: usize, named: usize) -> Self {
		Self {
			registers: Registers::default(),
			rows: [coins, named].map(Vec::with_capacity),
			least: [0; 2],
		}
	}

	/// To go on from `registers`: none of its rows are had, and no fewest
	/// rows. The room is kept.
	pub fn clear_from(&mut self, registers: &Registers) {
		self.registers = *registers;
		self.rows.iter_mut().for_each(Vec::clear);
		self.least = [0; 2];
	}

	/// The registers, as the last entry left them.
	pub fn registers(&self) -> &Registers {
		&self.registers
	}

	/// The transaction that comes next is left out. It's for where one has just
	/// ended, or where none has begun: there's a rule that says so, which the
	/// rows are held to.
	pub fn leave_out(&mut self) {
		self.registers.does = false;
		if let Some(row) = self.rows[Kind::Coins as usize].last_mut() {
			row[at::COUNT + 1] = 0;
		}
	}

	/// `entry`, the list's next ([`Registers::step`]): its hashes asked of
	/// `asked`.
	pub fn push(
		&mut self,
		entry: &Entry,
		slots: impl FnMut(u32) -> Option<Slot>,
		asked: &mut Compressions,
	) -> Result<Does, Broken> {
		let before = self.registers;
		let does = self.registers.step(entry, slots)?;
		let after = self.registers;
		if does.slotted.is_some() || does.named.is_some() {
			let row = named_row(&before, entry, does.slotted.as_ref(), &after, asked);
			self.put(Kind::Named, row);
			return Ok(does);
		}
		let (blocks, count) = entry.blocks();
		if matches!(entry, Entry::Spent { .. }) {
			let of = (&blocks[0], blocks[1..count].first());
			self.put(Kind::Coins, coin_row(&before, of, &after));
			return Ok(does);
		}
		let mut at = before;
		for (which, block) in blocks[..count].iter().enumerate() {
			let mut then = Registers {
				count: at.count.wrapping_add(1),
				..at
			};
			if which + 1 == count {
				then = after;
			}
			self.put(Kind::Coins, coin_row(&at, (block, None), &then));
			at = then;
		}
		Ok(does)
	}

	/// Has each coin spent that was climbed from be changed at the node that's
	/// climbed to, if `is_climbed` says so of it: of its number among the coins
	/// changed, in their order ([`crate::shared::Shared::is_climbed`]).
	pub fn climbed(&mut self, is_climbed: impl Fn(usize) -> bool) {
		use at::coin::*;
		let changes = |row: &&mut [u32; at::MOST]| row[SPENDS] | row[MAKES] != 0;
		let rows = self.rows[Kind::Coins as usize].iter_mut();
		for (at, row) in rows.filter(changes).enumerate() {
			if row[TWO] != 0 && is_climbed(at) {
				(row[SPENDS], row[CLIMBS]) = (0, !0);
			}
		}
	}

	fn put(&mut self, kind: Kind, row: [u32; at::MOST]) {
		let rows = &mut self.rows[kind as usize];
		assert!(
			rows.len() < rows.capacity(),
			"more of a list than there's room for"
		);
		rows.push(row);
	}

	/// How many rows of `kind` are in use.
	pub fn len(&self, kind: Kind) -> usize {
		self.rows[kind as usize].len()
	}

	/// Whether none are.
	pub fn is_empty(&self) -> bool {
		self.rows.iter().all(Vec::is_empty)
	}

	/// Has the table of `kind` be of `2^log_rows` rows at the least.
	pub fn at_least(&mut self, kind: Kind, log_rows: usize) {
		self.least[kind as usize] = log_rows;
	}

	/// How many rows the table of `kind` has, as a power of two: with rows that
	/// aren't in use to fill it out.
	pub fn log_rows(&self, kind: Kind) -> usize {
		let rows = self.rows[kind as usize].len();
		let needed = rows.next_power_of_two().trailing_zeros() as usize;
		needed.max(self.least[kind as usize])
	}

	/// Into `out`, the rows of the table of `kind`, of the circuit `circuit` is
	/// ([`circuit`]): of `2^log_rows` rows.
	pub fn rows(&self, kind: Kind, circuit: &Circuit, out: &mut [u32]) {
		let cols = 1usize << circuit.log_cols;
		let count = 1usize << self.log_rows(kind);
		assert!(out.len() == cols * count, "rows of another number");
		let (rows, free) = (&self.rows[kind as usize], free_of(kind));
		let idle = [0; at::MOST];
		par::chunks(out, cols, cols << 4, |from, part| {
			for (at, place) in part.chunks_exact_mut(cols).enumerate() {
				let own = rows.get(from / cols + at).unwrap_or(&idle);
				let mut concrete = Concrete::new(place, &own[..free], &[], &[], &[]);
				row(kind, &mut concrete, &mut Silent);
				concrete.finish();
			}
		});
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::circuit::Table;
	use crate::compression;
	use crate::list::Climbed;
	use crate::test_support::{FuzzRng, allocations_during};
	use std::sync::OnceLock;

	/// The two tables' circuits, and the hashing's.
	fn circuits() -> &'static [Circuit; 3] {
		static MADE: OnceLock<[Circuit; 3]> = OnceLock::new();
		MADE.get_or_init(|| {
			[
				circuit(Kind::Coins),
				circuit(Kind::Named),
				compression::circuit(),
			]
		})
	}

	/// The block's height, where its slot isn't its height; and its first
	/// position.
	const HEIGHT: u32 = 65_536 + 400;
	const FIRST: u64 = (3 << 32) + 7;

	/// What the list's done from: with some of the block done before it.
	fn came() -> Registers {
		Registers {
			count: 9,
			does: true,
			reveals: 1,
			first: FIRST,
			height: HEIGHT,
			next: FIRST + u64::from(u32::MAX - 7),
			spent: (1 << 100) + 5,
			made: 77,
		}
	}

	/// The blocks' slots, as they're kept: the block's own, that of one whose
	/// commitment is to be revealed, and one that a coin's age is held to.
	#[derive(Clone)]
	struct Kept([Slot; 3]);

	impl Kept {
		fn new() -> Self {
			let begun = Slot::begun;
			Self([
				begun(FIRST, HEIGHT),
				begun(FIRST - 500, HEIGHT - 6).committed(&[0x61; 32]),
				begun(FIRST - 900, HEIGHT - 90).showing(&[0x62; 32]),
			])
		}

		fn at(&self, height: u32) -> Option<Slot> {
			self.0.iter().find(|slot| slot.height == height).copied()
		}

		fn put(&mut self, slotted: &Slotted) {
			let at = self.0.iter().position(|slot| *slot == slotted.before);
			self.0[at.expect("a slot as it's kept")] = slotted.after;
		}
	}

	const SPENT: Entry = Entry::Spent {
		position: (2 << 32) + 6,
		coin: [0x11; 32],
		climbed: None,
	};
	/// The same coin, and what its lowest levels come to.
	const CLIMBED: Entry = Entry::Spent {
		position: (2 << 32) + 6,
		coin: [0x11; 32],
		climbed: Some(Climbed {
			levels: 2,
			nodes: [[0x12; 32], [0x13; 32]],
		}),
	};
	const MADE: Entry = Entry::Made { coin: [0x22; 32] };
	const SHOWN: Entry = Entry::Shown { secret: [0x33; 32] };
	const UPDATED: Entry = Entry::Updated {
		place: 5 << 96 | 6 << 64 | 7 << 32 | 8,
		was: [0x44; 32],
		record: [0x55; 32],
	};
	const REVEALED: Entry = Entry::Revealed {
		height: HEIGHT - 6,
		commitment: [0x61; 32],
		place: 1 << 96 | 2 << 64 | 3 << 32 | 4,
		record: [0x77; 32],
	};
	const COMMITTED: Entry = Entry::Committed {
		commitment: [0x88; 32],
	};
	const AGED: Entry = Entry::Aged {
		height: HEIGHT - 90,
		first: FIRST - 900,
	};
	const END: Entry = Entry::End {
		spent: (1 << 64) + 9,
		made: u64::MAX as u128,
	};

	/// Two transactions: one of every kind of entry, and one that pays.
	const ALL: [Entry; 13] = [
		SPENT, AGED, SHOWN, SHOWN, MADE, MADE, UPDATED, COMMITTED, REVEALED, END, SPENT, MADE, END,
	];

	/// A list that's done: its rows, its hashes, and what each entry changed.
	struct Done {
		came: Registers,
		doing: Doing,
		asked: Compressions,
		entries: Vec<Entry>,
		does: Vec<Does>,
		kept: Kept,
		/// Which of the coins it changes are at the node they were climbed to.
		from: Vec<usize>,
	}

	/// `entries` done from `came`: the transactions whose numbers are in `out`
	/// left out.
	fn done(mut came: Registers, entries: &[Entry], out: &[usize]) -> Done {
		let mut doing = Doing::with_room(32, 16);
		let mut asked = Compressions::with_room(64);
		let mut kept = Kept::new();
		doing.clear_from(&came);
		let mut number = 0;
		let mut does = Vec::new();
		if out.contains(&0) {
			doing.leave_out();
			came = *doing.registers();
		}
		for entry in entries {
			let did = doing.push(entry, |at| kept.at(at), &mut asked).unwrap();
			if let Some(slotted) = &did.slotted {
				kept.put(slotted);
			}
			does.push(did);
			if matches!(entry, Entry::End { .. }) {
				number += 1;
				if out.contains(&number) {
					doing.leave_out();
				}
			}
		}
		Done {
			came,
			doing,
			asked,
			entries: entries.to_vec(),
			does,
			kept,
			from: Vec::new(),
		}
	}

	/// The same: the coins changed whose numbers are in `from` at the nodes that
	/// they were climbed to.
	fn done_from(entries: &[Entry], out: &[usize], from: &[usize]) -> Done {
		let mut done = done(came(), entries, out);
		done.doing.climbed(|at| from.contains(&at));
		done.from = from.to_vec();
		done
	}

	fn table<'a>(circuit: &'a Circuit, words: &'a [u32]) -> Table<'a> {
		Table {
			circuit,
			words,
			program: &[],
			public: &[],
		}
	}

	/// The list that says a change, as whoever makes it receives it.
	fn change(
		kind: u32,
		place: u128,
		before: &crate::domain::Hash,
		after: &crate::domain::Hash,
	) -> Vec<F> {
		let place = wide::<4>(place);
		let (before, after) = (words_of(before), words_of(after));
		let mut list = vec![
			element(&[kind, place[0], place[1], place[2]]),
			element(&place[3..]),
		];
		for hash in [before, after] {
			list.extend([element(&hash[..4]), element(&hash[4..])]);
		}
		list
	}

	impl Done {
		/// The list's blocks, as its own table receives them.
		fn blocks(&self) -> Vec<Vec<F>> {
			let blocks = self.entries.iter().flat_map(|entry| {
				let (blocks, count) = entry.blocks();
				blocks.into_iter().take(count)
			});
			let numbered = (self.came.count..).zip(blocks);
			let said = |(count, block): (u32, Block)| {
				let parts = block.as_chunks::<4>().0.iter().map(|part| element(part));
				std::iter::once(element(&[ENTRY, count]))
					.chain(parts)
					.collect()
			};
			numbered.map(said).collect()
		}

		/// What it changes, as the trees' tables receive it.
		fn changes(&self) -> Vec<Vec<F>> {
			let mut lists = Vec::new();
			let mut coins = 0;
			for (does, entry) in self.does.iter().zip(&self.entries) {
				if let Some(coin) = &does.coin {
					let mut place = u128::from(coin.position);
					let mut nodes = [coin.before, coin.after];
					if let Entry::Spent {
						climbed: Some(climbed),
						..
					} = entry
						&& self.from.contains(&coins)
					{
						place = place >> climbed.levels | u128::from(climbed.levels) << 64;
						nodes = climbed.nodes;
					}
					lists.push(change(CHANGE, place, &nodes[0], &nodes[1]));
					coins += 1;
				}
				if let Some(slotted) = &does.slotted {
					let slot = slotted.before.height & 0xffff;
					let [before, after] = [slotted.before, slotted.after].map(|slot| slot.leaf());
					lists.push(change(SLOT_CHANGE, slot.into(), &before, &after));
				}
				if let Some(named) = &does.named {
					assert_eq!(named.of, Of::Names);
					lists.push(change(
						NAME_CHANGE,
						named.place,
						&named.before,
						&named.after,
					));
				}
			}
			lists
		}

		/// Whether its rows hold, and with the thread from `came` to `last`, the
		/// list's `blocks` and the trees' `changes`, what's sent is what's
		/// received.
		fn holds(
			&self,
			(came, last): (&Registers, &Registers),
			blocks: Vec<Vec<F>>,
			changes: Vec<Vec<F>>,
		) -> bool {
			let mut words = [Kind::Coins, Kind::Named].map(|kind| {
				let circuit = &circuits()[kind as usize];
				let mut words = vec![0; (1 << circuit.log_cols) << self.doing.log_rows(kind)];
				self.doing.rows(kind, circuit, &mut words);
				words
			});
			let [coins, named] = &mut words;
			let hashing = &circuits()[2];
			let mut hashed = vec![0; (1 << hashing.log_cols) << self.asked.log_rows()];
			self.asked.rows(hashing, &mut hashed);
			let tables = [
				table(&circuits()[0], coins),
				table(&circuits()[1], named),
				table(hashing, &hashed),
			];
			let mut sent = vec![came.said().to_vec()];
			let mut received = vec![last.said().to_vec()];
			received.extend(blocks);
			received.extend(changes);
			for table in &tables {
				if table.broken().is_some() {
					return false;
				}
				let (sends, receives) = table.traffic();
				sent.extend(sends);
				received.extend(receives);
			}
			let key = |list: &Vec<F>| list.iter().map(|e| e.0).collect::<Vec<_>>();
			sent.sort_by_key(key);
			received.sort_by_key(key);
			sent == received
		}

		fn as_it_is(&self) -> bool {
			let ends = (&self.came, self.doing.registers());
			self.holds(ends, self.blocks(), self.changes())
		}
	}

	#[test]
	fn the_circuits() {
		let lens =
			|lists: &[Vec<crate::circuit::Sum>]| lists.iter().map(Vec::len).collect::<Vec<_>>();
		let [coins, named, _] = circuits();
		assert_eq!((coins.log_cols, coins.program_cols), (8, 0));
		assert_eq!(lens(&coins.sends), [5, 5, 6, 6]);
		assert_eq!(lens(&coins.receives), [6]);
		assert_eq!((named.log_cols, named.program_cols), (8, 0));
		assert_eq!(lens(&named.sends), [5, 5, 6, 9, 9, 9, 9, 9, 6, 6]);
		assert_eq!(lens(&named.receives), [6]);
		for circuit in [coins, named] {
			assert!(circuit.muls.is_empty() && circuit.public_sends.is_empty());
		}
	}

	#[test]
	fn what_each_entry_does() {
		let all = done(came(), &ALL, &[]);
		let own = Slot::begun(FIRST, HEIGHT);
		let coin = |position: u64, before, after| Does {
			coin: Some(Change {
				position,
				before,
				after,
			}),
			..Does::default()
		};
		let slotted = |before: Slot, after: Slot| Does {
			slotted: Some(Slotted { before, after }),
			..Does::default()
		};
		let named = |place, before, after| Named {
			of: Of::Names,
			place,
			before,
			after,
		};
		// A coin made takes the next position: its low word goes round here.
		let next = came().next;
		assert_eq!(next + 1, FIRST + (1 << 32) - 7);
		let [kept, shown] = [HEIGHT - 6, HEIGHT - 90].map(|at| Kept::new().at(at).unwrap());
		let once = own.showing(&[0x33; 32]);
		let twice = once.showing(&[0x33; 32]);
		let expected = [
			coin((2 << 32) + 6, [0x11; 32], EMPTY),
			slotted(shown, shown),
			slotted(own, once),
			slotted(once, twice),
			coin(next, EMPTY, [0x22; 32]),
			coin(next + 1, EMPTY, [0x22; 32]),
			Does {
				named: Some(named(
					5 << 96 | 6 << 64 | 7 << 32 | 8,
					[0x44; 32],
					[0x55; 32],
				)),
				..Does::default()
			},
			slotted(twice, twice.committed(&[0x88; 32])),
			Does {
				named: Some(named(1 << 96 | 2 << 64 | 3 << 32 | 4, EMPTY, [0x77; 32])),
				..slotted(kept, kept.revealed())
			},
			Does::default(),
			coin((2 << 32) + 6, [0x11; 32], EMPTY),
			coin(next + 2, EMPTY, [0x22; 32]),
			Does::default(),
		];
		assert_eq!(all.does, expected);
		let last = Registers {
			count: came().count + 15,
			reveals: 2,
			next: next + 3,
			spent: came().spent + 2 * ((1 << 64) + 9),
			made: came().made + 2 * u128::from(u64::MAX),
			..came()
		};
		assert_eq!(*all.doing.registers(), last);
		assert_eq!(all.kept.at(HEIGHT), Some(twice.committed(&[0x88; 32])));
	}

	#[test]
	fn what_the_block_refuses() {
		// Nothing's changed by an entry that's refused; and none is, of a
		// transaction that's left out.
		let refused = |came: Registers, entry: Entry, slots: &Kept, why: Broken| {
			let mut registers = came;
			let done = registers.step(&entry, |at| slots.at(at));
			assert_eq!((done, registers), (Err(why), came));
			let mut out = Registers {
				does: false,
				..came
			};
			let (_, count) = entry.blocks();
			assert_eq!(out.step(&entry, |at| slots.at(at)), Ok(Does::default()));
			assert_eq!(out.count, came.count + count as u32);
			assert!(!out.does);
		};
		let kept = Kept::new();
		let revealing = |height: u32, commitment: u8| Entry::Revealed {
			height,
			commitment: [commitment; 32],
			place: 4,
			record: [0x77; 32],
		};
		// Of 5 blocks before, and of 289; and at the ends of its window.
		for (ago, holds) in [(5, false), (6, true), (288, true), (289, false)] {
			let slot = Slot::begun(FIRST - 500, HEIGHT - ago).committed(&[0x61; 32]);
			let slots = Kept([kept.0[0], slot, kept.0[2]]);
			let entry = revealing(HEIGHT - ago, 0x61);
			match holds {
				true => assert!(came().step(&entry, |at| slots.at(at)).is_ok()),
				false => refused(came(), entry, &slots, Broken::OutOfTime),
			}
		}
		// Of another commitment than its slot has, of one that was revealed, and of
		// a block that isn't kept; and a sixth.
		refused(
			came(),
			revealing(HEIGHT - 6, 0x62),
			&kept,
			Broken::NotCommitted,
		);
		let mut spent = kept.clone();
		spent.0[1] = spent.0[1].revealed();
		refused(came(), REVEALED, &spent, Broken::NotCommitted);
		refused(
			came(),
			revealing(HEIGHT - 7, 0x61),
			&kept,
			Broken::NotCommitted,
		);
		let most = |reveals: usize| Registers {
			reveals: reveals as u32,
			..came()
		};
		refused(most(REVEALS), REVEALED, &kept, Broken::TooMany);
		assert!(most(REVEALS - 1).step(&REVEALED, |at| kept.at(at)).is_ok());
		// A second commitment.
		let mut had = kept.clone();
		had.0[0] = had.0[0].committed(&[1; 32]);
		refused(came(), COMMITTED, &had, Broken::TooMany);
		// An age held to another beginning than the block had.
		let aged = Entry::Aged {
			height: HEIGHT - 90,
			first: FIRST - 901,
		};
		refused(came(), aged, &kept, Broken::TooYoung);
	}

	#[test]
	fn a_list_is_done_as_it_says() {
		let all = done(came(), &ALL, &[]);
		assert_eq!(
			(all.doing.len(Kind::Coins), all.doing.len(Kind::Named)),
			(7, 6)
		);
		assert!(!all.doing.is_empty());
		assert!(all.as_it_is());
		// From other registers than it had, or to others than it leaves: any of
		// them.
		let edits: [fn(&mut Registers); 8] = [
			|it| it.count += 1,
			|it| it.does = !it.does,
			|it| it.reveals += 1,
			|it| it.first ^= 1 << 32,
			|it| it.height += 1,
			|it| it.next += 1,
			|it| it.spent ^= 1 << 127,
			|it| it.made ^= 1,
		];
		let last = *all.doing.registers();
		for (at, edit) in edits.iter().enumerate() {
			let (mut first, mut after) = (came(), last);
			edit(&mut first);
			edit(&mut after);
			assert!(
				!all.holds((&first, &last), all.blocks(), all.changes()),
				"edit {at}"
			);
			assert!(
				!all.holds((&came(), &after), all.blocks(), all.changes()),
				"edit {at}"
			);
		}
		// With a block of the list or a change left out, one more, or another.
		for (which, count) in [all.blocks().len(), all.changes().len()]
			.into_iter()
			.enumerate()
		{
			let holds = |edit: &dyn Fn(&mut Vec<Vec<F>>)| {
				let mut lists = [all.blocks(), all.changes()];
				edit(&mut lists[which]);
				let [blocks, changes] = lists;
				all.holds((&came(), &last), blocks, changes)
			};
			assert!(holds(&|_| {}));
			for at in 0..count {
				assert!(!holds(&|lists| {
					lists.remove(at);
				}));
				assert!(!holds(&|lists| lists.push(lists[at].clone())));
				assert!(!holds(&|lists| lists[at][1].0 ^= 1));
			}
		}
	}

	#[test]
	fn a_coin_is_spent_from_where_it_was_climbed_to() {
		// Or from where it is, whichever's said, and however many others are: it's
		// the one change or the other, and the blocks are the list's either way.
		let all = [
			CLIMBED, AGED, MADE, END, SPENT, CLIMBED, MADE, MADE, END, CLIMBED, END,
		];
		let blocks = all.iter().map(|entry| entry.blocks().1).sum::<usize>();
		assert_eq!(blocks, all.len() + 3);
		for from in [&[][..], &[0], &[3], &[0, 3], &[0, 3, 6]] {
			let done = done_from(&all, &[], from);
			assert!(done.as_it_is(), "{from:?}");
			let last = done.doing.registers();
			assert_eq!(last.count, came().count + blocks as u32);
			assert_eq!(last.next, came().next + 3);
			assert_eq!(done.doing.len(Kind::Coins), 10);
			// Not as if it were at the others too, or at fewer.
			for at in [0, 3, 6] {
				let mut other = done_from(&all, &[], from);
				match other.from.iter().position(|had| *had == at) {
					Some(had) => _ = other.from.remove(had),
					None => other.from.push(at),
				}
				assert!(!other.as_it_is(), "{from:?} {at}");
			}
		}
		// One that isn't climbed is where it is, whatever's said.
		let mut done = done_from(&all, &[], &[2]);
		done.from.clear();
		assert!(done.as_it_is());
		// Of one that's left out, both blocks are gone through, and nothing's done.
		for (out, from) in [(&[0][..], 1), (&[1], 0), (&[2], 0), (&[0, 1, 2], 0)] {
			let done = done_from(&all, out, &[from]);
			assert!(done.as_it_is(), "{out:?}");
			let last = done.doing.registers();
			assert_eq!(last.count, came().count + blocks as u32);
		}
	}

	#[test]
	fn a_transaction_is_done_or_left_out() {
		// The first, the second or both left out: nothing of it's done, and the
		// blocks are gone through all the same.
		for out in [&[0][..], &[1], &[0, 1]] {
			let some = done(came(), &ALL, out);
			assert!(some.as_it_is(), "{out:?}");
			let does = |number: usize| !out.contains(&number);
			let last = some.doing.registers();
			assert_eq!(last.count, came().count + 15);
			let made = 2 * u64::from(does(0)) + u64::from(does(1));
			assert_eq!(last.next, came().next + made);
			assert_eq!(last.reveals, 1 + u32::from(does(0)));
			let ends = u128::from(does(0)) + u128::from(does(1));
			assert_eq!(last.spent, came().spent + ends * ((1 << 64) + 9));
			// What comes after is done: unless that's left out too.
			assert!(last.does);
			let (first, second) = some.does.split_at(10);
			let nothing = |of: &[Does]| of.iter().all(|does| *does == Does::default());
			assert_eq!((nothing(first), nothing(second)), (!does(0), !does(1)));
		}
		// The one after the list, too.
		let out = done(came(), &ALL, &[2]);
		assert!(!out.doing.registers().does && out.as_it_is());
		// Nor is a part of the list that begins within one that's left out done,
		// or one that ends there.
		for entries in [&ALL[3..], &ALL[..6]] {
			let part = done(came(), entries, &[0]);
			assert!(part.as_it_is());
		}
		// A list of nothing leaves all as it is.
		let nothing = done(came(), &[], &[]);
		assert!(nothing.doing.is_empty() && nothing.as_it_is());
	}

	/// The row of `kind` of the words `free`.
	fn made(kind: Kind, free: &[u32; at::MOST]) -> Vec<u32> {
		let circuit = &circuits()[kind as usize];
		let mut words = vec![0; 1 << circuit.log_cols];
		let mut concrete = Concrete::new(&mut words, &free[..free_of(kind)], &[], &[], &[]);
		row(kind, &mut concrete, &mut Silent);
		concrete.finish();
		words
	}

	fn held_by(kind: Kind, free: &[u32; at::MOST]) -> bool {
		table(&circuits()[kind as usize], &made(kind, free))
			.broken()
			.is_none()
	}

	/// A row of each kind of entry, done and left out.
	fn each_row() -> Vec<(Kind, [u32; at::MOST])> {
		let mut rows = Vec::new();
		for out in [&[][..], &[0]] {
			let all = done(came(), &ALL[..10], out);
			for kind in [Kind::Coins, Kind::Named] {
				let own = &all.doing.rows[kind as usize];
				rows.extend(own.iter().map(|row| (kind, *row)));
			}
		}
		// And a coin with what's climbed from it: spent from there, or not.
		for (out, from) in [(&[][..], &[0][..]), (&[], &[]), (&[0], &[])] {
			let one = done_from(&[CLIMBED], out, from);
			let own = &one.doing.rows[Kind::Coins as usize];
			rows.extend(own.iter().map(|row| (Kind::Coins, *row)));
		}
		assert_eq!(rows.len(), 4 + 6 + 12 + 3);
		rows
	}

	#[test]
	fn nothing_of_a_row_can_be_changed() {
		// A bit of any word the prover gives, changed: the row doesn't hold, or
		// what it says isn't what it was.
		let mut rng = FuzzRng::new(67);
		for (which, (kind, free)) in each_row().into_iter().enumerate() {
			let own = &circuits()[kind as usize];
			let words = made(kind, &free);
			let before = table(own, &words);
			assert_eq!(before.broken(), None, "row {which}");
			let before = before.traffic();
			for word in 0..free_of(kind) {
				for _ in 0..3 {
					let mut changed = free;
					changed[word] ^= 1 << rng.below(32);
					let words = made(kind, &changed);
					let table = table(own, &words);
					let held = table.broken().is_none();
					assert!(
						!held || table.traffic() != before,
						"row {which} word {word}"
					);
				}
			}
		}
	}

	#[test]
	fn a_row_is_in_use_or_it_isnt() {
		for kind in [Kind::Coins, Kind::Named] {
			let nothing = [0; at::MOST];
			assert!(held_by(kind, &nothing));
			for word in 1..free_of(kind) {
				let mut idle = nothing;
				idle[word] = 1 << (word % 32);
				assert!(!held_by(kind, &idle), "word {word}");
			}
		}
		// In use in some of the mask's bits alone, with words of no other bits: it
		// would say what it likes.
		for (kind, free) in each_row() {
			for bits in [1, 1 << 31, 0xffff, !1, DOING | ENTRY] {
				let partly = free.map(|word| word & bits);
				assert!(!held_by(kind, &partly), "{bits:x}");
			}
		}
	}

	#[test]
	fn a_coin_row_that_breaks_a_rule_doesnt_hold() {
		use at::coin::{CLIMBS, ENDS, MAKES, NEXT, SECOND, SPENDS, TWO};
		let row = |entry: &Entry, does: bool| {
			let of = Registers { does, ..came() };
			let mut after = of;
			after.step(entry, |_| None).unwrap();
			let (blocks, count) = entry.blocks();
			coin_row(&of, (&blocks[0], blocks[1..count].first()), &after)
		};
		let forced = |entry: &Entry, does: bool, change: &dyn Fn(&mut [u32; at::MOST])| {
			let mut free = row(entry, does);
			assert!(held_by(Kind::Coins, &free));
			change(&mut free);
			held_by(Kind::Coins, &free)
		};
		// What comes after is done as this is, unless this is an end.
		for does in [true, false] {
			for (entry, ends) in [(SPENT, false), (MADE, false), (END, true)] {
				let turned = forced(&entry, does, &|w| w[at::COUNT + 1] ^= !0);
				assert_eq!(turned, ends);
				assert!(!forced(&entry, does, &|w| w[at::COUNT + 1] ^= 1));
			}
		}
		// The reveals are as they were, and the next block is the next.
		for (entry, does) in [SPENT, MADE, END]
			.map(|entry| [(entry, true), (entry, false)])
			.as_flattened()
		{
			for at in [at::COUNT, at::COUNT + 2] {
				assert!(!forced(entry, *does, &|w| w[at] ^= 1));
				assert!(!forced(entry, *does, &|w| w[at] = 0));
			}
		}
		// A coin of one that's done is spent or made as the list says, and one of
		// one that's left out isn't.
		for mask in [SPENDS, MAKES, ENDS] {
			for entry in [SPENT, MADE, END] {
				assert!(!forced(&entry, true, &|w| w[mask] ^= !0));
			}
			assert!(!forced(&SPENT, false, &|w| w[mask] ^= !0));
		}
		// One with what's climbed from it is spent from one or the other: not both,
		// and not neither. And one without is from where it is.
		assert!(forced(&CLIMBED, true, &|w| {
			(w[SPENDS], w[CLIMBS]) = (0, !0);
		}));
		assert!(!forced(&CLIMBED, true, &|w| w[CLIMBS] = !0));
		assert!(!forced(&CLIMBED, true, &|w| w[SPENDS] = 0));
		assert!(!forced(&CLIMBED, false, &|w| w[CLIMBS] = !0));
		assert!(!forced(&SPENT, true, &|w| {
			(w[SPENDS], w[CLIMBS]) = (0, !0);
		}));
		// The two blocks are what they say, whether they're done or not: after no
		// other is there a second, nor is any other the second.
		for does in [true, false] {
			assert!(!forced(&CLIMBED, does, &|w| w[TWO] = 0));
			for kind in [0, kind::SPENT, kind::WAS, kind::END] {
				assert!(!forced(&CLIMBED, does, &|w| w[SECOND] = kind));
			}
			for kind in [0, kind::MADE, kind::REVEALED, kind::CLIMBED] {
				assert!(!forced(&CLIMBED, does, &|w| w[at::BLOCK_AT] = kind));
			}
			for entry in [MADE, END] {
				let second = CLIMBED.blocks().0[1];
				assert!(!forced(&entry, does, &|w| {
					w[TWO] = !0;
					w[SECOND..][..BLOCK].copy_from_slice(&second);
					w[at::COUNT] += 1;
				}));
			}
			// And what's climbed is no block of its own, if it's done.
			let (blocks, _) = CLIMBED.blocks();
			let of = Registers { does, ..came() };
			let then = Registers {
				count: of.count + 1,
				..of
			};
			let alone = coin_row(&of, (&blocks[1], None), &then);
			assert_eq!(held_by(Kind::Coins, &alone), !does);
		}
		// A coin that's spent leaves the next position, and one made takes it; an
		// end adds what it says, and nothing else does.
		assert!(!forced(&SPENT, true, &|w| w[NEXT] = w[NEXT].wrapping_add(1)));
		assert!(!forced(&MADE, true, &|w| w[NEXT] = w[NEXT].wrapping_sub(1)));
		for (word, entry) in [
			(SPENT_AT, SPENT),
			(MADE_AT, MADE),
			(SPENT_AT, END),
			(MADE_AT + 3, END),
		] {
			assert!(!forced(&entry, true, &|w| w[word] ^= 1));
		}
		// An end of one that's left out adds nothing.
		let out = row(&END, false);
		assert_eq!(out[SPENT_AT..][..4], wide::<4>(came().spent));
		// What a transaction that's done does to names or slots isn't passed over.
		for entry in [SHOWN, UPDATED, REVEALED, COMMITTED, AGED] {
			let (blocks, count) = entry.blocks();
			for block in &blocks[..count] {
				let then = Registers {
					count: came().count + 1,
					..came()
				};
				assert!(!held_by(
					Kind::Coins,
					&coin_row(&came(), (block, None), &then)
				));
				let [of, then] = [came(), then].map(|it| Registers { does: false, ..it });
				assert!(held_by(Kind::Coins, &coin_row(&of, (block, None), &then)));
			}
		}
	}

	const SPENT_AT: usize = at::coin::SPENT;
	const MADE_AT: usize = at::coin::MADE;

	/// The registers after `entry`, of a name or a slot, is done from [`came`]'s.
	fn then(entry: &Entry) -> Registers {
		let (_, count) = entry.blocks();
		let reveals = matches!(entry, Entry::Revealed { .. });
		Registers {
			count: came().count + count as u32,
			reveals: came().reveals + u32::from(reveals),
			..came()
		}
	}

	#[test]
	fn a_named_rows_words_follow_from_its_entry() {
		use at::named::{AGES, AGO, FIRST as SLOT, SECOND, UPDATES};
		let mut asked = Compressions::with_room(1024);
		let mut forced = |entry: &Entry, slotted: Option<Slot>, change: &[(usize, u32)]| {
			let after = |slot: Slot| match entry {
				Entry::Revealed { .. } => slot.revealed(),
				_ => slot,
			};
			let slotted = slotted.map(|before| Slotted {
				before,
				after: after(before),
			});
			let mut row = named_row(&came(), entry, slotted.as_ref(), &then(entry), &mut asked);
			for (at, word) in change {
				row[*at] = *word;
			}
			held_by(Kind::Named, &row)
		};
		let [_, kept, aged] = Kept::new().0;
		// The second block, of an entry that has one, is of what was: and of any
		// other it's nothing.
		for (entry, slot) in [(UPDATED, None), (REVEALED, Some(kept))] {
			assert!(forced(&entry, slot, &[(SECOND, kind::WAS)]));
			for other in [0, kind::SPENT, kind::MADE, kind::END] {
				assert!(!forced(&entry, slot, &[(SECOND, other)]));
			}
		}
		for at in [SECOND, SECOND + 1, SECOND + BLOCK - 1] {
			assert!(forced(&AGED, Some(aged), &[(at, 0)]));
			assert!(!forced(&AGED, Some(aged), &[(at, 1)]));
		}
		// An update has no slot.
		for at in [SLOT, SLOT + 2, SLOT + 3, AGO - 1] {
			assert!(forced(&UPDATED, None, &[(at, 0)]));
			assert!(!forced(&UPDATED, None, &[(at, 1)]));
		}
		// How long ago a commitment was isn't the prover's to say.
		let revealed = |ago: u32| {
			let Entry::Revealed {
				commitment,
				place,
				record,
				..
			} = REVEALED
			else {
				unreachable!()
			};
			let height = HEIGHT - ago;
			let slot = Slot::begun(FIRST - 500, height).committed(&[0x61; 32]);
			let entry = Entry::Revealed {
				height,
				commitment,
				place,
				record,
			};
			(entry, Some(slot))
		};
		let said = [(AGO, 6), (AGO + 1, 0), (AGO + 2, 282)];
		for (ago, holds) in [(5, false), (6, true), (7, false), (289, false)] {
			let (entry, slot) = revealed(ago);
			assert_eq!(forced(&entry, slot, &said), holds, "{ago}");
		}
		// And an entry is of the one kind that it says.
		assert!(!forced(&AGED, Some(aged), &[(AGES, 0)]));
		assert!(!forced(&AGED, Some(aged), &[(UPDATES, !0)]));
	}

	#[test]
	fn a_named_row_that_breaks_a_rule_doesnt_hold() {
		let mut asked = Compressions::with_room(1024);
		// The row of `entry`, with a slot as it's said to be and then to be: as a
		// prover could make it, who keeps no rule.
		let mut forced =
			|came: &Registers, entry: &Entry, slotted: Option<(Slot, Slot)>, after: &Registers| {
				let slotted = slotted.map(|(before, after)| Slotted { before, after });
				let row = named_row(came, entry, slotted.as_ref(), after, &mut asked);
				held_by(Kind::Named, &row)
			};
		let [own, kept, aged] = Kept::new().0;
		// As they are.
		let shown = own.showing(&[0x33; 32]);
		let commits = own.committed(&[0x88; 32]);
		let slots = [
			(UPDATED, None),
			(REVEALED, Some((kept, kept.revealed()))),
			(COMMITTED, Some((own, commits))),
			(SHOWN, Some((own, shown))),
			(AGED, Some((aged, aged))),
		];
		for (entry, slots) in &slots {
			assert!(forced(&came(), entry, *slots, &then(entry)), "{entry:?}");
			// One that's left out has no such row; and what comes after is done.
			let [out, after] = [came(), then(entry)].map(|it| Registers { does: false, ..it });
			assert!(!forced(&out, entry, *slots, &then(entry)));
			assert!(!forced(&out, entry, *slots, &after));
			assert!(!forced(&came(), entry, *slots, &after));
			// The numbers after aren't the prover's to say.
			for edit in [
				(|it| it.count += 1) as fn(&mut Registers),
				|it| it.count -= 1,
				|it| it.reveals += 1,
				|it| it.reveals = 0,
			] {
				let mut after = then(entry);
				edit(&mut after);
				assert!(!forced(&came(), entry, *slots, &after), "{entry:?}");
			}
		}
		// A slot of another block than the list says, or than the block itself; or
		// that began elsewhere, for an age or the block's own.
		for (entry, slots) in &slots[1..] {
			let (was, is) = slots.unwrap();
			let other = |edit: fn(&mut Slot)| {
				let mut slots = (was, is);
				edit(&mut slots.0);
				edit(&mut slots.1);
				Some(slots)
			};
			assert!(!forced(
				&came(),
				entry,
				other(|slot| slot.height += 1),
				&then(entry)
			));
			assert!(!forced(
				&came(),
				entry,
				other(|slot| slot.height += 1 << 16),
				&then(entry)
			));
			// (Where a reveal's block began is for its slot's leaf to say.)
			let first = forced(&came(), entry, other(|slot| slot.first += 1), &then(entry));
			assert_eq!(first, matches!(entry, Entry::Revealed { .. }));
			// Kept other than it was, in what the entry doesn't change.
			let mut wrong = is;
			match entry {
				Entry::Shown { .. } => wrong.commitment = [1; 32],
				_ => wrong.secrets = [1; 32],
			}
			assert!(!forced(&came(), entry, Some((was, wrong)), &then(entry)));
		}
		// A commitment where there was one; or another than the list's.
		let had = own.committed(&[1; 32]);
		assert!(!forced(
			&came(),
			&COMMITTED,
			Some((had, commits)),
			&then(&COMMITTED)
		));
		assert!(!forced(
			&came(),
			&COMMITTED,
			Some((own, had)),
			&then(&COMMITTED)
		));
		// A reveal of another than the slot kept, or of one that's kept still.
		let other = kept.committed(&[1; 32]);
		assert!(!forced(
			&came(),
			&REVEALED,
			Some((other, other.revealed())),
			&then(&REVEALED)
		));
		assert!(!forced(
			&came(),
			&REVEALED,
			Some((kept, kept)),
			&then(&REVEALED)
		));
		// One out of its window; at its ends it's in.
		for (ago, holds) in [
			(0, false),
			(5, false),
			(6, true),
			(288, true),
			(289, false),
			(u32::MAX, false),
		] {
			let height = HEIGHT.wrapping_sub(ago);
			let slot = Slot::begun(FIRST - 500, height).committed(&[0x61; 32]);
			let Entry::Revealed {
				commitment,
				place,
				record,
				..
			} = REVEALED
			else {
				unreachable!()
			};
			let entry = Entry::Revealed {
				height,
				commitment,
				place,
				record,
			};
			let slots = Some((slot, slot.revealed()));
			assert_eq!(
				forced(&came(), &entry, slots, &then(&entry)),
				holds,
				"{ago}"
			);
		}
		// An age that changes what the slot keeps.
		assert!(!forced(
			&came(),
			&AGED,
			Some((aged, aged.committed(&[1; 32]))),
			&then(&AGED)
		));
	}

	#[test]
	fn nothing_allocates() {
		let mut doing = Doing::with_room(32, 16);
		let mut asked = Compressions::with_room(64);
		let mut kept = Kept::new();
		let mut words = [Kind::Coins, Kind::Named]
			.map(|kind| vec![0; (1 << circuits()[kind as usize].log_cols) << 4]);
		crate::par::tests::started();
		let during = allocations_during(|| {
			doing.clear_from(&came());
			for entry in &ALL {
				let does = doing.push(entry, |at| kept.at(at), &mut asked).unwrap();
				if let Some(slotted) = &does.slotted {
					kept.put(slotted);
				}
			}
			doing.push(&CLIMBED, |_| None, &mut asked).unwrap();
			doing.climbed(|_| true);
			for kind in [Kind::Coins, Kind::Named] {
				doing.at_least(kind, 4);
				doing.rows(kind, &circuits()[kind as usize], &mut words[kind as usize]);
			}
			std::hint::black_box(doing.registers().said());
		});
		assert_eq!(during, 0);
	}

	#[test]
	#[should_panic(expected = "more of a list than there's room for")]
	fn more_than_there_is_room_for() {
		let mut doing = Doing::with_room(1, 0);
		let mut asked = Compressions::with_room(1);
		doing.clear_from(&came());
		for _ in 0..2 {
			doing.push(&MADE, |_| None, &mut asked).unwrap();
		}
	}
}
