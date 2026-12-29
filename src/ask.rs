//! Asking: how one table of a proof has work done by another.
//!
//! A table that does a kind of work receives, for each piece of it, a list
//! on the bus ([`crate::circuit`]) that says the work: what kind it is, what
//! goes in, and what comes out. A table that wants the work done sends that
//! list, from words of its own. What's sent must be what's received, as
//! often: so what was asked for was done, and came to what whoever asked
//! has it as.
//!
//! Nothing says where. A list is matched by being the same list, so there
//! are no addresses, and whoever asks needn't know which row does the work,
//! nor whoever works who asked. Two that ask for the same thing are two
//! lists, and two rows do it.
//!
//! # The kind
//!
//! The first word of a list is the kind of work: one of the numbers here,
//! each a single bit, and each the number of one kind and never of another.
//! A row that asks for nothing, or does nothing, has a list that's nothing,
//! which the bus doesn't count: so a word that's the kind or nothing is also
//! whether the row is in use. The kinds are numbered as the reference
//! numbers them; each comes here with the table that does it.

use crate::circuit::Sum;

/// One use of BLAKE3's compression ([`crate::compression`]).
pub const COMPRESSION: u32 = 1 << 0;

/// The list that says one compression. `head` is four words as one
/// element: the kind, how many bytes of the block are hashed, BLAKE3's
/// flags, and the counter's word. Then the chaining value, the block, and the first eight words of
/// what's given, four words to an element. Allocates: circuits are made
/// once.
pub fn compression(head: Sum, cv: [Sum; 2], block: [Sum; 4], given: [Sum; 2]) -> Vec<Sum> {
	let parts = cv.into_iter().chain(block).chain(given);
	std::iter::once(head).chain(parts).collect()
}

/// A climb of a tree, from a leaf to its root ([`crate::climb`]). The
/// reference numbers its climbs so.
pub const CLIMB: u32 = 1 << 1;

/// The list that says a climb. `head` is four words as one element: the
/// kind, the first two words of the label each hash is at (the layer, type
/// and key pair, then the tree) and how many levels. Then the public seed,
/// the leaf, the leaf's place, and the root. Allocates: circuits are made
/// once.
pub fn climb(head: Sum, seed: Sum, leaf: Sum, place: Sum, root: Sum) -> Vec<Sum> {
	vec![head, seed, leaf, place, root]
}

/// A node of the state's tree of outputs changed for another
/// ([`crate::shared`]): a leaf, for the items that ask it. The reference
/// numbers its changes so.
pub const CHANGE: u32 = 1 << 2;

/// The list that says what an item changes in a tree. `head` is four words
/// as one element: the kind, and the place's lowest three words, the lowest
/// first; `rest` is its highest word. (A place of the outputs' is two words:
/// the third is how high the node is, which for a leaf is nothing.) Then the leaf that was there and the
/// leaf that's put, eight words each as two elements. Allocates: circuits are made once.
pub fn change(head: Sum, rest: Sum, before: [Sum; 2], after: [Sum; 2]) -> Vec<Sum> {
	let parts = before.into_iter().chain(after);
	[head, rest].into_iter().chain(parts).collect()
}

/// A leaf of the tree of names changed for another, and of the tree of the
/// blocks' slots, as [`CHANGE`] is of the state's: their lists are the
/// same. The reference has one kind, which says the tree.
pub const NAME_CHANGE: u32 = 1 << 16;
pub const SLOT_CHANGE: u32 = 1 << 17;

/// The roots of the tree of names and of the slots, as one change leaves
/// each for the next ([`crate::change`]): threads, so that every change is in
/// one, each once. The reference numbers what's kept of its tree of names so.
pub const NAMES: u32 = 1 << 15;
pub const SLOTS: u32 = 1 << 18;

/// The registers of a block's logic as one item leaves them for the next
/// ([`crate::items`]): a thread, so that every item is in it, each once, in
/// the block's order. The list is the kind, then the item's number and what
/// the item before was, and then the registers ([`crate::items::said`]).
/// The reference numbers its logic's thread so.
pub const LOGIC: u32 = 1 << 5;

/// The list that says a tree's root after `head`'s number of changes.
/// `head` is two words as one element: the kind, and the number. Then the
/// root, eight words as two elements. Allocates: circuits are made once.
pub fn state(head: Sum, root: [Sum; 2]) -> Vec<Sum> {
	let [low, high] = root;
	vec![head, low, high]
}

/// A WOTS+ key, from a signature of a message ([`crate::wots`]). The
/// reference numbers its chains so.
pub const WOTS: u32 = 1 << 3;

/// The list that says a WOTS+ signature's key. `head` is three words as one
/// element: the kind, the first word of the key pair's label (its layer,
/// and the key pair from the third byte on) and the tree. Then the public
/// seed, the message signed and the key, four words each. Allocates:
/// circuits are made once.
pub fn wots(head: Sum, seed: Sum, message: Sum, key: Sum) -> Vec<Sum> {
	vec![head, seed, message, key]
}

/// A window of the text the work reads, with how many times it had been
/// read ([`crate::worked`]): the kind and the window's number as one element,
/// the count, then its 16 words. The reference numbers it so.
pub const TEXT: u32 = 1 << 8;

/// An item of the table the work reads: the kind and its number as one
/// element, then its 16 words ([`crate::worked`]).
pub const ITEM: u32 = 1 << 9;

/// What a header's work mixed: the kind and the mask of the pairs picked
/// among, the seed, then the mix ([`crate::worked`]).
pub const MIXED: u32 = 1 << 10;

/// How far the chain had come before a block and has come with it: the two
/// hashes a block's proof states, which its root asks of itself
/// ([`crate::block`]). The reference numbers it so.
pub const REACH: u32 = 1 << 11;

/// An entry of the cache items are made from, with how many times it had
/// been read: as a window of the text is ([`crate::worked`]).
pub const CACHE: u32 = 1 << 12;

/// The mix an item begins with: the kind and the item's number, then the
/// mix ([`crate::worked`]).
pub const BEGINS: u32 = 1 << 13;

/// The mix an item's steps leave: likewise ([`crate::worked`]).
pub const STEPPED: u32 = 1 << 14;

/// A signature of a transaction ([`crate::signed`]). The reference numbers
/// its signatures so.
pub const SIGNED: u32 = 1 << 4;

/// The keys of a policy's way, as one leaves them for the next
/// ([`crate::items`]): how many are still to sign and how many more there may
/// be, what they sign, what the keys so far are hashed to and what all of
/// them are to be. The policy sends the first and receives the last.
pub const WAY_KEYS: u32 = 1 << 19;

/// A secret whose SHA-256 is asked, and the lock it comes to
/// ([`crate::locks`]): each the kind and the asking policy's number as one
/// element, then eight words. Two lists, as the first of the table's rows of
/// a secret has it, and the last what it comes to.
pub const SECRET: u32 = 1 << 20;
pub const LOCK: u32 = 1 << 21;

/// A block of the list of what transactions do ([`crate::list`]): the kind and
/// the block's number as one element, then its sixteen words.
pub const ENTRY: u32 = 1 << 22;

/// The hash of that list, as each block leaves it for the next: the kind and
/// how many blocks there are as one element, then the hash.
pub const LIST: u32 = 1 << 23;

/// The registers of a list as it's done to the state, as one entry leaves them
/// for the next ([`crate::doing`]): the kind, then what each part of the list
/// says.
pub const DOING: u32 = 1 << 24;

/// A coin that's spent, whose lowest levels are climbed before it's put on the
/// list ([`crate::coin_climb`]): said as its block of the list is.
pub const COIN_CLIMB: u32 = 1 << 25;

/// The list that says a signature: the kind (one word), the public key's
/// seed and root, and the message signed, eight words as two elements.
/// Allocates: circuits are made once.
pub fn signed(kind: Sum, seed: Sum, root: Sum, message: [Sum; 2]) -> Vec<Sum> {
	let [low, high] = message;
	vec![kind, seed, root, low, high]
}
