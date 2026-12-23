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

/// The list that says one compression. `head` is three words as one
/// element: the kind, how many bytes of the block are hashed, and BLAKE3's
/// flags. Then the chaining value, the block, and the first eight words of
/// what's given, four words to an element. Allocates: circuits are made
/// once.
pub fn compression(head: Sum, cv: [Sum; 2], block: [Sum; 4], given: [Sum; 2]) -> Vec<Sum> {
	let parts = cv.into_iter().chain(block).chain(given);
	std::iter::once(head).chain(parts).collect()
}
