//! A header's work, outside any proof: memory-hard, as Ethash is, and read
//! from a text every node keeps. As the reference has it, but for how many
//! steps an item is (`docs/proof.md`, step 6).
//!
//! **The text** is the American King James Bible as the gzip file
//! `resources/akjv.txt.gz`, read as it is: nothing is unpacked. It's read in
//! **windows** of 64 bytes (a BLAKE3 block): [`WINDOWS`] of them, spread
//! evenly from its first byte to its last, so each overlaps the next and
//! every byte is in one or two. The low bits of a word pick a window.
//!
//! **The cache** is 16 MB that can't be told from chance, made once from
//! the text ([`Cache`]). An entry is 16 words. The first is hashed from the
//! text's hash and each other from the one before. Then three times over,
//! each is hashed again from the one before it and one its first word
//! picks. So no entry can be had without the others.
//!
//! **An item** is made from its number, the cache and the text, and from no
//! other item. It begins as the hash, under a key that's its number, of the
//! window the number picks, twice over: 16 words, its mix. Then come its
//! steps, each reading an entry of the cache and a window of the text that
//! the mix picks, and mixing them in. The item is the last mix, hashed under
//! two keys. A step reads places no one knows until the item is being
//! made, and every step reads the text.
//!
//! **A miner's table** holds the items: `2^24` at first (1 GB), twice as
//! many each epoch up to `2^29`. An item is the same in every epoch, so a
//! table that grows keeps what it has, and a header's height says which
//! table its work is of.
//!
//! **The work** begins from a seed hashed from what the work is done on and
//! a nonce; the mix is 32 words from it. Each read picks two items that lie
//! together and a window, by the mix as it is, and mixes them in. The mix
//! is hashed, which the header holds; that with the seed is the result,
//! held against a target ([`crate::target`]).
//!
//! With the table a try is a few hashes and some reads of memory. Without
//! it each item read is made, so checking a header is 128 items of
//! [`Params::MAIN`]'s steps each, reading most of the text.
//!
//! The reference's reads and mixing are Ethash's, and so are ours. Nothing
//! here allocates but the cache, made once.

use crate::blake3;
use crate::domain::{self, Domain, Hash};
use std::sync::OnceLock;

/// The text.
pub static TEXT: &[u8] = include_bytes!("../resources/akjv.txt.gz");

/// How many bytes a window is, and how many windows there are.
pub const WINDOW: usize = 64;
pub const WINDOWS: usize = 1 << 15;

// The file is the one expected, and its windows cover it.
const _: () = assert!(TEXT.len() == 1_291_059);
const _: () = assert!((TEXT.len() - WINDOW) / (WINDOWS - 1) < WINDOW);

/// How many words the mix is.
pub const MIX: usize = 32;

/// What a word is multiplied by where two are mixed: FNV's prime.
pub const PRIME: u32 = 0x0100_0193;

/// An item: 16 words.
pub type Item = [u32; 16];

/// What the work goes by.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
	/// How many steps an item is from its number: each a read of the
	/// cache, and of the text.
	pub steps: u32,
	/// How many times the work reads: two items and a window each time.
	pub reads: u32,
	/// How many items the table has at first, and at the most, as powers of
	/// two.
	pub log_items: u32,
	pub log_most: u32,
	/// How many blocks an epoch is: the table is twice the size in each,
	/// until it's at its most.
	pub epoch: u32,
	/// How many entries the cache has, as a power of two.
	pub log_cache: u32,
}

impl Params {
	/// The main network's: an epoch a year. The reference has 512 steps.
	pub const MAIN: Params = Params {
		steps: 256,
		reads: 64,
		log_items: 24,
		log_most: 29,
		epoch: 144 * 365,
		log_cache: 18,
	};

	/// How many items the table has at the height `height`, as a power of
	/// two.
	pub fn log_items_at(&self, height: u32) -> u32 {
		let grown = (height / self.epoch).min(self.log_most - self.log_items);
		self.log_items + grown
	}

	/// What picks a pair of items at the height `height`: the bits of a
	/// word that say which pair, of half as many pairs as there are items.
	pub fn mask_at(&self, height: u32) -> u32 {
		(1 << (self.log_items_at(height) - 1)) - 1
	}
}

/// The words of `bytes`, four bytes to a word, little-endian.
fn words<const N: usize>(bytes: &[u8]) -> [u32; N] {
	assert_eq!(bytes.len(), 4 * N);
	let (fours, _) = bytes.as_chunks::<4>();
	std::array::from_fn(|at| u32::from_le_bytes(fours[at]))
}

/// The bytes of `words`: `B` is four times as many.
fn bytes<const B: usize>(words: &[u32]) -> [u8; B] {
	assert_eq!(B, 4 * words.len());
	let mut bytes = [0; B];
	let (fours, _) = bytes.as_chunks_mut::<4>();
	for (four, word) in fours.iter_mut().zip(words) {
		*four = word.to_le_bytes();
	}
	bytes
}

/// The keyed hash of `block` under the key that `key`'s words are.
fn under(key: &[u32; 8], block: &[u8]) -> [u32; 8] {
	words(&blake3::keyed_hash(&bytes(key), block))
}

/// Where the window `at` begins in the text.
fn begins(at: usize) -> usize {
	assert!(at < WINDOWS, "no such window");
	(at as u64 * (TEXT.len() - WINDOW) as u64 / (WINDOWS as u64 - 1)) as usize
}

/// The window `at` of the text: its bytes.
pub fn window_bytes(at: usize) -> &'static [u8; WINDOW] {
	TEXT[begins(at)..][..WINDOW].try_into().expect("a window")
}

/// The window `at` of the text, as words.
pub fn window(at: usize) -> [u32; 16] {
	words(window_bytes(at))
}

/// The window a word picks: by its low bits.
pub fn picked(word: u32) -> usize {
	word as usize & (WINDOWS - 1)
}

/// The key the item numbered `index` begins from.
pub fn first(index: u32) -> [u32; 8] {
	[Domain::WorkItem as u32, index, 0, 0, 0, 0, 0, 0]
}

/// The hash under `key` of the window its second word picks: how an item
/// begins, from the key its number is.
pub fn step(key: &[u32; 8]) -> [u32; 8] {
	under(key, window_bytes(picked(key[1])))
}

/// How many words an entry of the cache is: as many as an item.
pub const ENTRY: usize = 16;
/// How many times over the cache is hashed again, each entry with one it
/// picks.
const ROUNDS: usize = 3;
/// The largest cache there's room to keep, as a power of two.
const LOG_CACHE_MOST: usize = 28;

/// The cache items are made from: `2^log` entries.
pub struct Cache {
	log: u32,
	entries: Vec<[u32; ENTRY]>,
}

impl Cache {
	/// Makes the cache of `2^log` entries: some millions of compressions
	/// for the main network's, one after another.
	pub fn new(log: u32) -> Self {
		let text = blake3::keyed_hash(&Domain::WorkCache.key(), TEXT);
		let keys = [text, domain::hash(Domain::WorkCache, &[&text])].map(|key| words::<8>(&key));
		// 16 words of 64 bytes: a hash under each key. (The block is taken
		// as words: the bytes are the words', little endian.)
		let hashed = |block: &[u32; ENTRY]| -> [u32; ENTRY] {
			let [low, high] = keys.map(|key| blake3::keyed_hash_block(&key, block));
			std::array::from_fn(|at| if at < 8 { low[at] } else { high[at - 8] })
		};
		let count = 1usize << log;
		let mut entries: Vec<[u32; ENTRY]> = Vec::with_capacity(count);
		let mut twice = [0; 64];
		twice[..32].copy_from_slice(&text);
		twice[32..].copy_from_slice(&text);
		entries.push(hashed(&words(&twice)));
		for at in 1..count {
			entries.push(hashed(&entries[at - 1]));
		}
		for _ in 0..ROUNDS {
			for at in 0..count {
				let picked = entries[at][0] as usize & (count - 1);
				let mut mixed = entries[(at + count - 1) % count];
				for (word, other) in mixed.iter_mut().zip(entries[picked]) {
					*word ^= other;
				}
				entries[at] = hashed(&mixed);
			}
		}
		Self { log, entries }
	}

	/// How many entries there are, as a power of two.
	pub fn log(&self) -> u32 {
		self.log
	}

	/// The entry `at`.
	pub fn entry(&self, at: usize) -> &[u32; ENTRY] {
		&self.entries[at]
	}

	/// The item numbered `index`, `steps` steps from it.
	pub fn item(&self, steps: u32, index: u32) -> Item {
		assert!(steps > 0, "an item of no steps");
		let mut mix = item_begun(index);
		for _ in 0..steps {
			let (entry, at) = step_picks(&mix, self.log);
			mix = stepped(&mix, self.entry(entry), &window(at));
		}
		item_ended(index, &mix)
	}
}

/// The cache of `2^log` entries, made when first wanted and kept for as
/// long as the program runs: one of each size.
pub fn cache(log: u32) -> &'static Cache {
	static MADE: [OnceLock<Cache>; LOG_CACHE_MOST + 1] =
		[const { OnceLock::new() }; LOG_CACHE_MOST + 1];
	MADE[log as usize].get_or_init(|| Cache::new(log))
}

/// The mix the item numbered `index` begins with: the hash of the window
/// the number picks, under the number's key, twice over.
pub fn item_begun(index: u32) -> [u32; ENTRY] {
	let hash = step(&first(index));
	std::array::from_fn(|at| hash[at % 8])
}

/// What a step of an item picks when its mix is `mix`: an entry of a cache
/// of `2^log_cache` entries, by the low bits of the mix's first word, and a
/// window of the text, by its tenth.
pub fn step_picks(mix: &[u32; ENTRY], log_cache: u32) -> (usize, usize) {
	(mix[0] as usize & ((1 << log_cache) - 1), picked(mix[9]))
}

/// An item's mix after a step: each word is the word after it mixed with a
/// word of the entry, and with a word of the window. So a word takes in
/// each word of an entry in turn, as the steps go by.
pub fn stepped(mix: &[u32; ENTRY], entry: &[u32; ENTRY], text: &[u32; 16]) -> [u32; ENTRY] {
	std::array::from_fn(|at| fnv(mix[(at + 1) % ENTRY], entry[at]) ^ text[at])
}

/// The key half an item is hashed under at the end: the first half, or the
/// second.
pub fn end_key(index: u32, second: bool) -> [u32; 8] {
	let which = 1 + u32::from(second);
	[Domain::WorkItem as u32, index, which, 0, 0, 0, 0, 0]
}

/// The item numbered `index`, when its mix has come to `mix`: the mix
/// hashed under the item's two keys.
pub fn item_ended(index: u32, mix: &[u32; ENTRY]) -> Item {
	let block: [u8; 64] = bytes(mix);
	let [low, high] = [false, true].map(|second| under(&end_key(index, second), &block));
	std::array::from_fn(|at| if at < 8 { low[at] } else { high[at - 8] })
}

/// The item numbered `index`, of work as `params` has it: made from the
/// cache, which is made first if it isn't yet.
pub fn item(params: &Params, index: u32) -> Item {
	cache(params.log_cache).item(params.steps, index)
}

/// Two words mixed: FNV's step.
pub fn fnv(a: u32, b: u32) -> u32 {
	a.wrapping_mul(PRIME) ^ b
}

/// What the work on `header` begins from, with the nonce `nonce`.
pub fn seed(header: &Hash, nonce: &Hash) -> [u32; 8] {
	words(&domain::hash(Domain::WorkSeed, &[header, nonce]))
}

/// The mix the work begins with: the seed, four times over.
pub fn begun(seed: &[u32; 8]) -> [u32; MIX] {
	std::array::from_fn(|at| seed[at % 8])
}

/// What the read numbered `read` picks when the mix is `mix`: the first of
/// two items that lie together, among the pairs `mask` leaves, and a
/// window.
pub fn picks(read: u32, seed: &[u32; 8], mix: &[u32; MIX], mask: u32) -> (u32, usize) {
	let pair = fnv(read ^ seed[0], mix[0]) & mask;
	(pair << 1, picked(fnv(read ^ seed[1], mix[16])))
}

/// The mix after a read: the two items `items` and the window `text` mixed
/// into `mix`.
pub fn mixed(mix: &[u32; MIX], items: [&Item; 2], text: &[u32; 16]) -> [u32; MIX] {
	std::array::from_fn(|at| fnv(mix[at], items[at / 16][at % 16]) ^ text[at % 16])
}

/// What work comes to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Worked {
	/// The mix, hashed: which the header holds, so whoever has no table can
	/// see for two hashes whether the result is the mix's.
	pub mix: Hash,
	/// What's held against the target.
	pub result: Hash,
}

/// What the mix `mix` comes to, of work that began from `seed`.
pub fn ended(mix: &[u32; MIX], seed: &[u32; 8]) -> Worked {
	let mix = domain::hash(Domain::WorkMix, &[&bytes::<128>(mix)]);
	let result = domain::hash(Domain::WorkResult, &[&mix, &bytes::<32>(seed)]);
	Worked { mix, result }
}

/// The result a header's work would have if the mix it holds, `mix`, were
/// what its work came to: two hashes, and no work. A header whose result by
/// this doesn't meet its target isn't worth doing the work again for.
pub fn claimed(on: &Hash, nonce: &Hash, mix: &Hash) -> Hash {
	domain::hash(Domain::WorkResult, &[mix, &bytes::<32>(&seed(on, nonce))])
}

/// The mix work comes to from `seed`, with `reads` reads among the pairs
/// `mask` leaves, when `item` gives each item by its number: from a table,
/// or made.
pub fn mixing(
	reads: u32,
	mask: u32,
	seed: &[u32; 8],
	mut item: impl FnMut(u32) -> Item,
) -> [u32; MIX] {
	let mut mix = begun(seed);
	for read in 0..reads {
		let (index, at) = picks(read, seed, &mix, mask);
		let (first, second) = (item(index), item(index + 1));
		mix = mixed(&mix, [&first, &second], &window(at));
	}
	mix
}

/// The work on `header` at the height `height`, with the nonce `nonce`:
/// with no table, each item made.
pub fn work(params: &Params, height: u32, header: &Hash, nonce: &Hash) -> Worked {
	let seed = seed(header, nonce);
	let mask = params.mask_at(height);
	let cache = cache(params.log_cache);
	let mix = mixing(params.reads, mask, &seed, |index| {
		cache.item(params.steps, index)
	});
	ended(&mix, &seed)
}

/// The result of the work, if `mix` is what a header's work came to: which
/// is then to be held against the header's target.
pub fn checked(
	params: &Params,
	height: u32,
	header: &Hash,
	nonce: &Hash,
	mix: &Hash,
) -> Option<Hash> {
	let worked = work(params, height, header, nonce);
	(worked.mix == *mix).then_some(worked.result)
}

#[cfg(test)]
mod tests {
	use super::*;

	/// The hash in `domain` of `parts`, under a key with `numbers` after
	/// the domain's own.
	fn hash_numbered(domain: Domain, numbers: [u32; 3], parts: &[&[u8]]) -> Hash {
		let mut key = domain.key();
		let (fours, _) = key[4..16].as_chunks_mut::<4>();
		for (four, number) in fours.iter_mut().zip(numbers) {
			*four = number.to_le_bytes();
		}
		blake3::keyed_hash_parts(&key, parts)
	}

	fn hash_in(domain: Domain, parts: &[&[u8]]) -> Hash {
		domain::hash(domain, parts)
	}

	/// Work that is quick: few steps, few reads, a small table.
	const SMALL: Params = Params {
		steps: 5,
		reads: 3,
		log_items: 6,
		log_most: 8,
		epoch: 10,
		log_cache: 6,
	};

	#[test]
	fn work_windows() {
		// The windows go from the first byte of the text to the last,
		// each over the next: so every byte is in one.
		assert_eq!(window_bytes(0), &TEXT[..WINDOW]);
		assert_eq!(window_bytes(WINDOWS - 1), &TEXT[TEXT.len() - WINDOW..]);
		for at in 1..WINDOWS {
			let moved = begins(at) - begins(at - 1);
			assert!(moved > 0 && moved < WINDOW, "window {}", at);
		}
		// As words, the lowest byte first: and a word picks by its low
		// bits.
		assert_eq!(window(7)[0].to_le_bytes(), window_bytes(7)[..4]);
		assert_eq!(&bytes::<64>(&window(7)), window_bytes(7));
		assert_eq!((picked(0x1234_8005), picked(0xffff_ffff)), (5, WINDOWS - 1));
	}

	#[test]
	#[should_panic(expected = "no such window")]
	fn work_no_window() {
		window_bytes(WINDOWS);
	}

	#[test]
	fn work_cache() {
		// The cache is made from the text's hash: the first entry from
		// that, each other from the entry before, and then three
		// times over each from the entry before it and one that it
		// picks. Here it is made again, of two entries, by hand.
		let text = blake3::keyed_hash(&Domain::WorkCache.key(), TEXT);
		let keys = [text, hash_in(Domain::WorkCache, &[&text])];
		let hashed = |block: &[u8]| -> Vec<u32> {
			let halves = keys.map(|key| blake3::keyed_hash(&key, block));
			halves
				.concat()
				.chunks(4)
				.map(|four| u32::from_le_bytes(four.try_into().unwrap()))
				.collect()
		};
		let mut entries = vec![hashed(&[text, text].concat())];
		entries.push(hashed(&bytes::<64>(&entries[0])));
		for _ in 0..3 {
			for at in 0..2 {
				let picked = entries[at][0] as usize & 1;
				let mixed: Vec<u32> = (0..16)
					.map(|word| entries[1 - at][word] ^ entries[picked][word])
					.collect();
				entries[at] = hashed(&bytes::<64>(&mixed));
			}
		}
		let made = Cache::new(1);
		assert_eq!(made.log(), 1);
		assert_eq!(
			(&made.entry(0)[..], &made.entry(1)[..]),
			(&entries[0][..], &entries[1][..])
		);
		// One of each size is made, once, and kept: and a cache of
		// another size is another cache.
		let kept = cache(6);
		assert_eq!(kept.entry(63), Cache::new(6).entry(63));
		assert!(std::ptr::eq(kept, cache(6)));
		assert_ne!(kept.entry(0), kept.entry(1));
		assert_ne!(kept.entry(0), cache(5).entry(0));
	}

	#[test]
	fn work_items() {
		// An item begins as the numbered hash, in the items' domain,
		// of the window that the number picks: twice over.
		let index = 0x0003_8011;
		let key = step(&first(index));
		let numbered = hash_numbered(Domain::WorkItem, [index, 0, 0], &[window_bytes(0x11)]);
		assert_eq!(bytes(&key), numbered);
		let begun = item_begun(index);
		assert_eq!((&begun[..8], &begun[8..]), (&key[..], &key[..]));
		// A step picks an entry of the cache by the low bits of the
		// mix's first word, and a window by its tenth.
		let mix: [u32; 16] = std::array::from_fn(|at| 0x8765_4321u32.rotate_left(at as u32));
		assert_eq!(
			step_picks(&mix, 6),
			((mix[0] & 63) as usize, picked(mix[9]))
		);
		assert_eq!(step_picks(&mix, 18).0, (mix[0] & 0x3_ffff) as usize);
		// And mixes them in: each word is the word after it, with a
		// word of the entry and a word of the window.
		let kept = cache(SMALL.log_cache);
		let (entry, at) = step_picks(&begun, SMALL.log_cache);
		let (entry, text) = (kept.entry(entry), window(at));
		let after = stepped(&begun, entry, &text);
		assert_eq!(after[0], fnv(begun[1], entry[0]) ^ text[0]);
		assert_eq!(after[7], fnv(begun[8], entry[7]) ^ text[7]);
		assert_eq!(after[15], fnv(begun[0], entry[15]) ^ text[15]);
		// The item is the mix at the last, hashed under its two keys:
		// which are its number's, as the first is, with which half it
		// is.
		let one = Params { steps: 1, ..SMALL };
		let made = item(&one, index);
		assert_eq!(made, item_ended(index, &after));
		let half = |which: u32| {
			hash_numbered(Domain::WorkItem, [index, which, 0], &[&bytes::<64>(&after)])
		};
		assert_eq!((bytes(&made[..8]), bytes(&made[8..])), (half(1), half(2)));
		assert_eq!((end_key(index, false)[2], end_key(index, true)[2]), (1, 2));
		assert_eq!(end_key(index, true)[..2], first(index)[..2]);
		// Two steps: the second from where the first left the mix.
		let (entry, at) = step_picks(&after, SMALL.log_cache);
		let twice = stepped(&after, kept.entry(entry), &window(at));
		let two = Params { steps: 2, ..SMALL };
		assert_eq!(item(&two, index), item_ended(index, &twice));
		assert_eq!(kept.item(2, index), item(&two, index));
		// Another number, another count of steps, or a cache of
		// another size, is another item.
		assert_ne!(item(&two, index + 1), item(&two, index));
		assert_ne!(item(&one, index), item(&two, index));
		let other = Params {
			log_cache: 5,
			..two
		};
		assert_ne!(item(&other, index), item(&two, index));
	}

	#[test]
	#[should_panic(expected = "an item of no steps")]
	fn work_no_steps() {
		item(&Params { steps: 0, ..SMALL }, 1);
	}

	#[test]
	fn work_table() {
		// The table is twice the size each epoch, until it is at its
		// most: and a pair is picked among half as many as its items.
		let sizes: Vec<u32> = [0, 9, 10, 19, 20, 25, 1000]
			.map(|height| SMALL.log_items_at(height))
			.to_vec();
		assert_eq!(sizes, [6, 6, 7, 7, 8, 8, 8]);
		assert_eq!((SMALL.mask_at(0), SMALL.mask_at(20)), (31, 127));
		let main = Params::MAIN;
		assert_eq!(
			(
				main.log_items_at(0),
				main.log_items_at(52_559),
				main.log_items_at(52_560)
			),
			(24, 24, 25)
		);
		assert_eq!(main.log_items_at(u32::MAX), 29);
		assert_eq!(main.mask_at(0), (1 << 23) - 1);
	}

	#[test]
	fn work_mixing() {
		assert_eq!(fnv(3, 5), (3 * PRIME) ^ 5);
		assert_eq!(fnv(0xffff_ffff, 0), PRIME.wrapping_neg());
		// The mix begins as the seed, four times.
		let seed = seed(&[1; 32], &[2; 32]);
		let mix = begun(&seed);
		assert_eq!((mix[0], mix[9], mix[31]), (seed[0], seed[1], seed[7]));
		// A read picks an even item within the table, and a window.
		let (index, at) = picks(2, &seed, &mix, 31);
		assert_eq!(index, (fnv(2 ^ seed[0], mix[0]) & 31) * 2);
		assert_eq!(at, picked(fnv(2 ^ seed[1], mix[16])));
		assert!(index % 2 == 0 && index < 64);
		// Each word of the mix takes in a word of the two items, and
		// a word of the window.
		let (a, b): (Item, Item) = (item(&SMALL, 4), item(&SMALL, 5));
		let text = window(9);
		let after = mixed(&mix, [&a, &b], &text);
		assert_eq!(after[3], fnv(mix[3], a[3]) ^ text[3]);
		assert_eq!(after[20], fnv(mix[20], b[4]) ^ text[4]);
		// The reads, one after another, each by the mix as it is.
		let mut read = Vec::new();
		let whole = mixing(2, 31, &seed, |index| {
			read.push(index);
			item(&SMALL, index)
		});
		let (first, at) = picks(0, &seed, &mix, 31);
		let made = |index: u32| item(&SMALL, index);
		let once = mixed(&mix, [&made(first), &made(first + 1)], &window(at));
		let (second, at) = picks(1, &seed, &once, 31);
		let twice = mixed(&once, [&made(second), &made(second + 1)], &window(at));
		assert_eq!(whole, twice);
		assert_eq!(read, [first, first + 1, second, second + 1]);
		assert_eq!(whole.len(), MIX);
	}

	#[test]
	fn work_worked() {
		// The whole of it: the mix hashed, and that hashed with the
		// seed.
		let (header, nonce) = ([7; 32], [9; 32]);
		let worked = work(&SMALL, 3, &header, &nonce);
		let began = seed(&header, &nonce);
		assert_eq!(bytes(&began), hash_in(Domain::WorkSeed, &[&header, &nonce]));
		let mix = mixing(SMALL.reads, 31, &began, |index| item(&SMALL, index));
		assert_eq!(worked, ended(&mix, &began));
		assert_eq!(worked.mix, hash_in(Domain::WorkMix, &[&bytes::<128>(&mix)]));
		assert_eq!(
			worked.result,
			hash_in(Domain::WorkResult, &[&worked.mix, &bytes::<32>(&began)])
		);
		// It is of that header, that nonce, and the table of that
		// height.
		assert_ne!(work(&SMALL, 3, &[8; 32], &nonce), worked);
		assert_ne!(work(&SMALL, 3, &header, &[8; 32]), worked);
		assert_eq!(work(&SMALL, 9, &header, &nonce), worked);
		// A header's mix is checked by doing the work: and one that is
		// not the work's is no mix.
		assert_eq!(
			checked(&SMALL, 3, &header, &nonce, &worked.mix),
			Some(worked.result)
		);
		assert_eq!(checked(&SMALL, 3, &header, &nonce, &[0; 32]), None);
		// What a mix is claimed to come to is what it does, with no
		// work done.
		assert_eq!(claimed(&header, &nonce, &worked.mix), worked.result);
		assert_ne!(claimed(&header, &nonce, &[0; 32]), worked.result);
	}

	#[test]
	fn work_pinned() {
		// What the work is, held to: a change to any rule of it is a
		// change here. With the reference's domain numbers in place of
		// ours, this was the reference's own: 3d5a1e582a70ab3c and
		// 655e0cbe563627ae.
		let worked = work(&SMALL, 25, &[7; 32], &[9; 32]);
		let hex = |bytes: &[u8]| {
			bytes
				.iter()
				.map(|byte| format!("{:02x}", byte))
				.collect::<String>()
		};
		assert_eq!(hex(&worked.mix[..8]), "8b13830b2e75edcb");
		assert_eq!(hex(&worked.result[..8]), "2b359c90d3c8bfb6");
	}

	#[test]
	fn nothing_allocates() {
		// Once the cache is made.
		let header = [7; 32];
		let worked = work(&SMALL, 3, &header, &[9; 32]);
		let n = crate::test_support::allocations_during(|| {
			assert_eq!(work(&SMALL, 3, &header, &[9; 32]), worked);
			assert_eq!(claimed(&header, &[9; 32], &worked.mix), worked.result);
		});
		assert_eq!(n, 0);
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_main_work() {
		// A header's work as the main network has it, held to.
		let worked = work(&Params::MAIN, 0, &[7; 32], &[9; 32]);
		let hex = |bytes: &[u8]| {
			bytes
				.iter()
				.map(|byte| format!("{byte:02x}"))
				.collect::<String>()
		};
		assert_eq!(hex(&worked.mix[..8]), "a9b01cecf492b1c2");
		assert_eq!(hex(&worked.result[..8]), "9b81f48c31e3e376");
		assert_eq!(
			checked(&Params::MAIN, 0, &[7; 32], &[9; 32], &worked.mix),
			Some(worked.result)
		);
		// Another table's height, and another table's pairs.
		assert_ne!(work(&Params::MAIN, 144 * 365, &[7; 32], &[9; 32]), worked);
	}
}
