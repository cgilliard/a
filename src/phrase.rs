//! A wallet's phrase: the words that its seed is made from, to be
//! written down, and from which the wallet is made again (`--restore`).
//!
//! The words are those of BIP39's English list (2048 of them, so that a
//! word is eleven bits, and no two begin with the same four letters).
//! The rest is not BIP39's: what is hashed is hashed with BLAKE3, as
//! everything here is.
//!
//! - A phrase is 16 bytes of entropy from the system and a check of
//!   four bits, the first of its hash ([`Domain::Phrase`]): 132 bits,
//!   which are 12 words, as BIP39's shortest phrase is. (Whoever searches
//!   for a phrase with a quantum computer has 64 bits of work, of BLAKE3
//!   and the making of a key, one after another, for each wallet: less
//!   than for the rest of what keeps the chain, and words that can be
//!   written down.)
//! - The wallet's seed, from which each of its keys is made, is the hash
//!   of the entropy and the network ([`Domain::Seed`]): so one phrase has
//!   other keys on another network, and a transaction signed on one is
//!   never one of the other's. The entropy is as random as a seed is, so
//!   there is no stretching, and no passphrase.
//!
//! As the reference has it (`tmp/z/src/phrase.rs`), but for the network.
//!
//! A phrase of BIP39's own is 12 words or more with a check of SHA-256,
//! and another wallet would take most of these phrases for none: which
//! is as well, since it would make other keys of them.

use crate::domain::{self, Domain, Hash};
use crate::network::Network;
use std::fmt;
use std::sync::OnceLock;

/// The words, one to a line, in their order.
const LIST: &str = include_str!("../resources/bip39-english.txt");

/// How many words a phrase is, and the bytes of entropy that it says.
pub const WORDS: usize = 12;
pub const ENTROPY_BYTES: usize = 16;

/// The bits of the check: the bits of the words past the entropy.
const CHECK_BITS: usize = WORDS * 11 - ENTROPY_BYTES * 8;

/// The words, in their order: the place of a word is its number.
fn words() -> &'static [&'static str] {
	static WORDS_OF: OnceLock<Vec<&'static str>> = OnceLock::new();
	WORDS_OF.get_or_init(|| {
		LIST.lines()
			.map(str::trim)
			.filter(|word| !word.is_empty())
			.collect()
	})
}

/// The check of `entropy`: the first [`CHECK_BITS`] of its hash, the
/// greatest bits of a byte, the others none.
fn check(entropy: &[u8; ENTROPY_BYTES]) -> u8 {
	domain::hash(Domain::Phrase, &[entropy])[0] & !(0xff >> CHECK_BITS)
}

/// The phrase of `entropy`: 12 words, each the next eleven bits of the
/// entropy and its check, the greatest bit first, with a space between.
pub fn phrase(entropy: &[u8; ENTROPY_BYTES]) -> String {
	let mut bytes = entropy.to_vec();
	bytes.push(check(entropy));
	let bit = |at: usize| (bytes[at / 8] >> (7 - at % 8)) & 1;
	let list = words();
	let word = |n: usize| {
		let number = (0..11).fold(0usize, |number, k| {
			number << 1 | usize::from(bit(n * 11 + k))
		});
		list[number]
	};
	(0..WORDS).map(word).collect::<Vec<_>>().join(" ")
}

/// Why words are no phrase.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Unphrased {
	/// Not 12 words.
	Count(usize),
	/// A word that is not on the list.
	Unknown(String),
	/// The words are of the list, and their check is not of them: a word
	/// is wrong, or two are out of their order.
	Check,
}

impl fmt::Display for Unphrased {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			Unphrased::Count(count) => write!(f, "a phrase is {} words, not {}", WORDS, count),
			Unphrased::Unknown(word) => write!(f, "'{}' is no word of the list", word),
			Unphrased::Check => f.write_str("the words are not a phrase: one of them is wrong"),
		}
	}
}

/// The entropy that `text` is the phrase of: its words, whatever the
/// case and the space between them, held to their check.
pub fn entropy(text: &str) -> Result<[u8; ENTROPY_BYTES], Unphrased> {
	let given: Vec<String> = text
		.split_whitespace()
		.map(str::to_ascii_lowercase)
		.collect();
	if given.len() != WORDS {
		return Err(Unphrased::Count(given.len()));
	}
	let list = words();
	let mut bytes = [0u8; ENTROPY_BYTES + 1];
	for (n, word) in given.iter().enumerate() {
		let number = list
			.iter()
			.position(|listed| listed == word)
			.ok_or_else(|| Unphrased::Unknown(word.clone()))?;
		for k in 0..11 {
			let at = n * 11 + k;
			let bit = (number >> (10 - k)) & 1;
			bytes[at / 8] |= (bit as u8) << (7 - at % 8);
		}
	}
	let entropy: [u8; ENTROPY_BYTES] = bytes[..ENTROPY_BYTES].try_into().expect("16 bytes");
	match check(&entropy) == bytes[ENTROPY_BYTES] {
		true => Ok(entropy),
		false => Err(Unphrased::Check),
	}
}

/// The wallet's seed on `network`, of the entropy of its phrase.
pub fn seed(entropy: &[u8; ENTROPY_BYTES], network: &Network) -> Hash {
	domain::hash(Domain::Seed, &[entropy, &network.nonce])
}

#[cfg(test)]
mod tests {
	use crate::network::{DEV, MAIN};
	use crate::phrase::{ENTROPY_BYTES, LIST, Unphrased, WORDS, entropy, phrase, seed, words};
	use crate::test_support::FuzzRng;

	#[test]
	fn phrase_list() {
		// The list is BIP39's English one: 2048 words in their order, no
		// two beginning with the same four letters.
		let list = words();
		assert_eq!(list.len(), 2048);
		assert_eq!(
			(list[0], list[1], list[2047]),
			("abandon", "ability", "zoo")
		);
		assert!(list.windows(2).all(|two| two[0] < two[1]));
		let mut begun: Vec<&str> = list.iter().map(|word| &word[..word.len().min(4)]).collect();
		begun.dedup();
		assert_eq!(begun.len(), 2048);
		assert_eq!(LIST.lines().count(), 2048);
	}

	#[test]
	fn phrase_words() {
		// A phrase is 12 words that are the entropy and its check: the
		// same entropy, the same words, and the words give it back.
		for fill in [0u8, 0xff, 0x5a, 7] {
			let made = [fill; ENTROPY_BYTES];
			let words = phrase(&made);
			assert_eq!(words.split(' ').count(), WORDS);
			assert_eq!(entropy(&words), Ok(made));
			assert_eq!(phrase(&made), words);
		}
		// All of the bits are in it: entropy that differs by a bit is
		// another phrase, and the first word is of the first bits.
		let made: [u8; ENTROPY_BYTES] = std::array::from_fn(|at| (at as u8).wrapping_mul(37));
		let mut other = made;
		other[ENTROPY_BYTES - 1] ^= 1;
		assert_ne!(phrase(&made), phrase(&other));
		assert!(phrase(&[0; ENTROPY_BYTES]).starts_with("abandon abandon "));
		assert!(phrase(&[0xff; ENTROPY_BYTES]).starts_with("zoo zoo "));
		// Whatever the case and the space between the words.
		let words = phrase(&made);
		let loud = format!("  {}\n", words.to_uppercase().replace(' ', "   "));
		assert_eq!(entropy(&loud), Ok(made));
		// The seed is of the entropy and the network: another of other
		// entropy, or on another network.
		assert_eq!(seed(&made, &MAIN), seed(&made, &MAIN));
		assert_ne!(seed(&made, &MAIN), seed(&other, &MAIN));
		assert_ne!(seed(&made, &MAIN), seed(&made, &DEV));
		assert_ne!(seed(&made, &MAIN)[..16], made[..]);
	}

	#[test]
	fn whatever_is_typed() {
		// A phrase as it's typed, and a great many things that are nearly
		// one: none stops the node, and what's taken for a phrase is the
		// phrase of what it was taken to be.
		let mut rng = FuzzRng::new(7);
		let typed = phrase(&[7; ENTROPY_BYTES]).into_bytes();
		let mut taken = 0;
		for _ in 0..20_000 {
			let mut bytes = typed.clone();
			for _ in 0..1 + rng.next() % 3 {
				let at = (rng.next() as usize) % bytes.len();
				match rng.next() % 3 {
					0 => bytes[at] = rng.next() as u8,
					1 => drop(bytes.remove(at)),
					_ => bytes.insert(at, b"az \n"[(rng.next() % 4) as usize]),
				}
			}
			if let Ok(found) = entropy(&String::from_utf8_lossy(&bytes)) {
				assert_eq!(entropy(&phrase(&found)), Ok(found));
				taken += 1;
			}
		}
		assert!(taken < 20_000);
	}

	#[test]
	fn phrase_wrong() {
		let made: [u8; ENTROPY_BYTES] =
			std::array::from_fn(|at| (at as u8).wrapping_mul(11).wrapping_add(3));
		let words: Vec<String> = phrase(&made).split(' ').map(String::from).collect();
		// Too few, or too many.
		assert_eq!(entropy(&words[..11].join(" ")), Err(Unphrased::Count(11)));
		let more = format!("{} zoo", words.join(" "));
		assert_eq!(entropy(&more), Err(Unphrased::Count(13)));
		// A word that is not on the list.
		let mut wrong = words.clone();
		wrong[5] = String::from("xyzzy");
		let told = entropy(&wrong.join(" "));
		assert_eq!(told, Err(Unphrased::Unknown(String::from("xyzzy"))));
		// A word changed for another, or two swapped: the check is not
		// theirs, nearly always. (Of the changes tried here, none.)
		let mut caught = 0;
		for at in 0..WORDS {
			let mut changed = words.clone();
			changed[at] = String::from(if words[at] == "zoo" { "abandon" } else { "zoo" });
			caught += usize::from(entropy(&changed.join(" ")) == Err(Unphrased::Check));
		}
		assert!(caught >= WORDS - 1, "{}", caught);
		let mut swapped = words.clone();
		swapped.swap(0, 1);
		if swapped != words {
			assert_ne!(entropy(&swapped.join(" ")), Ok(made));
		}
		// What is said of each.
		assert_eq!(
			Unphrased::Count(3).to_string(),
			"a phrase is 12 words, not 3"
		);
		let unknown = Unphrased::Unknown(String::from("x")).to_string();
		assert_eq!(unknown, "'x' is no word of the list");
		assert_eq!(
			Unphrased::Check.to_string(),
			"the words are not a phrase: one of them is wrong"
		);
	}
}
