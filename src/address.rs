//! A wallet's address as it's written: its key (`crate::transaction::Address`)
//! in bech32m (BIP 350), after the letters `tab` and the stroke `1`.
//!
//! The 32 bytes of the key are written five bits to a character, of an
//! alphabet of 32 that leaves out what is easily taken for something
//! else (`1`, `b`, `i`, `o`); then six characters of a check that finds
//! any four characters written wrongly, and any one run of them out of
//! place. There is no version, and no other prefix: 62 characters in
//! all, as `tab1qqq…`. It's written in small letters; one written all
//! in capitals is read the same, and one of both is none.
//!
//! As the reference has it (`tmp/z/src/address.rs`), but of the key
//! itself, and without invoices.

use crate::transaction::Address;

/// What an address begins with, before the stroke.
pub const PREFIX: &str = "tab";
/// How many characters of an address are of the id, and how many of
/// the check: and the whole.
const DATA: usize = 52;
const CHECK: usize = 6;
pub const LEN: usize = PREFIX.len() + 1 + DATA + CHECK;

/// The alphabet: a character for each five bits.
const CHARSET: &[u8; 32] = b"qpzry9x8gf2tvdw0s3jn54khce6mua7l";

/// What the check of bech32m comes to, where bech32's comes to one.
const BECH32M: u32 = 0x2bc8_30a3;

/// The check over `values`, five bits each (BIP 173).
fn polymod(values: impl Iterator<Item = u8>) -> u32 {
	const GENERATOR: [u32; 5] = [
		0x3b6a_57b2,
		0x2650_8e6d,
		0x1ea1_19fa,
		0x3d42_33dd,
		0x2a14_62b3,
	];
	let mut check = 1u32;
	for value in values {
		let top = check >> 25;
		check = (check & 0x1ff_ffff) << 5 ^ u32::from(value);
		for (bit, generator) in GENERATOR.iter().enumerate() {
			if top >> bit & 1 == 1 {
				check ^= generator;
			}
		}
	}
	check
}

/// The prefix `prefix` as the check takes it in: the high bits of each
/// letter, a nought, and their low bits.
fn prefix_values(prefix: &str) -> impl Iterator<Item = u8> + '_ {
	let high = prefix.bytes().map(|byte| byte >> 5);
	let low = prefix.bytes().map(|byte| byte & 31);
	high.chain([0]).chain(low)
}

/// `bytes`, five bits at a time, the first first: the last filled out
/// with noughts.
fn fives(bytes: &[u8]) -> Vec<u8> {
	let mut out = Vec::with_capacity((bytes.len() * 8).div_ceil(5));
	let (mut acc, mut bits) = (0u32, 0u32);
	for byte in bytes {
		acc = (acc << 8 | u32::from(*byte)) & 0xfff;
		bits += 8;
		while bits >= 5 {
			bits -= 5;
			out.push((acc >> bits & 31) as u8);
		}
	}
	if bits > 0 {
		out.push((acc << (5 - bits) & 31) as u8);
	}
	out
}

/// `bytes` written after `prefix` and the stroke, with the check.
fn write(prefix: &str, bytes: &[u8]) -> String {
	let data = fives(bytes);
	let values = prefix_values(prefix)
		.chain(data.iter().copied())
		.chain([0; CHECK]);
	let check = polymod(values) ^ BECH32M;
	let mut out = String::with_capacity(prefix.len() + 1 + data.len() + CHECK);
	out.push_str(prefix);
	out.push('1');
	for value in data {
		out.push(char::from(CHARSET[usize::from(value)]));
	}
	for at in 0..CHECK {
		let value = check >> (5 * (CHECK - 1 - at)) & 31;
		out.push(char::from(CHARSET[value as usize]));
	}
	out
}

/// The `N` bytes that `text` says after `prefix` and the stroke: none, if
/// it is not so many, whole and with its check, as it was written.
fn read<const N: usize>(prefix: &str, text: &str) -> Option<[u8; N]> {
	let data = (N * 8).div_ceil(5);
	if text.len() != prefix.len() + 1 + data + CHECK || !text.is_ascii() {
		return None;
	}
	let lower = text.bytes().any(|byte| byte.is_ascii_lowercase());
	let upper = text.bytes().any(|byte| byte.is_ascii_uppercase());
	if lower && upper {
		return None;
	}
	let text = text.to_ascii_lowercase();
	let rest = text.strip_prefix(prefix)?.strip_prefix('1')?;
	let value = |byte: u8| CHARSET.iter().position(|c| *c == byte).map(|at| at as u8);
	let values: Vec<u8> = rest.bytes().map(value).collect::<Option<_>>()?;
	if polymod(prefix_values(prefix).chain(values.iter().copied())) != BECH32M {
		return None;
	}
	// The five bits at a time back to bytes: what is left over is no
	// more than four bits, and noughts.
	let mut out = [0u8; N];
	let (mut acc, mut bits, mut at) = (0u32, 0u32, 0);
	for five in &values[..data] {
		acc = (acc << 5 | u32::from(*five)) & 0xfff;
		bits += 5;
		if bits >= 8 {
			bits -= 8;
			out[at] = (acc >> bits & 0xff) as u8;
			at += 1;
		}
	}
	(bits < 5 && acc & ((1 << bits) - 1) == 0).then_some(out)
}

/// The address `key`, as it's written.
pub fn encode(key: &Address) -> String {
	write(PREFIX, key)
}

/// The address `text` is: none, if it's no address, whole and as it was
/// written.
pub fn decode(text: &str) -> Option<Address> {
	read::<32>(PREFIX, text)
}

/// The address `text` says: as it's written, or as 64 digits of base
/// sixteen.
pub fn of(text: &str) -> Option<Address> {
	decode(text).or_else(|| hex(text))
}

/// The 32 bytes that 64 digits of base sixteen are.
fn hex(text: &str) -> Option<Address> {
	if text.len() != 64 || !text.is_ascii() {
		return None;
	}
	let mut out = [0; 32];
	for (at, byte) in out.iter_mut().enumerate() {
		*byte = u8::from_str_radix(&text[2 * at..2 * at + 2], 16).ok()?;
	}
	Some(out)
}

/// An address cut short, to be told of in a line: its first twelve
/// characters and its last four.
pub fn short(id: &Address) -> String {
	let whole = encode(id);
	format!("{}…{}", &whole[..12], &whole[LEN - 4..])
}

#[cfg(test)]
mod tests {
	use crate::address::{LEN, decode, encode, of, short};
	use crate::mining::Hex;

	#[test]
	fn address_round() {
		// An id is written as an address, and read back: of the length
		// it is to be, in small letters, of the alphabet.
		for seed in 0..=255u8 {
			let id = crate::blake3::hash(&[seed]);
			let address = encode(&id);
			assert_eq!(address.len(), LEN);
			assert!(address.starts_with("tab1"));
			assert_eq!(decode(&address), Some(id));
			assert_eq!(decode(&address.to_ascii_uppercase()), Some(id));
		}
		// What is known: an id of noughts, and one of ones.
		// (As BIP 350's own code writes them.)
		let none = "tab1qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqa2wnyq";
		let all = "tab1lllllllllllllllllllllllllllllllllllllllllllllllllllsl5dzdh";
		assert_eq!(
			(encode(&[0; 32]), encode(&[0xff; 32])),
			(none.into(), all.into())
		);
		assert_eq!(
			(decode(none), decode(all)),
			(Some([0; 32]), Some([0xff; 32]))
		);
	}

	#[test]
	fn address_strict() {
		// What is not an address, whole, is none: a character other than
		// it was, two out of place, cut short, too long, of both cases, of
		// another prefix, or of a character of no alphabet.
		let id = crate::blake3::hash(b"a wallet");
		let address = encode(&id);
		let bytes = address.as_bytes();
		for at in 4..LEN {
			let mut wrong = bytes.to_vec();
			wrong[at] = if wrong[at] == b'q' { b'p' } else { b'q' };
			assert_eq!(decode(std::str::from_utf8(&wrong).unwrap()), None, "{}", at);
		}
		let mut swapped = bytes.to_vec();
		swapped.swap(10, 11);
		if swapped != bytes {
			assert_eq!(decode(std::str::from_utf8(&swapped).unwrap()), None);
		}
		assert_eq!(decode(&address[..LEN - 1]), None);
		assert_eq!(decode(&format!("{}q", address)), None);
		let mixed = format!("TAB{}", &address[3..]);
		assert_eq!(decode(&mixed), None);
		assert_eq!(decode(&format!("bob{}", &address[3..])), None);
		assert_eq!(
			decode(&format!("{}b{}", &address[..10], &address[11..])),
			None
		);
		// Read as an address, or as 64 digits; and cut short to be told.
		assert_eq!(of(&address), Some(id));
		assert_eq!(of(&Hex(&id).to_string()), Some(id));
		assert_eq!(of(&Hex(&id).to_string().to_uppercase()), Some(id));
		assert_eq!(of(&Hex(&id).to_string()[1..]), None);
		assert_eq!(of("tab1"), None);
		assert_eq!(of(&"é".repeat(32)), None);
		let told = short(&id);
		assert!(told.starts_with(&address[..12]) && told.ends_with(&address[LEN - 4..]));
	}
}
