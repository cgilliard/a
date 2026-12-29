//! scrypt (RFC 7914), and what it is made of: SHA-256 (FIPS 180-4), HMAC
//! (RFC 2104) and PBKDF2 (RFC 8018) over it, and the Salsa20/8 core.
//!
//! A key is made from a password with it so that each guess at the
//! password costs whoever guesses a great deal of memory as well as time:
//! which is cheap for the one who knows the password, once, and dear for
//! one who tries a great many, on machines made for trying them. The
//! wallet's secret is locked under such a key (`crate::wallet`).
//!
//! Nothing else here is for any other use: the node's own hashes are
//! BLAKE3's ([`crate::blake3`]). (As the reference has it.)

/// The words that SHA-256 begins from, and the constants of its rounds.
pub(crate) const BEGUN: [u32; 8] = [
	0x6a09_e667,
	0xbb67_ae85,
	0x3c6e_f372,
	0xa54f_f53a,
	0x510e_527f,
	0x9b05_688c,
	0x1f83_d9ab,
	0x5be0_cd19,
];
pub(crate) const ROUNDS: [u32; 64] = [
	0x428a_2f98,
	0x7137_4491,
	0xb5c0_fbcf,
	0xe9b5_dba5,
	0x3956_c25b,
	0x59f1_11f1,
	0x923f_82a4,
	0xab1c_5ed5,
	0xd807_aa98,
	0x1283_5b01,
	0x2431_85be,
	0x550c_7dc3,
	0x72be_5d74,
	0x80de_b1fe,
	0x9bdc_06a7,
	0xc19b_f174,
	0xe49b_69c1,
	0xefbe_4786,
	0x0fc1_9dc6,
	0x240c_a1cc,
	0x2de9_2c6f,
	0x4a74_84aa,
	0x5cb0_a9dc,
	0x76f9_88da,
	0x983e_5152,
	0xa831_c66d,
	0xb003_27c8,
	0xbf59_7fc7,
	0xc6e0_0bf3,
	0xd5a7_9147,
	0x06ca_6351,
	0x1429_2967,
	0x27b7_0a85,
	0x2e1b_2138,
	0x4d2c_6dfc,
	0x5338_0d13,
	0x650a_7354,
	0x766a_0abb,
	0x81c2_c92e,
	0x9272_2c85,
	0xa2bf_e8a1,
	0xa81a_664b,
	0xc24b_8b70,
	0xc76c_51a3,
	0xd192_e819,
	0xd699_0624,
	0xf40e_3585,
	0x106a_a070,
	0x19a4_c116,
	0x1e37_6c08,
	0x2748_774c,
	0x34b0_bcb5,
	0x391c_0cb3,
	0x4ed8_aa4a,
	0x5b9c_ca4f,
	0x682e_6ff3,
	0x748f_82ee,
	0x78a5_636f,
	0x84c8_7814,
	0x8cc7_0208,
	0x90be_fffa,
	0xa450_6ceb,
	0xbef9_a3f7,
	0xc671_78f2,
];

/// A block of SHA-256, taken into `state`.
fn compress(state: &mut [u32; 8], block: &[u8; 64]) {
	let mut w = [0u32; 64];
	for (word, bytes) in w.iter_mut().zip(block.as_chunks::<4>().0) {
		*word = u32::from_be_bytes(*bytes);
	}
	for at in 16..64 {
		let (a, b) = (w[at - 15], w[at - 2]);
		let low = a.rotate_right(7) ^ a.rotate_right(18) ^ (a >> 3);
		let high = b.rotate_right(17) ^ b.rotate_right(19) ^ (b >> 10);
		w[at] = w[at - 16]
			.wrapping_add(low)
			.wrapping_add(w[at - 7])
			.wrapping_add(high);
	}
	let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
	for at in 0..64 {
		let big = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
		let choice = (e & f) ^ (!e & g);
		let first = h
			.wrapping_add(big)
			.wrapping_add(choice)
			.wrapping_add(ROUNDS[at])
			.wrapping_add(w[at]);
		let big = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
		let most = (a & b) ^ (a & c) ^ (b & c);
		let second = big.wrapping_add(most);
		(h, g, f, e) = (g, f, e, d.wrapping_add(first));
		(d, c, b, a) = (c, b, a, first.wrapping_add(second));
	}
	let after = [a, b, c, d, e, f, g, h];
	for (word, add) in state.iter_mut().zip(after) {
		*word = word.wrapping_add(add);
	}
}

/// The SHA-256 of `parts`, one after another.
pub fn sha256(parts: &[&[u8]]) -> [u8; 32] {
	let mut state = BEGUN;
	let mut block = [0u8; 64];
	let (mut held, mut length) = (0usize, 0u64);
	for byte in parts.iter().flat_map(|part| part.iter()) {
		block[held] = *byte;
		held += 1;
		length += 1;
		if held == 64 {
			compress(&mut state, &block);
			held = 0;
		}
	}
	// The padding: a bit, nothing as far as the block's last eight
	// bytes, and there the length in bits.
	block[held] = 0x80;
	block[held + 1..].fill(0);
	if held >= 56 {
		compress(&mut state, &block);
		block.fill(0);
	}
	block[56..].copy_from_slice(&(length * 8).to_be_bytes());
	compress(&mut state, &block);
	let mut out = [0u8; 32];
	for (to, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(state) {
		to.copy_from_slice(&word.to_be_bytes());
	}
	out
}

/// The HMAC, with SHA-256, of `parts` under `key`.
pub fn hmac(key: &[u8], parts: &[&[u8]]) -> [u8; 32] {
	let mut padded = [0u8; 64];
	match key.len() > 64 {
		true => padded[..32].copy_from_slice(&sha256(&[key])),
		false => padded[..key.len()].copy_from_slice(key),
	}
	let inner: [u8; 64] = std::array::from_fn(|at| padded[at] ^ 0x36);
	let outer: [u8; 64] = std::array::from_fn(|at| padded[at] ^ 0x5c);
	let mut all: Vec<&[u8]> = vec![&inner];
	all.extend_from_slice(parts);
	let within = sha256(&all);
	sha256(&[&outer, &within])
}

/// PBKDF2 with HMAC-SHA-256: `length` bytes of key from `password` and
/// `salt`, each block of them hashed `rounds` times.
pub fn pbkdf2(password: &[u8], salt: &[u8], rounds: u32, length: usize) -> Vec<u8> {
	let mut out = Vec::with_capacity(length + 32);
	let mut number = 1u32;
	while out.len() < length {
		let mut last = hmac(password, &[salt, &number.to_be_bytes()]);
		let mut block = last;
		for _ in 1..rounds {
			last = hmac(password, &[&last]);
			for (to, from) in block.iter_mut().zip(last) {
				*to ^= from;
			}
		}
		out.extend_from_slice(&block);
		number += 1;
	}
	out.truncate(length);
	out
}

/// The Salsa20/8 core: sixteen words, mixed in their place.
fn salsa(block: &mut [u32; 16]) {
	let mut x = *block;
	let mut quarter = |a: usize, b: usize, c: usize, d: usize| {
		x[b] ^= x[a].wrapping_add(x[d]).rotate_left(7);
		x[c] ^= x[b].wrapping_add(x[a]).rotate_left(9);
		x[d] ^= x[c].wrapping_add(x[b]).rotate_left(13);
		x[a] ^= x[d].wrapping_add(x[c]).rotate_left(18);
	};
	for _ in 0..4 {
		// The columns, and then the rows.
		quarter(0, 4, 8, 12);
		quarter(5, 9, 13, 1);
		quarter(10, 14, 2, 6);
		quarter(15, 3, 7, 11);
		quarter(0, 1, 2, 3);
		quarter(5, 6, 7, 4);
		quarter(10, 11, 8, 9);
		quarter(15, 12, 13, 14);
	}
	for (word, add) in block.iter_mut().zip(x) {
		*word = word.wrapping_add(add);
	}
}

/// scrypt's mixing of a block of `2 * r` runs of sixteen words, from
/// `from` into `to`: each run mixed with the one before it, the even
/// ones put first and the odd ones after.
fn block_mix(from: &[u32], to: &mut [u32], r: usize) {
	let mut last: [u32; 16] = from[(2 * r - 1) * 16..].try_into().expect("sixteen words");
	for at in 0..2 * r {
		for (word, with) in last.iter_mut().zip(&from[at * 16..]) {
			*word ^= with;
		}
		salsa(&mut last);
		let place = (at / 2 + (at % 2) * r) * 16;
		to[place..place + 16].copy_from_slice(&last);
	}
}

/// scrypt's memory-hard mixing of one block, with `2^log_n` copies of
/// it held meanwhile: which is what a guess costs.
fn ro_mix(block: &mut [u32], log_n: u32, r: usize) {
	let (words, n) = (32 * r, 1usize << log_n);
	let mut held = vec![0u32; words * n];
	let mut other = vec![0u32; words];
	for at in 0..n {
		held[at * words..][..words].copy_from_slice(block);
		block_mix(&held[at * words..][..words], &mut other, r);
		block.copy_from_slice(&other);
	}
	for _ in 0..n {
		// (By the first word of the last run: the low bits of a number
		// that is read the lowest byte first.)
		let pick = block[(2 * r - 1) * 16] as usize & (n - 1);
		for (word, with) in block.iter_mut().zip(&held[pick * words..][..words]) {
			*word ^= with;
		}
		block_mix(block, &mut other, r);
		block.copy_from_slice(&other);
	}
}

/// The bytes that scrypt holds at once for the parameters `log_n`, `r`
/// and `p`: none, if they are more than a number holds.
pub fn memory(log_n: u32, r: u32, p: u32) -> Option<u64> {
	let block = 128u64.checked_mul(u64::from(r))?;
	let held = block.checked_mul(1u64.checked_shl(log_n)?)?;
	held.checked_add(block.checked_mul(u64::from(p))?)
}

/// scrypt: `length` bytes of key from `password` and `salt`, with
/// `2^log_n` blocks of `r` held, `p` times over. `log_n`, `r` and `p`
/// are each one at the least.
pub fn scrypt(
	password: &[u8],
	salt: &[u8],
	(log_n, r, p): (u32, u32, u32),
	length: usize,
) -> Vec<u8> {
	assert!(log_n >= 1 && r >= 1 && p >= 1, "scrypt of nothing");
	let (r, p) = (r as usize, p as usize);
	let mut bytes = pbkdf2(password, salt, 1, 128 * r * p);
	let mut block = vec![0u32; 32 * r];
	for run in bytes.chunks_exact_mut(128 * r) {
		for (word, from) in block.iter_mut().zip(run.as_chunks::<4>().0) {
			*word = u32::from_le_bytes(*from);
		}
		ro_mix(&mut block, log_n, r);
		for (to, word) in run.as_chunks_mut::<4>().0.iter_mut().zip(&block) {
			to.copy_from_slice(&word.to_le_bytes());
		}
	}
	pbkdf2(password, &bytes, 1, length)
}

#[cfg(test)]
mod test {
	use crate::scrypt::{hmac, memory, pbkdf2, scrypt, sha256};

	fn hex(bytes: &[u8]) -> String {
		bytes.iter().map(|byte| format!("{byte:02x}")).collect()
	}

	#[test]
	fn scrypt_sha256() {
		// FIPS 180-4's examples: of nothing, of three bytes, and of what
		// is more than a block.
		assert_eq!(
			hex(&sha256(&[])),
			"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
		);
		assert_eq!(
			hex(&sha256(&[b"abc"])),
			"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
		);
		let long = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
		let whole = "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1";
		assert_eq!(hex(&sha256(&[long])), whole);
		// In parts, as whole: and of a length that fills its block but
		// for the length's own room, which is then in the next.
		assert_eq!(hex(&sha256(&[&long[..7], &long[7..]])), whole);
		assert_eq!(sha256(&[&[7; 56]]), sha256(&[&[7; 20], &[7; 36]]));
		assert_ne!(sha256(&[&[7; 56]]), sha256(&[&[7; 55]]));
	}

	#[test]
	fn scrypt_hmac() {
		// RFC 4231's first two cases, and its case of a key that is
		// longer than a block.
		assert_eq!(
			hex(&hmac(&[0x0b; 20], &[b"Hi There"])),
			"b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"
		);
		assert_eq!(
			hex(&hmac(b"Jefe", &[b"what do ya want ", b"for nothing?"])),
			"5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
		);
		let said = b"Test Using Larger Than Block-Size Key - Hash Key First";
		assert_eq!(
			hex(&hmac(&[0xaa; 131], &[said])),
			"60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"
		);
	}

	#[test]
	fn scrypt_pbkdf2() {
		// RFC 7914's: of one round, and of many.
		assert_eq!(
			hex(&pbkdf2(b"passwd", b"salt", 1, 64)),
			"55ac046e56e3089fec1691c22544b605f94185216dde0465e68b9d57c20dacbc\
			 49ca9cccf179b645991664b39d77ef317c71b845b1e30bd509112041d3a19783"
		);
		assert_eq!(
			hex(&pbkdf2(b"Password", b"NaCl", 80_000, 64)),
			"4ddcd8f60b98be21830cee5ef22701f9641a4418d04c0414aeff08876b34ab56\
			 a1d425a1225833549adb841b51c9b3176a272bdebba1d078478f62b397f33c8d"
		);
		// As many bytes as are asked for, of the same.
		assert_eq!(
			pbkdf2(b"passwd", b"salt", 1, 40)[..],
			pbkdf2(b"passwd", b"salt", 1, 64)[..40]
		);
	}

	#[test]
	fn scrypt_known_answers() {
		// RFC 7914's.
		assert_eq!(
			hex(&scrypt(b"", b"", (4, 1, 1), 64)),
			"77d6576238657b203b19ca42c18a0497f16b4844e3074ae8dfdffa3fede21442\
			 fcd0069ded0948f8326a753a0fc81f17e8d3e0fb2e0d3628cf35e20c38d18906"
		);
		assert_eq!(
			hex(&scrypt(b"password", b"NaCl", (10, 8, 16), 64)),
			"fdbabe1c9d3472007856e7190d01e9fe7c6ad7cbc8237830e77376634b373162\
			 2eaf30d92e22a3886ff109279d9830dac727afb94a83ee6d8360cbdfa2cc0640"
		);
		assert_eq!(
			hex(&scrypt(b"pleaseletmein", b"SodiumChloride", (14, 8, 1), 64)),
			"7023bdcb3afd7348461c06cd81fd38ebfda8fbba904f8e3ea9b543f6545da1f2\
			 d5432955613f0fcf62d49705242a9af9e61e85dc0d651e40dfcf017b45575887"
		);
		// What it holds: 128 bytes to each of `r`, for each of the
		// copies, and for each of the `p`.
		assert_eq!(memory(14, 8, 1), Some(1024 * (16_384 + 1)));
		assert_eq!(memory(64, 8, 1), None);
	}
}
