//! SHAKE256 (FIPS 202): Keccak with output of any length.
//!
//! The node hashes with BLAKE3. This is here to check `sphincs` against
//! NIST's test vectors, which only exist for the standard hashes.
//!
//! Portable code only: no allocation and no `unsafe`.

/// Bytes taken in or put out per permutation.
const RATE: usize = 136;

const ROUND_CONSTANTS: [u64; 24] = [
	0x0000_0000_0000_0001,
	0x0000_0000_0000_8082,
	0x8000_0000_0000_808A,
	0x8000_0000_8000_8000,
	0x0000_0000_0000_808B,
	0x0000_0000_8000_0001,
	0x8000_0000_8000_8081,
	0x8000_0000_0000_8009,
	0x0000_0000_0000_008A,
	0x0000_0000_0000_0088,
	0x0000_0000_8000_8009,
	0x0000_0000_8000_000A,
	0x0000_0000_8000_808B,
	0x8000_0000_0000_008B,
	0x8000_0000_0000_8089,
	0x8000_0000_0000_8003,
	0x8000_0000_0000_8002,
	0x8000_0000_0000_0080,
	0x0000_0000_0000_800A,
	0x8000_0000_8000_000A,
	0x8000_0000_8000_8081,
	0x8000_0000_0000_8080,
	0x0000_0000_8000_0001,
	0x8000_0000_8000_8008,
];

/// Rho and pi together: following pi from lane 1, where each lane goes, and
/// how far it's rotated.
const RHO_PI: [(usize, u32); 24] = [
	(10, 1),
	(7, 3),
	(11, 6),
	(17, 10),
	(18, 15),
	(3, 21),
	(5, 28),
	(16, 36),
	(8, 45),
	(21, 55),
	(24, 2),
	(4, 14),
	(15, 27),
	(23, 41),
	(19, 56),
	(13, 8),
	(12, 25),
	(2, 43),
	(20, 62),
	(14, 18),
	(22, 39),
	(9, 61),
	(6, 20),
	(1, 44),
];

/// Fills `out` with SHAKE256 of `parts`, one after the other.
pub fn shake256(parts: &[&[u8]], out: &mut [u8]) {
	let mut state = [0u64; 25];
	let mut at = 0;
	for part in parts {
		for &byte in *part {
			if at == RATE {
				permute(&mut state);
				at = 0;
			}
			xor_byte(&mut state, at, byte);
			at += 1;
		}
	}
	if at == RATE {
		permute(&mut state);
		at = 0;
	}
	// SHAKE's suffix and the padding.
	xor_byte(&mut state, at, 0x1F);
	xor_byte(&mut state, RATE - 1, 0x80);
	for block in out.chunks_mut(RATE) {
		permute(&mut state);
		for (bytes, lane) in block.chunks_mut(8).zip(state) {
			bytes.copy_from_slice(&lane.to_le_bytes()[..bytes.len()]);
		}
	}
}

fn xor_byte(state: &mut [u64; 25], at: usize, byte: u8) {
	state[at / 8] ^= u64::from(byte) << (8 * (at % 8));
}

/// Keccak-f[1600]. Lane (x, y) is `a[x + 5 * y]`.
fn permute(a: &mut [u64; 25]) {
	for constant in ROUND_CONSTANTS {
		// Theta.
		let mut c = [0; 5];
		for x in 0..5 {
			c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
		}
		for x in 0..5 {
			let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
			for y in 0..5 {
				a[x + 5 * y] ^= d;
			}
		}
		// Rho and pi.
		let mut moving = a[1];
		for (to, by) in RHO_PI {
			let next = a[to];
			a[to] = moving.rotate_left(by);
			moving = next;
		}
		// Chi.
		for y in 0..5 {
			let mut row = [0; 5];
			row.copy_from_slice(&a[5 * y..5 * y + 5]);
			for x in 0..5 {
				a[x + 5 * y] = row[x] ^ (!row[(x + 1) % 5] & row[(x + 2) % 5]);
			}
		}
		// Iota.
		a[0] ^= constant;
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	fn hex(bytes: &[u8]) -> String {
		bytes.iter().map(|b| format!("{b:02x}")).collect()
	}

	/// Input lengths, and the first 32 bytes out, from OpenSSL (Python's
	/// `hashlib.shake_256`). The input is 0, 1, ..., 250, 0, 1, ...
	const CASES: [(usize, &str); 12] = [
		(
			0,
			"46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f",
		),
		(
			1,
			"b8d01df855f7075882c636f6ddeacf41e5de0bbf30042ef0a86e36f4b8600d54",
		),
		(
			7,
			"552294355aff5c43a2c7009607e47c0ca3720536eeccb2f7560d1574ce1a1979",
		),
		(
			8,
			"b44dae93f2360c4914fa999f3aed53901d47a1b614109e4bfbe8a595d5dd5058",
		),
		(
			64,
			"755e8863a2b2bc067f51c1637a71c819d524dc37c17ba7a29c6ee3767c996a49",
		),
		(
			135,
			"c45dae624ad8a2f5aa7bac9d7557737fd91c96eedb70a6be5574d57a844eade0",
		),
		(
			136,
			"b7ff4073b3f5a8eabd6e17705ca7f6761a31058f9df781a6a47e3a3063b9d67a",
		),
		(
			137,
			"01d90952c642a5eb2a8fc9d713f843a45d7ac05132dddcb2efc9bebc27e37bcb",
		),
		(
			271,
			"946985982420b82481721a498ef0c8668d553177fd0da17bc67db9d2034d12ea",
		),
		(
			272,
			"e3299fa992163e7ffc875aff708dac93d2157e9b4ccaa2a13ba1ca4ef0b40f29",
		),
		(
			273,
			"3bf949e3523de3b5a8cb9e105ae817050987d0f31655722fa601e460d60c5dda",
		),
		(
			8192,
			"9cc49c82718707b00f1de5c812d620d7c1519b895bb968c07f1b5343e5e7a93c",
		),
	];
	const NIST_START: &str = "cd8a920ed141aa0407a22d59288652e9d9f1a7ee0c1e7c1ca699424da84a904d";
	const NIST_END: &str = "6a1a9d7846436e4dca5728b6f760eef0ca92bf0be5615e96959d767197a0beeb";

	#[test]
	fn known_answers() {
		for (len, expected) in CASES {
			let input: Vec<u8> = (0..len).map(|i| (i % 251) as u8).collect();
			let mut out = [0; 32];
			shake256(&[&input], &mut out);
			assert_eq!(hex(&out), expected, "{len} bytes");
			// However it's split.
			let (a, b) = input.split_at(len / 3);
			shake256(&[a, &[], b], &mut out);
			assert_eq!(hex(&out), expected, "{len} bytes, split");
		}
		// NIST's example: 1,600 bits of 0xA3, and 512 bytes out.
		let mut out = [0; 512];
		shake256(&[&[0xA3; 200]], &mut out);
		assert_eq!(hex(&out[..32]), NIST_START);
		assert_eq!(hex(&out[480..]), NIST_END);
	}
}
