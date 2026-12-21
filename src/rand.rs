//! Random numbers: our own CSPRNG built on Blake3, seeded from the operating
//! system. See `docs/protocol.md`, "Random numbers".
//!
//! The OS is used once per generator, for a 32-byte seed. Everything after
//! that is Blake3 keyed output with "fast key erasure": each refill produces
//! the next key along with the output, and overwrites the key that produced
//! it. Output bytes are zeroed in the buffer as they're handed out. Someone
//! who later reads the generator's memory can't reconstruct earlier output.
//!
//! The erasure is best effort: Rust doesn't guarantee that copies the
//! compiler makes along the way (registers, temporaries on the stack) get
//! cleared.

use crate::blake3::{self, KEY_LEN};
use crate::error::Error;

/// Output bytes per refill, after the `KEY_LEN` that become the next key.
/// With the key, a refill is 512 bytes: exactly 8 Blake3 output blocks.
const BUF_LEN: usize = 480;

/// Turns the OS seed into the first key.
const SEED_CONTEXT: &str = "tabminer 2026-12-21 rand seed";

/// A cryptographically secure random number generator. Each thread that
/// needs random numbers creates its own, so no locks are involved.
///
/// Deliberately not `Clone`, since two copies would produce the same output,
/// and not `Debug`, since it holds its key.
pub struct Rng {
	key: [u8; KEY_LEN],
	/// The latest refill. The first `KEY_LEN` bytes were the next key and are
	/// zeroed; output not yet handed out is `buf[pos..]`, and everything
	/// before `pos` is zeroed.
	buf: [u8; KEY_LEN + BUF_LEN],
	pos: usize,
}

impl Rng {
	/// A generator seeded with 32 bytes from the OS: `/dev/urandom` on Unix,
	/// `BCryptGenRandom` on Windows. It never runs unseeded: if the OS can't
	/// provide entropy, this fails with `EntropySourceNotFound`,
	/// `EntropySourcePermissionDenied`, `EntropySourceFailed` (Windows), or
	/// `UnknownIOError`.
	pub fn new() -> Result<Self, Error> {
		let mut seed = [0u8; 32];
		os::fill(&mut seed)?;
		let rng = Self::from_seed(&seed);
		seed.fill(0);
		Ok(rng)
	}

	fn from_seed(seed: &[u8; 32]) -> Self {
		let len = KEY_LEN + BUF_LEN;
		Self {
			key: blake3::derive_key(SEED_CONTEXT, seed),
			buf: [0; KEY_LEN + BUF_LEN],
			// Empty: the first request refills.
			pos: len,
		}
	}

	/// Fills `out` with random bytes. Doesn't allocate.
	pub fn fill(&mut self, mut out: &mut [u8]) {
		while !out.is_empty() {
			if self.pos == self.buf.len() {
				self.refill();
			}
			let take = (self.buf.len() - self.pos).min(out.len());
			let (head, rest) = std::mem::take(&mut out).split_at_mut(take);
			let used = &mut self.buf[self.pos..self.pos + take];
			head.copy_from_slice(used);
			used.fill(0);
			self.pos += take;
			out = rest;
		}
	}

	/// `N` random bytes, e.g. `bytes::<16>()` for a message ID.
	pub fn bytes<const N: usize>(&mut self) -> [u8; N] {
		let mut out = [0; N];
		self.fill(&mut out);
		out
	}

	pub fn u64(&mut self) -> u64 {
		u64::from_le_bytes(self.bytes())
	}

	/// Generates the next 512 bytes from the current key. The first 32
	/// become the new key, replacing the old one.
	fn refill(&mut self) {
		blake3::Hasher::new_keyed(&self.key).finalize_xof(&mut self.buf);
		self.key.copy_from_slice(&self.buf[..KEY_LEN]);
		self.buf[..KEY_LEN].fill(0);
		self.pos = KEY_LEN;
	}
}

#[cfg(unix)]
mod os {
	use crate::error::{Code, Error};
	use std::fs::File;
	use std::io::{self, Read};

	/// Reads the seed from `/dev/urandom`. Plain `std::fs`, no `unsafe`.
	pub fn fill(seed: &mut [u8; 32]) -> Result<(), Error> {
		let mut file = File::open("/dev/urandom").map_err(|e| open_error(&e))?;
		file.read_exact(seed).map_err(|e| unknown_io_error(&e))
	}

	pub fn open_error(e: &io::Error) -> Error {
		match e.kind() {
			io::ErrorKind::NotFound => Error::new(Code::EntropySourceNotFound),
			io::ErrorKind::PermissionDenied => Error::new(Code::EntropySourcePermissionDenied),
			_ => unknown_io_error(e),
		}
	}

	fn unknown_io_error(e: &io::Error) -> Error {
		Error::new(Code::UnknownIOError {
			kind: e.kind(),
			errno: e.raw_os_error(),
		})
	}
}

#[cfg(windows)]
mod os {
	use crate::error::{Code, Error};
	use std::ffi::c_void;

	const BCRYPT_USE_SYSTEM_PREFERRED_RNG: u32 = 0x0000_0002;

	#[link(name = "bcrypt")]
	unsafe extern "system" {
		fn BCryptGenRandom(
			algorithm: *mut c_void,
			buffer: *mut u8,
			buffer_len: u32,
			flags: u32,
		) -> i32;
	}

	/// Reads the seed from the system RNG via `BCryptGenRandom`.
	pub fn fill(seed: &mut [u8; 32]) -> Result<(), Error> {
		// SAFETY: `seed` is valid for writes of its 32 bytes. A null algorithm
		// handle with BCRYPT_USE_SYSTEM_PREFERRED_RNG is the documented way to
		// use the system's preferred RNG.
		let status = unsafe {
			BCryptGenRandom(
				std::ptr::null_mut(),
				seed.as_mut_ptr(),
				seed.len() as u32,
				BCRYPT_USE_SYSTEM_PREFERRED_RNG,
			)
		};
		// STATUS_SUCCESS is 0; failures are negative NTSTATUS values.
		if status == 0 {
			Ok(())
		} else {
			Err(Error::new(Code::EntropySourceFailed(status)))
		}
	}
}

#[cfg(not(any(unix, windows)))]
compile_error!("rand: no OS entropy source for this platform");

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::allocations_during;

	fn stream(rng: &mut Rng, len: usize) -> Vec<u8> {
		let mut out = vec![0; len];
		rng.fill(&mut out);
		out
	}

	#[test]
	fn seeds_from_the_os() {
		let a: [u8; 32] = Rng::new().unwrap().bytes();
		let b: [u8; 32] = Rng::new().unwrap().bytes();
		assert_ne!(a, b);
		assert_ne!(a, [0; 32]);
	}

	#[test]
	fn same_seed_gives_the_same_stream() {
		let mut a = Rng::from_seed(&[1; 32]);
		let mut b = Rng::from_seed(&[1; 32]);
		let mut c = Rng::from_seed(&[2; 32]);
		let a = stream(&mut a, 2000);
		assert_eq!(a, stream(&mut b, 2000));
		assert_ne!(a, stream(&mut c, 2000));
	}

	/// Pins down the exact construction, so a change to it can't go
	/// unnoticed: key0 = derive_key(context, seed); each refill is 512 bytes
	/// of keyed output whose first 32 bytes are the next key.
	#[test]
	fn follows_the_documented_construction() {
		let seed = [7; 32];
		let keyed_output = |key: &[u8; 32]| {
			let mut out = [0u8; 512];
			blake3::Hasher::new_keyed(key).finalize_xof(&mut out);
			out
		};
		let first = keyed_output(&blake3::derive_key(SEED_CONTEXT, &seed));
		let key1: [u8; 32] = first[..32].try_into().unwrap();
		let second = keyed_output(&key1);
		let mut expected = first[32..].to_vec();
		expected.extend_from_slice(&second[32..]);

		let mut rng = Rng::from_seed(&seed);
		assert_eq!(stream(&mut rng, 2 * BUF_LEN), expected);
		assert_eq!(rng.key, second[..32]);
	}

	#[test]
	fn pieces_give_the_same_stream_as_one_request() {
		let whole = stream(&mut Rng::from_seed(&[3; 32]), 5000);
		let mut rng = Rng::from_seed(&[3; 32]);
		let mut pieces = Vec::new();
		// Uneven sizes, so requests straddle refills.
		for size in [1, 16, 0, 479, 480, 481, 7, 33].iter().cycle() {
			if pieces.len() >= whole.len() {
				break;
			}
			let size = (*size).min(whole.len() - pieces.len());
			pieces.extend(stream(&mut rng, size));
		}
		assert_eq!(pieces, whole);
		// The helpers draw from the same stream.
		let mut a = Rng::from_seed(&[4; 32]);
		let mut b = Rng::from_seed(&[4; 32]);
		let id: [u8; 16] = a.bytes();
		assert_eq!(id.to_vec(), stream(&mut b, 16));
		assert_eq!(a.u64().to_le_bytes().to_vec(), stream(&mut b, 8));
	}

	#[test]
	fn old_keys_and_used_output_are_erased() {
		let seed = [5; 32];
		let key0 = blake3::derive_key(SEED_CONTEXT, &seed);
		let mut rng = Rng::from_seed(&seed);
		let first = stream(&mut rng, 100);
		// The key that produced the output is gone, replaced by the next one.
		assert_ne!(rng.key, key0);
		// Everything handed out, and the next key's copy, is zeroed.
		assert!(rng.buf[..rng.pos].iter().all(|&b| b == 0));
		assert_eq!(rng.pos, KEY_LEN + 100);
		// The output itself isn't left anywhere in the buffer.
		assert!(!rng.buf.windows(16).any(|w| w == &first[..16]));
		assert!(!rng.buf.windows(32).any(|w| w == key0));
	}

	#[test]
	fn does_not_allocate() {
		let mut rng = Rng::new().unwrap();
		let mut out = [0u8; 3000];
		let n = allocations_during(|| {
			for _ in 0..50 {
				rng.fill(&mut out);
				rng.bytes::<16>();
				rng.u64();
			}
		});
		assert_eq!(n, 0);
	}

	#[test]
	fn output_looks_uniform() {
		// A sanity check, not a statistical test suite: 1 MiB should have
		// close to half its bits set, and every byte value about equally often.
		let data = stream(&mut Rng::new().unwrap(), 1 << 20);
		let ones: u64 = data.iter().map(|b| u64::from(b.count_ones())).sum();
		let bits = (data.len() * 8) as f64;
		assert!((ones as f64 / bits - 0.5).abs() < 0.002, "{ones} of {bits}");
		let mut counts = [0u32; 256];
		for &b in &data {
			counts[b as usize] += 1;
		}
		let expected = data.len() as f64 / 256.0;
		let chi_square: f64 = counts
			.iter()
			.map(|&c| (c as f64 - expected).powi(2) / expected)
			.sum();
		// 255 degrees of freedom: about 255 on average, and above 400 with
		// vanishingly small probability for a uniform source.
		assert!(chi_square < 400.0, "chi-square {chi_square}");
	}

	#[cfg(unix)]
	#[test]
	fn os_errors_are_specific() {
		use crate::error::Code;
		use std::io;
		let code = |kind| os::open_error(&io::Error::from(kind)).code().clone();
		assert_eq!(code(io::ErrorKind::NotFound), Code::EntropySourceNotFound);
		assert_eq!(
			code(io::ErrorKind::PermissionDenied),
			Code::EntropySourcePermissionDenied
		);
		assert!(matches!(
			code(io::ErrorKind::Other),
			Code::UnknownIOError { .. }
		));
	}
}
