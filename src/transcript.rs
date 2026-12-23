//! The transcript of a proof: what turns a proof where a verifier would
//! answer the prover with random challenges into one a prover makes alone
//! (Fiat and Shamir's way).
//!
//! A transcript is 32 bytes, the state. Each step replaces it with the hash
//! of the state and what the step adds, in the step's own
//! [domain](crate::domain):
//!
//! | step | adds | gives |
//! |---|---|---|
//! | absorb | what the prover sends, at most 992 bytes | |
//! | challenge | nothing | the new state, as a challenge |
//! | ground challenge | an 8-byte number | the new state, if it ends in enough zero bits |
//!
//! A challenge is the state its step leaves: a hash of everything before,
//! which no prover can choose, and the next step starts from it. A prover
//! and a verifier taking the same steps with the same bytes get the same
//! challenges.
//!
//! # What's absorbed is told apart
//!
//! Absorbing is one step, however many bytes, unless there are more than
//! 992: then all but the last 992 or fewer go in steps of their own, in a
//! domain that says more is coming. So what's absorbed in one call is never
//! what's absorbed in two, whatever the lengths, and absorbing nothing is a
//! step too. A proof whose parts had other lengths gets other challenges.
//!
//! # For a circuit
//!
//! A proof is checked inside another by a circuit taking these steps again.
//! That's what the lengths are for: a step hashes at most one BLAKE3 chunk,
//! a chain of the compression function the circuit has, with no tree. The
//! state is half a block, so two field elements fill out the first block
//! and four each block after. A challenge is one compression; so is
//! absorbing two elements, or a hash.
//!
//! # Grinding
//!
//! Where one challenge alone would let a false proof through more often
//! than allowed, the prover is made to work for it: it has to find a number
//! that makes the step leave a state ending in so many zero bits
//! ([`Transcript::grind`]). Each new challenge it would try then costs it
//! twice as many hashes per bit, on average. The number goes in the step
//! that gives the challenge, not one before it, so a worked-for challenge
//! costs the verifier no more hashing than any other.
//!
//! The challenge is the first half of the state and the zeros are at the
//! end of the second, so the work fixes no bit of a challenge.
//!
//! Nothing here allocates.

use crate::domain::{Domain, Hash, hash};
use crate::field::F;
use crate::par;

/// The most bytes one step adds: with the state, one BLAKE3 chunk.
pub const STEP: usize = 1024 - 32;

/// The transcript of one proof, as far as it has come.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transcript {
	state: Hash,
}

impl Transcript {
	/// A transcript of a proof of `what`: the kind of proof and everything
	/// fixed for it before the prover says anything, at most 1,024 bytes.
	/// Two that start from different bytes share no challenge.
	pub fn new(what: &[u8]) -> Self {
		Self {
			state: hash(Domain::Transcript, &[what]),
		}
	}

	/// One step: the state becomes the hash of itself and `adds`.
	fn step(&mut self, domain: Domain, adds: &[u8]) {
		self.state = hash(domain, &[&self.state, adds]);
	}

	/// Takes in `bytes` the prover sends.
	pub fn absorb(&mut self, bytes: &[u8]) {
		let mut left = bytes;
		while left.len() > STEP {
			let (part, rest) = left.split_at(STEP);
			self.step(Domain::AbsorbMore, part);
			left = rest;
		}
		self.step(Domain::Absorb, left);
	}

	/// Takes in `elements` the prover sends: the same as absorbing their
	/// bytes, one after another.
	pub fn absorb_elements(&mut self, elements: &[F]) {
		// A step's worth at a time, written out on the stack.
		const EACH: usize = STEP / F::BYTES;
		let mut bytes = [0; EACH * F::BYTES];
		let mut parts = elements.chunks(EACH).peekable();
		if parts.peek().is_none() {
			self.step(Domain::Absorb, &[]);
		}
		while let Some(part) = parts.next() {
			for (to, element) in bytes.as_chunks_mut::<{ F::BYTES }>().0.iter_mut().zip(part) {
				to.copy_from_slice(&element.to_bytes());
			}
			let domain = match parts.peek() {
				Some(_) => Domain::AbsorbMore,
				None => Domain::Absorb,
			};
			self.step(domain, &bytes[..part.len() * F::BYTES]);
		}
	}

	/// The first half of the state, as an element.
	fn element(&self) -> F {
		let (half, _) = self.state.split_first_chunk().expect("32 bytes");
		F::from_bytes(half)
	}

	/// A challenge: an element nothing absorbed so far was chosen knowing.
	pub fn challenge(&mut self) -> F {
		self.step(Domain::Challenge, &[]);
		self.element()
	}

	/// A challenge that's a number below `2^bits`: one of so many places,
	/// each as likely as another.
	pub fn index(&mut self, bits: u32) -> u64 {
		assert!(bits <= 64, "more bits than a number has");
		self.step(Domain::Challenge, &[]);
		let (low, _) = self.state.split_first_chunk().expect("32 bytes");
		u64::from_le_bytes(*low) & u64::MAX.checked_shr(64 - bits).unwrap_or(0)
	}

	/// The state: what everything taken in comes to.
	pub fn state(&self) -> Hash {
		self.state
	}

	/// The state a ground challenge leaves when `nonce` is tried, if it ends
	/// in `bits` zero bits.
	fn worked(&self, bits: u32, nonce: u64) -> Option<Hash> {
		assert!(bits <= 64, "more bits than a number has");
		let state = hash(Domain::Ground, &[&self.state, &nonce.to_le_bytes()]);
		let (_, end) = state.split_last_chunk::<8>().expect("32 bytes");
		// The state's last byte is the highest of these, so its last bits
		// are the highest.
		(u64::from_le_bytes(*end).leading_zeros() >= bits).then_some(state)
	}

	/// A worked-for challenge, as its maker has it: finds the first number
	/// that makes the state end in `bits` zero bits, and returns it, to be
	/// sent with the proof, and the challenge. About `2^bits` hashes.
	///
	/// The numbers are tried some at a time, each thread a run of them, and
	/// the least that does the work is taken: so what's found is what one
	/// thread would find. The first are few, as little work is soon done, and
	/// then they're more.
	pub fn grind(&mut self, bits: u32) -> (u64, F) {
		let (mut from, mut some) = (0u64, 1usize << 10);
		let (nonce, state) = loop {
			let tried = par::ranges(some, 1 << 11, |run| {
				let mut own = run.map(|at| from + at as u64);
				own.find_map(|nonce| Some((nonce, self.worked(bits, nonce)?)))
			});
			if let Some(&found) = tried.as_slice().iter().flatten().next() {
				break found;
			}
			from = from
				.checked_add(some as u64)
				.expect("no number in 2^64 does the work");
			some = (2 * some).min(1 << 20);
		};
		self.state = state;
		(nonce, self.element())
	}

	/// A worked-for challenge, as the verifier has it: the challenge `nonce`
	/// gives, if it makes the state end in `bits` zero bits. If not, there's
	/// none, the proof isn't to be accepted, and the transcript is as it was.
	pub fn ground(&mut self, bits: u32, nonce: u64) -> Option<F> {
		self.state = self.worked(bits, nonce)?;
		Some(self.element())
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::blake3;
	use crate::field::some_elements;
	use crate::test_support::allocations_during;

	/// What a step makes of `state` in the domain numbered `domain`, adding
	/// `adds`: by BLAKE3 alone.
	fn step(domain: u8, state: Hash, adds: &[u8]) -> Hash {
		let mut key = [0; 32];
		key[0] = domain;
		blake3::keyed_hash(&key, &[&state[..], adds].concat())
	}

	const ABSORB_MORE: u8 = 8;
	const ABSORB: u8 = 9;
	const CHALLENGE: u8 = 10;
	const GROUND: u8 = 11;

	#[test]
	fn on_threads_the_least_number_is_found() {
		// Numbers far enough on to be tried by several threads at once, and
		// what's found is the first that does the work, as one thread finds.
		crate::par::tests::started();
		for seed in 0..6u8 {
			let mut transcript = Transcript::new(b"grinding");
			transcript.absorb(&[seed]);
			let first = (0..).find(|&n| transcript.worked(12, n).is_some()).unwrap();
			let mut ground = transcript.clone();
			let (nonce, challenge) = ground.grind(12);
			assert_eq!(nonce, first, "seed {seed}");
			assert_eq!(transcript.ground(12, nonce), Some(challenge));
			assert_eq!(transcript, ground);
		}
	}

	#[test]
	fn each_step_is_its_hash() {
		let mut key = [0; 32];
		key[0] = 7;
		let begun = blake3::keyed_hash(&key, b"a proof");
		let mut t = Transcript::new(b"a proof");
		assert_eq!(t.state(), begun);

		t.absorb(b"sent");
		let absorbed = step(ABSORB, begun, b"sent");
		assert_eq!(t.state, absorbed);

		let challenge = t.challenge();
		let challenged = step(CHALLENGE, absorbed, b"");
		assert_eq!(t.state, challenged);
		// The challenge is the state's first half, lowest byte first.
		let half: [u8; 16] = challenged[..16].try_into().unwrap();
		assert_eq!(challenge, F(u128::from_le_bytes(half)));
		// And what an independent BLAKE3, in Python, gives.
		assert_eq!(challenge, F(0xa0bb_684a_2a9b_470c_6f0f_cb0f_f907_f968));
	}

	#[test]
	fn the_same_steps_give_the_same_challenges() {
		let run = |what: &[u8], sent: &[u8]| {
			let mut t = Transcript::new(what);
			t.absorb(sent);
			(t.challenge(), t.challenge(), t.index(20))
		};
		let (first, second, index) = run(b"proof", b"sent");
		assert_eq!(run(b"proof", b"sent"), (first, second, index));
		assert_ne!(first, second);
		// Other bytes anywhere before, and they're others.
		assert_ne!(run(b"proof", b"sent!").0, first);
		assert_ne!(run(b"prooF", b"sent").0, first);
		// What's absorbed after a challenge doesn't change it, but changes
		// the next.
		let mut a = Transcript::new(b"proof");
		let mut b = a.clone();
		assert_eq!(a.challenge(), b.challenge());
		a.absorb(b"more");
		assert_ne!(a.challenge(), b.challenge());
	}

	#[test]
	fn absorbing_tells_lengths_apart() {
		let begun = Transcript::new(b"lengths");
		let state = |parts: &[&[u8]]| {
			let mut t = begun.clone();
			for part in parts {
				t.absorb(part);
			}
			t.state
		};
		// Absorbing nothing is a step.
		assert_eq!(state(&[b""]), step(ABSORB, begun.state, b""));
		assert_ne!(state(&[b""]), begun.state);
		assert_ne!(state(&[b"", b""]), state(&[b""]));
		// One call isn't two, wherever the bytes are cut.
		assert_ne!(state(&[b"abcd"]), state(&[b"ab", b"cd"]));
		assert_ne!(state(&[b"abcd"]), state(&[b"abcd", b""]));
		assert_ne!(state(&[b"abcd"]), state(&[b"", b"abcd"]));

		// As many bytes as a step adds are one step.
		let bytes: Vec<u8> = (0..2 * STEP + 5).map(|i| i as u8).collect();
		assert_eq!(
			state(&[&bytes[..STEP]]),
			step(ABSORB, begun.state, &bytes[..STEP])
		);
		// One more, and the first go in a step that says so.
		let more = step(ABSORB_MORE, begun.state, &bytes[..STEP]);
		let last = step(ABSORB, more, &bytes[STEP..STEP + 1]);
		assert_eq!(state(&[&bytes[..STEP + 1]]), last);
		// Which isn't the two parts absorbed one by one.
		assert_ne!(last, state(&[&bytes[..STEP], &bytes[STEP..STEP + 1]]));
		// Twice as many are two steps, and the last isn't empty.
		let last = step(ABSORB, more, &bytes[STEP..2 * STEP]);
		assert_eq!(state(&[&bytes[..2 * STEP]]), last);
		// And five more are three.
		let more = step(ABSORB_MORE, more, &bytes[STEP..2 * STEP]);
		let last = step(ABSORB, more, &bytes[2 * STEP..]);
		assert_eq!(state(&[&bytes]), last);
	}

	#[test]
	fn elements_are_absorbed_as_their_bytes() {
		// Around a step's worth (62 elements): none, fewer, as many, more,
		// and more than two steps.
		let all = some_elements(1, 130);
		for count in [0, 1, 2, 61, 62, 63, 124, 125, 130] {
			let bytes: Vec<u8> = all[..count].iter().flat_map(|e| e.to_bytes()).collect();
			let (mut a, mut b) = (Transcript::new(b"e"), Transcript::new(b"e"));
			a.absorb_elements(&all[..count]);
			b.absorb(&bytes);
			assert_eq!(a, b, "{count}");
		}
		// Two of them, with the state, are one block.
		assert_eq!(32 + 2 * F::BYTES, 64);
	}

	#[test]
	fn an_index_is_the_low_bits() {
		let mut t = Transcript::new(b"index");
		// The low bits of the state's first eight bytes.
		let mut u = t.clone();
		u.challenge();
		let first = u64::from_le_bytes(u.state[..8].try_into().unwrap());
		assert_eq!(t.clone().index(64), first);
		assert_eq!(t.clone().index(63), first & (u64::MAX >> 1));
		assert_eq!(t.clone().index(10), first & 0x3ff);
		assert_eq!(t.clone().index(1), first & 1);
		// Of no bits there's one place, and it's a step all the same.
		let before = t.clone();
		assert_eq!(t.index(0), 0);
		assert_eq!(t, u);
		assert_ne!(t, before);
		// Each is below what it's to be below, and they aren't all one.
		let all: Vec<u64> = (0..200).map(|_| t.index(4)).collect();
		assert!(all.iter().all(|&index| index < 16));
		for place in 0..16 {
			assert!(all.contains(&place), "{place} of {all:?}");
		}
	}

	#[test]
	#[should_panic(expected = "more bits than a number has")]
	fn an_index_of_too_many_bits() {
		Transcript::new(b"index").index(65);
	}

	#[test]
	fn grinding() {
		let begun = Transcript::new(b"work");
		for bits in [0, 1, 5, 10] {
			let mut prover = begun.clone();
			let (nonce, challenge) = prover.grind(bits);
			// The state is the step's, and ends in the zeros.
			let state = step(GROUND, begun.state, &nonce.to_le_bytes());
			assert_eq!(prover.state, state);
			let end = u64::from_le_bytes(state[24..].try_into().unwrap());
			assert!(end.leading_zeros() >= bits, "{bits} bits: {end:x}");
			// They're the last bits of the state: of its last byte first.
			if bits >= 8 {
				assert_eq!(state[31], 0);
			}
			// It's the first number that does the work.
			let sooner = (0..nonce).filter(|&n| begun.clone().ground(bits, n).is_some());
			assert_eq!(sooner.count(), 0);
			// The verifier gets the same challenge and state.
			let mut verifier = begun.clone();
			assert_eq!(verifier.ground(bits, nonce), Some(challenge));
			assert_eq!(verifier, prover);
			assert_eq!(verifier.challenge(), prover.challenge());
		}
		// With no work asked, the first number does it.
		assert_eq!(begun.clone().grind(0).0, 0);
	}

	#[test]
	fn a_number_that_does_not_do_the_work() {
		// No challenge, and the transcript is left as it was.
		let begun = Transcript::new(b"work");
		let (nonce, _) = begun.clone().grind(8);
		let wrong = (0..).find(|&n| n != nonce && begun.clone().ground(8, n).is_none());
		let mut t = begun.clone();
		assert_eq!(t.ground(8, wrong.unwrap()), None);
		assert_eq!(t, begun);
		// The number that does it for some bits may not for more.
		let more = (9..=64).find(|&bits| begun.clone().ground(bits, nonce).is_none());
		assert!(more.is_some());
		// And a worked-for challenge isn't the one had for nothing.
		let mut plain = begun.clone();
		assert_ne!(begun.clone().ground(8, nonce), Some(plain.challenge()));
	}

	#[test]
	#[should_panic(expected = "more bits than a number has")]
	fn grinding_too_many_bits() {
		Transcript::new(b"work").ground(65, 0);
	}

	#[test]
	fn nothing_allocates() {
		let elements = some_elements(2, 200);
		let bytes = [7; 3000];
		let mut t = Transcript::new(b"alloc");
		let n = allocations_during(|| {
			t.absorb(&bytes);
			t.absorb_elements(&elements);
			t.challenge();
			t.index(12);
			let (nonce, _) = t.clone().grind(4);
			t.ground(4, nonce);
		});
		assert_eq!(n, 0);
	}
}
