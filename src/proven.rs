//! A proof, as bytes: how one is written to be sent and kept, and read back.
//! The reference's way of writing one.
//!
//! Each thing after another, a number its lowest byte first, and before each
//! run of things how many there are, in four bytes; before each part a proof
//! may or may not have, a byte for whether it's there.
//!
//! # Read into room
//!
//! A proof is read into room for one of its shape ([`Proof::shaped`]),
//! which never grows: bytes that say a part is there where the room has
//! none, or none where it has one, or that say a run is longer than the
//! room has for it, are no proof. Whether every run is as long as the
//! proof's shape wants is for the verifier to find, as it does of any
//! proof. So nothing allocates as a proof is read or written.

use crate::argument::{Bus, Part, Proof, Zero};
use crate::commit::Opening;
use crate::domain::Hash;
use crate::field::F;
use crate::sumcheck::Round;

/// Bytes that are being written, after what's there.
struct Writing<'a>(&'a mut Vec<u8>);

impl Writing<'_> {
	/// How many things follow.
	fn count(&mut self, count: usize) {
		let count = u32::try_from(count).expect("no more things than four bytes count");
		self.0.extend_from_slice(&count.to_le_bytes());
	}

	fn element(&mut self, element: F) {
		self.0.extend_from_slice(&element.to_bytes());
	}

	fn elements(&mut self, elements: &[F]) {
		self.count(elements.len());
		elements.iter().for_each(|&element| self.element(element));
	}

	fn pairs(&mut self, pairs: &[Round]) {
		self.count(pairs.len());
		pairs
			.iter()
			.flatten()
			.for_each(|&element| self.element(element));
	}

	fn hashes(&mut self, hashes: &[Hash]) {
		self.count(hashes.len());
		hashes
			.iter()
			.for_each(|hash| self.0.extend_from_slice(hash));
	}

	fn numbers(&mut self, numbers: &[u64]) {
		self.count(numbers.len());
		(numbers.iter()).for_each(|number| self.0.extend_from_slice(&number.to_le_bytes()));
	}

	/// Whether a thing is there, and the thing if it is.
	fn maybe<T>(&mut self, thing: &Option<T>, write: impl FnOnce(&mut Self, &T)) {
		self.0.push(u8::from(thing.is_some()));
		if let Some(thing) = thing {
			write(self, thing);
		}
	}

	fn zero(&mut self, zero: &Zero) {
		self.pairs(&zero.rounds);
		zero.ends.iter().for_each(|&end| self.element(end));
	}

	fn part(&mut self, part: &Part) {
		self.maybe(&part.constraints, Self::zero);
		self.maybe(&part.muls, Self::zero);
		self.maybe(&part.bus, Self::bus);
		self.pairs(&part.row_rounds);
		self.elements(&part.row_ends);
		self.pairs(&part.bit_rounds);
		self.elements(&[part.bit_end]);
		self.pairs(&part.program_rounds);
		self.elements(&[part.program_end]);
		self.elements(&part.sums);
		self.elements(&part.program_sums);
	}

	fn opening(&mut self, opening: &Opening) {
		self.elements(&opening.rounds);
		self.numbers(&opening.nonces);
		self.hashes(&opening.roots);
		self.elements(&opening.last);
		self.count(opening.leaves.len());
		opening
			.leaves
			.iter()
			.for_each(|leaves| self.elements(leaves));
		self.count(opening.paths.len());
		opening.paths.iter().for_each(|path| self.hashes(path));
		self.elements(&opening.joined);
		self.hashes(&opening.joined_path);
	}

	fn bus(&mut self, bus: &Bus) {
		self.elements(&bus.products);
		self.pairs(&bus.rounds);
		self.count(bus.ends.len());
		bus.ends
			.iter()
			.flatten()
			.flatten()
			.for_each(|&end| self.element(end));
	}
}

/// Bytes that are being read, from the first on.
struct Reading<'a>(&'a [u8]);

impl Reading<'_> {
	fn take<const N: usize>(&mut self) -> Option<[u8; N]> {
		let (taken, rest) = self.0.split_at_checked(N)?;
		self.0 = rest;
		taken.try_into().ok()
	}

	/// How many things follow: no more than `room` has room for.
	fn count(&mut self, room: usize) -> Option<usize> {
		let count = u32::from_le_bytes(self.take()?);
		usize::try_from(count).ok().filter(|&count| count <= room)
	}

	fn element(&mut self) -> Option<F> {
		Some(F::from_bytes(&self.take()?))
	}

	/// Into `into`, a run of no more than it has room for.
	fn run<T>(
		&mut self,
		into: &mut Vec<T>,
		mut one: impl FnMut(&mut Self) -> Option<T>,
	) -> Option<()> {
		let count = self.count(into.capacity())?;
		into.clear();
		for _ in 0..count {
			into.push(one(self)?);
		}
		Some(())
	}

	fn elements(&mut self, into: &mut Vec<F>) -> Option<()> {
		self.run(into, Self::element)
	}

	fn pairs(&mut self, into: &mut Vec<Round>) -> Option<()> {
		self.run(into, |r| Some([r.element()?, r.element()?]))
	}

	fn hashes(&mut self, into: &mut Vec<Hash>) -> Option<()> {
		self.run(into, Self::take)
	}

	fn numbers(&mut self, into: &mut Vec<u64>) -> Option<()> {
		self.run(into, |r| Some(u64::from_le_bytes(r.take()?)))
	}

	/// Into `into`, a thing that's there if the room has one, and not if
	/// not.
	fn maybe<T>(
		&mut self,
		into: &mut Option<T>,
		read: impl FnOnce(&mut Self, &mut T) -> Option<()>,
	) -> Option<()> {
		match (self.take()?, into) {
			([0], None) => Some(()),
			([1], Some(thing)) => read(self, thing),
			_ => None,
		}
	}

	/// Into `into`, as many elements as it has, with no count before.
	fn each(&mut self, into: &mut [F]) -> Option<()> {
		for to in into {
			*to = self.element()?;
		}
		Some(())
	}

	/// Exactly as many elements as `into` has.
	fn fixed(&mut self, into: &mut [F]) -> Option<()> {
		(self.count(into.len())? == into.len()).then_some(())?;
		self.each(into)
	}

	fn zero(&mut self, zero: &mut Zero) -> Option<()> {
		self.pairs(&mut zero.rounds)?;
		self.each(&mut zero.ends)
	}

	fn bus(&mut self, bus: &mut Bus) -> Option<()> {
		self.fixed(&mut bus.products)?;
		self.pairs(&mut bus.rounds)?;
		self.run(&mut bus.ends, |r| {
			let mut end = [[F::ZERO; 2]; 2];
			r.each(end.as_flattened_mut())?;
			Some(end)
		})
	}

	fn part(&mut self, part: &mut Part) -> Option<()> {
		self.maybe(&mut part.constraints, Self::zero)?;
		self.maybe(&mut part.muls, Self::zero)?;
		self.maybe(&mut part.bus, Self::bus)?;
		self.pairs(&mut part.row_rounds)?;
		self.elements(&mut part.row_ends)?;
		self.pairs(&mut part.bit_rounds)?;
		self.fixed(std::slice::from_mut(&mut part.bit_end))?;
		self.pairs(&mut part.program_rounds)?;
		self.fixed(std::slice::from_mut(&mut part.program_end))?;
		self.elements(&mut part.sums)?;
		self.elements(&mut part.program_sums)
	}

	fn opening(&mut self, opening: &mut Opening) -> Option<()> {
		self.elements(&mut opening.rounds)?;
		self.numbers(&mut opening.nonces)?;
		self.hashes(&mut opening.roots)?;
		self.elements(&mut opening.last)?;
		(self.count(opening.leaves.len())? == opening.leaves.len()).then_some(())?;
		opening
			.leaves
			.iter_mut()
			.try_for_each(|leaves| self.elements(leaves))?;
		(self.count(opening.paths.len())? == opening.paths.len()).then_some(())?;
		opening
			.paths
			.iter_mut()
			.try_for_each(|path| self.hashes(path))?;
		self.elements(&mut opening.joined)?;
		self.hashes(&mut opening.joined_path)
	}
}

/// Writes `proof` after what `out` has, which is to have room for it
/// ([`len`]): nothing allocates.
pub fn write(proof: &Proof, out: &mut Vec<u8>) {
	assert!(
		out.capacity() - out.len() >= len(proof),
		"no room for the proof"
	);
	let w = &mut Writing(out);
	w.0.extend_from_slice(&proof.root);
	w.numbers(&proof.nonces);
	w.count(proof.parts.len());
	proof.parts.iter().for_each(|part| w.part(part));
	w.pairs(&proof.point_rounds);
	w.elements(&proof.values);
	w.opening(&proof.opening);
}

/// Into `into`, room for a proof of a shape ([`Proof::shaped`]), the proof
/// that `bytes` are, to the last byte. None if they're no proof of a shape
/// the room has room for: and then what's in the room is no proof.
pub fn read(bytes: &[u8], into: &mut Proof) -> Option<()> {
	let r = &mut Reading(bytes);
	into.root = r.take()?;
	r.numbers(&mut into.nonces)?;
	(r.count(into.parts.len())? == into.parts.len()).then_some(())?;
	into.parts.iter_mut().try_for_each(|part| r.part(part))?;
	r.pairs(&mut into.point_rounds)?;
	r.elements(&mut into.values)?;
	r.opening(&mut into.opening)?;
	r.0.is_empty().then_some(())
}

/// How many bytes `proof` is, written.
pub fn len(proof: &Proof) -> usize {
	bytes(proof, &|vec_len, _| vec_len)
}

/// The most bytes a proof read into `room` may be: of every run as long as
/// the room has room for.
pub fn most(room: &Proof) -> usize {
	bytes(room, &|_, capacity| capacity)
}

/// How many bytes `proof` is written, of runs `size(len, capacity)` long.
fn bytes(proof: &Proof, size: &dyn Fn(usize, usize) -> usize) -> usize {
	const COUNT: usize = 4;
	let run = |each: usize, len: usize, capacity: usize| COUNT + each * size(len, capacity);
	let elements = |v: &Vec<F>| run(F::BYTES, v.len(), v.capacity());
	let pairs = |v: &Vec<Round>| run(2 * F::BYTES, v.len(), v.capacity());
	let hashes = |v: &Vec<Hash>| run(32, v.len(), v.capacity());
	let numbers = |v: &Vec<u64>| run(8, v.len(), v.capacity());
	let one = COUNT + F::BYTES;
	let zero =
		|zero: &Option<Zero>| 1 + zero.as_ref().map_or(0, |z| pairs(&z.rounds) + 3 * F::BYTES);
	let bus = |bus: &Option<Bus>| {
		1 + bus.as_ref().map_or(0, |b| {
			let ends = run(4 * F::BYTES, b.ends.len(), b.ends.capacity());
			COUNT + 2 * F::BYTES + pairs(&b.rounds) + ends
		})
	};
	let part = |p: &Part| {
		zero(&p.constraints)
			+ zero(&p.muls)
			+ bus(&p.bus)
			+ pairs(&p.row_rounds)
			+ elements(&p.row_ends)
			+ pairs(&p.bit_rounds)
			+ one
			+ pairs(&p.program_rounds)
			+ one
			+ elements(&p.sums)
			+ elements(&p.program_sums)
	};
	let o = &proof.opening;
	32 + numbers(&proof.nonces)
		+ COUNT
		+ proof.parts.iter().map(part).sum::<usize>()
		+ pairs(&proof.point_rounds)
		+ elements(&proof.values)
		+ elements(&o.rounds)
		+ numbers(&o.nonces)
		+ hashes(&o.roots)
		+ elements(&o.last)
		+ COUNT
		+ o.leaves.iter().map(elements).sum::<usize>()
		+ COUNT
		+ o.paths.iter().map(hashes).sum::<usize>()
		+ elements(&o.joined)
		+ hashes(&o.joined_path)
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::argument::tests::{Whole, prove_all, sets, small, stated_of, takes_all};
	use crate::test_support::{FuzzRng, allocations_during};

	/// Room for a proof of `set`, and the proof made of it.
	fn made(set: &[Whole]) -> (Proof, Proof) {
		(
			Proof::shaped(&small(), &stated_of(set)),
			prove_all(&small(), set).0,
		)
	}

	fn written(proof: &Proof) -> Vec<u8> {
		let mut bytes = Vec::with_capacity(len(proof));
		write(proof, &mut bytes);
		bytes
	}

	#[test]
	fn a_proof_is_read_as_it_was_written() {
		// Of every shape here: as long as said, no longer than its room may
		// be, and taken as it was.
		for set in sets() {
			let (mut room, proof) = made(&set);
			let bytes = written(&proof);
			assert_eq!(bytes.len(), len(&proof));
			assert!(bytes.len() <= most(&room));
			read(&bytes, &mut room).unwrap();
			assert_eq!(room, proof);
			assert!(takes_all(&small(), &set, &room));
			// After what's there already.
			let mut after = Vec::with_capacity(3 + bytes.len());
			after.extend_from_slice(&[1, 2, 3]);
			write(&proof, &mut after);
			assert_eq!(after[3..], bytes);
		}
	}

	#[test]
	fn a_proof_with_work_in_it() {
		// Its numbers found for the challenges, the argument's and the
		// opening's, read as they were written.
		use crate::argument::tests::mixed_table;
		let whole = [mixed_table(2, &[9])];
		let mut template = small();
		template.round_bits = 125;
		let proof = prove_all(&template, &whole).0;
		assert!(!proof.nonces.is_empty() && !proof.opening.nonces.is_empty());
		let mut room = Proof::shaped(&template, &stated_of(&whole));
		let bytes = written(&proof);
		read(&bytes, &mut room).unwrap();
		assert_eq!(room, proof);
		// Cut short anywhere, a number among them.
		for len in 0..bytes.len() {
			assert!(read(&bytes[..len], &mut room).is_none(), "{len} bytes");
		}
	}

	#[test]
	fn runs_of_another_number_where_the_shape_has_one() {
		// A single element in a run of two, or of none; and an opening of
		// another number of trees, or paths.
		let at = |bytes: &[u8], into: &mut [F]| Reading(bytes).fixed(into);
		let one = [&1u32.to_le_bytes()[..], &[7; F::BYTES]].concat();
		assert!(at(&one, &mut [F::ZERO]).is_some());
		let none = 0u32.to_le_bytes();
		assert!(at(&none, &mut [F::ZERO]).is_none());
		let two = [&2u32.to_le_bytes()[..], &[7; 2 * F::BYTES]].concat();
		assert!(at(&two, &mut [F::ZERO]).is_none());
		let set = &sets()[0];
		let proof = prove_all(&small(), set).0;
		let opening = |opening: &Opening| {
			let mut bytes = Vec::with_capacity(len(&proof));
			Writing(&mut bytes).opening(opening);
			let mut room = Proof::shaped(&small(), &stated_of(set)).opening;
			Reading(&bytes).opening(&mut room)
		};
		assert!(opening(&proof.opening).is_some());
		let mut other = proof.opening.clone();
		other.leaves.pop();
		assert!(opening(&other).is_none());
		let mut other = proof.opening.clone();
		other.paths.pop();
		assert!(opening(&other).is_none());
	}

	#[test]
	fn nothing_allocates() {
		let set = &sets()[1];
		let (mut room, proof) = made(set);
		let mut bytes = Vec::with_capacity(len(&proof));
		assert_eq!(allocations_during(|| write(&proof, &mut bytes)), 0);
		assert_eq!(allocations_during(|| read(&bytes, &mut room).unwrap()), 0);
		// Nor as one with longer runs is read after it, or bytes that are no
		// proof.
		let (_, other) = made(set);
		let longer = written(&other);
		assert_eq!(allocations_during(|| read(&longer, &mut room).unwrap()), 0);
		assert_eq!(
			allocations_during(|| assert!(read(&longer[1..], &mut room).is_none())),
			0
		);
	}

	#[test]
	fn bytes_that_are_no_proof() {
		let set = &sets()[0];
		let (mut room, proof) = made(set);
		let bytes = written(&proof);
		// Cut short anywhere, or with more after.
		for len in 0..bytes.len() {
			assert!(read(&bytes[..len], &mut room).is_none(), "{len} bytes");
		}
		assert!(read(&[&bytes[..], &[0]].concat(), &mut room).is_none());
		// The count of the parts: of another number of tables.
		let parts = 32 + 4 + 8 * proof.nonces.len();
		for count in [0, 2, u32::MAX] {
			let mut other = bytes.clone();
			other[parts..parts + 4].copy_from_slice(&count.to_le_bytes());
			assert!(read(&other, &mut room).is_none(), "{count}");
		}
		// The nonces: more than there's room for.
		let mut other = bytes.clone();
		other[32..36].copy_from_slice(&3u32.to_le_bytes());
		assert!(read(&other, &mut room).is_none());
		// A part that the shape doesn't have, or none where it has one, or
		// a byte for it that is neither.
		let constraints = parts + 4;
		assert_eq!(
			bytes[constraints],
			u8::from(proof.parts[0].constraints.is_some())
		);
		for byte in [0, 1, 2] {
			let mut other = bytes.clone();
			other[constraints] = byte;
			let read = read(&other, &mut room);
			assert_eq!(read.is_some(), other == bytes, "{byte}");
		}
		// Into a room of another shape.
		let (mut other, _) = made(&sets()[2]);
		assert!(read(&bytes, &mut other).is_none());
	}

	/// Whether bytes of the proof of `sets[of]`, altered by the seed
	/// `seed`, are either no proof, or one that isn't taken: if they're not
	/// the bytes themselves. How many rooms they were read into, whole.
	fn altered_is_refused(sets: &[Vec<Whole>], made: &[(Proof, Proof)], seed: u64) -> usize {
		let mut rng = FuzzRng::new(seed);
		let of = rng.below(sets.len());
		let mut bytes = written(&made[of].1);
		for _ in 0..1 + rng.below(3) {
			let at = rng.below(bytes.len());
			match rng.below(5) {
				0 => bytes[at] ^= 1 << rng.below(8),
				// Cut to nothing in the test of cutting.
				1 => bytes.truncate(at.max(1)),
				2 => bytes.insert(at, rng.next() as u8),
				3 if bytes.len() > 1 => drop(bytes.remove(at)),
				_ => {
					// A count, or what may be one, of another number.
					let at = at.min(bytes.len().saturating_sub(4));
					let count = [0, 1, rng.next() as u32 & 0xff, u32::MAX][rng.below(4)];
					let len = (bytes.len() - at).min(4);
					bytes[at..at + len].copy_from_slice(&count.to_le_bytes()[..len]);
				}
			}
		}
		let ours = written(&made[of].1);
		let mut whole = 0;
		for set in sets {
			// A room made as rooms are: a clone has no room past its length.
			let mut room = Proof::shaped(&small(), &stated_of(set));
			if read(&bytes, &mut room).is_some() {
				whole += 1;
				// Written again, it's the bytes read.
				assert_eq!(written(&room), bytes, "seed {seed}");
				// Bytes read are written as they were: of the same bytes, the
				// same proof.
				let made = bytes == ours;
				let taken = takes_all(&small(), set, &room);
				assert!(made || !taken, "seed {seed}: bytes not made are taken");
			}
		}
		whole
	}

	#[test]
	fn nothing_but_the_bytes_made_is_taken() {
		// A great many bytes that are nearly a proof's: a bit turned, cut
		// short, a byte more or less, a count of another number. Nothing
		// brings the reader or the verifier to a stop, and nothing but the
		// very bytes made is taken. A few here: the fuzz job has many more.
		let sets = sets();
		let made: Vec<(Proof, Proof)> = sets.iter().map(|set| made(set)).collect();
		let whole: usize = (0..40)
			.map(|seed| altered_is_refused(&sets, &made, seed))
			.sum();
		// Enough of them are read whole for the verifier to have them.
		assert!(whole >= 5, "{whole}");
	}

	#[test]
	#[ignore]
	#[cfg(not(coverage))]
	fn fuzz_proven() {
		let sets = sets();
		let made: Vec<(Proof, Proof)> = sets.iter().map(|set| made(set)).collect();
		crate::test_support::fuzz("fuzz_proven", |seed| {
			altered_is_refused(&sets, &made, seed);
		});
	}

	#[test]
	#[should_panic(expected = "no room for the proof")]
	fn no_room_to_write_in() {
		let (_, proof) = made(&sets()[0]);
		write(&proof, &mut Vec::with_capacity(len(&proof) - 1));
	}
}
