//! The code a proof's commitments are of: Reed and Solomon's, where a
//! message is the coefficients of a polynomial and its codeword is the
//! polynomial's values at more points than it has coefficients. Two
//! polynomials of `n` coefficients agree at fewer than `n` points, so two
//! codewords differ nearly everywhere, and a look at a few places of a
//! codeword tells, very nearly, which message it's of.
//!
//! In this field the points can't be the powers of one element, as with the
//! usual fast transform, so the transform here is another, which adds where
//! that one multiplies (Lin, Chung and Han's, in their basis of
//! polynomials). A codeword is folded to one of half the length as Diamond
//! and Posen fold it (FRI-Binius), which is what lets a commitment be
//! opened.
//!
//! # The points
//!
//! A codeword of `2^k` entries has the values at the `2^k` elements that
//! are sums of `1, x, ..., x^(k-1)`: those below `2^k` as numbers. So an
//! entry's place in the codeword, as a number, is the point it's the value
//! at.
//!
//! # The polynomials
//!
//! `W_i` is the polynomial that's zero at each of the first `2^i` points,
//! the sums of `1, ..., x^(i-1)`, and nowhere else: the product of `X + u`
//! over them. It's linear over the bits: `W_i(a + b) = W_i(a) + W_i(b)`.
//! `Ŵ_i` is `W_i` divided by its value at `x^i`, so it's one there, and
//! still linear and zero at those points.
//!
//! A message of `2^m` coefficients `c` is the polynomial
//!
//! ```text
//! P = sum over j of c[j] X_j     X_j = the product of Ŵ_i over the bits i of j
//! ```
//!
//! `X_j` has degree `j`, so these are all the polynomials of degree below
//! `2^m`, each once. The codeword is `P` at every point: `2^k` of them for
//! `2^m` coefficients, where `k - m` is how many times longer than its
//! message a codeword is, as a power of two.
//!
//! # The transform
//!
//! The half of the coefficients whose place has bit `m - 1` all have
//! `Ŵ_(m-1)` in them, and the other half don't. So `P` is `u + Ŵ_(m-1) v`,
//! with `u` and `v` polynomials of half as many coefficients. At a point,
//! `Ŵ_i` depends on the point's bits from bit `i` up, the lower ones being
//! among its zeros: it's some `t` wherever those bits are the same and bit
//! `i` is clear, and `t + 1` where bit `i` is set. So for the points that
//! share their bits above `i`, which lie together in a block of
//! `2^(i+1)`:
//!
//! ```text
//! u' = u + t v        v' = v + u'
//! ```
//!
//! leaves in the block's lower half the polynomial for the lower half of
//! its points, and in the upper half the one for the upper half, each of
//! half as many coefficients. That's layer `i`. The layers go from the
//! highest, `m - 1`, in blocks that halve each time, down to layer 0, which
//! leaves a value at each point. `t` is [`Code::twiddle`].
//!
//! # Folding
//!
//! Layer 0 is the last, and can be undone: from a block's two entries, `u`
//! and `v` come back. Mixed by a challenge `r`, as `(1 + r) u + r v`, they
//! become one entry where there were two, and the word of those, half as
//! long, is what the transform would have made of the message `c'[b] = (1 +
//! r) c[2b] + r c[2b+1]` had it stopped before layer 0. So it's a codeword
//! too, of a message half as long, and is folded in turn by undoing layer
//! 1, and so on.
//!
//! That message is the first with its lowest variable set to `r`, when a
//! message is read as a multilinear polynomial's values on the cube
//! ([`crate::multilinear::fold`]). So a codeword folded once for each
//! variable has, in every entry, that polynomial at the challenges.
//!
//! # Memory and speed
//!
//! A [`Code`] is made once, at startup, for the longest word; after that
//! nothing here allocates: the caller hands in the words. Everything runs
//! on the calling thread for now.
//!
//! Where a word is too long to stay in the processor's cache, its highest
//! layers are done three at a time, so the word is read and written once
//! for the three instead of once for each ([`across`]).

use crate::alg::Alg;
use crate::field::F;
use crate::multilinear::halve;
use crate::par::{self, LEAST};

/// The code whose words have `2^log_len` entries, with what the transform
/// and the folding need of it worked out.
pub struct Code {
	log_len: usize,
	/// For each layer `i`, `Ŵ_i` at `x^(i+1)`, at `x^(i+2)` and so on up to
	/// the last a point is a sum of.
	hats: Vec<Vec<F>>,
	/// For each layer, the sums of the first of those, the first two and so
	/// on: what a block's twiddle differs by from the block before's.
	steps: Vec<Vec<F>>,
	/// For each layer `i`, `W_i` at `x^i`, which `W_i` is divided by to be
	/// `Ŵ_i`; and its inverse.
	roots: Vec<F>,
	inverses: Vec<F>,
}

/// How many entries of a word are few enough to stay in the processor's
/// cache while every layer left is done on them. Smaller in tests, so that
/// small words take the path long ones do.
const NEAR: usize = if cfg!(test) { 1 << 4 } else { 1 << 13 };
/// How many layers are done at once where a word is too long for that.
const AT_ONCE: usize = 3;
/// The most twiddles for that many layers at once.
const MOST_TWIDDLES: usize = (1 << AT_ONCE) - 1;

/// How many entries a block that [`Code::folded_by`] folds at once can
/// have.
pub const BLOCK_MOST: usize = 64;

/// Some layers of the transform done at once on a block, which is `N`
/// equal lanes for `log2(N)` layers. The entries at one place of each lane
/// only have to do with one another, so each place is done whole and the
/// block is gone over once. `twiddles` are each layer's, the highest
/// first ([`Code::twiddles_of`]).
///
/// The block is cut into its lanes; when `divided`, those are divided among
/// the prover's threads, as for a block that's one of fewer than there are
/// threads.
fn across(block: &mut [F], lanes: usize, twiddles: &[F], divided: bool) {
	match lanes {
		2 => across_lanes::<2>(block, twiddles, divided),
		4 => across_lanes::<4>(block, twiddles, divided),
		8 => across_lanes::<8>(block, twiddles, divided),
		_ => panic!("no such number of layers at once"),
	}
}

/// [`across`] for `N` lanes.
fn across_lanes<const N: usize>(block: &mut [F], twiddles: &[F], divided: bool) {
	let mut lanes = block.chunks_exact_mut(block.len() / N);
	let lanes: [&mut [F]; N] = std::array::from_fn(|_| lanes.next().expect("N lanes"));
	if divided {
		par::lanes(lanes, LEAST / N, |_, lanes| across_so_many(lanes, twiddles));
	} else {
		across_so_many(lanes, twiddles);
	}
}

/// [`across`] for `N` lanes: the number is fixed when this is compiled, so
/// what's done at a place is laid out whole, with no loop.
///
/// The lanes lie far apart, a power of two apart: read side by side, they'd
/// all want the same few places in the cache and push each other out. So
/// some places of every lane are first brought together, a lane at a time;
/// the layers are done on them there; and they're put back.
fn across_so_many<const N: usize>(mut lanes: [&mut [F]; N], twiddles: &[F]) {
	/// How many places are brought together at a time.
	const TOGETHER: usize = 256;
	let twiddles = &twiddles[..N - 1];
	let len = lanes[0].len();
	let mut near = [[F::ZERO; N]; TOGETHER];
	for from in (0..len).step_by(TOGETHER) {
		let near = &mut near[..TOGETHER.min(len - from)];
		for (which, lane) in lanes.iter().enumerate() {
			for (held, &entry) in near.iter_mut().zip(&lane[from..]) {
				held[which] = entry;
			}
		}
		for held in near.iter_mut() {
			// A layer takes each of its blocks and adds across the two
			// halves: here a block is some of the entries held.
			let (mut half, mut first) = (N / 2, 0);
			while half >= 1 {
				for (block, both) in held.chunks_exact_mut(2 * half).enumerate() {
					let t = twiddles[first + block];
					for u in 0..half {
						both[u] += t * both[half + u];
						both[half + u] += both[u];
					}
				}
				first += N / (2 * half);
				half /= 2;
			}
		}
		for (which, lane) in lanes.iter_mut().enumerate() {
			for (held, entry) in near.iter().zip(&mut lane[from..]) {
				*entry = held[which];
			}
		}
	}
}

impl Code {
	/// The code of words of `2^log_len` entries. Allocates: made once.
	pub fn new(log_len: usize) -> Self {
		assert!(log_len < 64, "a word of more entries than can be counted");
		// `W_0` is `X`, so at `x^j` it's `x^j`. And `W_(i+1)` is `W_i` times
		// `W_i` shifted by `x^i`, which by linearity is `W_i` plus its value
		// at `x^i`.
		let mut at: Vec<F> = (0..log_len).map(|j| F(1 << j)).collect();
		let mut hats = Vec::with_capacity(log_len);
		let roots: Vec<F> = (0..log_len).map(|_| F::ZERO).collect();
		let (mut roots, mut inverses) = (roots.clone(), roots);
		for i in 0..log_len {
			let by = at[i].inv();
			(roots[i], inverses[i]) = (at[i], by);
			hats.push(at[i + 1..].iter().map(|&w| w * by).collect::<Vec<F>>());
			let here = at[i];
			for w in &mut at[i..] {
				*w *= *w + here;
			}
		}
		let sums = |hats: &Vec<F>| {
			let sum = |sum: &mut F, &hat: &F| {
				*sum += hat;
				Some(*sum)
			};
			hats.iter().scan(F::ZERO, sum).collect()
		};
		let steps = hats.iter().map(sums).collect();
		Self {
			log_len,
			hats,
			steps,
			roots,
			inverses,
		}
	}

	/// How many entries a word has, as a power of two.
	pub fn log_len(&self) -> usize {
		self.log_len
	}

	/// `Ŵ_layer` at the points of block `block` of that layer whose bit
	/// `layer` is clear; at the others it's one more. A layer's blocks are
	/// of `2^(layer+1)` points, counted from zero.
	pub fn twiddle(&self, layer: usize, block: usize) -> F {
		let hats = &self.hats[layer];
		assert!(block >> hats.len() == 0, "a block that the layer has not");
		// The point is the sum of a power of `x` for each bit of the block's
		// number, and `Ŵ` of a sum is the sum.
		let bits = (0..hats.len()).filter(|bit| block >> bit & 1 == 1);
		bits.fold(F::ZERO, |sum, bit| sum + hats[bit])
	}

	/// The twiddles of the blocks of `layer` one after another, from block
	/// `first` on. Each comes from the one before: a block's number differs
	/// from the last in its lowest bits, as far up as the first one set.
	fn twiddles_from(&self, layer: usize, first: usize) -> impl Iterator<Item = F> + '_ {
		let steps = &self.steps[layer];
		let step = move |t: &mut F, block: usize| {
			if block > first {
				*t += steps[block.trailing_zeros() as usize];
			}
			Some(*t)
		};
		(first..).scan(self.twiddle(layer, first), step)
	}

	/// Into `out`, the twiddles of the layers `low..high`, done at once on
	/// block `block` of the highest of them: that layer's one, then the
	/// lower layer's two for the block's halves, and so on down. Returns
	/// how many.
	fn twiddles_of(&self, low: usize, high: usize, block: usize, out: &mut [F]) -> usize {
		let mut count = 0;
		for (down, layer) in (low..high).rev().enumerate() {
			for part in 0..1 << down {
				out[count] = self.twiddle(layer, (block << down) + part);
				count += 1;
			}
		}
		count
	}

	/// Into `word`, the codeword of `message`: the `2^m` coefficients of a
	/// polynomial, `m` no more than the code is long.
	pub fn encode(&self, message: &[F], word: &mut [F]) {
		self.encode_from(message, 0, word);
	}

	/// Into `word`, what the transform makes of `message` when it stops
	/// before layer `layer`: the word that the codeword of a message
	/// `2^layer` times as long is folded to, when the message is folded to
	/// this one. It's a codeword of the code that starts at that layer,
	/// `2^(log_len - layer)` entries.
	pub fn encode_from(&self, message: &[F], layer: usize, word: &mut [F]) {
		assert!(message.len().is_power_of_two(), "no message of that length");
		let log_message = message.len().trailing_zeros() as usize;
		assert!(
			layer + log_message <= self.log_len,
			"a message longer than a word"
		);
		let len = 1usize << (self.log_len - layer);
		assert!(word.len() == len, "a word of another length");
		self.encode_part(message, layer, 0, word);
	}

	/// Into `part`, the entries of [`Code::encode_from`]'s word from copy
	/// `first` of the message on, as many copies as `part` has room for:
	/// each copy is the transform of the message on points of its own, so
	/// a word may be made a copy at a time, in room for one.
	pub fn encode_part(&self, message: &[F], layer: usize, first: usize, part: &mut [F]) {
		assert!(message.len().is_power_of_two(), "no message of that length");
		let log_message = message.len().trailing_zeros() as usize;
		assert!(
			layer + log_message <= self.log_len,
			"a message longer than a word"
		);
		let copies = part.len() / message.len();
		assert!(
			copies > 0 && copies * message.len() == part.len(),
			"not whole copies"
		);
		assert!(
			(first + copies) << log_message <= 1usize << (self.log_len - layer),
			"copies the word has not"
		);
		// Where the part begins in the word.
		let base = first << log_message;
		let word = part;
		let len = word.len();
		// The message over and over: each copy is the polynomial, for the
		// points that share the bits above its highest layer.
		par::chunks(word, message.len(), LEAST, |_, part| {
			for copy in part.chunks_exact_mut(message.len()) {
				copy.copy_from_slice(message);
			}
		});
		// The layers whose blocks are long are done some at once, so the
		// word is gone over once for them all: it's too long to stay in the
		// cache, and going over it is what costs.
		let top = layer + log_message;
		let long = top.min(layer + NEAR.trailing_zeros() as usize);
		let mut high = top;
		while high > long {
			let low = high.saturating_sub(AT_ONCE).max(long);
			let block_len = 1usize << (high - layer);
			let lanes = 1 << (high - low);
			let blocks = len / block_len;
			let mut twiddles = [F::ZERO; MOST_TWIDDLES];
			if blocks >= par::threads() {
				// Each thread has whole blocks.
				par::chunks(word, block_len, LEAST, |from, part| {
					let mut twiddles = [F::ZERO; MOST_TWIDDLES];
					for (at, block) in part.chunks_exact_mut(block_len).enumerate() {
						let number = (base + from) / block_len + at;
						let count = self.twiddles_of(low, high, number, &mut twiddles);
						across(block, lanes, &twiddles[..count], false);
					}
				});
			} else {
				// The blocks are few: each is divided among the threads.
				for (at, block) in word.chunks_exact_mut(block_len).enumerate() {
					let count = self.twiddles_of(low, high, base / block_len + at, &mut twiddles);
					across(block, lanes, &twiddles[..count], true);
				}
			}
			high = low;
		}
		// The rest: a run short enough to stay in the cache has every layer
		// left done on it, then the next run.
		let near = 1usize << (long - layer);
		par::chunks(word, near, LEAST, |from, part| {
			for (at, run) in part.chunks_exact_mut(near).enumerate() {
				let begins = base + from + near * at;
				for i in (layer..long).rev() {
					let half = 1usize << (i - layer);
					let twiddles = self.twiddles_from(i, begins / (2 * half));
					for (both, t) in run.chunks_exact_mut(2 * half).zip(twiddles) {
						let (lower, upper) = both.split_at_mut(half);
						for (u, v) in lower.iter_mut().zip(upper) {
							*u += t * *v;
							*v += *u;
						}
					}
				}
			}
		});
	}

	/// What the entries `lower` and `upper` of block `block` of layer
	/// `layer` fold to by the challenge `r`: the layer undone, and the two
	/// it was made from mixed.
	pub fn fold_pair(&self, layer: usize, block: usize, lower: F, upper: F, r: F) -> F {
		fold_by(self.twiddle(layer, block), lower, upper, r)
	}

	/// Into `out`, `word` folded by the challenge `r`, with `word` left as
	/// it is. `layer` is how many times it was folded already, which its
	/// length must bear out.
	pub fn folded(&self, word: &[F], layer: usize, r: F, out: &mut [F]) {
		self.check(word.len(), layer);
		assert!(out.len() == word.len() / 2, "a word of another length");
		par::chunks(out, 1, LEAST, |from, part| {
			let pairs = word[2 * from..].as_chunks::<2>().0;
			let twiddles = self.twiddles_from(layer, from);
			for ((to, &[lower, upper]), t) in part.iter_mut().zip(pairs).zip(twiddles) {
				*to = fold_by(t, lower, upper, r);
			}
		});
	}

	/// Folds `word` by the challenge `r` where it lies, and returns the
	/// result: its first half. `layer` is how many times it was folded
	/// already, which its length must bear out.
	pub fn fold<'a>(&self, word: &'a mut [F], layer: usize, r: F) -> &'a mut [F] {
		self.check(word.len(), layer);
		// Pair `b` goes to place `b`, never past the pair, and runs of them are
		// made so that none is overwritten before it's read
		// ([`crate::multilinear::halve`]).
		let half = word.len() / 2;
		halve(word, |from, out, pairs| {
			let twiddles = self.twiddles_from(layer, from);
			for ((to, &[lower, upper]), t) in
				out.iter_mut().zip(pairs.as_chunks::<2>().0).zip(twiddles)
			{
				*to = fold_by(t, lower, upper, r);
			}
		});
		&mut word[..half]
	}

	/// Into `out`, `word` folded by each of `challenges` in turn, with `word`
	/// left as it is: so no word between is kept. `layer` is how many times
	/// it was folded already, which its length must bear out. Each block of
	/// `2^n` entries, `n` the number of challenges, folds to one entry by
	/// itself: it's done in a buffer on the stack, so at most
	/// [`BLOCK_MOST`] entries.
	pub fn folded_by(&self, word: &[F], layer: usize, challenges: &[F], out: &mut [F]) {
		let n = challenges.len();
		assert!(n >= 1 && 1 << n <= BLOCK_MOST, "blocks too long to fold");
		self.check(word.len(), layer);
		assert!(layer + n <= self.log_len, "nothing left to fold");
		assert!(out.len() == word.len() >> n, "a word of another length");
		// Each thread has some of the blocks.
		par::chunks(out, 1, LEAST >> n, |first, out| {
			let word = &word[first << n..];
			self.folded_blocks(word, layer, challenges, first, out, None);
		});
	}

	/// [`Code::folded_by`], with what it makes added to `out` under `scale`,
	/// not put there. With no challenges, what's added is `word` itself.
	pub fn folded_adding(
		&self,
		word: &[F],
		layer: usize,
		challenges: &[F],
		scale: F,
		out: &mut [F],
	) {
		let n = challenges.len();
		assert!(1 << n <= BLOCK_MOST, "blocks too long to fold");
		self.check(word.len(), layer);
		assert!(layer + n <= self.log_len, "nothing left to fold");
		assert!(out.len() == word.len() >> n, "a word of another length");
		if n == 0 {
			par::chunks(out, 1, LEAST, |first, out| {
				for (to, from) in out.iter_mut().zip(&word[first..]) {
					*to += scale * *from;
				}
			});
			return;
		}
		par::chunks(out, 1, LEAST >> n, |first, out| {
			let word = &word[first << n..];
			self.folded_blocks(word, layer, challenges, first, out, Some(scale));
		});
	}

	/// [`Code::folded_by`] for the blocks from block `first`, which `word`
	/// begins at, into `out`: or added to it under a scale, if there's one.
	fn folded_blocks(
		&self,
		word: &[F],
		layer: usize,
		challenges: &[F],
		first: usize,
		out: &mut [F],
		adding: Option<F>,
	) {
		let n = challenges.len();
		// The twiddle of the pair before the next at each depth: block after
		// block, a depth's pairs follow on from the block before's. Before
		// the first there's none, and the first pair's is zero, its number
		// having no bits.
		let mut twiddles = [F::ZERO; BLOCK_MOST.trailing_zeros() as usize];
		for (d, t) in twiddles[..n].iter_mut().enumerate() {
			let pair = first << (n - d - 1);
			if pair > 0 {
				*t = self.twiddle(layer + d, pair - 1);
			}
		}
		let mut buffer = [F::ZERO; BLOCK_MOST];
		for (at, (to, from)) in out.iter_mut().zip(word.chunks_exact(1 << n)).enumerate() {
			let block = first + at;
			let buffer = &mut buffer[..1 << n];
			buffer.copy_from_slice(from);
			let mut len = 1 << n;
			for (d, &r) in challenges.iter().enumerate() {
				let steps = &self.steps[layer + d];
				let first = block * len / 2;
				for pair in 0..len / 2 {
					let at = first + pair;
					if at > 0 {
						twiddles[d] += steps[at.trailing_zeros() as usize];
					}
					buffer[pair] = fold_by(twiddles[d], buffer[2 * pair], buffer[2 * pair + 1], r);
				}
				len /= 2;
			}
			match adding {
				None => *to = buffer[0],
				Some(scale) => *to += scale * buffer[0],
			}
		}
	}

	/// That a word of `len` entries has been folded `layer` times, and can
	/// be again.
	fn check(&self, len: usize, layer: usize) {
		assert!(layer < self.log_len, "nothing left to fold");
		assert!(
			len == 1 << (self.log_len - layer),
			"a word of another length"
		);
	}
}

// What follows is the verifier's, and is written over any arithmetic
// ([`crate::alg`]): it has a place in a word not as a number, whose bits it
// could go by, but as an element. Nothing allocates: the caller hands in
// the memory.
impl Code {
	/// Into `out`, `Ŵ_i` at `y` for each layer `i` from `first`, as many as
	/// `out` has room for.
	///
	/// `W_0` is `X`, and each `W` after it is the one before times itself
	/// plus its value at its own power of `x`: so they come one from
	/// another, a product each, from the first.
	pub fn hats_at<A: Alg>(&self, alg: &mut A, y: &A::V, first: usize, out: &mut [A::V]) {
		let end = first + out.len();
		assert!(end <= self.log_len, "a layer that the code has not");
		let mut w = y.clone();
		for layer in 0..end {
			if layer >= first {
				out[layer - first] = alg.scale(&w, self.inverses[layer]);
			}
			if layer + 1 < end {
				// `w (w + root)`, as one operation.
				let nothing = alg.zero();
				w = alg.fused(&w, &nothing, self.roots[layer], &w, &nothing);
			}
		}
	}

	/// Folds `entries`, which are `2^k` runs side by side of `2^n` entries
	/// of a word, by the `n` challenges `challenges`, where they lie: each
	/// run to one entry, and those in order, in the first `2^k` places.
	/// Those are entries side by side of the word the challenges fold to.
	/// `layer` is how often the word was folded before, and `y` the place
	/// of the first entry in the word as it first was, as an element: that
	/// place's bits, each at its power of `x`. `hats` has room for as many
	/// values as there are challenges. Returns how many entries are left.
	pub fn fold_runs<A: Alg>(
		&self,
		alg: &mut A,
		layer: usize,
		y: &A::V,
		entries: &mut [A::V],
		challenges: &[A::V],
		hats: &mut [A::V],
	) -> usize {
		assert!(
			entries.len().is_power_of_two() && entries.len() >> challenges.len() > 0,
			"entries of another number"
		);
		let hats = &mut hats[..challenges.len()];
		self.hats_at(alg, y, layer, hats);
		let mut len = entries.len();
		for (done, (r, hat)) in challenges.iter().zip(hats.iter()).enumerate() {
			for at in 0..len / 2 {
				// The twiddle of a pair is that of the first run's first entry
				// and what the pair's place among the entries adds: `Ŵ` of a
				// sum being the sum.
				// `u = (Ŵ + within) v + lower`, then `(u + v) r + u`: each one
				// operation.
				let within = self.twiddle(layer + done, at);
				let nothing = alg.zero();
				let v = alg.add(&entries[2 * at], &entries[2 * at + 1]);
				let u = alg.fused(hat, &nothing, within, &v, &entries[2 * at]);
				entries[at] = alg.fused(&u, &v, F::ZERO, r, &u);
			}
			len /= 2;
		}
		len
	}

	/// What one run of `2^n` entries of a word folds to by the `n`
	/// challenges `challenges` ([`Code::fold_runs`]).
	pub fn fold_run<A: Alg>(
		&self,
		alg: &mut A,
		layer: usize,
		y: &A::V,
		entries: &mut [A::V],
		challenges: &[A::V],
		hats: &mut [A::V],
	) -> A::V {
		assert!(
			entries.len() == 1 << challenges.len(),
			"entries of another number"
		);
		self.fold_runs(alg, layer, y, entries, challenges, hats);
		entries[0].clone()
	}

	/// The entry, at the place `y` is of, of what the transform makes of
	/// `message` when it stops before layer `layer` ([`Code::encode_from`]):
	/// the polynomial `message` is the coefficients of, at that point.
	/// `message` is worked in and spent; `hats` has room for as many values
	/// as it has variables.
	pub fn entry_at<A: Alg>(
		&self,
		alg: &mut A,
		layer: usize,
		y: &A::V,
		message: &mut [A::V],
		hats: &mut [A::V],
	) -> A::V {
		assert!(message.len().is_power_of_two(), "no message of that length");
		let variables = message.len().trailing_zeros() as usize;
		let hats = &mut hats[..variables];
		self.hats_at(alg, y, layer, hats);
		// A coefficient whose place has a bit has that bit's layer's `Ŵ` in
		// it: so the coefficients are taken two by two, the lowest layer
		// first.
		let mut len = message.len();
		for hat in hats.iter() {
			for at in 0..len / 2 {
				message[at] = alg.add_mul(&message[2 * at], hat, &message[2 * at + 1]);
			}
			len /= 2;
		}
		message[0].clone()
	}
}

/// What the entries `lower` and `upper` of a block with twiddle `t` fold
/// to by the challenge `r`.
fn fold_by(t: F, lower: F, upper: F, r: F) -> F {
	// The layer undone: what was added is added again, and so is gone.
	let v = lower + upper;
	let u = lower + t * v;
	// And `(1 + r) u + r v`.
	u + r * (u + v)
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::alg::Field;
	use crate::field::some_elements;
	use crate::multilinear;
	use crate::test_support::allocations_during;

	/// `W_i` at `point`, by definition: the product of `point + u` over the
	/// first `2^i` points.
	fn w(i: usize, point: F) -> F {
		(0..1u128 << i).fold(F::ONE, |product, u| product * (point + F(u)))
	}

	/// `Ŵ_i` at `point`.
	fn hat(i: usize, point: F) -> F {
		w(i, point) * w(i, F(1 << i)).inv()
	}

	/// The polynomial of the coefficients `message` at `point`, by
	/// definition: a sum of the coefficients, each times its `X_j`.
	fn polynomial(message: &[F], point: F) -> F {
		let x = |j: usize| {
			let bits = (0..usize::BITS as usize).filter(|i| j >> i & 1 == 1);
			bits.fold(F::ONE, |product, i| product * hat(i, point))
		};
		let terms = message.iter().enumerate().map(|(j, &c)| c * x(j));
		terms.fold(F::ZERO, |sum, term| sum + term)
	}

	fn encode_from(code: &Code, message: &[F], layer: usize) -> Vec<F> {
		let mut word = vec![F::ZERO; 1 << (code.log_len() - layer)];
		code.encode_from(message, layer, &mut word);
		word
	}

	fn encode(code: &Code, message: &[F]) -> Vec<F> {
		encode_from(code, message, 0)
	}

	#[test]
	fn a_word_a_copy_at_a_time() {
		copy_at_a_time();
	}

	#[test]
	fn on_threads_a_word_a_copy_at_a_time() {
		// A copy's long layers divided among the threads.
		crate::par::tests::started();
		copy_at_a_time();
	}

	/// Each copy of the message, made by itself, is the word's: of words
	/// short and long, from the first layer and from others, and a run of
	/// copies at once as well.
	fn copy_at_a_time() {
		for (log_len, log_message, layer) in [(6, 2, 0), (6, 3, 2), (12, 9, 0), (12, 7, 3)] {
			let code = Code::new(log_len);
			let message = some_elements(log_len as u64, 1 << log_message);
			let word = encode_from(&code, &message, layer);
			let copies = word.len() >> log_message;
			let mut copy = vec![F::ZERO; message.len()];
			for at in 0..copies {
				code.encode_part(&message, layer, at, &mut copy);
				assert_eq!(
					copy,
					word[at * message.len()..][..message.len()],
					"{log_len} {at}"
				);
			}
			let mut two = vec![F::ZERO; 2 * message.len()];
			code.encode_part(&message, layer, copies - 2, &mut two);
			assert_eq!(two, word[word.len() - two.len()..]);
		}
	}

	#[test]
	#[should_panic(expected = "copies the word has not")]
	fn a_copy_the_word_has_not() {
		Code::new(4).encode_part(&[F::ONE; 4], 0, 4, &mut [F::ZERO; 4]);
	}

	#[test]
	#[should_panic(expected = "not whole copies")]
	fn not_whole_copies() {
		Code::new(4).encode_part(&[F::ONE; 4], 0, 0, &mut [F::ZERO; 6]);
	}

	#[test]
	fn hats() {
		// `Ŵ_i` is one at `x^i`, zero at the points below it, and linear.
		for i in 0..5 {
			assert_eq!(hat(i, F(1 << i)), F::ONE);
			for below in 0..1u128 << i {
				assert_eq!(hat(i, F(below)), F::ZERO);
			}
			let points = some_elements(i as u64, 2);
			let sum = hat(i, points[0]) + hat(i, points[1]);
			assert_eq!(hat(i, points[0] + points[1]), sum);
		}
	}

	#[test]
	fn twiddles() {
		// A twiddle is `Ŵ` of its layer at its block's first point, and at
		// every point of the block's lower half; one more in the upper half.
		let code = Code::new(6);
		assert_eq!(code.log_len(), 6);
		for layer in 0..6 {
			for block in 0..1usize << (5 - layer) {
				let t = code.twiddle(layer, block);
				let first = block << (layer + 1);
				for within in 0..1usize << (layer + 1) {
					let upper = within >> layer & 1 == 1;
					let expected = t + F(u128::from(upper));
					assert_eq!(hat(layer, F((first + within) as u128)), expected);
				}
			}
		}
		// One after another, they're the same as each by itself.
		for layer in 0..6 {
			let blocks = 1usize << (5 - layer);
			let each: Vec<F> = (0..blocks).map(|b| code.twiddle(layer, b)).collect();
			// From any block on.
			for first in [0, blocks / 3, blocks - 1] {
				let run: Vec<F> = code
					.twiddles_from(layer, first)
					.take(blocks - first)
					.collect();
				assert_eq!(run, each[first..], "layer {layer} from {first}");
			}
			// And those of some layers done at once.
			if layer >= 2 {
				let block = blocks / 2;
				let mut all = [F::ZERO; MOST_TWIDDLES];
				assert_eq!(code.twiddles_of(layer - 2, layer + 1, block, &mut all), 7);
				let mut expected = vec![code.twiddle(layer, block)];
				expected.extend([0, 1].map(|part| code.twiddle(layer - 1, 2 * block + part)));
				expected.extend([0, 1, 2, 3].map(|part| code.twiddle(layer - 2, 4 * block + part)));
				assert_eq!(all[..], expected, "layer {layer}");
			}
		}
		// The first block of every layer starts at zero.
		assert_eq!(code.twiddle(3, 0), F::ZERO);
		// Of one entry, there's nothing to transform.
		assert_eq!(Code::new(0).log_len(), 0);
	}

	#[test]
	#[should_panic(expected = "a block that the layer has not")]
	fn a_block_the_layer_has_not() {
		Code::new(6).twiddle(2, 8);
	}

	#[test]
	#[should_panic(expected = "a word of more entries than can be counted")]
	fn too_long_a_code() {
		Code::new(64);
	}

	#[test]
	fn each_entry_is_the_polynomial_at_its_place() {
		for (log_len, log_message) in [(0, 0), (3, 0), (1, 1), (4, 2), (6, 4), (5, 5)] {
			let code = Code::new(log_len);
			let message = some_elements((log_len * 8 + log_message) as u64, 1 << log_message);
			let word = encode(&code, &message);
			assert_eq!(word.len(), 1 << log_len);
			for (place, &entry) in word.iter().enumerate() {
				let value = polynomial(&message, F(place as u128));
				assert_eq!(entry, value, "{place} of 2^{log_len}");
			}
		}
	}

	/// The codeword of `message` from layer `layer`, a layer at a time: what
	/// [`Code::encode_from`] is to make however it goes about it.
	fn plain(code: &Code, message: &[F], layer: usize) -> Vec<F> {
		let log_message = message.len().trailing_zeros() as usize;
		let len = 1usize << (code.log_len() - layer);
		let mut word: Vec<F> = message.iter().copied().cycle().take(len).collect();
		for i in (layer..layer + log_message).rev() {
			let half = 1 << (i - layer);
			for (both, t) in word
				.chunks_exact_mut(2 * half)
				.zip(code.twiddles_from(i, 0))
			{
				let (lower, upper) = both.split_at_mut(half);
				for (u, v) in lower.iter_mut().zip(upper) {
					*u += t * *v;
					*v += *u;
				}
			}
		}
		word
	}

	#[test]
	fn long_words_are_the_same_word() {
		// A word too long to stay in the cache has its high layers done
		// several at once: three, two or one, in one block or several.
		// (`NEAR` is small in tests.)
		// The last has lanes longer than are brought together at a time.
		let message = some_elements(77, 1 << 12);
		for (log_len, log_message, layer) in [
			(8, 8, 0),
			(9, 7, 0),
			(9, 6, 2),
			(10, 8, 1),
			(8, 5, 0),
			(7, 6, 0),
			(12, 12, 0),
		] {
			let code = Code::new(log_len);
			let message = &message[..1 << log_message];
			let expected = plain(&code, message, layer);
			assert!(
				encode_from(&code, message, layer) == expected,
				"2^{log_len}, 2^{log_message} from {layer}"
			);
		}
		// And a short one, which the plain way is known to be right for.
		let code = Code::new(6);
		assert_eq!(
			plain(&code, &message[..16], 0),
			encode(&code, &message[..16])
		);
	}

	#[test]
	fn on_threads_it_is_the_same() {
		// Long enough to be divided among the threads, and held to the plain
		// way: blocks enough for each thread to have whole ones, and blocks
		// fewer than the threads, each divided among them.
		crate::par::tests::started();
		let message = some_elements(78, 1 << 15);
		for (log_len, log_message, layer) in [(15, 13, 0), (15, 15, 0), (16, 14, 1)] {
			let code = Code::new(log_len);
			let message = &message[..1 << log_message];
			let expected = plain(&code, message, layer);
			let word = encode_from(&code, message, layer);
			assert!(
				word == expected,
				"2^{log_len}, 2^{log_message} from {layer}"
			);
		}
		// Folding, by one and by several, each pair by itself.
		let code = Code::new(16);
		let word = encode(&code, &message[..1 << 14]);
		let r = F(0x1234_5678_9abc);
		let by_pairs: Vec<F> = (0..word.len() / 2)
			.map(|b| code.fold_pair(0, b, word[2 * b], word[2 * b + 1], r))
			.collect();
		let mut out = vec![F::ZERO; word.len() / 2];
		code.folded(&word, 0, r, &mut out);
		assert!(out == by_pairs);
		let mut folded = word.clone();
		assert!(code.fold(&mut folded, 0, r) == &by_pairs[..]);
		let challenges = some_elements(79, 3);
		let mut each = word.clone();
		let mut len = each.len();
		for (d, &r) in challenges.iter().enumerate() {
			len = code.fold(&mut each[..len], d, r).len();
		}
		let mut at_once = vec![F::ZERO; len];
		code.folded_by(&word, 0, &challenges, &mut at_once);
		assert!(at_once == each[..len]);
		let mut added = vec![F::ONE; len];
		code.folded_adding(&word, 0, &challenges, F(5), &mut added);
		assert!(
			added
				.iter()
				.zip(&at_once)
				.all(|(a, b)| *a == F::ONE + F(5) * *b)
		);
		let mut added = vec![F::ONE; word.len()];
		code.folded_adding(&word, 0, &[], F(5), &mut added);
		assert!(
			added
				.iter()
				.zip(&word)
				.all(|(a, b)| *a == F::ONE + F(5) * *b)
		);
	}

	#[test]
	#[should_panic(expected = "no such number of layers at once")]
	fn three_lanes() {
		across(&mut [F::ONE; 6], 3, &[F::ONE; 2], false);
	}

	#[test]
	fn the_code_is_linear() {
		// The codeword of a sum is the sum of the codewords, and that of a
		// message times something is the codeword times it.
		let code = Code::new(6);
		let (a, b) = (some_elements(1, 16), some_elements(2, 16));
		let by = some_elements(3, 1)[0];
		let mixed: Vec<F> = a.iter().zip(&b).map(|(&a, &b)| a + by * b).collect();
		let (word_a, word_b) = (encode(&code, &a), encode(&code, &b));
		let expected: Vec<F> = word_a
			.iter()
			.zip(&word_b)
			.map(|(&a, &b)| a + by * b)
			.collect();
		assert_eq!(encode(&code, &mixed), expected);
		assert!(encode(&code, &[F::ZERO; 16]).iter().all(|&e| e == F::ZERO));
	}

	#[test]
	fn codewords_differ_nearly_everywhere() {
		// A polynomial of `n` coefficients, not zero, is zero at fewer than
		// `n` points: so two codewords differ in more than `2^k - 2^m`
		// places.
		let code = Code::new(6);
		for seed in 0..20 {
			let mut message = some_elements(seed, 8);
			// Some with few coefficients, some with many.
			for c in &mut message[(seed as usize % 8) + 1..] {
				*c = F::ZERO;
			}
			let word = encode(&code, &message);
			assert!(word.iter().filter(|&&e| e == F::ZERO).count() < 8);
		}
		// One that's zero at just the points it's made to be: `X_4`, which
		// is `Ŵ_2`, at the first four and nowhere else.
		let mut one = [F::ZERO; 8];
		one[4] = F::ONE;
		let word = encode(&code, &one);
		let zeros: Vec<usize> = (0..64).filter(|&place| word[place] == F::ZERO).collect();
		assert_eq!(zeros, [0, 1, 2, 3]);
		assert_eq!(word[4], F::ONE);
	}

	#[test]
	fn folding() {
		let code = Code::new(6);
		let message = some_elements(9, 16);
		let challenges = some_elements(10, 4);
		let mut word = encode(&code, &message);
		let mut left = message.clone();
		let (mut word, mut left) = (&mut word[..], &mut left[..]);
		for (layer, &r) in challenges.iter().enumerate() {
			// Each pair folds to what the word does, and so does the word
			// left where it was.
			let before = word.to_vec();
			word = code.fold(word, layer, r);
			let mut out = vec![F::ZERO; before.len() / 2];
			code.folded(&before, layer, r, &mut out);
			assert_eq!(out, word);
			assert_eq!(word.len(), before.len() / 2);
			for (block, &entry) in word.iter().enumerate() {
				let (lower, upper) = (before[2 * block], before[2 * block + 1]);
				assert_eq!(code.fold_pair(layer, block, lower, upper, r), entry);
			}
			// And the word is what the transform makes of the message with
			// its lowest variable set to the challenge.
			left = multilinear::fold(left, r);
			assert_eq!(word, encode_from(&code, left, layer + 1), "layer {layer}");
		}
		// Folded once for each variable, every entry is the message, as a
		// polynomial of them, at the challenges.
		let value = multilinear::evaluate(&message, &challenges, &mut [F::ZERO; 8]);
		assert_eq!(word, [value; 4]);
	}

	#[test]
	fn folding_by_a_bit_keeps_half() {
		// A challenge that's a bit keeps the coefficients at the places
		// with that bit: the folded word is their codeword, a layer up.
		let code = Code::new(5);
		let message = some_elements(11, 8);
		for bit in 0..2 {
			let mut word = encode(&code, &message);
			let word = code.fold(&mut word, 0, F(bit as u128));
			let kept: Vec<F> = (0..4).map(|place| message[2 * place + bit]).collect();
			assert_eq!(word, encode_from(&code, &kept, 1));
		}
	}

	#[test]
	#[should_panic(expected = "no message of that length")]
	fn a_message_of_three() {
		encode(&Code::new(4), &[F::ONE; 3]);
	}

	#[test]
	#[should_panic(expected = "a message longer than a word")]
	fn a_message_longer_than_a_word() {
		encode(&Code::new(2), &[F::ONE; 8]);
	}

	#[test]
	#[should_panic(expected = "a word of another length")]
	fn encoding_into_a_shorter_word() {
		Code::new(3).encode(&[F::ONE; 2], &mut [F::ZERO; 4]);
	}

	#[test]
	#[should_panic(expected = "a word of another length")]
	fn encoding_into_a_longer_word() {
		Code::new(3).encode(&[F::ONE; 2], &mut [F::ZERO; 16]);
	}

	#[test]
	#[should_panic(expected = "nothing left to fold")]
	fn folding_nothing() {
		Code::new(2).fold(&mut [F::ONE], 2, F::ONE);
	}

	#[test]
	#[should_panic(expected = "nothing left to fold")]
	fn folding_nothing_elsewhere() {
		Code::new(2).folded(&[F::ONE], 2, F::ONE, &mut []);
	}

	#[test]
	#[should_panic(expected = "a word of another length")]
	fn folding_a_word_of_another_length_elsewhere() {
		Code::new(3).folded(&[F::ONE; 8], 1, F::ONE, &mut [F::ZERO; 4]);
	}

	#[test]
	#[should_panic(expected = "a word of another length")]
	fn folding_into_a_word_of_another_length() {
		Code::new(3).folded(&[F::ONE; 8], 0, F::ONE, &mut [F::ZERO; 3]);
	}

	#[test]
	#[should_panic(expected = "a word of another length")]
	fn folding_a_word_of_another_length() {
		Code::new(3).fold(&mut [F::ONE; 8], 1, F::ONE);
	}

	/// What the verifier works out from a place as an element is what the
	/// code has from the place as a number.
	#[test]
	fn by_elements() {
		let alg = &mut Field;
		let code = Code::new(7);
		// `Ŵ` at a point.
		for place in [0u128, 1, 5, 64, 127] {
			let mut hats = [F::ZERO; 7];
			code.hats_at(alg, &F(place), 0, &mut hats);
			let direct: Vec<F> = (0..7).map(|i| hat(i, F(place))).collect();
			assert_eq!(hats[..], direct, "place {place}");
			let mut some = [F::ZERO; 3];
			code.hats_at(alg, &F(place), 2, &mut some);
			assert_eq!(some[..], direct[2..5]);
		}
		code.hats_at(alg, &F(9), 3, &mut []);

		// A run of a word, folded: each run of four of a word folded once
		// already.
		let message = some_elements(31, 16);
		let mut word = encode(&code, &message);
		let word = code.fold(&mut word, 0, F(99)).to_vec();
		let challenges = some_elements(32, 2);
		let mut folded = word.clone();
		let folded = code.fold(&mut folded, 1, challenges[0]);
		let folded = code.fold(folded, 2, challenges[1]);
		let mut hats = [F::ZERO; 4];
		for (run, entries) in word.chunks(4).enumerate() {
			// The run's first entry is at this place of the word as it first
			// was: its place now, and a bit for the fold before.
			let y = F((run as u128 * 4) << 1);
			let by_element =
				code.fold_run(alg, 1, &y, &mut entries.to_vec(), &challenges, &mut hats);
			assert_eq!(by_element, folded[run], "run {run}");
		}
		// Of one entry, with nothing to fold it by, it's the entry.
		assert_eq!(
			code.fold_run(alg, 3, &F(8), &mut [F(5)], &[], &mut []),
			F(5)
		);

		// An entry of what the transform makes of a message, from a layer:
		// by the place alone.
		for layer in [0, 2, 3] {
			let message = some_elements(33 + layer as u64, 8);
			let word = encode_from(&code, &message, layer);
			for (place, &entry) in word.iter().enumerate() {
				let y = F((place as u128) << layer);
				let at = code.entry_at(alg, layer, &y, &mut message.clone(), &mut hats);
				assert_eq!(at, entry, "place {place}");
			}
		}
	}

	#[test]
	fn several_runs_fold_as_each_alone() {
		// As each run by itself, which starts further along.
		let code = Code::new(6);
		let entries = some_elements(91, 16);
		let challenges = some_elements(92, 2);
		let alg = &mut Field;
		let mut hats = [F::ZERO; 4];
		// The sixteen are the third leaf of sixteen, of a word folded once:
		// four runs of four.
		let y = F(2 << 5);
		let mut all = entries.clone();
		assert_eq!(
			code.fold_runs(alg, 1, &y, &mut all, &challenges, &mut hats),
			4
		);
		for run in 0..4 {
			let mut own = entries[4 * run..4 * (run + 1)].to_vec();
			let begins = y + F((run as u128) << 3);
			assert_eq!(
				all[run],
				code.fold_run(alg, 1, &begins, &mut own, &challenges, &mut hats),
				"run {run}"
			);
		}
		// And folded on, they come to what the whole does at once.
		let more = some_elements(93, 2);
		let both: Vec<F> = challenges.iter().chain(&more).copied().collect();
		let whole = code.fold_run(alg, 1, &y, &mut entries.clone(), &both, &mut hats);
		assert_eq!(
			code.fold_run(alg, 3, &y, &mut all[..4], &more, &mut hats),
			whole
		);
		// With no challenge, the entries are as they were.
		let mut same = entries.clone();
		assert_eq!(code.fold_runs(alg, 1, &y, &mut same, &[], &mut hats), 16);
		assert_eq!(same, entries);
	}

	#[test]
	#[should_panic(expected = "entries of another number")]
	fn folding_runs_of_another_number() {
		Code::new(4).fold_runs(
			&mut Field,
			0,
			&F::ONE,
			&mut [F::ONE; 2],
			&[F::ONE; 2],
			&mut [F::ZERO; 2],
		);
	}

	#[test]
	#[should_panic(expected = "entries of another number")]
	fn folding_a_run_of_another_number() {
		Code::new(4).fold_run(
			&mut Field,
			0,
			&F::ONE,
			&mut [F::ONE; 4],
			&[F::ONE],
			&mut [F::ZERO; 1],
		);
	}

	#[test]
	#[should_panic(expected = "no message of that length")]
	fn an_entry_of_a_message_of_three() {
		Code::new(4).entry_at(&mut Field, 0, &F::ONE, &mut [F::ONE; 3], &mut [F::ZERO; 2]);
	}

	#[test]
	#[should_panic(expected = "a layer that the code has not")]
	fn hats_past_the_last_layer() {
		Code::new(4).hats_at(&mut Field, &F::ONE, 2, &mut [F::ZERO; 3]);
	}

	#[test]
	fn folding_by_several_at_once() {
		// Is folding by each in turn, from every layer, by as many as a block
		// can take.
		let code = Code::new(8);
		for (layer, n) in [(0, 1), (0, 4), (1, 3), (2, 6), (5, 3), (7, 1)] {
			let word = some_elements(40 + layer as u64, 1 << (8 - layer));
			let challenges = some_elements(50 + n as u64, n);
			let mut each = word.clone();
			let mut len = each.len();
			for (d, &r) in challenges.iter().enumerate() {
				len = code.fold(&mut each[..len], layer + d, r).len();
			}
			let mut out = vec![F::ZERO; len];
			code.folded_by(&word, layer, &challenges, &mut out);
			assert_eq!(out, each[..len], "layer {layer}, {n} at once");
			// And added under a scale, to what was there.
			let mut added = some_elements(60 + layer as u64, len);
			let sum: Vec<F> = added
				.iter()
				.zip(&out)
				.map(|(a, b)| *a + F(7) * *b)
				.collect();
			code.folded_adding(&word, layer, &challenges, F(7), &mut added);
			assert_eq!(added, sum, "layer {layer}, {n} added");
		}
		// By none, it's the word itself that's added.
		let word = some_elements(70, 1 << 6);
		let mut added = some_elements(71, 1 << 6);
		let sum: Vec<F> = added
			.iter()
			.zip(&word)
			.map(|(a, b)| *a + F(9) * *b)
			.collect();
		code.folded_adding(&word, 2, &[], F(9), &mut added);
		assert_eq!(added, sum);
	}

	#[test]
	#[should_panic(expected = "blocks too long to fold")]
	fn adding_by_too_many_at_once() {
		let code = Code::new(8);
		code.folded_adding(&[F::ZERO; 256], 0, &[F::ONE; 7], F::ONE, &mut [F::ZERO; 2]);
	}

	#[test]
	#[should_panic(expected = "nothing left to fold")]
	fn adding_past_the_end_at_once() {
		Code::new(4).folded_adding(&[F::ZERO; 4], 2, &[F::ONE; 3], F::ONE, &mut []);
	}

	#[test]
	#[should_panic(expected = "a word of another length")]
	fn adding_into_another_length() {
		Code::new(4).folded_adding(&[F::ZERO; 16], 0, &[], F::ONE, &mut [F::ZERO; 8]);
	}

	#[test]
	#[should_panic(expected = "blocks too long to fold")]
	fn folding_by_too_many_at_once() {
		let code = Code::new(8);
		code.folded_by(&[F::ZERO; 256], 0, &[F::ONE; 7], &mut [F::ZERO; 2]);
	}

	#[test]
	#[should_panic(expected = "blocks too long to fold")]
	fn folding_by_none() {
		Code::new(8).folded_by(&[F::ZERO; 256], 0, &[], &mut [F::ZERO; 256]);
	}

	#[test]
	#[should_panic(expected = "nothing left to fold")]
	fn folding_past_the_end_at_once() {
		Code::new(4).folded_by(&[F::ZERO; 4], 2, &[F::ONE; 3], &mut []);
	}

	#[test]
	#[should_panic(expected = "a word of another length")]
	fn folding_into_another_length_at_once() {
		Code::new(4).folded_by(&[F::ZERO; 16], 0, &[F::ONE; 2], &mut [F::ZERO; 8]);
	}

	#[test]
	fn nothing_allocates() {
		let code = Code::new(9);
		let message = some_elements(50, 1 << 7);
		let (mut word, mut out) = (vec![F::ZERO; 1 << 9], vec![F::ZERO; 1 << 8]);
		let mut hats = [F::ZERO; 8];
		let mut run = [F::ONE; 8];
		let mut small = [F::ONE; 4];
		let n = allocations_during(|| {
			code.encode(&message, &mut word);
			code.folded(&word, 0, F(3), &mut out);
			code.folded_by(&word, 0, &[F(1), F(2)], &mut out[..128]);
			code.folded_adding(&word, 0, &[F(1), F(2)], F(4), &mut out[..128]);
			code.fold(&mut word, 0, F(3));
			code.fold_run(
				&mut Field,
				0,
				&F(8),
				&mut run,
				&[F(1), F(2), F(3)],
				&mut hats,
			);
			code.entry_at(&mut Field, 1, &F(8), &mut small, &mut hats);
		});
		assert_eq!(n, 0);
	}
}
