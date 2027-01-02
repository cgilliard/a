//! The commitment to a multilinear polynomial, and the proof of its value
//! at a point: BaseFold's way (Zeilberger, Chen and Fisch) on the code and
//! folding of [`crate::code`], as Diamond and Posen have it for this kind of
//! field (FRI-Binius).
//!
//! A polynomial is its values on the cube ([`crate::multilinear`]).
//! Committing to it takes those values as a message and gives the root of
//! the tree over the message's codeword ([`Prover::commit`]). The codeword
//! is some times longer than the message, and two messages' codewords
//! differ nearly everywhere: so the root holds its maker to one polynomial,
//! and a few places of the word are enough to check it by.
//!
//! # The opening
//!
//! The claim is that the polynomial `f` is `v` at a point `z`: that the sum
//! of `f`'s values, each under the weight of `z` at its corner, is `v`. It's
//! proven a variable at a time, the lowest first, as a sumcheck is
//! ([`crate::sumcheck`], whose way with weights this is). In round `i`,
//! what's left to sum over the variables after `i` is a line in variable
//! `i`: the prover sends what the line rises by, the claim gives where it
//! starts, and a challenge `r_i` makes the claim that of the line at `r_i`.
//!
//! The same challenge folds the codeword ([`Code::fold`]): it folds to the
//! codeword of `f` with that variable set to `r_i`. Every few rounds
//! (`arity`) the prover commits to what the word has become. When few
//! enough values are left (`last` variables), the prover sends them and
//! commits to no more: they're a polynomial of the variables left, and the
//! claim must be its value at the rest of `z`.
//!
//! Then the queries. Each names a leaf of the first word at random. The
//! leaf is opened and folded by the rounds' challenges to one entry of the
//! next committed word; that word's leaf holding the entry is opened, with
//! the entry as just made and the others as sent, and folded in turn; and
//! the last is found in the codeword of the values sent, which the verifier
//! makes for itself. A prover whose first word is far from every codeword,
//! or whose later words aren't what the one before folds to, is caught by
//! each query with a chance set by the code's rate: so there are enough.
//!
//! # How it can go wrong, and what's done about it
//!
//! The level is that of `docs/proof.md`: every challenge lets a false proof
//! through with a chance of at most `2^-round_bits` ([`Params::proven`]
//! makes that 125, for 124 bits). Counted with what's proven, and nothing
//! only thought to be so:
//!
//! - **A round's challenge** does two things, and may fail at either. The
//!   line sent is false and the challenge is where it meets the true one:
//!   one chance in `2^128`. Or the word was far from the code and the
//!   challenge folds it to one that's near: `n` chances for a word of `n`
//!   entries (the proximity gap of Ben-Sasson, Carmon, Ishai, Kopparty and
//!   Saraf, up to half the code's distance). Together, `n + 1`.
//! - **The challenge a second polynomial joins by** likewise: a false value
//!   it hides, one chance; a far word it brings near, `n` (the same gap,
//!   for the line through the two words).
//! - Where that's more than the level allows, the prover works for the
//!   challenge ([`Transcript::grind`]) by the bits it's short
//!   ([`Params::charge`]): this counts work as chance, and is an
//!   assumption.
//! - **A query** that looks at a word which is far, or isn't what the last
//!   folds to, passes with a chance of at most `(1 + rate) / 2`: so it's
//!   worth `1 - log2(1 + rate)` bits, never a whole one
//!   ([`QUERY_MICROBITS`]). The bits the queries are short of the level are
//!   worked for before they're drawn.
//!
//! The charge for folding is by the length of the word folded. The papers
//! that give the gap for many rounds at once (Diamond and Posen; Diamond
//! and Gruen) would have it by the length of the word it's folded to, some
//! rounds on, which is less: what's charged here is safe by either, and
//! costs the prover more hashing than it might.
//!
//! # A polynomial that joins
//!
//! A second polynomial, of fewer variables and committed to beforehand
//! ([`Joiner`]), can be opened with the first: at the same point, as far as
//! it has variables, which are the first's highest. This is how a proof
//! opens its witness and its circuit's fixed program together. Both claims
//! are in the transcript before anything else. When the first has been
//! folded down to the second's size, before round `k`, a challenge `theta`
//! is drawn and the second is added under it: its values to what's left of
//! the first's, its codeword to the word, and its value to the claim. From
//! there the opening is of the sum, one polynomial under one weight.
//!
//! - **The claim.** The rounds leave the weights of the rounds gone by out
//!   of the claim, as the sumcheck does: so before round `k` the claim is
//!   the folded first under `eq` of the rest of the point, which is the
//!   second's point. Adding the second's value under `theta` makes it the
//!   sum's claim. A false value for either, or for both, passes for one
//!   `theta` of all the elements.
//! - **The code.** A word folded `k` times is a codeword of the code that
//!   starts at layer `k` ([`Code::encode_from`]). So the second is encoded
//!   in that code, and its commitment is for joining at `k` and nowhere
//!   else; `k` follows from the parameters.
//! - **No word is committed to where it joins.** The first's word is folded
//!   at once from one committed word to the next, and folding is linear: so
//!   the next is the first's folded, with the second's folded from `k`
//!   added under `theta` ([`Code::folded_adding`]). A query's leaf, of the
//!   tree whose rounds `k` falls in, is folded as far as `k`, to entries
//!   side by side; the second's word is opened at those entries, a leaf of
//!   its own tree; they're added under `theta`; and the folding goes on. So
//!   a query checks the same chain of folds, through a word that's the sum:
//!   which no tree holds, as no tree holds the words between two committed
//!   ones. A second polynomial costs an opening one tree's leaves and paths,
//!   and no tree more.
//!
//! These three are this code's own, and what must be written out in full
//! and tested for it. The tests hold an opening with a second polynomial to
//! what's true, at every round it can join, in trees of every shape, and to
//! nothing false in either value or in both.
//!
//! # Memory
//!
//! A [`Prover`] and a [`Verifier`] take their memory once, for their
//! parameters, and an [`Opening`] its room ([`Opening::with_room`]); a
//! [`Joiner`] is made once, for what it commits to. After that nothing here
//! allocates. Committing keeps the polynomial, its
//! codeword and every word committed to while opening; an opening spends
//! the commitment, which is made again for the next. The prover's long
//! loops are divided among its threads ([`crate::par`]).

use crate::alg::{Alg, Field, Script};
use crate::code::Code;
use crate::domain::Hash;
use crate::field::F;
use crate::merkle::{self, LEAF_MOST, Tree};
use crate::multilinear::{eq_table, fold, halve};
use crate::par::{self, LEAST};
use crate::touch;
use crate::transcript::Transcript;

/// What a query is worth, in millionths of a bit, when a codeword is
/// `2^(i+1)` times as long as its message: `1 - log2(1 + 2^-(i+1))`, rounded
/// down. Whole numbers, so nothing inexact decides how many queries there
/// are.
pub const QUERY_MICROBITS: [u64; 8] = [
	415_037, 678_071, 830_074, 912_537, 955_605, 977_632, 988_772, 994_375,
];

/// How many bits are worked for before the queries are drawn, where the
/// level asks that many: each takes a query or more off a proof, and costs
/// the prover twice the hashing of the one before.
pub const QUERY_BITS: u32 = 20;

/// How a commitment is made and opened. The prover and the verifier must
/// have the same.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
	/// How many variables the polynomial has.
	pub variables: usize,
	/// How many times longer than its message a codeword is, as a power of
	/// two.
	pub log_rate: usize,
	/// How many rounds there are between one committed word and the next:
	/// a leaf has an entry for each way those rounds can go.
	pub arity: usize,
	/// How many variables are left when what remains of the polynomial is
	/// sent as it is.
	pub last: usize,
	/// The round before which a second polynomial joins, if one does: it
	/// has that many variables fewer.
	pub join: Option<usize>,
	/// How many queries there are.
	pub queries: usize,
	/// How many bits are worked for before the queries are drawn.
	pub query_bits: u32,
	/// How unlikely each challenge is to let a false proof through, as a
	/// power of two.
	pub round_bits: u32,
}

impl Params {
	/// The parameters for a polynomial of `variables` variables at the level
	/// `level`, as `docs/proof.md` defines one, with codewords `2^log_rate`
	/// times as long as their messages.
	pub fn proven(variables: usize, log_rate: usize, level: u32) -> Self {
		assert!((1..=8).contains(&log_rate), "no such rate");
		assert!(level < 128, "more than the field has");
		let params = Self {
			variables,
			log_rate,
			arity: 4,
			last: 8,
			join: None,
			queries: 0,
			query_bits: 0,
			round_bits: level + 1,
		};
		params.with_query_bits(QUERY_BITS)
	}

	/// The same, with `bits` bits worked for before the queries are drawn,
	/// and as many queries as are then wanted: fewer for more work. For a
	/// proof whose size matters more than the time it takes to make.
	pub fn with_query_bits(mut self, bits: u32) -> Self {
		assert!((1..=8).contains(&self.log_rate), "no such rate");
		self.query_bits = bits.min(self.round_bits);
		let wanted = u64::from(self.round_bits - self.query_bits) * 1_000_000;
		let queries = wanted.div_ceil(QUERY_MICROBITS[self.log_rate - 1]);
		self.queries = queries.max(1) as usize;
		self
	}

	/// The same, with a second polynomial of `variables` variables to join.
	pub fn joined_by(mut self, variables: usize) -> Self {
		assert!(variables < self.variables, "one that's no smaller");
		self.join = Some(self.variables - variables);
		self
	}

	/// How many bits a challenge is to be worked for, when it may turn a
	/// word of `2^log_len` entries that's far from the code into one that's
	/// near, and may hide one false value besides.
	pub fn charge(&self, log_len: usize) -> u32 {
		(self.round_bits + log_len as u32 + 1).saturating_sub(128)
	}

	/// That something can be made with these parameters: if not, it's the
	/// caller's mistake.
	fn check(&self) {
		assert!(self.variables + self.log_rate < 64, "a word too long");
		assert!(self.log_rate >= 1, "a code that adds nothing");
		assert!(
			self.arity >= 1 && 1 << self.arity <= LEAF_MOST,
			"no such leaves"
		);
		assert!(self.queries >= 1, "no queries");
		assert!(self.query_bits <= 64, "more work than can be asked");
		if let Some(join) = self.join {
			assert!(0 < join && join < self.rounds(), "nowhere for one to join");
		}
	}

	/// Where a second polynomial joins, if one does: the round, and the tree
	/// in whose rounds it is, the last committed to before it. A leaf of
	/// that tree is folded as far as the round, to entries side by side of
	/// the word then, and the second's entries there are added to them.
	fn joined(&self) -> Option<(usize, usize)> {
		self.join.map(|join| (join, (join - 1) / self.arity))
	}

	/// How many rounds there are before what's left is sent.
	fn rounds(&self) -> usize {
		self.variables.saturating_sub(self.last)
	}

	/// How long the first word is, as a power of two.
	fn log_len(&self) -> usize {
		self.variables + self.log_rate
	}

	/// How many words are committed to: the first, then one before every
	/// `arity` rounds.
	fn trees(&self) -> usize {
		self.rounds().max(1).div_ceil(self.arity)
	}

	/// The round before which tree `tree`'s word is committed to.
	fn start(&self, tree: usize) -> usize {
		tree * self.arity
	}

	/// How many entries tree `tree`'s word has.
	fn word_len(&self, tree: usize) -> usize {
		1 << (self.log_len() - self.start(tree))
	}

	/// The round at which tree `tree`'s word gives way to the next committed
	/// to, or to what's sent.
	fn end(&self, tree: usize) -> usize {
		((tree + 1) * self.arity).min(self.rounds())
	}

	/// How many entries a leaf of tree `tree` has, as a power of two: one
	/// for each way the rounds it lasts for can go.
	fn leaf_log(&self, tree: usize) -> usize {
		self.end(tree) - self.start(tree)
	}

	/// How many leaves tree `tree` has, as a power of two.
	fn height(&self, tree: usize) -> usize {
		self.log_len() - self.end(tree)
	}

	/// How many of a query's lowest bits are cut off to give its leaf in
	/// tree `tree`.
	fn shift(&self, tree: usize) -> usize {
		self.end(tree) - self.end(0)
	}
}

/// The proof of what a committed polynomial is at a point.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Opening {
	/// For each round, what its line rises by.
	pub rounds: Vec<F>,
	/// The numbers found for the challenges worked for, in the order drawn.
	pub nonces: Vec<u64>,
	/// The roots of the words committed to after the first.
	pub roots: Vec<Hash>,
	/// What's left of the polynomial after the last round: its values.
	pub last: Vec<F>,
	/// For each tree, the entries of the leaves the queries come to: each
	/// leaf once, in the order of their places. In a tree after the first,
	/// an entry a leaf of the tree before folds to is left out: the
	/// verifier makes it.
	pub leaves: Vec<Vec<F>>,
	/// For each tree, what shows those leaves to be of it.
	pub paths: Vec<Vec<Hash>>,
	/// The entries of the word of the polynomial that joins, where the
	/// queries want them: as many side by side as a leaf of the tree it
	/// joins in has come to, each such run once, in the order of their
	/// places.
	pub joined: Vec<F>,
	/// What shows those entries to be of it.
	pub joined_path: Vec<Hash>,
}

impl Opening {
	/// An opening made with `params` of nothing: what's sent in its rounds
	/// all zeros, of the lengths it has, and no leaves. What stands in an
	/// opening's place where only its shape is wanted. Allocates: made once.
	pub fn shaped(params: &Params) -> Self {
		let mut opening = Self::with_room(params);
		opening.rounds.resize(params.rounds(), F::ZERO);
		opening.roots.resize(params.trees() - 1, [0; 32]);
		opening
			.last
			.resize(1 << (params.variables - params.rounds()), F::ZERO);
		opening
	}

	/// Room for an opening made with `params`, which then never grows: as
	/// much as the most an opening may be, however the queries fall.
	/// Allocates: made once.
	pub fn with_room(params: &Params) -> Self {
		params.check();
		let trees = params.trees();
		let queries = params.queries;
		// The most leaves of tree `t` the queries may come to: each its own.
		let places = |t: usize| queries.min(1 << params.height(t));
		let path = |t: usize| merkle::most_path(params.height(t), places(t));
		// A leaf of a tree after the first has an entry, at the least, that
		// a leaf of the tree before folds to, which isn't sent.
		let leaves = |t: usize| match t {
			0 => places(0) << params.leaf_log(0),
			_ => places(t) * ((1 << params.leaf_log(t)) - 1),
		};
		let (joined, joined_path) = match params.joined() {
			Some((join, tree)) => (places(tree) << (params.end(tree) - join), path(tree)),
			None => (0, 0),
		};
		Self {
			rounds: Vec::with_capacity(params.rounds()),
			nonces: Vec::with_capacity(params.rounds() + 2),
			roots: Vec::with_capacity(trees - 1),
			last: Vec::with_capacity(1 << (params.variables - params.rounds())),
			leaves: (0..trees)
				.map(|t| touch::room(leaves(t), F::ZERO))
				.collect(),
			paths: (0..trees).map(|t| touch::room(path(t), [0; 32])).collect(),
			joined: touch::room(joined, F::ZERO),
			joined_path: touch::room(joined_path, [0; 32]),
		}
	}

	/// Empties every part, keeping its room.
	fn clear(&mut self) {
		self.rounds.clear();
		self.nonces.clear();
		self.roots.clear();
		self.last.clear();
		self.leaves.iter_mut().for_each(Vec::clear);
		self.paths.iter_mut().for_each(Vec::clear);
		self.joined.clear();
		self.joined_path.clear();
	}

	/// How many bytes the opening is, each part written as it is: an
	/// element in 16 bytes, a number in 8, a hash in 32.
	pub fn size(&self) -> usize {
		let leaves: usize = self.leaves.iter().map(Vec::len).sum();
		let paths: usize = self.paths.iter().map(Vec::len).sum();
		let elements = self.rounds.len() + self.last.len() + leaves + self.joined.len();
		let hashes = self.roots.len() + paths + self.joined_path.len();
		F::BYTES * elements + 8 * self.nonces.len() + 32 * hashes
	}
}

/// A challenge, as its maker has it: worked for by `bits` bits, if any, with
/// the number found added to `nonces`.
pub(crate) fn drawn(transcript: &mut Transcript, bits: u32, nonces: &mut Vec<u64>) -> F {
	if bits == 0 {
		return transcript.challenge();
	}
	let (nonce, challenge) = transcript.grind(bits);
	nonces.push(nonce);
	challenge
}

/// A polynomial committed to for joining openings made with some
/// parameters, and for nothing else: its values, and the root of the tree
/// over its codeword in the code that starts where it joins, whose leaves
/// are as many entries as a leaf of the tree it joins in has come to by
/// then. Made once, for what it is: a circuit's fixed program. Neither the
/// codeword nor the tree is kept: they're made again as an opening is, in
/// the prover's room, so a prover of several such keeps the room once.
pub struct Joiner {
	params: Params,
	values: Vec<F>,
	root: Hash,
}

impl Joiner {
	/// Commits to the polynomial whose values on the cube are `values`, to
	/// join openings made with `params`. Allocates: made once.
	pub fn new(params: Params, values: &[F]) -> Self {
		params.check();
		let (join, tree) = params.joined().expect("nowhere for one to join");
		assert!(
			values.len() == 1 << (params.variables - join),
			"values of another length"
		);
		let log_len = params.log_len();
		let mut word = vec![F::ZERO; 1 << (log_len - join)];
		Code::new(log_len).encode_from(values, join, &mut word);
		let mut hashes = Tree::with_room(params.height(tree));
		hashes.build(&word, 1 << (params.end(tree) - join));
		Self {
			params,
			values: values.to_vec(),
			root: hashes.root(),
		}
	}

	/// The commitment: what's given, to be held to the polynomial.
	pub fn root(&self) -> Hash {
		self.root
	}
}

/// What the prover keeps of a commitment, to open it with: the polynomial,
/// the tree over its codeword, and room for the words committed to while
/// opening, with their trees. The room may be for commitments made with several
/// parameters ([`Prover::with_room`]), one at a time: each is made in the
/// room's beginning, of the length it is.
pub struct Prover {
	/// The parameters of the commitment last made, those the room is for,
	/// and the code of each length of word they have.
	params: Params,
	all: Vec<Params>,
	codes: Vec<Code>,
	/// The polynomial committed to, as it was given.
	values: Vec<F>,
	/// Room for as many entries as the polynomial has: a copy of the message
	/// in the codeword as it's made, a copy at a time; or the polynomial as
	/// the rounds fold it.
	room: Vec<F>,
	/// For each tree after the first, the word committed to: the codeword,
	/// in the code that starts at the round the tree does, of what the rounds
	/// before have folded the polynomial to ([`Code::encode_from`]), which
	/// is what the codeword folds to. The codeword itself isn't kept, but
	/// made a copy at a time in `room`: to build its tree, and again for the
	/// leaves the queries ask for. So is the codeword of what joins.
	words: Vec<Vec<F>>,
	challenges: Vec<F>,
	trees: Vec<Tree>,
	/// The tree over the codeword of what joins, if anything does: made as
	/// it's opened.
	joined_tree: Tree,
	/// A codeword committed to in a test, in place of the polynomial's.
	#[cfg(test)]
	given: Option<Vec<F>>,
	weights: Vec<F>,
	queries: Vec<usize>,
	places: Vec<usize>,
	made: Vec<usize>,
	scratch: Vec<usize>,
}

/// Builds `tree` over the codeword of `message` in the code `code` from
/// layer `layer` on, `leaf` entries to a leaf: a copy of the message at a
/// time, each made in `room`.
fn built(code: &Code, message: &[F], layer: usize, leaf: usize, room: &mut [F], tree: &mut Tree) {
	let copies = 1 << (code.log_len() - layer) >> message.len().trailing_zeros();
	tree.begin((copies * message.len()) / leaf);
	for copy in 0..copies {
		code.encode_part(message, layer, copy, room);
		tree.leaves(copy * message.len() / leaf, room, leaf);
	}
	tree.finish();
}

/// Into `out`, the entries of the leaves at `places` (which rise), `leaf`
/// entries each, of the codeword of `message` in the code `code` from layer
/// `layer` on: made again a copy at a time in `room`, of the copies a leaf
/// asked for is in.
fn leaves_of(
	code: &Code,
	message: &[F],
	layer: usize,
	(places, leaf): (&[usize], usize),
	room: &mut [F],
	out: &mut Vec<F>,
) {
	let mut made = None;
	for &place in places {
		let (copy, within) = (
			(place * leaf) / message.len(),
			(place * leaf) % message.len(),
		);
		if made != Some(copy) {
			code.encode_part(message, layer, copy, room);
			made = Some(copy);
		}
		out.extend_from_slice(&room[within..within + leaf]);
	}
}

/// The code of `codes` of words of `2^log_len` entries.
fn code_of(codes: &[Code], log_len: usize) -> &Code {
	let code = codes.iter().find(|code| code.log_len() == log_len);
	code.expect("room for the parameters")
}

impl Prover {
	/// Room for commitments made with `params`. Allocates: made once.
	pub fn new(params: Params) -> Self {
		Self::with_room(&[params])
	}

	/// Room for commitments made with any of `all`, one at a time: of the
	/// most each part of the room is for any of them. The first is the one
	/// commitments are made with until another is chosen
	/// ([`Prover::with`]). Allocates: made once.
	pub fn with_room(all: &[Params]) -> Self {
		let &params = all.first().expect("room for no commitment");
		all.iter().for_each(Params::check);
		let most = |of: &dyn Fn(&Params) -> usize| all.iter().map(of).max().unwrap_or(0);
		let trees = most(&Params::trees);
		// The most of tree `t`'s, of those that have it.
		let of_tree = |t: usize, of: &dyn Fn(&Params) -> usize| {
			most(&|p| if t < p.trees() { of(p) } else { 0 })
		};
		// The first word is made in `room`.
		let word = |t: usize| match t {
			0 => Vec::new(),
			_ => vec![F::ZERO; of_tree(t, &|p| p.word_len(t))],
		};
		let height = |t: usize| of_tree(t, &|p| p.height(t));
		let queries = most(&|p| p.queries);
		let joined_height = most(&|p| p.joined().map_or(0, |(_, tree)| p.height(tree)));
		let mut lens: Vec<usize> = all.iter().map(Params::log_len).collect();
		lens.sort_unstable();
		lens.dedup();
		Self {
			params,
			all: all.to_vec(),
			codes: lens.into_iter().map(Code::new).collect(),
			values: vec![F::ZERO; most(&|p| 1 << p.variables)],
			room: vec![F::ZERO; most(&|p| 1 << p.variables)],
			words: (0..trees).map(word).collect(),
			challenges: vec![F::ZERO; most(&Params::rounds)],
			trees: (0..trees).map(|t| Tree::with_room(height(t))).collect(),
			joined_tree: Tree::with_room(joined_height),
			#[cfg(test)]
			given: None,
			weights: vec![F::ZERO; most(&|p| 1 << p.variables.saturating_sub(1))],
			queries: Vec::with_capacity(queries),
			places: Vec::with_capacity(queries),
			made: Vec::with_capacity(queries),
			scratch: vec![0; queries],
		}
	}

	/// Has the commitments made from now be made with `params`: which the
	/// room must have been made for.
	pub fn with(&mut self, params: &Params) {
		assert!(self.all.contains(params), "parameters there's no room for");
		self.params = *params;
	}

	/// Commits to the polynomial whose values on the cube are `values`, and
	/// returns the root: what's given to be held to it.
	pub fn commit(&mut self, values: &[F]) -> Hash {
		assert!(
			values.len() == 1 << self.params.variables,
			"values of another length"
		);
		self.values[..values.len()].copy_from_slice(values);
		let p = self.params;
		let code = code_of(&self.codes, p.log_len());
		let room = &mut self.room[..values.len()];
		built(
			code,
			values,
			0,
			1 << p.leaf_log(0),
			room,
			&mut self.trees[0],
		);
		#[cfg(test)]
		{
			self.given = None;
		}
		self.trees[0].root()
	}

	/// Commits to `word` as if it were the codeword of the polynomial whose
	/// values are `values`, as a prover that isn't honest may: and opens it
	/// so, each word after it what the one before folds to.
	#[cfg(test)]
	fn commit_word(&mut self, values: &[F], word: Vec<F>) -> Hash {
		self.commit(values);
		self.trees[0].build(&word, 1 << self.params.leaf_log(0));
		self.given = Some(word);
		self.trees[0].root()
	}

	/// Proves, into `out`, what the committed polynomial is at `point`: and,
	/// if `joiner` is there, what its polynomial is at the point's last
	/// coordinates, as many as it has variables. Both roots, the point, and
	/// the values claimed are to be what the transcript already has: a value
	/// it hasn't could be chosen to suit the challenges. Spends the
	/// commitment.
	pub fn open(
		&mut self,
		point: &[F],
		joiner: Option<&Joiner>,
		transcript: &mut Transcript,
		out: &mut Opening,
	) {
		let p = self.params;
		assert!(point.len() == p.variables, "a point of another length");
		assert!(joiner.is_some() == p.join.is_some(), "one to join, or none");
		assert!(
			joiner.is_none_or(|joiner| joiner.params == p),
			"one to join made for other parameters"
		);
		let joining = p.joined().zip(joiner);
		let log_len = p.log_len();
		let code = code_of(&self.codes, log_len);
		if let Some(((join, tree), joiner)) = joining {
			let room = &mut self.room[..joiner.values.len()];
			let leaf = 1 << (p.end(tree) - join);
			built(
				code,
				&joiner.values,
				join,
				leaf,
				room,
				&mut self.joined_tree,
			);
		}
		out.clear();
		let mut len = 1 << p.variables;
		// The polynomial, to be folded round by round: what was given is kept
		// for the leaves the queries ask for.
		self.room[..len].copy_from_slice(&self.values[..len]);
		// The weights of the corners of the variables after the round's own,
		// as in a sumcheck under weights.
		if let Some(after) = point.get(1..) {
			eq_table(after, &mut self.weights[..len / 2]);
		}
		for round in 0..p.rounds() {
			if let Some(((join, _), joiner)) = joining
				&& join == round
			{
				// The second polynomial joins, its values to what's left of
				// the first's: and its word to the word, which is folded at
				// once from one committed word to the next, so it's added to
				// the next.
				let theta = drawn(transcript, p.charge(log_len - round), &mut out.nonces);
				par::chunks(&mut self.room[..len], 1, LEAST, |from, part| {
					for (value, more) in part.iter_mut().zip(&joiner.values[from..]) {
						*value += theta * *more;
					}
				});
			}
			if round % p.arity == 0 && round > 0 {
				// The codeword of what the polynomial is folded to, with what
				// joins in by now: what the word before folds to, as the code
				// folds, with what joins in added as it joins.
				let tree = round / p.arity;
				let word = &mut self.words[tree][..p.word_len(tree)];
				code.encode_from(&self.room[..len], round, word);
				#[cfg(test)]
				if let Some(given) = &self.given {
					let before = match tree {
						1 => &given[..],
						_ => &self.words[tree - 1][..p.word_len(tree - 1)],
					};
					let challenges = &self.challenges[p.start(tree - 1)..round];
					let mut folded = vec![F::ZERO; p.word_len(tree)];
					code.folded_by(before, p.start(tree - 1), challenges, &mut folded);
					self.words[tree][..folded.len()].copy_from_slice(&folded);
				}
				let word = &self.words[tree][..p.word_len(tree)];
				self.trees[tree].build(word, 1 << p.leaf_log(tree));
				let root = self.trees[tree].root();
				transcript.absorb(&root);
				out.roots.push(root);
			}
			// What the round's line rises by: over the corners of the
			// variables after, what the two values that differ in the round's
			// variable differ by.
			let half = len / 2;
			let (weights, values) = (&self.weights, &self.room);
			let parts = par::ranges(half, LEAST, |corners| {
				let rise = |sum: F, corner: usize| {
					sum + weights[corner] * (values[2 * corner] + values[2 * corner + 1])
				};
				corners.fold(F::ZERO, rise)
			});
			let rise = parts
				.as_slice()
				.iter()
				.fold(F::ZERO, |sum, &part| sum + part);
			transcript.absorb_elements(&[rise]);
			out.rounds.push(rise);
			let r = drawn(transcript, p.charge(log_len - round), &mut out.nonces);
			fold(&mut self.room[..len], r);
			self.challenges[round] = r;
			if half >= 2 {
				halve(&mut self.weights[..half], |_, out, pairs| {
					for (to, &[zero, one]) in out.iter_mut().zip(pairs.as_chunks::<2>().0) {
						*to = zero + one;
					}
				});
			}
			len = half;
		}
		out.last.extend_from_slice(&self.room[..len]);
		transcript.absorb_elements(&out.last);

		drawn(transcript, p.query_bits, &mut out.nonces);
		self.queries.clear();
		for _ in 0..p.queries {
			self.queries
				.push(transcript.index(p.height(0) as u32) as usize);
		}
		// The entries of a word that the leaves of the word before fold to:
		// the verifier makes them, and isn't sent them.
		self.made.clear();
		for tree in 0..p.trees() {
			self.places.clear();
			self.places
				.extend(self.queries.iter().map(|q| q >> p.shift(tree)));
			self.places.sort_unstable();
			self.places.dedup();
			let leaf = 1 << p.leaf_log(tree);
			if tree == 0 {
				// None of the first's is made: it's made again, as the leaves
				// asked for are in each copy.
				let values = &self.values[..1 << p.variables];
				let room = &mut self.room[..values.len()];
				leaves_of(
					code,
					values,
					0,
					(&self.places, leaf),
					room,
					&mut out.leaves[0],
				);
				#[cfg(test)]
				if let Some(given) = &self.given {
					out.leaves[0].clear();
					for &place in &self.places {
						out.leaves[0].extend_from_slice(&given[place * leaf..][..leaf]);
					}
				}
			} else {
				let word = &self.words[tree];
				let mut made = self.made.iter().peekable();
				for &place in &self.places {
					let entries = word.iter().enumerate().skip(place * leaf).take(leaf);
					for (entry, &value) in entries {
						if made.next_if(|&&at| at == entry).is_none() {
							out.leaves[tree].push(value);
						}
					}
				}
			}
			self.trees[tree].open(&self.places, &mut self.scratch, &mut out.paths[tree]);
			// A leaf folds to the entry, of the next word, at its own place.
			std::mem::swap(&mut self.made, &mut self.places);
		}
		// The second's entries that go with each leaf of the tree it joins
		// in: a leaf of its own tree.
		if let Some(((join, tree), joiner)) = joining {
			self.places.clear();
			self.places
				.extend(self.queries.iter().map(|q| q >> p.shift(tree)));
			self.places.sort_unstable();
			self.places.dedup();
			let leaf = 1 << (p.end(tree) - join);
			let room = &mut self.room[..joiner.values.len()];
			let asked = (&self.places[..], leaf);
			leaves_of(code, &joiner.values, join, asked, room, &mut out.joined);
			(self.joined_tree).open(&self.places, &mut self.scratch, &mut out.joined_path);
		}
	}
}

/// The number the tree of the polynomial that joins goes by, in what's
/// asked of an [`Opens`]: none of the opening's own.
pub const JOINER: usize = usize::MAX;

/// A tree whose leaves are to be shown, as the verifier asks for them.
pub struct Leaves<'a, R> {
	/// Which of the opening's trees it is: the first is 0, and the second
	/// polynomial's is [`JOINER`].
	pub tree: usize,
	pub root: &'a R,
	/// How many leaves it has, and how many entries a leaf, each as a power
	/// of two.
	pub height: usize,
	pub leaf: usize,
	/// How many of a query's lowest bits are cut off to give the place of
	/// its leaf in this tree.
	pub shift: usize,
}

/// What shows the leaves the queries of an opening come to, to a verifier
/// over the arithmetic `A`: there's one kind for each kind of arithmetic,
/// as there is of transcript ([`crate::alg`]).
pub trait Opens<A: Alg, S: Script<A>> {
	/// Into `out`, for each of `queries` in order, the entries of the leaf
	/// of `tree` it comes to, shown to be of the tree. In a tree after the
	/// first, `made` has for each query the entry the leaf of the tree
	/// before folded to: it's one of the leaf's, at the place the query's
	/// bits say, and the leaf is of the tree only with it there. `None` if
	/// they aren't shown.
	fn leaves(
		&mut self,
		alg: &mut A,
		tree: &Leaves<S::Root>,
		queries: &[S::Index],
		made: Option<&[A::V]>,
		out: &mut [A::V],
	) -> Option<()>;

	/// A query's place, less its `shift` lowest bits, as an element: its
	/// bits each at its power of `x`.
	fn place(&mut self, alg: &mut A, query: &S::Index, shift: usize) -> A::V;
}

/// The verifier's memory for checking openings made with some parameters,
/// over the arithmetic `A` and the transcript `S`. Made once.
pub struct Room<A: Alg, S: Script<A>> {
	code: Code,
	challenges: Vec<A::V>,
	roots: Vec<S::Root>,
	queries: Vec<S::Index>,
	made: Vec<A::V>,
	entries: Vec<A::V>,
	joined: Vec<A::V>,
	last: Vec<A::V>,
	message: Vec<A::V>,
	hats: Vec<A::V>,
}

impl<A: Alg, S: Script<A>> Room<A, S> {
	/// Room for checking openings made with `params`. Allocates: made once.
	pub fn new(params: &Params, alg: &mut A) -> Self {
		params.check();
		let mut values = |len: usize| (0..len).map(|_| alg.zero()).collect::<Vec<A::V>>();
		let left = 1 << (params.variables - params.rounds());
		let joined = params.joined().map_or(0, |(join, tree)| {
			params.queries << (params.end(tree) - join)
		});
		Self {
			code: Code::new(params.log_len()),
			challenges: values(params.rounds()),
			roots: Vec::with_capacity(params.trees()),
			queries: Vec::with_capacity(params.queries),
			made: values(params.queries),
			entries: values(params.queries << params.arity),
			joined: values(joined),
			last: values(left),
			message: values(left),
			hats: values(params.arity.max(params.variables - params.rounds())),
		}
	}
}

/// The polynomial `values` at `point`, folding `values` where they lie
/// ([`crate::multilinear::evaluate`]).
pub(crate) fn evaluate<A: Alg>(alg: &mut A, values: &mut [A::V], point: &[A::V]) -> A::V {
	let mut len = values.len();
	for coordinate in point {
		for corner in 0..len / 2 {
			// The line through the two values, at the coordinate: the first,
			// and what the two differ by as far along as that. One operation.
			let (zero, one) = (&values[2 * corner], &values[2 * corner + 1]);
			values[corner] = alg.fused(zero, one, F::ZERO, coordinate, zero);
		}
		len /= 2;
	}
	values[0].clone()
}

/// Checks an opening, that the polynomial committed to as `root` is `value`
/// at `point`: and, if `joiner` is there, that the polynomial committed to
/// as its root is its value at the point's last coordinates, as many as it
/// has variables. [`Verifier::verify`] is this over the field's arithmetic,
/// with the leaves as the opening has them. Written over any arithmetic,
/// its transcript, and what shows its leaves ([`crate::alg`]). `opening` is
/// read for what the prover sends in the rounds; its leaves are `opens`'s
/// to show. `None` if it isn't shown.
#[allow(clippy::too_many_arguments)]
pub fn check<A: Alg, S: Script<A>, O: Opens<A, S>>(
	alg: &mut A,
	script: &mut S,
	opens: &mut O,
	params: &Params,
	room: &mut Room<A, S>,
	root: &S::Root,
	joiner: Option<(&S::Root, &A::V)>,
	point: &[A::V],
	value: &A::V,
	opening: &Opening,
) -> Option<()> {
	params.check();
	assert!(point.len() == params.variables, "a point of another length");
	assert!(
		joiner.is_some() == params.join.is_some(),
		"one to join, or none"
	);
	let joining = params.joined().zip(joiner);
	let (rounds, trees) = (params.rounds(), params.trees());
	let left = 1 << (params.variables - rounds);
	let shaped = opening.rounds.len() == rounds
		&& opening.roots.len() == trees - 1
		&& opening.last.len() == left
		&& opening.leaves.len() == trees
		&& opening.paths.len() == trees;
	if !shaped {
		return None;
	}
	let mut nonces = opening.nonces.iter().copied();
	room.roots.clear();
	room.roots.push(root.clone());
	let mut claim = value.clone();
	let mut theta = alg.zero();
	for (round, (coordinate, rise)) in point.iter().zip(&opening.rounds).enumerate() {
		let bits = params.charge(params.log_len() - round);
		// The second's value joins the claim, under the challenge it joins
		// by: from here the sum is of the two added, under one weight.
		if let Some(((join, _), (_, joined))) = joining
			&& join == round
		{
			theta = script.ground(alg, bits, || nonces.next())?;
			claim = alg.add_mul(&claim, &theta, joined);
		}
		if round % params.arity == 0 && round > 0 {
			let root = script.root(alg, &opening.roots[round / params.arity - 1]);
			room.roots.push(root);
		}
		let [rise] = script.absorb_elements(alg, &[*rise]);
		let r = script.ground(alg, bits, || nonces.next())?;
		// The line starts where the claim makes it: at the claim, less what
		// it rises by as far as the point's coordinate. So at the challenge
		// it's the claim and the rise from the one to the other.
		let along = alg.add(coordinate, &r);
		claim = alg.add_mul(&claim, &along, &rise);
		room.challenges[round] = r;
	}
	script.absorb_into(alg, &opening.last, &mut room.last);
	room.message.clone_from_slice(&room.last);
	let at = evaluate(alg, &mut room.message, &point[rounds..]);
	alg.same(&at, &claim)?;
	script.ground(alg, params.query_bits, || nonces.next())?;
	if nonces.next().is_some() {
		return None;
	}

	// Tree by tree, from the first word down: the leaves the queries come
	// to are of the tree, and each folds to an entry of the next word, whose
	// leaf is then shown with it.
	room.queries.clear();
	for _ in 0..params.queries {
		room.queries
			.push(script.index(alg, params.height(0) as u32));
	}
	let code = &room.code;
	// A place in a word that's been folded is, in the word as it first was,
	// so many bits further up: as an element, so many powers of `x`.
	let up = |alg: &mut A, opens: &mut O, query: &S::Index, shift: usize, layer: usize| {
		let place = opens.place(alg, query, shift);
		alg.scale(&place, F(1 << layer))
	};
	for tree in 0..trees {
		let (from, to) = (params.start(tree), params.end(tree));
		let leaves = Leaves {
			tree,
			root: &room.roots[tree],
			height: params.height(tree),
			leaf: to - from,
			shift: params.shift(tree),
		};
		let leaf = 1 << leaves.leaf;
		let entries = &mut room.entries[..params.queries * leaf];
		let made = (tree > 0).then_some(&room.made[..]);
		opens.leaves(alg, &leaves, &room.queries, made, entries)?;
		// If the second polynomial joins in this tree's rounds, each query
		// has the entries of its word that go with the leaf: as many as the
		// leaf has come to when it joins.
		let joins = joining.filter(|((_, joins_in), _)| *joins_in == tree);
		let joined = match joins {
			Some(((join, _), (root, _))) => {
				let leaves = Leaves {
					tree: JOINER,
					root,
					height: leaves.height,
					leaf: to - join,
					shift: leaves.shift,
				};
				let joined = &mut room.joined[..params.queries << leaves.leaf];
				opens.leaves(alg, &leaves, &room.queries, None, joined)?;
				Some((join, &*joined))
			}
			None => None,
		};
		for (at, query) in room.queries.iter().enumerate() {
			let y = up(alg, opens, query, leaves.shift, to);
			let run = &mut entries[at * leaf..(at + 1) * leaf];
			let hats = &mut room.hats;
			room.made[at] = match joined {
				// Folded as far as where it joins; the second's entries added,
				// each under the challenge; and the sum folded the rest of the
				// way.
				Some((join, joined)) => {
					let before = &room.challenges[from..join];
					let left = code.fold_runs(alg, from, &y, run, before, hats);
					let joined = &joined[at * left..(at + 1) * left];
					for (value, more) in run[..left].iter_mut().zip(joined) {
						*value = alg.add_mul(value, &theta, more);
					}
					let after = &room.challenges[join..to];
					match after.is_empty() {
						true => run[0].clone(),
						false => code.fold_run(alg, join, &y, &mut run[..left], after, hats),
					}
				}
				None => {
					let challenges = &room.challenges[from..to];
					code.fold_run(alg, from, &y, run, challenges, hats)
				}
			};
		}
	}
	// And what the last leaves fold to is in the codeword of what was sent:
	// the polynomial sent, at each query's place.
	let shift = rounds - params.end(0);
	for (query, made) in room.queries.iter().zip(&room.made) {
		let y = up(alg, opens, query, shift, rounds);
		room.message.clone_from_slice(&room.last);
		let sent = code.entry_at(alg, rounds, &y, &mut room.message, &mut room.hats);
		alg.same(&sent, made)?;
	}
	Some(())
}

/// The leaves of an opening as it's sent: each tree's together, with what
/// their ways up share left out. With the memory to put them back together:
/// after a tree's leaves are shown, `places` has where each is, rising and
/// each once, and `whole` their entries, in that order.
pub(crate) struct Shown<'a> {
	pub(crate) opening: &'a Opening,
	pub(crate) places: &'a mut Vec<usize>,
	pub(crate) made: &'a mut Vec<(usize, F)>,
	pub(crate) whole: &'a mut Vec<F>,
	pub(crate) hashes: &'a mut Vec<(usize, Hash)>,
}

impl Opens<Field, Transcript> for Shown<'_> {
	fn leaves(
		&mut self,
		_: &mut Field,
		tree: &Leaves<Hash>,
		queries: &[u64],
		made: Option<&[F]>,
		out: &mut [F],
	) -> Option<()> {
		let leaf = 1usize << tree.leaf;
		let place = |query: u64| (query >> tree.shift) as usize;
		self.places.clear();
		self.places.extend(queries.iter().map(|&q| place(q)));
		self.places.sort_unstable();
		self.places.dedup();
		// The entries that were made, each with its place in the word: the
		// place of the leaf before, which is the query's with fewer bits cut
		// off.
		self.made.clear();
		if let Some(made) = made {
			let before = |query: u64| (query >> (tree.shift - tree.leaf)) as usize;
			self.made
				.extend(queries.iter().map(|&q| before(q)).zip(made.iter().copied()));
			self.made.sort_unstable_by_key(|&(entry, _)| entry);
			self.made.dedup_by_key(|&mut (entry, _)| entry);
		}
		let (given, path) = match tree.tree {
			JOINER => (&self.opening.joined, &self.opening.joined_path),
			at => (&self.opening.leaves[at], &self.opening.paths[at]),
		};
		if given.len() + self.made.len() != self.places.len() * leaf {
			return None;
		}
		let mut given = given.iter().copied();
		let mut known = self.made.iter().copied().peekable();
		self.whole.clear();
		for place in self.places.iter() {
			for entry in place * leaf..(place + 1) * leaf {
				let made = known.next_if(|&(at, _)| at == entry);
				self.whole.push(match made {
					Some((_, value)) => value,
					None => given.next()?,
				});
			}
		}
		self.hashes.clear();
		let whole = self.whole.chunks_exact(leaf).map(merkle::leaf);
		self.hashes.extend(self.places.iter().copied().zip(whole));
		if !merkle::verify(tree.root, tree.height, self.hashes, path) {
			return None;
		}
		for (at, &query) in queries.iter().enumerate() {
			let found = self.places.binary_search(&place(query)).ok()?;
			out[at * leaf..(at + 1) * leaf]
				.copy_from_slice(&self.whole[found * leaf..(found + 1) * leaf]);
		}
		Some(())
	}

	fn place(&mut self, _: &mut Field, query: &u64, shift: usize) -> F {
		F(u128::from(*query >> shift))
	}
}

/// What checks openings made with some parameters, over the field: its
/// memory, made once.
pub struct Verifier {
	params: Params,
	room: Room<Field, Transcript>,
	places: Vec<usize>,
	made: Vec<(usize, F)>,
	whole: Vec<F>,
	hashes: Vec<(usize, Hash)>,
}

impl Verifier {
	/// Room for checking openings made with `params`. Allocates: made once.
	pub fn new(params: Params) -> Self {
		let queries = params.queries;
		Self {
			params,
			room: Room::new(&params, &mut Field),
			places: Vec::with_capacity(queries),
			made: Vec::with_capacity(queries),
			whole: Vec::with_capacity(queries << params.arity),
			hashes: Vec::with_capacity(queries),
		}
	}

	/// Whether `opening` shows the polynomial committed to as `root` to be
	/// `value` at `point`: and, if `joiner` is there, the polynomial
	/// committed to as its root to be its value at the point's last
	/// coordinates. The roots, the point and the values are to be what the
	/// transcript already has. Nothing an opening holds makes this fail
	/// other than by saying no.
	pub fn verify(
		&mut self,
		root: &Hash,
		joiner: Option<(&Hash, F)>,
		point: &[F],
		value: F,
		opening: &Opening,
		transcript: &mut Transcript,
	) -> bool {
		// What's asked for is all an opening may hold.
		let joined = opening.joined.is_empty() && opening.joined_path.is_empty();
		if self.params.join.is_none() && !joined {
			return false;
		}
		let joiner = joiner.as_ref().map(|(root, value)| (*root, value));
		let shown = &mut Shown {
			opening,
			places: &mut self.places,
			made: &mut self.made,
			whole: &mut self.whole,
			hashes: &mut self.hashes,
		};
		let params = &self.params;
		check(
			&mut Field,
			transcript,
			shown,
			params,
			&mut self.room,
			root,
			joiner,
			point,
			&value,
			opening,
		)
		.is_some()
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::field::some_elements;
	use crate::multilinear;
	use crate::test_support::allocations_during;

	/// Parameters for a test: small, and with no work asked.
	fn small(variables: usize, log_rate: usize, arity: usize, last: usize) -> Params {
		Params {
			variables,
			log_rate,
			arity,
			last,
			join: None,
			queries: 12,
			query_bits: 0,
			round_bits: 0,
		}
	}

	fn value_at(values: &[F], point: &[F]) -> F {
		multilinear::evaluate(values, point, &mut vec![F::ZERO; values.len() / 2 + 1])
	}

	/// What's absorbed before an opening: the claims.
	fn claimed(value: F, joined: Option<F>) -> Transcript {
		let mut transcript = Transcript::new(b"opening");
		transcript.absorb_elements(&[value]);
		if let Some(joined) = joined {
			transcript.absorb_elements(&[joined]);
		}
		transcript
	}

	/// What a test opens: a polynomial, committed to, perhaps one that joins
	/// it, a point, and what each is there.
	/// The codeword of the polynomial whose values are `values`, with the
	/// parameters `params`.
	fn encode(values: &[F], params: &Params) -> Vec<F> {
		let mut word = vec![F::ZERO; params.word_len(0)];
		Code::new(params.log_len()).encode(values, &mut word);
		word
	}

	struct Case {
		params: Params,
		values: Vec<F>,
		prover: Prover,
		root: Hash,
		joiner: Option<Joiner>,
		point: Vec<F>,
		value: F,
		joined: Option<F>,
	}

	impl Case {
		fn new(params: Params, seed: u64) -> Self {
			let values = some_elements(seed, 1 << params.variables);
			let point = some_elements(seed ^ 0x55, params.variables);
			let value = value_at(&values, &point);
			let mut prover = Prover::new(params);
			let root = prover.commit(&values);
			let (mut joiner, mut joined) = (None, None);
			if let Some(join) = params.join {
				let values = some_elements(seed ^ 0xaa, 1 << (params.variables - join));
				joined = Some(value_at(&values, &point[join..]));
				joiner = Some(Joiner::new(params, &values));
			}
			Self {
				params,
				values,
				prover,
				root,
				joiner,
				point,
				value,
				joined,
			}
		}

		/// The opening, and the transcript as it leaves it.
		fn open(&mut self) -> (Opening, Transcript) {
			let mut transcript = claimed(self.value, self.joined);
			let mut opening = Opening::with_room(&self.params);
			let joiner = self.joiner.as_ref();
			self.prover
				.open(&self.point, joiner, &mut transcript, &mut opening);
			// It's spent: committed again, for the next.
			self.prover.commit(&self.values);
			(opening, transcript)
		}

		/// Whether `opening` is taken for the claims `value` and `joined`,
		/// and the transcript as it leaves it.
		fn verified(&self, opening: &Opening, value: F, joined: Option<F>) -> (bool, Transcript) {
			let mut transcript = claimed(value, joined);
			let root = self.joiner.as_ref().map(Joiner::root);
			let joiner = root.as_ref().zip(joined);
			let mut verifier = Verifier::new(self.params);
			let point = &self.point;
			let held = verifier.verify(&self.root, joiner, point, value, opening, &mut transcript);
			(held, transcript)
		}

		/// Whether `opening` is taken for the claim `value`, with what's
		/// true of the second.
		fn takes(&self, opening: &Opening, value: F) -> bool {
			self.verified(opening, value, self.joined).0
		}

		/// Whether `opening` is taken for what's true.
		fn holds(&self, opening: &Opening) -> bool {
			self.takes(opening, self.value)
		}
	}

	#[test]
	fn the_number_of_queries() {
		// What the reference prototype came to, at its level and rate: 155
		// are 105.1 bits, and 20 are worked for.
		let params = Params::proven(24, 2, 124);
		assert_eq!(
			(params.queries, params.query_bits, params.round_bits),
			(155, 20, 125)
		);
		assert_eq!((params.arity, params.last), (4, 8));
		let bits = 155 * QUERY_MICROBITS[1] + 20_000_000;
		assert!((125_000_000..125_000_000 + QUERY_MICROBITS[1]).contains(&bits));
		// A lower rate asks fewer, a higher level more.
		assert_eq!(Params::proven(24, 3, 124).queries, 127);
		assert_eq!(Params::proven(24, 1, 124).queries, 253);
		assert_eq!(Params::proven(24, 2, 126).queries, 158);
		// More work before the queries, and fewer of them.
		let published = params.with_query_bits(24);
		assert_eq!((published.queries, published.query_bits), (149, 24));
		assert_eq!(params.with_query_bits(0).queries, 185);
		// A level so low that work alone meets it still asks one.
		let low = Params::proven(4, 2, 10);
		assert_eq!((low.queries, low.query_bits), (1, 11));
		assert_eq!(QUERY_BITS, 20);
	}

	#[test]
	fn what_a_query_is_worth() {
		for (i, &microbits) in QUERY_MICROBITS.iter().enumerate() {
			let rate = 0.5f64.powi(i as i32 + 1);
			let worth = 1.0 - (1.0 + rate).log2();
			assert_eq!(microbits, (worth * 1e6).floor() as u64, "rate 2^-{}", i + 1);
		}
	}

	#[test]
	fn the_charge_for_folding() {
		// A challenge has one chance in `2^128` for each entry of the word
		// and one more: at the prototype's level a word of `2^26` entries is
		// 24 bits short, and one of four entries none.
		let params = Params::proven(24, 2, 124);
		assert_eq!(params.charge(26), 24);
		assert_eq!(params.charge(3), 1);
		assert_eq!(params.charge(2), 0);
		assert_eq!(params.charge(0), 0);
		assert_eq!(small(4, 1, 2, 0).charge(40), 0);
	}

	#[test]
	fn where_words_are_committed_to() {
		// Every few rounds, until what's left is sent.
		let params = Params::proven(24, 2, 124);
		assert_eq!(
			(params.log_len(), params.rounds(), params.trees()),
			(26, 16, 4)
		);
		let starts: Vec<usize> = (0..4).map(|t| params.start(t)).collect();
		assert_eq!(starts, [0, 4, 8, 12]);
		let leaves: Vec<usize> = (0..4).map(|t| params.leaf_log(t)).collect();
		assert_eq!(leaves, [4, 4, 4, 4]);
		let heights: Vec<usize> = (0..4).map(|t| params.height(t)).collect();
		assert_eq!(heights, [22, 18, 14, 10]);
		// A query's leaf, tree by tree, is its place less the bits each fold
		// takes.
		let places: Vec<usize> = (0..4).map(|t| 0x2abcde >> params.shift(t)).collect();
		assert_eq!(places, [0x2abcde, 0x2abcd, 0x2abc, 0x2ab]);

		// Rounds that aren't a whole number of arities: the last leaves are
		// smaller.
		let params = small(9, 1, 4, 3);
		assert_eq!((params.rounds(), params.trees()), (6, 2));
		assert_eq!((params.leaf_log(0), params.leaf_log(1)), (4, 2));
		// With nothing to fold, there's the one tree, of single entries.
		let params = small(3, 2, 4, 8);
		assert_eq!((params.rounds(), params.trees()), (0, 1));
		assert_eq!((params.leaf_log(0), params.height(0)), (0, 5));
	}

	#[test]
	fn openings_of_every_shape_hold() {
		// Polynomials of every size, cut every way.
		let mut seed = 0;
		for variables in 0..9 {
			for (log_rate, arity, last) in [(1, 1, 0), (2, 2, 1), (1, 3, 2), (2, 4, 3), (3, 4, 8)] {
				seed += 1;
				let mut case = Case::new(small(variables, log_rate, arity, last), seed);
				let (opening, prover) = case.open();
				assert!(case.holds(&opening), "{:?}", case.params);
				assert_eq!(opening.rounds.len(), variables.saturating_sub(last));
				assert_eq!(opening.last.len(), 1 << variables.min(last));
				assert!(opening.nonces.is_empty());
				// The verifier takes the same steps.
				let (held, transcript) = case.verified(&opening, case.value, None);
				assert!(held);
				assert_eq!(transcript, prover);
				// And it's of that value and no other.
				assert!(!case.takes(&opening, case.value + F::ONE));
			}
		}
	}

	#[test]
	fn on_threads_openings_hold() {
		// A polynomial long enough for every part of committing and opening
		// to be divided among the threads, with work asked for.
		crate::par::tests::started();
		let mut params = small(15, 1, 4, 3);
		params.round_bits = 113;
		params.query_bits = 4;
		let mut case = Case::new(params, 41);
		let (opening, _) = case.open();
		assert!(case.holds(&opening));
		assert!(!case.takes(&opening, case.value + F::ONE));
		assert!(!opening.nonces.is_empty());
	}

	#[test]
	fn a_second_polynomial_joins() {
		// Of every size that can join, in trees of every shape: inside a
		// tree's rounds, where a word is committed to, and in the last tree.
		let mut seed = 100;
		for (variables, arity, last) in [(6, 2, 1), (8, 4, 2), (9, 3, 0), (7, 1, 3), (10, 4, 1)] {
			for join in 1..variables - last {
				seed += 1;
				let params = small(variables, 1, arity, last).joined_by(variables - join);
				let mut case = Case::new(params, seed);
				let (opening, prover) = case.open();
				let (held, verifier) = case.verified(&opening, case.value, case.joined);
				assert!(held, "{params:?}");
				assert_eq!(prover, verifier);
				assert!(!opening.joined.is_empty());
				// Neither value can be another.
				let (value, joined) = (case.value, case.joined.unwrap());
				let takes = |value, joined| case.verified(&opening, value, Some(joined)).0;
				assert!(!takes(value + F::ONE, joined));
				assert!(!takes(value, joined + F::ONE));
				// Nor the two be off in ways an honest sum would hide: the
				// challenge is drawn after both are said.
				assert!(!takes(value + F::ONE, joined + F::ONE));
				assert!(!takes(value + F(2), joined + F::ONE));
			}
		}
	}

	#[test]
	fn on_threads_a_second_polynomial_joins() {
		// Long enough for the second's values, and its word folded to the
		// next committed, to be divided among the threads.
		crate::par::tests::started();
		let params = small(15, 1, 4, 3).joined_by(14);
		let mut case = Case::new(params, 42);
		let (opening, _) = case.open();
		assert!(case.holds(&opening));
		let joined = case.joined.unwrap() + F::ONE;
		assert!(!case.verified(&opening, case.value, Some(joined)).0);
	}

	#[test]
	fn what_joins_is_of_the_code_where_it_joins() {
		// A codeword of the code the first word is in when it's been folded
		// as often as it then has: so the sum is one, of the polynomials'
		// sum.
		let params = small(6, 1, 2, 1).joined_by(4);
		let case = Case::new(params, 14);
		let joiner = case.joiner.as_ref().unwrap();
		let code = Code::new(7);
		let mut word = encode(&case.values, &params);
		let mut values = case.values.clone();
		let (mut len, mut left) = (word.len(), values.len());
		for (round, r) in some_elements(15, 2).into_iter().enumerate() {
			len = code.fold(&mut word[..len], round, r).len();
			multilinear::fold(&mut values[..left], r);
			left /= 2;
		}
		let mut joined = vec![F::ZERO; len];
		code.encode_from(&joiner.values, 2, &mut joined);
		let theta = F(77);
		let add = |a: &[F], b: &[F]| -> Vec<F> {
			a.iter().zip(b).map(|(a, b)| *a + theta * *b).collect()
		};
		let sum = add(&word[..len], &joined);
		let mut encoded = vec![F::ZERO; len];
		code.encode_from(&add(&values[..left], &joiner.values), 2, &mut encoded);
		assert_eq!(sum, encoded);
		// Its leaves are as many entries as a leaf of the first tree has come
		// to when it joins: here, one.
		let mut tree = Tree::with_room(params.height(0));
		tree.build(&joined, 1);
		assert_eq!(joiner.root(), tree.root());
	}

	#[test]
	fn nothing_of_what_joins_can_be_changed() {
		let mut case = Case::new(small(8, 1, 3, 2).joined_by(6), 16);
		let (opening, _) = case.open();
		assert!(case.holds(&opening));
		for at in 0..opening.joined.len() {
			let mut altered = opening.clone();
			altered.joined[at] += F::ONE;
			assert!(!case.holds(&altered), "entry {at}");
		}
		for at in 0..opening.joined_path.len() {
			let mut altered = opening.clone();
			altered.joined_path[at][5] ^= 2;
			assert!(!case.holds(&altered), "hash {at}");
		}
		let mut fewer = opening.clone();
		fewer.joined.pop();
		assert!(!case.holds(&fewer));
		// Nor can another polynomial join for it: one that's opened is held
		// to its own root, and to no other.
		let second = some_elements(99, 1 << 6);
		let other = Joiner::new(case.params, &second);
		let joined = value_at(&second, &case.point[2..]);
		let mut transcript = claimed(case.value, Some(joined));
		let mut theirs = Opening::with_room(&case.params);
		case.prover
			.open(&case.point, Some(&other), &mut transcript, &mut theirs);
		assert!(!case.verified(&theirs, case.value, Some(joined)).0);
		let mut verifier = Verifier::new(case.params);
		let mut transcript = claimed(case.value, Some(joined));
		let joiner = Some((&other.root(), joined));
		let point = &case.point;
		assert!(verifier.verify(
			&case.root,
			joiner,
			point,
			case.value,
			&theirs,
			&mut transcript
		));
		// And an opening with nothing to join holds nothing of one.
		let mut alone = Case::new(small(8, 1, 3, 2), 18);
		let (mut opening, _) = alone.open();
		assert!(alone.holds(&opening));
		opening.joined.push(F::ONE);
		assert!(!alone.holds(&opening));
		opening.joined.clear();
		opening.joined_path.push([0; 32]);
		assert!(!alone.holds(&opening));
	}

	#[test]
	fn work_is_asked_for_where_it_joins() {
		let mut params = small(7, 2, 2, 2).joined_by(4);
		params.round_bits = 123;
		params.query_bits = 6;
		let mut case = Case::new(params, 19);
		let (opening, _) = case.open();
		assert!(case.holds(&opening));
		// One for each round, one where it joins, and one for the queries.
		assert_eq!(opening.nonces.len(), 5 + 1 + 1);
		for at in 0..opening.nonces.len() {
			let mut altered = opening.clone();
			altered.nonces[at] ^= 1 << 41;
			assert!(!case.holds(&altered), "nonce {at}");
		}
	}

	#[test]
	fn made_entries_are_not_sent() {
		// A leaf of a tree after the first is sent without the entry a leaf
		// of the tree before folds to: one entry fewer for each of those.
		let params = small(9, 1, 3, 2);
		let mut case = Case::new(params, 3);
		let (opening, _) = case.open();
		assert!(case.holds(&opening));
		// How many leaves a tree had opened is how many entries the next
		// word had made: counted here from what was sent.
		let mut before = opening.leaves[0].len() >> params.leaf_log(0);
		for (tree, sent) in opening.leaves.iter().enumerate().skip(1) {
			let leaf = 1usize << params.leaf_log(tree);
			let leaves = (sent.len() + before).div_ceil(leaf);
			assert_eq!(leaves * leaf, sent.len() + before, "tree {tree}");
			assert!(leaves <= before);
			before = leaves;
		}
	}

	#[test]
	fn work_is_asked_for_every_challenge() {
		let mut params = small(7, 2, 2, 2);
		params.round_bits = 123;
		params.query_bits = 6;
		let mut case = Case::new(params, 7);
		let (opening, _) = case.open();
		assert!(case.holds(&opening));
		// A number for each round whose word is long enough to want one, and
		// for the queries.
		let charged = |round: usize| params.charge(9 - round) > 0;
		let rounds = (0..5).filter(|&round| charged(round)).count();
		assert_eq!((rounds, charged(3)), (5, true));
		assert_eq!(opening.nonces.len(), rounds + 1);
		// No number can be another, be left out, or be one too many.
		for at in 0..opening.nonces.len() {
			let mut altered = opening.clone();
			altered.nonces[at] ^= 1 << 40;
			assert!(!case.holds(&altered), "nonce {at}");
			let mut without = opening.clone();
			without.nonces.remove(at);
			assert!(!case.holds(&without), "nonce {at}");
		}
		let mut more = opening.clone();
		more.nonces.push(0);
		assert!(!case.holds(&more));
	}

	#[test]
	fn nothing_of_an_opening_can_be_changed() {
		let mut case = Case::new(small(8, 1, 3, 2), 9);
		let (opening, _) = case.open();
		assert!(case.holds(&opening));
		let refused = |what: &str, alter: &dyn Fn(&mut Opening)| {
			let mut altered = opening.clone();
			alter(&mut altered);
			assert!(!case.holds(&altered), "{what}");
		};
		for at in 0..opening.rounds.len() {
			refused("a round", &|o| o.rounds[at] += F::ONE);
		}
		for at in 0..opening.roots.len() {
			refused("a root", &|o| o.roots[at][0] ^= 1);
		}
		for at in 0..opening.last.len() {
			refused("a value sent", &|o| o.last[at] += F::ONE);
		}
		for tree in 0..opening.leaves.len() {
			for at in 0..opening.leaves[tree].len() {
				refused("an entry", &|o| o.leaves[tree][at] += F::ONE);
			}
			for at in 0..opening.paths[tree].len() {
				refused("a hash", &|o| o.paths[tree][at][3] ^= 4);
			}
		}
		// Nor can it be for another point, or another commitment.
		let mut other = Case::new(small(8, 1, 3, 2), 9);
		other.point[3] += F::ONE;
		assert!(!other.holds(&opening));
		let other = Case::new(small(8, 1, 3, 2), 10);
		assert!(!other.takes(&opening, case.value));
	}

	#[test]
	fn an_opening_of_another_shape_is_refused() {
		// And not otherwise objected to.
		let mut case = Case::new(small(8, 1, 3, 2), 11);
		let (opening, _) = case.open();
		let refused = |what: &str, alter: &dyn Fn(&mut Opening)| {
			let mut altered = opening.clone();
			alter(&mut altered);
			assert!(!case.holds(&altered), "{what}");
		};
		refused("no rounds", &|o| o.rounds.clear());
		refused("a round fewer", &|o| {
			o.rounds.pop();
		});
		refused("a round more", &|o| o.rounds.push(F::ONE));
		refused("a root fewer", &|o| {
			o.roots.pop();
		});
		refused("a root more", &|o| o.roots.push([0; 32]));
		refused("fewer values", &|o| o.last.truncate(1));
		refused("more values", &|o| o.last.extend([F::ONE; 4]));
		refused("no values", &|o| o.last.clear());
		refused("a tree fewer", &|o| {
			o.leaves.pop();
		});
		refused("a tree more", &|o| o.leaves.push(Vec::new()));
		refused("paths fewer", &|o| {
			o.paths.pop();
		});
		refused("paths more", &|o| o.paths.push(Vec::new()));
		refused("an entry fewer", &|o| {
			o.leaves[0].pop();
		});
		refused("a leaf more", &|o| o.leaves[1].extend([F::ONE; 8]));
		refused("no leaves", &|o| o.leaves[0].clear());
		refused("a hash fewer", &|o| {
			o.paths[0].pop();
		});
		refused("a hash more", &|o| o.paths[1].push([0; 32]));
		refused("nothing", &|o| *o = Opening::default());
	}

	#[test]
	fn a_word_that_is_not_a_codeword_is_caught() {
		// One far from every codeword, however its maker goes on from it:
		// here it opens the word as if it were what it should be.
		let mut params = small(8, 2, 2, 2);
		params.queries = 40;
		let mut case = Case::new(params, 12);
		let mut word = encode(&case.values, &params);
		for entry in word.iter_mut().step_by(2) {
			*entry += F::ONE;
		}
		case.root = case.prover.commit_word(&case.values, word);
		let mut transcript = claimed(case.value, None);
		let mut opening = Opening::with_room(&params);
		case.prover
			.open(&case.point, None, &mut transcript, &mut opening);
		assert!(!case.holds(&opening));

		// One that's a codeword of another polynomial is opened as that
		// one's, and at the point it's another value.
		let mut case = Case::new(params, 12);
		let other = Case::new(params, 13);
		let word = encode(&other.values, &params);
		case.root = case.prover.commit_word(&case.values, word);
		let mut transcript = claimed(case.value, None);
		let mut opening = Opening::with_room(&params);
		case.prover
			.open(&case.point, None, &mut transcript, &mut opening);
		assert!(!case.holds(&opening));
	}

	#[test]
	fn the_size_of_an_opening() {
		let opening = Opening {
			rounds: vec![F::ONE; 3],
			nonces: vec![0; 2],
			roots: vec![[0; 32]; 1],
			last: vec![F::ONE; 4],
			leaves: vec![vec![F::ONE; 8], vec![F::ONE; 2]],
			paths: vec![vec![[0; 32]; 5], vec![]],
			joined: vec![F::ONE; 4],
			joined_path: vec![[0; 32]; 3],
		};
		assert_eq!(opening.size(), 16 * 21 + 8 * 2 + 32 * 9);
		assert_eq!(Opening::default().size(), 0);
	}

	#[test]
	fn nothing_allocates() {
		// After the room is taken: committing, opening and checking.
		let mut params = small(9, 2, 3, 2).joined_by(5);
		params.round_bits = 120;
		params.query_bits = 3;
		let values = some_elements(20, 1 << 9);
		let point = some_elements(21, 9);
		let value = value_at(&values, &point);
		let second = some_elements(22, 1 << 5);
		let joined = value_at(&second, &point[4..]);
		let mut prover = Prover::new(params);
		let joiner = Joiner::new(params, &second);
		let mut verifier = Verifier::new(params);
		let mut opening = Opening::with_room(&params);
		let mut held = false;
		// Twice, into the same room: what the first left is gone.
		let n = allocations_during(|| {
			for _ in 0..2 {
				let root = prover.commit(&values);
				let mut transcript = Transcript::new(b"opening");
				prover.open(&point, Some(&joiner), &mut transcript, &mut opening);
				let mut transcript = Transcript::new(b"opening");
				let joiner = Some((&joiner.root(), joined));
				held = verifier.verify(&root, joiner, &point, value, &opening, &mut transcript);
			}
		});
		assert_eq!(n, 0);
		assert!(held);
	}

	#[test]
	fn a_room_for_several_parameters() {
		// One room, for commitments made with any of three sets of
		// parameters, one after another: each opening as a room of its own
		// makes it, and nothing allocated.
		let all = [
			small(9, 2, 3, 2).joined_by(5),
			small(6, 1, 2, 1),
			small(10, 1, 4, 3),
		];
		let opened = |params: &Params, prover: &mut Prover, opening: &mut Opening| {
			let values = some_elements(params.variables as u64, 1 << params.variables);
			let point = some_elements(7, params.variables);
			let second = params.join.map(|join| {
				let values = some_elements(8, 1 << (params.variables - join));
				Joiner::new(*params, &values)
			});
			let root = prover.commit(&values);
			let mut transcript = Transcript::new(b"opening");
			prover.open(&point, second.as_ref(), &mut transcript, opening);
			(root, transcript)
		};
		let mut alone: Vec<(Hash, Opening)> = Vec::new();
		for params in &all {
			let mut opening = Opening::with_room(params);
			let (root, _) = opened(params, &mut Prover::new(*params), &mut opening);
			alone.push((root, opening));
		}
		let mut prover = Prover::with_room(&all);
		let mut openings: Vec<Opening> = all.iter().map(Opening::with_room).collect();
		for at in [2, 0, 1, 2, 1, 0] {
			prover.with(&all[at]);
			let (root, _) = opened(&all[at], &mut prover, &mut openings[at]);
			assert_eq!((root, &openings[at]), (alone[at].0, &alone[at].1));
		}
		// Once each is made: nothing allocates.
		let values = some_elements(3, 1 << 6);
		let point = some_elements(4, 6);
		let n = allocations_during(|| {
			prover.with(&all[2]);
			prover.with(&all[1]);
			prover.commit(&values);
			let mut transcript = Transcript::new(b"opening");
			prover.open(&point, None, &mut transcript, &mut openings[1]);
		});
		assert_eq!(n, 0);
	}

	#[test]
	#[should_panic(expected = "parameters there's no room for")]
	fn parameters_with_no_room() {
		let mut prover = Prover::with_room(&[small(6, 1, 2, 1), small(9, 2, 3, 2)]);
		prover.with(&small(10, 1, 2, 1));
	}

	#[test]
	#[should_panic(expected = "room for no commitment")]
	fn room_for_none() {
		Prover::with_room(&[]);
	}

	#[test]
	#[should_panic(expected = "no such rate")]
	fn no_such_rate() {
		Params::proven(8, 9, 124);
	}

	#[test]
	#[should_panic(expected = "more than the field has")]
	fn no_such_level() {
		Params::proven(8, 2, 128);
	}

	#[test]
	#[should_panic(expected = "a word too long")]
	fn a_word_too_long() {
		Prover::new(small(62, 2, 2, 1));
	}

	#[test]
	#[should_panic(expected = "a code that adds nothing")]
	fn a_code_that_adds_nothing() {
		Prover::new(small(4, 0, 2, 1));
	}

	#[test]
	#[should_panic(expected = "no such leaves")]
	fn no_such_leaves() {
		Prover::new(small(4, 1, 7, 1));
	}

	#[test]
	#[should_panic(expected = "no queries")]
	fn no_queries() {
		let mut params = small(4, 1, 2, 1);
		params.queries = 0;
		Verifier::new(params);
	}

	#[test]
	#[should_panic(expected = "more work than can be asked")]
	fn more_work_than_can_be_asked() {
		let mut params = small(4, 1, 2, 1);
		params.query_bits = 65;
		Opening::with_room(&params);
	}

	#[test]
	#[should_panic(expected = "values of another length")]
	fn values_of_another_length() {
		Prover::new(small(4, 1, 2, 1)).commit(&[F::ONE; 8]);
	}

	#[test]
	#[should_panic(expected = "a point of another length")]
	fn opening_at_a_point_of_another_length() {
		let mut case = Case::new(small(4, 1, 2, 1), 1);
		let mut opening = Opening::with_room(&case.params);
		case.prover.open(
			&case.point[1..],
			None,
			&mut Transcript::new(b"opening"),
			&mut opening,
		);
	}

	#[test]
	#[should_panic(expected = "a point of another length")]
	fn verifying_at_a_point_of_another_length() {
		let case = Case::new(small(4, 1, 2, 1), 1);
		let mut verifier = Verifier::new(case.params);
		let t = &mut Transcript::new(b"opening");
		verifier.verify(&case.root, None, &[], case.value, &Opening::default(), t);
	}

	#[test]
	#[should_panic(expected = "one that's no smaller")]
	fn joined_by_one_no_smaller() {
		small(4, 1, 2, 1).joined_by(4);
	}

	#[test]
	#[should_panic(expected = "nowhere for one to join")]
	fn nowhere_for_one_to_join() {
		Prover::new(small(4, 1, 2, 3).joined_by(3));
	}

	#[test]
	#[should_panic(expected = "nowhere for one to join")]
	fn a_joiner_with_nothing_to_join() {
		Joiner::new(small(4, 1, 2, 1), &[F::ONE; 4]);
	}

	#[test]
	#[should_panic(expected = "values of another length")]
	fn a_joiner_of_another_length() {
		Joiner::new(small(4, 1, 2, 1).joined_by(2), &[F::ONE; 8]);
	}

	#[test]
	#[should_panic(expected = "one to join, or none")]
	fn opening_without_the_one_to_join() {
		let mut case = Case::new(small(5, 1, 2, 1).joined_by(3), 1);
		let mut opening = Opening::with_room(&case.params);
		let t = &mut Transcript::new(b"opening");
		case.prover.open(&case.point, None, t, &mut opening);
	}

	#[test]
	#[should_panic(expected = "one to join made for other parameters")]
	fn opening_with_one_made_for_other_parameters() {
		let mut case = Case::new(small(5, 1, 2, 1).joined_by(3), 1);
		let other = Joiner::new(small(5, 2, 2, 1).joined_by(3), &[F::ONE; 8]);
		let mut opening = Opening::with_room(&case.params);
		let t = &mut Transcript::new(b"opening");
		case.prover.open(&case.point, Some(&other), t, &mut opening);
	}

	#[test]
	#[should_panic(expected = "one to join, or none")]
	fn verifying_with_one_to_join_where_there_is_none() {
		let case = Case::new(small(4, 1, 2, 1), 1);
		let mut verifier = Verifier::new(case.params);
		let t = &mut Transcript::new(b"opening");
		let joiner = Some((&case.root, F::ONE));
		verifier.verify(
			&case.root,
			joiner,
			&case.point,
			case.value,
			&Opening::default(),
			t,
		);
	}

	#[test]
	#[should_panic(expected = "nowhere for one to join")]
	fn joining_before_the_first_round() {
		let mut params = small(4, 1, 2, 1);
		params.join = Some(0);
		Prover::new(params);
	}
}
