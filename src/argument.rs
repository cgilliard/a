//! The argument: the proof that the rows of a table satisfy its circuit,
//! every one of them. It brings all a circuit says, of all the rows, down
//! to one opening of a commitment to the rows.
//!
//! # What's committed to
//!
//! The rows' words, four to an element of the field, as the values of a
//! polynomial ([`pack`], [`crate::commit`]). The bits of those elements are
//! then the values of a polynomial too, of seven more variables: and it's of
//! the bits that a circuit speaks. A bit is known by which bit of its word
//! it is (five variables, the lowest), which word of its row (the next),
//! and which row (the highest).
//!
//! A circuit's program, if it has one, is committed to the same way, once,
//! by whoever makes the circuit ([`commit_programs`]): the proof is against
//! its root.
//!
//! # The steps
//!
//! 1. **The constraints**: `a & b = c`, for every bit of every constraint
//!    of every row. With a bit as zero or one, that's `a b + c = 0`. At a
//!    point `tau` drawn at random, the sum of that over them all, each under
//!    the weight of `tau`, is claimed to be nothing: which it is for every
//!    `tau` only if each is. A sumcheck over the bits kept as words
//!    ([`crate::sumcheck::prove_bits`]) leaves the three sides at a point,
//!    which the prover sends.
//! 2. **The multiplications**: `x y + z = 0` in the field, for every
//!    multiplication of every row, the same way.
//! 3. **The bus**: each list a row sends or receives is made one element by
//!    two challenges ([`crate::weights::fingerprint`]). All that's sent,
//!    multiplied together, must be all that's received, which grand
//!    products show ([`crate::product`]): for lists that aren't the same
//!    lists as often, the products agree for few challenges. A row sends as
//!    many lists as it receives, some all zeros, which are the same element
//!    either way and cancel. What a table sends of its public values, once
//!    and by no row, the verifier multiplies in, having those values.
//! 4. **To the rows.** Each of those left a value at a point: of a side of
//!    the constraints, of the multiplications, of what's sent or received.
//!    Each such value is a sum over the rows, under the weights of the rows'
//!    part of its point, of the bits of each row under weights the circuit
//!    gives ([`crate::weights`]): with the bits of the row before under
//!    others, and those of the program. A challenge for each makes the
//!    claims one, and a sumcheck over the rows brings them to one point of
//!    the rows, `zeta`.
//! 5. **To the bits of a row.** What's left is sums over the bits of a row,
//!    of the rows' polynomial at `zeta`: a sumcheck over those bits brings
//!    them to a point, and to one value of the bits' polynomial there. The
//!    same for the program.
//! 6. **To the elements**: ring switching ([`crate::switch`]) turns a value
//!    of the bits' polynomial into a sum over the elements committed to,
//!    under weights the verifier can work out at any point.
//! 7. **To a point, and the opening**: a last sumcheck brings that sum to
//!    the elements' polynomial at one point, and the program's at the same
//!    point; and the commitment is opened there, with the program's joining
//!    it ([`crate::commit`]).
//!
//! # The row before
//!
//! A circuit may read the row before, the last being before the first. A
//! sum over the rows of what each reads of the row before it, under the
//! weights of a point, is a sum of what each row holds under the weights of
//! the row after it: the same weights, each moved to the row before. Those
//! are a polynomial of the rows as well, and its value at a point is worked
//! out from the two points ([`next_at`]).
//!
//! # Several tables
//!
//! A proof is of one table or several, each with a circuit of its own and
//! rows of its own number: a table whose rows hash, say, and a narrower one
//! whose rows multiply. Steps 1 to 6 are each table's own, on the one
//! transcript. Two things they share:
//!
//! - **The bus.** Its challenges are drawn once, and what's checked is that
//!   all that's sent, by all the tables, is all they receive: no table has
//!   to balance by itself. So what one table makes, another has. In each
//!   table as many lists are sent as received, lists of zeros among them,
//!   so over all the tables those cancel as they do in one.
//! - **The commitment.** The tables' rows are one polynomial, each table's
//!   in a part of its own, the largest first: a part is the corners where
//!   the highest variables are some bits. The programs are another, the
//!   same way. So the sums ring switching leaves are each over a part: a
//!   challenge for each makes them one sum over the whole, under weights
//!   that are each table's in its part and nothing elsewhere, and step 7 is
//!   done once.
//!
//! In step 7 the programs' polynomial is of fewer variables than the rows':
//! as a polynomial of all of them it doesn't go by the lowest, and its
//! weights are nothing but where the lowest are zeros. So it's proven as a
//! product that joins the sumcheck once those are set
//! ([`crate::sumcheck::prove_joined`]), kept at its own size: what's sent is
//! as if it were spread over the whole, and the whole is never made.
//!
//! # What the verifier does
//!
//! It works out every weight it needs at one point, from the circuit
//! ([`crate::weights::Form`]), and all of it is written over any arithmetic
//! and its transcript ([`crate::alg`]): so a verifier that's itself a
//! circuit does the same.
//!
//! # Memory
//!
//! A [`Prover`] takes its room once, for the circuits and numbers of rows
//! of the tables it proves, and a [`Proof`] its shape ([`Proof::shaped`]);
//! a [`Room`] and a [`Verifier`] likewise. After that nothing here
//! allocates. What a table's step needs only while it's done is shared by
//! the tables, sized for the largest. The prover's long loops are divided
//! among its threads ([`crate::par`]).

use crate::alg::{self, Alg, Field, Script};
use crate::circuit::{Circuit, Source, Table};
use crate::commit::{self, Joiner, Opening, Params, drawn};
use crate::domain::Hash;
use crate::field::F;
use crate::multilinear::eq_table;
use crate::par::{self, LEAST};
use crate::product;
use crate::sumcheck::{self, BitsRoom, Late, Product, Round, Single};
use crate::switch::{self, BITS, LOG_BITS};
use crate::transcript::Transcript;
use crate::weights::{
	FACTORS, Form, SIDES, WORD, Weights, fingerprint, fingerprint_of, log_of, of_bus,
	of_constraints, of_muls, over,
};

/// How many variables say which bit of a word a bit is.
const LOG_WORD: usize = 5;
/// How many words there are to an element, as a power of two.
const LOG_PACK: usize = LOG_BITS - LOG_WORD;
/// The most tables a proof is of.
pub const TABLES_MOST: usize = 16;
/// The most checks a table has: its constraints, its multiplications and
/// the bus.
const CHECKS: usize = 3;
/// The most sums over a row's bits a check leaves at the point of the rows:
/// its own, the row before's, and the program's.
const PER: usize = 3;

/// Into `out`, the elements `words` are committed to as: four words to
/// each, the first the lowest 32 bits.
pub fn pack(words: &[u32], out: &mut [F]) {
	assert!(
		words.len() == out.len() << LOG_PACK,
		"words of another number"
	);
	par::fill(out, 1 << 14, |at| {
		let four = words[at << LOG_PACK..(at + 1) << LOG_PACK].iter().rev();
		F(four.fold(0, |whole, word| whole << 32 | u128::from(*word)))
	});
}

/// What's sent for a check that some things are nothing everywhere: the
/// rounds of its sumcheck, and the three sides at the point those leave.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Zero {
	pub rounds: Vec<Round>,
	pub ends: [F; 3],
}

/// What's sent for the bus: the products of what's sent and of what's
/// received, and the proof of them ([`crate::product`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Bus {
	pub products: [F; 2],
	pub rounds: Vec<Round>,
	pub ends: Vec<[[F; 2]; 2]>,
}

/// One table's part of a proof.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Part {
	/// The constraints, if the circuit has any.
	pub constraints: Option<Zero>,
	/// The multiplications, if it has any.
	pub muls: Option<Zero>,
	/// The bus, if it sends or receives.
	pub bus: Option<Bus>,
	/// The sumcheck over the rows, and what it leaves: for each check, the
	/// sums over a row's bits, the row before's and the program's, at the
	/// point of the rows.
	pub row_rounds: Vec<Round>,
	pub row_ends: Vec<F>,
	/// The sumcheck over the bits of a row, and the bits' polynomial at the
	/// point it leaves.
	pub bit_rounds: Vec<Round>,
	pub bit_end: F,
	/// The same for the program, if there is one.
	pub program_rounds: Vec<Round>,
	pub program_end: F,
	/// The 128 sums of ring switching, for the rows and for the program.
	pub sums: Vec<F>,
	pub program_sums: Vec<F>,
}

/// The proof that some tables satisfy their circuits, and that what they
/// send on the bus is what they receive.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Proof {
	/// The commitment to the rows of all the tables.
	pub root: Hash,
	/// The numbers found for the challenges worked for, in the order drawn.
	pub nonces: Vec<u64>,
	/// Each table's part, in the tables' order.
	pub parts: Vec<Part>,
	/// The sumcheck that brings the sum over the elements to a point, and
	/// the polynomials there: the rows', and the programs'.
	pub point_rounds: Vec<Round>,
	pub values: Vec<F>,
	/// The opening of the commitment at that point.
	pub opening: Opening,
}

impl Proof {
	/// A proof of the shape one of the tables `stated` has, made with
	/// `template`, with nothing in it: room for one, which a [`Prover`]
	/// writes into, and what stands in a proof's place where only its shape
	/// is wanted. Allocates: made once.
	pub fn shaped(template: &Params, stated: &[Stated]) -> Self {
		let plan = Plan::new(template, stated);
		let zero = |variables: usize| Zero {
			rounds: vec![[F::ZERO; 2]; variables],
			ends: [F::ZERO; 3],
		};
		let part = |(table, shape): (&Stated, &Shape)| {
			let circuit = table.circuit;
			let checks = shape.checks(circuit);
			let per = shape.per();
			Part {
				constraints: (!circuit.constraints.is_empty())
					.then(|| zero(LOG_WORD + shape.constraints + shape.rows)),
				muls: (!circuit.muls.is_empty()).then(|| zero(shape.muls + shape.rows)),
				bus: shape.bussed().then(|| {
					let depth = shape.slots + shape.rows;
					Bus {
						products: [F::ZERO; 2],
						rounds: vec![[F::ZERO; 2]; product::rounds(depth)],
						ends: vec![[[F::ZERO; 2]; 2]; depth],
					}
				}),
				row_rounds: vec![[F::ZERO; 2]; if checks > 0 { shape.rows } else { 0 }],
				row_ends: vec![F::ZERO; per * checks],
				bit_rounds: vec![[F::ZERO; 2]; LOG_WORD + shape.cols],
				bit_end: F::ZERO,
				program_rounds: vec![[F::ZERO; 2]; shape.program.map_or(0, |cols| LOG_WORD + cols)],
				program_end: F::ZERO,
				sums: vec![F::ZERO; BITS],
				program_sums: vec![F::ZERO; shape.program.map_or(0, |_| BITS)],
			}
		};
		Self {
			root: [0; 32],
			nonces: Vec::with_capacity(2),
			parts: stated.iter().zip(&plan.shapes).map(part).collect(),
			point_rounds: vec![[F::ZERO; 2]; plan.rows.variables],
			values: vec![F::ZERO; 1 + plan.params.join.iter().len()],
			opening: Opening::with_room(&plan.params),
		}
	}

	/// How many numbers it holds for challenges worked for: what one made
	/// with `template` for `stated` has.
	pub fn nonces_of(template: &Params, stated: &[Stated]) -> usize {
		let plan = Plan::new(template, stated);
		let bussed = plan.shapes.iter().any(Shape::bussed);
		usize::from(bussed && plan.bus_bits() > 0) + usize::from(template.charge(LOG_BITS) > 0)
	}
}

/// What a proof says of a table, without its rows: its circuit, how many
/// rows it has, as a power of two, and its public values.
#[derive(Clone, Copy)]
pub struct Stated<'a> {
	pub circuit: &'a Circuit,
	pub rows: usize,
	pub public: &'a [u32],
}

impl<'a> Stated<'a> {
	/// What's said of the table `table`.
	pub fn of(table: &Table<'a>) -> Self {
		let rows = table.rows();
		assert!(rows.is_power_of_two(), "rows that are no power of two");
		Self {
			circuit: table.circuit,
			rows: log_of(rows),
			public: table.public,
		}
	}
}

/// The sizes of a table, as powers of two: what every step goes by.
struct Shape {
	rows: usize,
	cols: usize,
	constraints: usize,
	muls: usize,
	/// How many lists a row sends, and receives: the more of the two.
	slots: usize,
	/// The most elements a list has.
	longest: usize,
	/// The words of the program for a row, if there is a program.
	program: Option<usize>,
	/// How many public words there are.
	public: usize,
}

impl Shape {
	/// The sizes of the table that `stated` is of.
	fn new(stated: &Stated) -> Self {
		let circuit = stated.circuit;
		assert!(
			circuit.log_cols >= LOG_PACK,
			"a row of less than an element"
		);
		assert!(
			stated.public.len() == circuit.public_words,
			"not the public values"
		);
		let program = (circuit.program_cols > 0).then(|| {
			let cols = circuit.program_cols;
			assert!(
				cols.is_power_of_two() && cols >= 1 << LOG_PACK,
				"no such program"
			);
			log_of(cols)
		});
		let lists = circuit.sends.iter().chain(&circuit.receives);
		let lists = lists.chain(&circuit.public_sends);
		let rows_say = !circuit.sends.is_empty() || !circuit.receives.is_empty();
		assert!(
			rows_say || circuit.public_sends.is_empty(),
			"public values sent to no row"
		);
		Self {
			rows: stated.rows,
			cols: circuit.log_cols,
			constraints: log_of(circuit.constraints.len()),
			muls: log_of(circuit.muls.len()),
			slots: log_of(circuit.sends.len().max(circuit.receives.len())),
			longest: lists.map(Vec::len).max().unwrap_or(0),
			program,
			public: circuit.public_words,
		}
	}

	/// How many variables the polynomial of the table's rows has.
	fn variables(&self) -> usize {
		self.cols - LOG_PACK + self.rows
	}

	/// How many the polynomial of its program has, if it has one.
	fn program_variables(&self) -> Option<usize> {
		self.program.map(|cols| cols - LOG_PACK + self.rows)
	}

	/// Whether it puts anything on the bus.
	fn bussed(&self) -> bool {
		self.longest > 0
	}

	/// How many checks it has.
	fn checks(&self, circuit: &Circuit) -> usize {
		usize::from(!circuit.constraints.is_empty())
			+ usize::from(!circuit.muls.is_empty())
			+ usize::from(self.bussed())
	}

	/// How many variables of the point a check of `kind` leaves say which
	/// constraint, multiplication or list.
	fn which(&self, kind: Kind) -> usize {
		match kind {
			Kind::Constraints => self.constraints,
			Kind::Muls => self.muls,
			Kind::Bus => self.slots,
		}
	}

	/// How many sums over a row's bits each check leaves at the point of the
	/// rows.
	fn per(&self) -> usize {
		if self.program.is_some() { 3 } else { 2 }
	}

	/// How many elements the table puts on the bus, sent and received, lists
	/// of zeros among them.
	fn traffic(&self) -> usize {
		(2 * self.longest) << (self.slots + self.rows)
	}

	/// How long the point a check of `kind` leaves is, and where the rows'
	/// part of it begins.
	fn left(&self, kind: Kind) -> (usize, usize) {
		let before = match kind {
			Kind::Constraints => LOG_WORD + self.constraints,
			Kind::Muls => self.muls,
			Kind::Bus => self.slots,
		};
		(before + self.rows, before)
	}
}

/// Where each of some polynomials lies in the one polynomial they're
/// committed to as.
struct Layout {
	/// For each, the corner its part begins at, and how many variables it
	/// has: or nothing, if it isn't there.
	at: Vec<Option<(usize, usize)>>,
	/// How many variables the one polynomial has.
	variables: usize,
}

impl Layout {
	/// The layout of polynomials of the variables `each`, in one of `least`
	/// variables or more. The largest is first, so each part begins at a
	/// multiple of its own length.
	fn new(each: &[Option<usize>], least: usize) -> Self {
		let mut order: Vec<usize> = (0..each.len()).filter(|i| each[*i].is_some()).collect();
		order.sort_by_key(|i| std::cmp::Reverse(each[*i]));
		let mut at = vec![None; each.len()];
		let mut next = 0;
		for i in order {
			let variables = each[i].unwrap_or(0);
			at[i] = Some((next, variables));
			next += 1usize << variables;
		}
		Self {
			at,
			variables: log_of(next).max(least),
		}
	}

	/// The range of the whole that polynomial `i` lies in, if it's there.
	fn range(&self, i: usize) -> Option<std::ops::Range<usize>> {
		self.at[i].map(|(at, variables)| at..at + (1 << variables))
	}
}

/// How much of the point `r` is in the part of `variables` variables that
/// begins at the corner `at`: one at its corners, and nothing at the others.
fn part_at<A: Alg>(alg: &mut A, at: usize, variables: usize, r: &[A::V]) -> A::V {
	let mut product = alg.one();
	for (bit, r) in r[variables..].iter().enumerate() {
		let here = match at >> (variables + bit) & 1 {
			1 => r.clone(),
			_ => {
				let one = alg.one();
				alg.add(&one, r)
			}
		};
		product = alg.mul(&product, &here);
	}
	product
}

/// All the sizes of a proof: each table's, where each lies in the
/// commitment, and how the commitment is made.
struct Plan {
	shapes: Vec<Shape>,
	rows: Layout,
	programs: Layout,
	params: Params,
}

impl Plan {
	/// The sizes of a proof of the tables `stated`, with a commitment made as
	/// `template` says: it says all but the sizes.
	fn new(template: &Params, stated: &[Stated]) -> Self {
		assert!(!stated.is_empty(), "no table to prove");
		assert!(
			stated.len() <= TABLES_MOST,
			"more tables than a proof is of"
		);
		let shapes: Vec<Shape> = stated.iter().map(Shape::new).collect();
		let each: Vec<Option<usize>> = shapes.iter().map(|shape| Some(shape.variables())).collect();
		let rows = Layout::new(&each, 0);
		// The programs' polynomial joins the opening, and so is of more
		// variables than are left when the opening sends what remains: it's
		// filled out with nothing to that.
		let each: Vec<Option<usize>> = shapes.iter().map(Shape::program_variables).collect();
		let programs = Layout::new(&each, template.last + 1);
		let any = each.iter().any(Option::is_some);
		// The programs join where the rows' polynomial has more variables
		// left than theirs.
		assert!(
			!any || programs.variables < rows.variables,
			"programs as large as the rows"
		);
		let params = Params {
			variables: rows.variables,
			join: any.then(|| rows.variables.saturating_sub(programs.variables)),
			..*template
		};
		Self {
			shapes,
			rows,
			programs,
			params,
		}
	}

	/// How many bits the bus's challenges are to be worked for: they may let
	/// lists that differ through, once for each element on the bus.
	fn bus_bits(&self) -> u32 {
		let traffic: usize = self.shapes.iter().map(Shape::traffic).sum();
		self.params.charge(log_of(traffic))
	}

	/// That `stated`, as table `at`, is of the circuit `circuit` and the
	/// table this was planned for.
	fn holds_for(&self, at: usize, circuit: &Circuit, stated: &Stated) {
		let shape = &self.shapes[at];
		assert!(
			std::ptr::eq(stated.circuit, circuit) && stated.rows == shape.rows,
			"tables other than those planned for"
		);
		assert!(stated.public.len() == shape.public, "not the public values");
	}
}

/// Commits to the programs of `tables`, for proofs of tables of their
/// circuits and numbers of rows, in this order, made with `template`: done
/// once for those. Allocates.
pub fn commit_programs(template: &Params, tables: &[Table]) -> Joiner {
	let stated: Vec<Stated> = tables.iter().map(Stated::of).collect();
	let with = tables.iter().filter(|table| table.circuit.program_cols > 0);
	let programs: Vec<&[u32]> = with.map(|table| table.program).collect();
	commit_programs_of(template, &stated, &programs)
}

/// The same, without the tables' rows: `stated` says what the tables are,
/// and `programs` are the programs of those that have one, in their order.
pub fn commit_programs_of(template: &Params, stated: &[Stated], programs: &[&[u32]]) -> Joiner {
	let plan = Plan::new(template, stated);
	let join = plan.params.join.expect("no program to commit to");
	let mut whole = vec![F::ZERO; 1 << (plan.rows.variables - join)];
	let mut programs = programs.iter();
	for i in 0..stated.len() {
		if let Some(range) = plan.programs.range(i) {
			let program = programs.next().expect("a program for each that has one");
			pack(program, &mut whole[range]);
		}
	}
	Joiner::new(plan.params, &whole)
}

/// The weights of the rows' part of the point `at`, each moved to the row
/// before, into `table`: the weight a row has when it's read as the row
/// before another.
fn next_table(at: &[F], table: &mut [F]) {
	eq_table(at, table);
	table.rotate_left(1);
}

/// That polynomial at the point `zeta`: the sum, over the rows, of the
/// weight of `zeta` at a row and the weight of `at` at the row after it.
pub fn next_at<A: Alg>(alg: &mut A, at: &[A::V], zeta: &[A::V]) -> A::V {
	// A row whose lowest `k` bits are ones and the next a zero is followed
	// by the row with those bits zeros and that one a one, and the rest the
	// same. And the last row, all ones, by the first.
	let one = alg.one();
	let mut sum = alg.zero();
	// What the bits below `k` come to: ones in the row, zeros after.
	let mut below = alg.one();
	for k in 0..at.len() {
		let not_zeta = alg.add(&one, &zeta[k]);
		let here = alg.mul(&not_zeta, &at[k]);
		let above = alg::eq(alg, &at[k + 1..], &zeta[k + 1..]);
		let term = alg.mul(&below, &here);
		sum = alg.add_mul(&sum, &term, &above);
		let not_at = alg.add(&one, &at[k]);
		let ones = alg.mul(&zeta[k], &not_at);
		below = alg.mul(&below, &ones);
	}
	alg.add(&sum, &below)
}

/// Into `out`, for each row the sum over its bits under `weights`, where a
/// row is `cols` words of `words`.
fn rows_under(weights: &[F], words: &[u32], cols: usize, out: &mut [F]) {
	par::fill(out, (1 << 12) / cols + 1, |row| {
		let each = words[cols * row..cols * (row + 1)]
			.iter()
			.zip(weights.as_chunks::<WORD>().0);
		each.fold(F::ZERO, |sum, (word, bits)| sum + over(bits, *word))
	});
}

/// Into `bits`, the bits of the rows as a polynomial of the rows, at the
/// point of the rows whose weights are `rows`: an element for each bit of a
/// row of `cols` words. Each thread has some of the words of a row, over
/// all the rows.
fn bits_at(rows: &[F], words: &[u32], cols: usize, bits: &mut [F]) {
	assert!(bits.len() == WORD * cols, "bits of another number");
	let least = (LEAST / rows.len().max(1)).max(1) * WORD;
	par::chunks(bits, WORD, least, |from, part| {
		part.fill(F::ZERO);
		let (first, count) = (from / WORD, part.len() / WORD);
		for (row, weight) in rows.iter().enumerate() {
			let own = &words[cols * row + first..][..count];
			for (word, bits) in own.iter().zip(part.as_chunks_mut::<WORD>().0) {
				let mut left = *word;
				while left != 0 {
					bits[left.trailing_zeros() as usize] += *weight;
					left &= left - 1;
				}
			}
		}
	});
}

/// Into `out`, as many challenges as it has room for, of which the first
/// is one: what several claims are made one by.
fn scales<A: Alg, S: Script<A>>(alg: &mut A, script: &mut S, out: &mut [A::V]) {
	for (at, scale) in out.iter_mut().enumerate() {
		*scale = match at {
			0 => alg.one(),
			_ => script.challenge(alg),
		};
	}
}

/// Into `out`, a point of as many coordinates as it has room for, each a
/// challenge.
fn point<A: Alg, S: Script<A>>(alg: &mut A, script: &mut S, out: &mut [A::V]) {
	for coordinate in out {
		*coordinate = script.challenge(alg);
	}
}

/// What begins every transcript of the argument: all a proof is of, and its
/// commitment. Each table's public values are taken in, a value for each
/// word, and given in `public`; and the commitment's root is given.
///
/// Not taken in: the circuits themselves, and the parameters of the
/// commitment. Neither is the prover's to choose: the verifier has both
/// from the code, and from nothing that came with the proof. The circuits
/// are made as the node starts, and a program a node checks is known by its
/// name, the root of its commitment, which is taken in. Were a circuit or a
/// parameter ever to come from the prover, it would have to be taken in
/// here first, or the challenges wouldn't be held to it.
#[allow(clippy::too_many_arguments)]
fn begin<'a, A: Alg, S: Script<A>>(
	alg: &mut A,
	script: &mut S,
	count: usize,
	stated: impl Fn(usize) -> Stated<'a>,
	programs: Option<&S::Root>,
	root: &Hash,
	words: &mut [F],
	mut public: impl FnMut(&mut A, &mut S, usize, &[F]),
) -> S::Root {
	// What's fixed for the kind of proof this is comes first, and all
	// together: so a transcript that's tables starts from what that comes
	// to, which is known beforehand.
	let mut sizes = [0u8; 8 * (1 + TABLES_MOST)];
	sizes[..8].copy_from_slice(&(count as u64).to_le_bytes());
	for at in 0..count {
		let rows = stated(at).rows as u64;
		sizes[8 * (at + 1)..8 * (at + 2)].copy_from_slice(&rows.to_le_bytes());
	}
	script.absorb(alg, &sizes[..8 * (1 + count)]);
	for at in 0..count {
		let table = stated(at);
		let words = &mut words[..table.public.len()];
		for (element, word) in words.iter_mut().zip(table.public) {
			*element = F(u128::from(*word));
		}
		public(alg, script, at, words);
	}
	if let Some(root) = programs {
		script.absorb_root(alg, root);
	}
	script.root(alg, root)
}

/// What a check is of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
	Constraints,
	Muls,
	Bus,
}

impl Kind {
	/// How many claims the check leaves.
	fn claims(self) -> usize {
		match self {
			Kind::Bus => 2,
			_ => 3,
		}
	}
}

/// What a check left, as the prover has it: whether there was one, and
/// the point.
struct Left {
	used: bool,
	kind: Kind,
	at: Vec<F>,
}

/// What the prover keeps of each table between the steps.
struct Own {
	lefts: [Left; CHECKS],
	/// The weights of each check's claims, made one; and one claim's.
	groups: Vec<Weights>,
	claim: Weights,
	/// Where its claims were brought to: the point of the elements of its
	/// rows, and of its program's.
	element: Vec<F>,
	program_element: Vec<F>,
}

/// What a table's step needs only while it's done: shared by the tables,
/// and big enough for the largest.
struct Scratch {
	sides: Vec<[u32; 3]>,
	bits: BitsRoom,
	three: [Vec<F>; 3],
	weights: Vec<F>,
	tau: Vec<F>,
	bus: [Vec<F>; 2],
	above: Vec<F>,
	product_weights: Vec<F>,
	each: Vec<F>,
	bit_weights: Vec<F>,
	rows: Vec<F>,
	zeta: Vec<F>,
	at_zeta: Vec<F>,
	of_rows: Vec<F>,
	of_program: Vec<F>,
	row_bits: Vec<F>,
	program_bits: Vec<F>,
	at_bits: Vec<F>,
	at_program: Vec<F>,
	public: Vec<F>,
	at: Vec<F>,
}

/// What proves tables of some circuits and numbers of rows: its memory,
/// made once. The room may be for proofs of several shapes
/// ([`Prover::with_room`]), one at a time: each table of each, and the
/// rows of them all, are in the beginning of the room's part for them.
pub struct Prover<'c> {
	planned: Vec<Planned<'c>>,
	commit: commit::Prover,
	/// The rows of all the tables as elements, and their weights in step 7:
	/// and the programs'.
	packed: Vec<F>,
	under: Vec<F>,
	programs: Vec<F>,
	program_under: Vec<F>,
	scratch: Scratch,
}

/// A shape of proof a prover has room for: its plan, its tables' circuits,
/// and what's kept of each table as it's proven.
struct Planned<'c> {
	plan: Plan,
	circuits: Vec<&'c Circuit>,
	own: Vec<Own>,
}

impl Planned<'_> {
	/// Whether `tables` are of this shape's circuits and numbers of rows.
	fn fits(&self, tables: &[Table]) -> bool {
		let fits = |(at, table): (usize, &Table)| {
			let (shape, stated) = (&self.plan.shapes[at], Stated::of(table));
			std::ptr::eq(stated.circuit, self.circuits[at]) && stated.rows == shape.rows
		};
		tables.len() == self.circuits.len() && tables.iter().enumerate().all(fits)
	}
}

impl<'c> Prover<'c> {
	/// Room for proving tables that `stated` says, with a commitment made as
	/// `template` says: of those circuits and numbers of rows, in that
	/// order. Their public values may be any. Allocates: made once.
	pub fn new(template: &Params, stated: &[Stated<'c>]) -> Self {
		Self::with_room(template, &[stated])
	}

	/// Room for proving tables of any of the shapes `all`, one proof at a
	/// time, each as [`Prover::new`] has it: of the most each part of the
	/// room is for any of them. So whoever proves several shapes, one after
	/// another, has only the room the largest wants. Allocates: made once.
	pub fn with_room(template: &Params, all: &[&[Stated<'c>]]) -> Self {
		let plans: Vec<Plan> = all
			.iter()
			.map(|stated| Plan::new(template, stated))
			.collect();
		let shapes: Vec<&Shape> = plans.iter().flat_map(|plan| &plan.shapes).collect();
		let most = |of: &dyn Fn(&Shape) -> usize| shapes.iter().map(|s| of(s)).max().unwrap_or(0);
		let most_of = |of: &dyn Fn(&Plan) -> usize| plans.iter().map(of).max().unwrap_or(0);
		let zeros = |len: usize| vec![F::ZERO; len];
		let constraint_variables = most(&|s| LOG_WORD + s.constraints + s.rows);
		let mul_len = most(&|s| 1 << (s.muls + s.rows));
		let bus_len = most(&|s| {
			if s.bussed() {
				1 << (s.slots + s.rows)
			} else {
				0
			}
		});
		let own = |(stated, plan): (&&[Stated<'c>], &Plan)| -> Vec<Own> {
			let own = stated.iter().zip(&plan.shapes).map(|(table, shape)| Own {
				lefts: [Kind::Constraints, Kind::Muls, Kind::Bus].map(|kind| Left {
					used: false,
					kind,
					at: Vec::with_capacity(shape.left(kind).0),
				}),
				groups: (0..CHECKS).map(|_| Weights::none(table.circuit)).collect(),
				claim: Weights::none(table.circuit),
				element: Vec::with_capacity(shape.variables()),
				program_element: Vec::with_capacity(shape.program_variables().unwrap_or(0)),
			});
			own.collect()
		};
		let owns: Vec<Vec<Own>> = all.iter().zip(&plans).map(own).collect();
		let programs = most_of(&|plan| {
			let join = plan.params.join;
			join.map_or(0, |join| 1 << (plan.rows.variables - join))
		});
		let scratch = Scratch {
			sides: vec![[0; 3]; most(&|s| 1 << (s.constraints + s.rows))],
			bits: BitsRoom::with_room(constraint_variables.max(LOG_WORD)),
			three: std::array::from_fn(|_| zeros(mul_len)),
			weights: zeros(mul_len / 2),
			tau: zeros(constraint_variables.max(most(&|s| s.muls + s.rows))),
			bus: std::array::from_fn(|_| zeros(bus_len)),
			above: zeros(2 * bus_len.saturating_sub(1)),
			product_weights: zeros(bus_len / 4),
			each: zeros(most(&|s| 1 << s.constraints.max(s.muls).max(s.slots))),
			bit_weights: zeros(WORD),
			rows: zeros(2 * CHECKS * PER * most(&|s| 1 << s.rows)),
			zeta: zeros(most(&|s| s.rows)),
			at_zeta: zeros(most(&|s| 1 << s.rows)),
			of_rows: zeros(most(&|s| WORD << s.cols)),
			of_program: zeros(most(&|s| s.program.map_or(0, |cols| WORD << cols))),
			row_bits: zeros(most(&|s| WORD << s.cols)),
			program_bits: zeros(most(&|s| s.program.map_or(0, |cols| WORD << cols))),
			at_bits: zeros(most(&|s| LOG_WORD + s.cols)),
			at_program: zeros(most(&|s| s.program.map_or(0, |cols| LOG_WORD + cols))),
			public: zeros(most(&|s| s.public)),
			at: zeros(most_of(&|plan| plan.rows.variables)),
		};
		let params: Vec<commit::Params> = plans.iter().map(|plan| plan.params).collect();
		let rows = most_of(&|plan| 1 << plan.rows.variables);
		let planned = (all.iter().zip(plans).zip(owns))
			.map(|((stated, plan), own)| Planned {
				plan,
				circuits: stated.iter().map(|table| table.circuit).collect(),
				own,
			})
			.collect();
		Self {
			commit: commit::Prover::with_room(&params),
			packed: zeros(rows),
			under: zeros(rows),
			programs: zeros(programs),
			program_under: zeros(programs),
			planned,
			scratch,
		}
	}

	/// Proves, into `proof`, that `tables` satisfy their circuits, and that
	/// what they send on the bus is what they receive. `programs` is the
	/// commitment to their programs, if any of their circuits has one
	/// ([`commit_programs`]); `proof` is of their shape ([`Proof::shaped`]).
	/// The rows aren't looked at for whether they do satisfy them: a proof
	/// of rows that don't is made, and is refused.
	pub fn prove(
		&mut self,
		tables: &[Table],
		programs: Option<&Joiner>,
		transcript: &mut Transcript,
		proof: &mut Proof,
	) {
		let planned = self.planned.iter_mut().find(|planned| planned.fits(tables));
		let Planned { plan, own, .. } = planned.expect("tables other than those planned for");
		assert!(
			programs.is_some() == plan.params.join.is_some(),
			"a program, or none"
		);
		assert!(
			proof.parts.len() == tables.len(),
			"a proof of another shape"
		);
		let Self {
			commit,
			packed,
			under,
			programs: program_values,
			program_under,
			scratch,
			..
		} = self;
		// The room's beginning, as long as this shape's rows and programs
		// are: where no part is, after the parts, is put to nothing, as a
		// proof of another shape may have left it otherwise.
		let rows = 1 << plan.rows.variables;
		let (packed, under) = (&mut packed[..rows], &mut under[..rows]);
		let program_len = plan.params.join.map_or(0, |join| rows >> join);
		let program_values = &mut program_values[..program_len];
		let program_under = &mut program_under[..program_len];
		let parts = |layout: &Layout| layout.at.iter().flatten().map(|(_, v)| 1 << v).sum();
		packed[parts(&plan.rows)..].fill(F::ZERO);
		under[parts(&plan.rows)..].fill(F::ZERO);
		program_values[parts(&plan.programs)..].fill(F::ZERO);
		program_under[parts(&plan.programs)..].fill(F::ZERO);
		commit.with(&plan.params);
		// The rows of all the tables, as elements: and the programs'.
		for (at, table) in tables.iter().enumerate() {
			let range = plan.rows.range(at).expect("every table has rows");
			pack(table.words, &mut packed[range]);
			if let Some(range) = plan.programs.range(at) {
				pack(table.program, &mut program_values[range]);
			}
		}
		proof.root = commit.commit(packed);
		proof.nonces.clear();
		let program_root = programs.map(Joiner::root);
		begin(
			&mut Field,
			transcript,
			tables.len(),
			|at| Stated::of(&tables[at]),
			program_root.as_ref(),
			&proof.root,
			&mut scratch.public,
			|_, transcript: &mut Transcript, _, words| transcript.absorb_elements(words),
		);

		// Each table's constraints and multiplications.
		for (((table, shape), own), part) in tables
			.iter()
			.zip(&plan.shapes)
			.zip(own.iter_mut())
			.zip(&mut proof.parts)
		{
			prove_checks(table, shape, own, scratch, part, transcript);
		}

		// The bus, of them all.
		let mut bus = None;
		if plan.shapes.iter().any(Shape::bussed) {
			let gamma = drawn(transcript, plan.bus_bits(), &mut proof.nonces);
			let alpha = transcript.challenge();
			let all = tables
				.iter()
				.zip(&plan.shapes)
				.zip(own.iter_mut())
				.zip(&mut proof.parts);
			for (((table, shape), own), part) in all {
				if shape.bussed() {
					prove_bus(table, shape, own, scratch, part, gamma, alpha, transcript);
				}
			}
			bus = Some((gamma, alpha));
		}

		// Each table's claims, down to the elements of its rows and of its
		// program: their weights there, as the parts of `under` and
		// `program_under`.
		for (at, (((table, shape), own), part)) in tables
			.iter()
			.zip(&plan.shapes)
			.zip(own.iter_mut())
			.zip(&mut proof.parts)
			.enumerate()
		{
			let range = plan.rows.range(at).expect("every table has rows");
			let elements = (&packed[range.clone()], &mut under[range]);
			let program = plan
				.programs
				.range(at)
				.map(|range| (&program_values[range.clone()], &mut program_under[range]));
			let reduced = Reduced {
				bus,
				elements,
				program,
			};
			prove_reduced(table, shape, own, scratch, part, reduced, transcript);
		}

		// One sum over the elements of them all: each table's part under a
		// challenge, which goes inside the map with its weights.
		let with_program = plan
			.shapes
			.iter()
			.filter(|shape| shape.program.is_some())
			.count();
		let mut thetas = [F::ZERO; TABLES_MOST];
		scales(&mut Field, transcript, &mut thetas[..tables.len()]);
		let mut program_thetas = [F::ZERO; TABLES_MOST];
		point(&mut Field, transcript, &mut program_thetas[..with_program]);
		let omega = drawn(transcript, plan.params.charge(LOG_BITS), &mut proof.nonces);
		for (at, theta) in thetas.iter().enumerate().take(tables.len()) {
			let range = plan.rows.range(at).expect("every table has rows");
			switch::weigh(omega, *theta, &mut under[range]);
		}
		let with = (0..tables.len()).filter_map(|at| plan.programs.range(at));
		for (range, theta) in with.zip(&program_thetas) {
			switch::weigh(omega, *theta, &mut program_under[range]);
		}
		let at = &mut scratch.at[..plan.rows.variables];
		let mut products = [Product {
			scale: F::ONE,
			f: packed,
			g: under,
		}];
		let rounds = &mut proof.point_rounds;
		match plan.params.join {
			Some(join) => {
				let late = Late {
					join,
					product: Product {
						scale: F::ONE,
						f: program_values,
						g: program_under,
					},
				};
				sumcheck::prove_joined(&mut products, late, transcript, rounds, at);
			}
			None => sumcheck::prove(
				&mut products,
				&mut [],
				None,
				&mut [],
				transcript,
				rounds,
				at,
			),
		}
		proof.values[0] = packed[0];
		if let Some(value) = proof.values.get_mut(1) {
			*value = program_values[0];
		}
		transcript.absorb_elements(&proof.values);
		commit.open(at, programs, transcript, &mut proof.opening);
	}
}

/// What a table's claims are brought down to, in the prover: the bus's
/// challenges, if there's a bus; its rows' elements, with room for their
/// weights; and its program's, if it has one.
struct Reduced<'a> {
	bus: Option<(F, F)>,
	elements: (&'a [F], &'a mut [F]),
	program: Option<(&'a [F], &'a mut [F])>,
}

/// Proves the constraints and the multiplications of `table`: what each
/// leaves is kept in `own`, and what's sent is put in `part`.
fn prove_checks(
	table: &Table,
	shape: &Shape,
	own: &mut Own,
	scratch: &mut Scratch,
	part: &mut Part,
	transcript: &mut Transcript,
) {
	let circuit = table.circuit;
	let [constraints, muls, bus] = &mut own.lefts;
	bus.used = false;
	constraints.used = false;
	constraints.at.clear();
	if !circuit.constraints.is_empty() {
		// Each side, for every constraint of every row, as a word: the
		// constraint lowest, then the row. The words are the bits of three
		// polynomials, and are kept as bits.
		let each = 1usize << shape.constraints;
		let sides = &mut scratch.sides[..each << shape.rows];
		par::chunks(sides, each, each.max(1 << 10), |from, part| {
			for (row, words) in part.chunks_exact_mut(each).enumerate() {
				let word = table.at(from / each + row);
				for (k, three) in words.iter_mut().enumerate() {
					*three = match circuit.constraints.get(k) {
						Some(constraint) => SIDES.map(|side| side(constraint).value(&word)),
						None => [0; 3],
					};
				}
			}
		});
		let variables = shape.left(Kind::Constraints).0;
		let tau = &mut scratch.tau[..variables];
		point(&mut Field, transcript, tau);
		let zero = part.constraints.as_mut().expect("a proof of another shape");
		constraints.at.resize(variables, F::ZERO);
		let bits = &mut scratch.bits;
		let ends = sumcheck::prove_bits(
			sides,
			tau,
			bits,
			transcript,
			&mut zero.rounds,
			&mut constraints.at,
		);
		transcript.absorb_elements(&ends);
		(zero.ends, constraints.used) = (ends, true);
	}
	muls.used = false;
	muls.at.clear();
	if !circuit.muls.is_empty() {
		let each = 1usize << shape.muls;
		let len = each << shape.rows;
		let [a, b, c] = &mut scratch.three;
		let three = [&mut a[..len], &mut b[..len], &mut c[..len]];
		par::lanes(three, 1 << 10, |from, [a, b, c]| {
			for (at, ((a, b), c)) in a.iter_mut().zip(b).zip(c).enumerate() {
				let place = from + at;
				let (row, k) = (place >> shape.muls, place & (each - 1));
				(*a, *b, *c) = match circuit.muls.get(k) {
					Some(mul) => {
						let word = table.at(row);
						(mul.x.value(&word), mul.y.value(&word), mul.z.value(&word))
					}
					None => (F::ZERO, F::ZERO, F::ZERO),
				};
			}
		});
		let variables = shape.left(Kind::Muls).0;
		let tau = &mut scratch.tau[..variables];
		point(&mut Field, transcript, tau);
		let zero = part.muls.as_mut().expect("a proof of another shape");
		muls.at.resize(variables, F::ZERO);
		let (a, b, c) = (&mut a[..len], &mut b[..len], &mut c[..len]);
		let mut products = [Product {
			scale: F::ONE,
			f: a,
			g: b,
		}];
		let mut singles = [Single {
			scale: F::ONE,
			l: c,
		}];
		let weights = &mut scratch.weights[..len / 2];
		let rounds = &mut zero.rounds;
		sumcheck::prove(
			&mut products,
			&mut singles,
			Some(tau),
			weights,
			transcript,
			rounds,
			&mut muls.at,
		);
		let [Product { f, g, .. }] = products;
		let [Single { l, .. }] = singles;
		let ends = [f[0], g[0], l[0]];
		transcript.absorb_elements(&ends);
		(zero.ends, muls.used) = (ends, true);
	}
}

/// Proves what all that `table` sends comes to, and all it receives, each
/// list made one element by `gamma` and `alpha`: what that leaves is kept
/// in `own`, and what's sent is put in `part`.
#[allow(clippy::too_many_arguments)]
fn prove_bus(
	table: &Table,
	shape: &Shape,
	own: &mut Own,
	scratch: &mut Scratch,
	part: &mut Part,
	gamma: F,
	alpha: F,
	transcript: &mut Transcript,
) {
	let circuit = table.circuit;
	// What each list of each row is, as one element: the list lowest, then
	// the row. Where there's no list, it's as one of zeros.
	let each = 1usize << shape.slots;
	let len = each << shape.rows;
	let [sends, receives] = &mut scratch.bus;
	let (sends, receives) = (&mut sends[..len], &mut receives[..len]);
	for (lists, all) in [
		(&circuit.sends, &mut *sends),
		(&circuit.receives, &mut *receives),
	] {
		par::chunks(all, each, each.max(1 << 10), |from, part| {
			for (row, own) in part.chunks_exact_mut(each).enumerate() {
				let word = table.at(from / each + row);
				for (k, place) in own.iter_mut().enumerate() {
					*place = match lists.get(k) {
						Some(list) => fingerprint(list, gamma, alpha, &word),
						None => gamma,
					};
				}
			}
		});
	}
	let depth = shape.slots + shape.rows;
	let bus = part.bus.as_mut().expect("a proof of another shape");
	let left = &mut own.lefts[2];
	left.used = true;
	left.at.clear();
	left.at.resize(depth, F::ZERO);
	let above = &mut scratch.above[..2 * (len - 1)];
	let weights = &mut scratch.product_weights[..len / 4];
	let (rounds, ends) = (&mut bus.rounds, &mut bus.ends);
	bus.products = product::prove(
		[sends, receives],
		above,
		weights,
		transcript,
		rounds,
		ends,
		&mut left.at,
	);
}

/// Into `out`, the weights of the bits of a row that claim `side` of the
/// check `left` of a table of `circuit` is of.
fn claim_weights(
	circuit: &Circuit,
	shape: &Shape,
	left: &Left,
	side: usize,
	bus: Option<(F, F)>,
	scratch: &mut Scratch,
	out: &mut Weights,
) {
	match left.kind {
		Kind::Constraints => {
			let (bit, which) = left.at[..LOG_WORD + shape.constraints].split_at(LOG_WORD);
			let each = &mut scratch.each[..1 << shape.constraints];
			eq_table(bit, &mut scratch.bit_weights);
			eq_table(which, each);
			of_constraints(out, circuit, SIDES[side], each, &scratch.bit_weights);
		}
		Kind::Muls => {
			let each = &mut scratch.each[..1 << shape.muls];
			eq_table(&left.at[..shape.muls], each);
			of_muls(out, circuit, FACTORS[side], each);
		}
		Kind::Bus => {
			let (gamma, alpha) = bus.expect("the bus's challenges");
			let each = &mut scratch.each[..1 << shape.slots];
			eq_table(&left.at[..shape.slots], each);
			let lists = [&circuit.sends, &circuit.receives][side];
			of_bus(out, lists, each, gamma, alpha);
		}
	}
}

/// Brings the claims `own` keeps of `table` down to its elements: to the
/// rows, to the bits of a row, and to the sums ring switching sends. What's
/// sent is put in `part`.
fn prove_reduced(
	table: &Table,
	shape: &Shape,
	own: &mut Own,
	scratch: &mut Scratch,
	part: &mut Part,
	reduced: Reduced,
	transcript: &mut Transcript,
) {
	let circuit = table.circuit;
	let Own {
		lefts,
		groups,
		claim,
		element,
		program_element,
	} = own;
	let lefts = &*lefts;
	let used = || lefts.iter().filter(|left| left.used);
	// The claims of each check made one, each under its own challenge: the
	// first under one.
	let mut count = 0;
	for (left, group) in used().zip(groups.iter_mut()) {
		group.clear();
		for side in 0..left.kind.claims() {
			claim_weights(circuit, shape, left, side, reduced.bus, scratch, claim);
			let scale = match count {
				0 => F::ONE,
				_ => transcript.challenge(),
			};
			count += 1;
			group.add(claim, scale);
		}
	}
	let checks = used().count();
	let groups = &groups[..checks];

	// To the rows: for each check, the sums over a row's bits it's of, each
	// under the weights of the rows it's under.
	let (rows, cols, per) = (1usize << shape.rows, 1usize << shape.cols, shape.per());
	let zeta = &mut scratch.zeta[..shape.rows];
	if checks == 0 {
		// With nothing to check, the rows are still opened: at a point that
		// nothing chose.
		point(&mut Field, transcript, zeta);
	} else {
		let n = per * checks;
		let mut buffers = scratch.rows[..2 * n * rows].chunks_exact_mut(rows);
		let mut sides = used().zip(groups).flat_map(|(left, group)| {
			let at = &left.at[shape.left(left.kind).1..];
			(0..per).map(move |j| (at, group, j))
		});
		let mut products: [Product; CHECKS * PER] = std::array::from_fn(|_| {
			let Some((at, group, j)) = sides.next() else {
				return Product {
					scale: F::ONE,
					f: &mut [],
					g: &mut [],
				};
			};
			let (f, g) = (buffers.next().expect("room"), buffers.next().expect("room"));
			match j {
				0 => {
					eq_table(at, f);
					rows_under(&group.row, table.words, cols, g);
				}
				1 => {
					next_table(at, f);
					rows_under(&group.before, table.words, cols, g);
				}
				_ => {
					eq_table(at, f);
					rows_under(&group.program, table.program, circuit.program_cols, g);
				}
			}
			Product {
				scale: F::ONE,
				f,
				g,
			}
		});
		let products = &mut products[..n];
		sumcheck::prove(
			products,
			&mut [],
			None,
			&mut [],
			transcript,
			&mut part.row_rounds,
			zeta,
		);
		for (end, product) in part.row_ends.iter_mut().zip(products.iter()) {
			*end = product.g[0];
		}
	}
	transcript.absorb_elements(&part.row_ends);

	// To the bits of a row: the weights of the bits the checks are of, made
	// one sum for the rows' bits and one for the program's, each check's
	// part under a challenge: a check's own and then the row before's for
	// the rows, and its own for the program.
	let mut of_rows = [F::ZERO; 2 * CHECKS];
	let of_rows = &mut of_rows[..2 * checks];
	scales(&mut Field, transcript, of_rows);
	let mut of_program = [F::ZERO; CHECKS];
	let of_program = &mut of_program[..shape.program.map_or(0, |_| checks)];
	scales(&mut Field, transcript, of_program);
	let rows_weights = &mut scratch.of_rows[..WORD << shape.cols];
	rows_weights.fill(F::ZERO);
	for (at, group) in groups.iter().enumerate() {
		for (part, scale) in [
			(&group.row, of_rows[2 * at]),
			(&group.before, of_rows[2 * at + 1]),
		] {
			for (weight, more) in rows_weights.iter_mut().zip(part) {
				*weight += scale * *more;
			}
		}
	}
	let at_zeta = &mut scratch.at_zeta[..rows];
	eq_table(zeta, at_zeta);
	let row_bits = &mut scratch.row_bits[..WORD << shape.cols];
	bits_at(at_zeta, table.words, cols, row_bits);
	let at_bits = &mut scratch.at_bits[..LOG_WORD + shape.cols];
	let mut products = [Product {
		scale: F::ONE,
		f: rows_weights,
		g: row_bits,
	}];
	let rounds = &mut part.bit_rounds;
	sumcheck::prove(
		&mut products,
		&mut [],
		None,
		&mut [],
		transcript,
		rounds,
		at_bits,
	);
	part.bit_end = products[0].g[0];
	transcript.absorb_elements(&[part.bit_end]);
	let mut at_program: &[F] = &[];
	if let Some(log_cols) = shape.program {
		let weights = &mut scratch.of_program[..WORD << log_cols];
		weights.fill(F::ZERO);
		for (group, scale) in groups.iter().zip(of_program.iter()) {
			for (weight, more) in weights.iter_mut().zip(&group.program) {
				*weight += *scale * *more;
			}
		}
		let bits = &mut scratch.program_bits[..WORD << log_cols];
		bits_at(at_zeta, table.program, circuit.program_cols, bits);
		let at = &mut scratch.at_program[..LOG_WORD + log_cols];
		let mut products = [Product {
			scale: F::ONE,
			f: weights,
			g: bits,
		}];
		let rounds = &mut part.program_rounds;
		sumcheck::prove(
			&mut products,
			&mut [],
			None,
			&mut [],
			transcript,
			rounds,
			at,
		);
		part.program_end = products[0].g[0];
		transcript.absorb_elements(&[part.program_end]);
		at_program = at;
	}

	// To the elements. The lowest seven coordinates of a bit's point say
	// which bit of its element it is: the rest, which element.
	let (packed, weights) = reduced.elements;
	element.clear();
	element.extend_from_slice(&at_bits[LOG_BITS..]);
	element.extend_from_slice(zeta);
	eq_table(element, weights);
	part.sums.copy_from_slice(&switch::sums(packed, weights));
	transcript.absorb_elements(&part.sums);
	program_element.clear();
	if let Some((packed, weights)) = reduced.program {
		program_element.extend_from_slice(&at_program[LOG_BITS..]);
		program_element.extend_from_slice(zeta);
		eq_table(program_element, weights);
		part.program_sums
			.copy_from_slice(&switch::sums(packed, weights));
		transcript.absorb_elements(&part.program_sums);
	}
}

/// What a check left, as the verifier has it: the point and the values
/// there, and the weights of the part of the point that says which
/// constraint, multiplication or list, and of the part that says which bit.
struct Heard<V> {
	used: bool,
	kind: Kind,
	at: Vec<V>,
	ends: [V; 3],
	each: Vec<V>,
	bits: Vec<V>,
}

impl<V: Clone> Heard<V> {
	/// The form of side `side` of what this check is of, in a table of
	/// `circuit`: `bus` is the bus's challenges.
	fn form<'a>(&'a self, circuit: &'a Circuit, side: usize, bus: &Option<(V, V)>) -> Form<'a, V> {
		match self.kind {
			Kind::Constraints => Form::Constraint {
				side: SIDES[side],
				each: &self.each,
				bits: &self.bits,
			},
			Kind::Muls => Form::Mul {
				side: FACTORS[side],
				each: &self.each,
			},
			Kind::Bus => {
				let (gamma, alpha) = bus.clone().expect("the bus's challenges");
				Form::Bus {
					lists: [&circuit.sends, &circuit.receives][side],
					each: &self.each,
					gamma,
					alpha,
				}
			}
		}
	}
}

/// What the verifier keeps of each table between the steps.
struct Held<V> {
	/// Its public values as they were taken in, a value for each word.
	public: Vec<V>,
	heard: [Heard<V>; CHECKS],
	/// Where its claims were brought to: the points of the elements of its
	/// rows and of its program, and the sums ring switching sent for each.
	element: Vec<V>,
	sums: Vec<V>,
	program_element: Vec<V>,
	program_sums: Vec<V>,
}

/// What a table's step needs in the verifier only while it's done: shared
/// by the tables, and big enough for the largest.
struct Spare<V> {
	tau: Vec<V>,
	scratch: Vec<V>,
	scales: Vec<V>,
	row_ends: Vec<V>,
	of_rows: Vec<V>,
	of_program: Vec<V>,
	zeta: Vec<V>,
	at_bits: Vec<V>,
	at_program: Vec<V>,
	bit: Vec<V>,
	word: Vec<V>,
	of_bits: Vec<V>,
}

/// The verifier's memory for checking proofs of tables of some circuits and
/// numbers of rows, over the arithmetic `A` and the transcript `S`: made
/// once. What a proof leaves to be opened, when the rest of it holds, is
/// kept here ([`Room::rest`]).
pub struct Room<'c, A: Alg, S: Script<A>> {
	plan: Plan,
	circuits: Vec<&'c Circuit>,
	held: Vec<Held<A::V>>,
	words: Vec<F>,
	spare: Spare<A::V>,
	thetas: Vec<A::V>,
	program_thetas: Vec<A::V>,
	added: Vec<A::V>,
	at: Vec<A::V>,
	values: Vec<A::V>,
	root: Option<S::Root>,
}

/// What a proof leaves to be opened, when all else of it holds: the
/// commitment to the tables' rows, as a root; the point; and what the rows'
/// polynomial is to be there, and the programs'.
pub struct Rest<'r, V, R> {
	pub root: &'r R,
	pub at: &'r [V],
	pub value: &'r V,
	pub joined: Option<&'r V>,
}

impl<'c, A: Alg, S: Script<A>> Room<'c, A, S> {
	/// Room for checking proofs of the tables `stated` says, made with
	/// `template`: of those circuits and numbers of rows, in that order.
	/// Their public values may be any. Allocates: made once.
	pub fn new(template: &Params, stated: &[Stated<'c>], alg: &mut A) -> Self {
		let plan = Plan::new(template, stated);
		let shapes = &plan.shapes;
		let most = |of: &dyn Fn(&Shape) -> usize| shapes.iter().map(of).max().unwrap_or(0);
		let zero = alg.zero();
		let values = |len: usize| vec![zero.clone(); len];
		let heard = |shape: &Shape, kind: Kind| Heard {
			used: false,
			kind,
			at: Vec::with_capacity(shape.left(kind).0),
			ends: [zero.clone(), zero.clone(), zero.clone()],
			each: values(1 << shape.which(kind)),
			bits: values(if kind == Kind::Constraints { WORD } else { 0 }),
		};
		let held = shapes
			.iter()
			.map(|shape| Held {
				public: values(shape.public),
				heard: [Kind::Constraints, Kind::Muls, Kind::Bus].map(|kind| heard(shape, kind)),
				element: Vec::with_capacity(shape.variables()),
				sums: values(BITS),
				program_element: Vec::with_capacity(shape.program_variables().unwrap_or(0)),
				program_sums: values(shape.program.map_or(0, |_| BITS)),
			})
			.collect();
		let checked = most(&|s| (LOG_WORD + s.constraints).max(s.muls).max(s.slots) + s.rows);
		let spare = Spare {
			tau: values(checked),
			scratch: values(checked),
			scales: values(3 * CHECKS),
			row_ends: values(CHECKS * PER),
			of_rows: values(2 * CHECKS),
			of_program: values(CHECKS),
			zeta: values(most(&|s| s.rows)),
			at_bits: values(most(&|s| LOG_WORD + s.cols)),
			at_program: values(most(&|s| s.program.map_or(0, |cols| LOG_WORD + cols))),
			bit: values(WORD),
			word: values(most(&|s| 1 << s.cols.max(s.program.unwrap_or(0)))),
			of_bits: values(BITS),
		};
		Self {
			circuits: stated.iter().map(|table| table.circuit).collect(),
			held,
			words: vec![F::ZERO; most(&|s| s.public)],
			spare,
			thetas: values(stated.len()),
			program_thetas: values(stated.len()),
			added: values(BITS),
			at: values(plan.rows.variables),
			values: values(1 + plan.params.join.iter().len()),
			root: None,
			plan,
		}
	}

	/// What the last proof checked leaves to be opened, if all else of it
	/// held.
	pub fn rest(&self) -> Option<Rest<'_, A::V, S::Root>> {
		let root = self.root.as_ref()?;
		Some(Rest {
			root,
			at: &self.at,
			value: &self.values[0],
			joined: self.values.get(1),
		})
	}

	/// The public values of table `table` as they were taken in, in the
	/// last proof checked: a value for each word.
	pub fn public(&self, table: usize) -> &[A::V] {
		&self.held[table].public
	}

	/// The parameters the opening is made with.
	pub fn params(&self) -> &Params {
		&self.plan.params
	}
}

/// Into `table`, the weights of the point `at`: of as many as it has
/// room for, the rest of it left as it was.
fn eq_on<A: Alg>(alg: &mut A, at: &[A::V], table: &mut [A::V]) {
	alg::eq_table(alg, at, &mut table[..1 << at.len()]);
}

/// Checks all of `proof` but the opening of its commitment: the tables
/// `stated` says, of the circuits and numbers of rows `room` was made for.
/// `programs` is the root of the commitment to their programs, if any of
/// the circuits has one. If the rest holds, what's left to be opened is in
/// `room` ([`Room::rest`]), with each table's public values as they were
/// taken in ([`Room::public`]). It's written over any arithmetic and its
/// transcript ([`crate::alg`]); [`Verifier`] is this over the field's, with
/// the opening. Nothing a proof holds can make this fail otherwise than by
/// saying no.
pub fn check<A: Alg, S: Script<A>>(
	alg: &mut A,
	script: &mut S,
	room: &mut Room<A, S>,
	stated: &[Stated],
	programs: Option<&S::Root>,
	proof: &Proof,
) -> Option<()> {
	room.root = None;
	assert!(
		stated.len() == room.circuits.len(),
		"tables other than those planned for"
	);
	for (at, table) in stated.iter().enumerate() {
		room.plan.holds_for(at, room.circuits[at], table);
	}
	let Room {
		plan,
		held,
		words,
		spare,
		thetas,
		program_thetas,
		added,
		at,
		values,
		root: kept,
		..
	} = room;
	assert!(
		programs.is_some() == plan.params.join.is_some(),
		"a program, or none"
	);
	if proof.parts.len() != stated.len() {
		return None;
	}
	let root = begin(
		alg,
		script,
		stated.len(),
		|at| stated[at],
		programs,
		&proof.root,
		words,
		|alg, script: &mut S, at, words| script.absorb_into(alg, words, &mut held[at].public),
	);
	let mut nonces = proof.nonces.iter().copied();

	// Each table's constraints and multiplications.
	let all = stated.iter().zip(&plan.shapes).zip(&proof.parts);
	for (((table, shape), part), held) in all.zip(held.iter_mut()) {
		check_checks(alg, script, table.circuit, shape, part, held, spare)?;
	}

	// The bus, of them all: all that's sent, multiplied together, is all
	// that's received.
	let mut bus = None;
	if plan.shapes.iter().any(Shape::bussed) {
		let gamma = script.ground(alg, plan.bus_bits(), || nonces.next())?;
		let alpha = script.challenge(alg);
		let (mut sent, mut received) = (alg.one(), alg.one());
		let all = stated.iter().zip(&plan.shapes).zip(&proof.parts);
		for (((table, shape), part), held) in all.zip(held.iter_mut()) {
			if part.bus.is_some() != shape.bussed() {
				return None;
			}
			let Some(proven) = &part.bus else {
				continue;
			};
			let depth = shape.slots + shape.rows;
			let heard = &mut held.heard[2];
			heard.at.clear();
			heard.at.resize(depth, alg.zero());
			let (rounds, ends, products) = (&proven.rounds, &proven.ends, &proven.products);
			let scratch = &mut spare.scratch[..depth];
			let (claims, products) = product::check(
				alg,
				script,
				depth,
				products,
				rounds,
				ends,
				&mut heard.at,
				scratch,
			)?;
			sent = alg.mul(&sent, &products[0]);
			received = alg.mul(&received, &products[1]);
			// With what the table itself sends: its public values, once.
			// No row has a place for such a list, where every list that's
			// received has one: so a list of nothing, which is `gamma`, is
			// put with what's received, and the two sides are of as many
			// lists.
			for list in &table.circuit.public_sends {
				let own = fingerprint_of(alg, list, &gamma, &alpha, &held.public);
				sent = alg.mul(&sent, &own);
				received = alg.mul(&received, &gamma);
			}
			let [sends, receives] = claims;
			heard.ends = [sends, receives, alg.zero()];
			eq_on(alg, &heard.at[..shape.slots], &mut heard.each);
			heard.used = true;
		}
		alg.same(&sent, &received)?;
		bus = Some((gamma, alpha));
	} else if proof.parts.iter().any(|part| part.bus.is_some()) {
		return None;
	}

	// Each table's claims, down to the elements.
	let all = stated.iter().zip(&plan.shapes).zip(&proof.parts);
	for (((table, shape), part), held) in all.zip(held.iter_mut()) {
		check_reduced(alg, script, table.circuit, shape, part, &bus, held, spare)?;
	}

	// One sum over the elements of them all.
	let tables = stated.len();
	let with_program = plan
		.shapes
		.iter()
		.filter(|shape| shape.program.is_some())
		.count();
	let (thetas, program_thetas) = (&mut thetas[..tables], &mut program_thetas[..with_program]);
	scales(alg, script, thetas);
	point(alg, script, program_thetas);
	let omega = script.ground(alg, plan.params.charge(LOG_BITS), || nonces.next())?;
	if nonces.next().is_some() {
		return None;
	}
	added.fill(alg.zero());
	let mut next_program = program_thetas.iter();
	for (held, theta) in held.iter().zip(thetas.iter()) {
		for (sum, more) in added.iter_mut().zip(&held.sums) {
			*sum = alg.add_mul(sum, theta, more);
		}
		if !held.program_sums.is_empty() {
			let theta = next_program.next().expect("a challenge for each program");
			for (sum, more) in added.iter_mut().zip(&held.program_sums) {
				*sum = alg.add_mul(sum, theta, more);
			}
		}
	}
	let claim = switch::claim(alg, &omega, added);

	// To a point: the weights there are each table's in its part of the
	// whole.
	if proof.values.len() != values.len() {
		return None;
	}
	let left = sumcheck::check(alg, script, None, claim, &proof.point_rounds, at)?;
	script.absorb_into(alg, &proof.values, values);
	let mut weight = alg.zero();
	let each = plan
		.shapes
		.iter()
		.zip(&plan.rows.at)
		.zip(held.iter())
		.zip(thetas.iter());
	for (((shape, part), held), theta) in each {
		let (part, variables) = (part.expect("every table has rows"), shape.variables());
		let own = switch::weight_at(alg, &omega, theta, &held.element, &at[..variables]);
		let within = part_at(alg, part.0, variables, at);
		weight = alg.add_mul(&weight, &within, &own);
	}
	let mut made = alg.mul(&values[0], &weight);
	if let Some(join) = plan.params.join {
		let (low, high) = at.split_at(join);
		// The programs' weights are nothing but where the lowest variables
		// are zeros.
		let mut zeros = alg.one();
		for r in low {
			let one = alg.one();
			let not = alg.add(&one, r);
			zeros = alg.mul(&zeros, &not);
		}
		let mut weight = alg.zero();
		let mut next_program = program_thetas.iter();
		let each = plan.shapes.iter().zip(&plan.programs.at).zip(held.iter());
		for ((shape, part), held) in each {
			if let (Some(variables), Some(part)) = (shape.program_variables(), part) {
				let theta = next_program.next().expect("a challenge for each program");
				let element = &held.program_element;
				let own = switch::weight_at(alg, &omega, theta, element, &high[..variables]);
				let within = part_at(alg, part.0, variables, high);
				weight = alg.add_mul(&weight, &within, &own);
			}
		}
		let scaled = alg.mul(&weight, &zeros);
		made = alg.add_mul(&made, &values[1], &scaled);
	}
	alg.same(&made, &left)?;
	*kept = Some(root);
	Some(())
}

/// Checks the constraints and the multiplications of a table of `circuit`:
/// what each leaves is kept in `held`.
fn check_checks<A: Alg, S: Script<A>>(
	alg: &mut A,
	script: &mut S,
	circuit: &Circuit,
	shape: &Shape,
	part: &Part,
	held: &mut Held<A::V>,
	spare: &mut Spare<A::V>,
) -> Option<()> {
	for heard in &mut held.heard {
		heard.used = false;
	}
	let [constraints, muls, _] = &mut held.heard;
	let both = [
		(
			constraints,
			&part.constraints,
			circuit.constraints.is_empty(),
		),
		(muls, &part.muls, circuit.muls.is_empty()),
	];
	for (heard, zero, none) in both {
		if zero.is_some() == none {
			return None;
		}
		let Some(zero) = zero else {
			continue;
		};
		let (variables, which) = (shape.left(heard.kind).0, shape.which(heard.kind));
		let tau = &mut spare.tau[..variables];
		point(alg, script, tau);
		heard.at.clear();
		heard.at.resize(variables, alg.zero());
		let nothing = alg.zero();
		let left = sumcheck::check(alg, script, Some(tau), nothing, &zero.rounds, &mut heard.at)?;
		heard.ends = script.absorb_elements(alg, &zero.ends);
		let made = alg.add_mul(&heard.ends[2], &heard.ends[0], &heard.ends[1]);
		alg.same(&made, &left)?;
		let first = match heard.kind {
			Kind::Constraints => {
				eq_on(alg, &heard.at[..LOG_WORD], &mut heard.bits);
				LOG_WORD
			}
			_ => 0,
		};
		eq_on(alg, &heard.at[first..first + which], &mut heard.each);
		heard.used = true;
	}
	Some(())
}

/// Follows the claims `held` keeps of a table of `circuit` down to its
/// elements, by what `part` has: where they're brought to is kept in
/// `held`, if all of it holds. `bus` is the bus's challenges.
#[allow(clippy::too_many_arguments)]
fn check_reduced<A: Alg, S: Script<A>>(
	alg: &mut A,
	script: &mut S,
	circuit: &Circuit,
	shape: &Shape,
	part: &Part,
	bus: &Option<(A::V, A::V)>,
	held: &mut Held<A::V>,
	spare: &mut Spare<A::V>,
) -> Option<()> {
	let Held {
		public,
		heard,
		element,
		sums,
		program_element,
		program_sums,
	} = held;
	let heard = &*heard;
	let used = || heard.iter().filter(|heard| heard.used);
	let checks = used().count();
	// The claims are made one, each under a challenge of its own, the first
	// under one: less what's the same on every row.
	let mut total = alg.zero();
	let mut count = 0;
	for heard in used() {
		for side in 0..heard.kind.claims() {
			let scale = match count {
				0 => alg.one(),
				_ => script.challenge(alg),
			};
			let fixed = heard.form(circuit, side, bus).fixed(alg, circuit, public);
			let rest = alg.add(&heard.ends[side], &fixed);
			total = alg.add_mul(&total, &scale, &rest);
			spare.scales[count] = scale;
			count += 1;
		}
	}

	// To the rows.
	let per = shape.per();
	if part.row_ends.len() != per * checks {
		return None;
	}
	let zeta = &mut spare.zeta[..shape.rows];
	let ends = &mut spare.row_ends[..per * checks];
	if checks == 0 {
		if !part.row_rounds.is_empty() {
			return None;
		}
		point(alg, script, zeta);
		script.absorb_into(alg, &part.row_ends, ends);
	} else {
		let left = sumcheck::check(alg, script, None, total, &part.row_rounds, zeta)?;
		script.absorb_into(alg, &part.row_ends, ends);
		// Each sum that was sent, under what its rows' weights are at the
		// point: the weights of the check's own point for a row's bits and
		// the program's, and those moved for the row before's.
		let mut made = alg.zero();
		for (heard, ends) in used().zip(ends.chunks_exact(per)) {
			let at = &heard.at[shape.left(heard.kind).1..];
			let own = alg::eq(alg, at, zeta);
			let next = next_at(alg, at, zeta);
			made = alg.add_mul(&made, &own, &ends[0]);
			made = alg.add_mul(&made, &next, &ends[1]);
			if per == 3 {
				made = alg.add_mul(&made, &own, &ends[2]);
			}
		}
		alg.same(&made, &left)?;
	}

	// To the bits of a row: the sums that were sent are made one, a check's
	// own and then the row before's each under a challenge, and the
	// program's likewise.
	let of_rows = &mut spare.of_rows[..2 * checks];
	scales(alg, script, of_rows);
	let of_program = &mut spare.of_program[..shape.program.map_or(0, |_| checks)];
	scales(alg, script, of_program);
	let (mut rows_left, mut program_left) = (alg.zero(), alg.zero());
	for (at, ends) in ends.chunks_exact(per).enumerate() {
		rows_left = alg.add_mul(&rows_left, &of_rows[2 * at], &ends[0]);
		rows_left = alg.add_mul(&rows_left, &of_rows[2 * at + 1], &ends[1]);
		if per == 3 {
			program_left = alg.add_mul(&program_left, &of_program[at], &ends[2]);
		}
	}
	let at_bits = &mut spare.at_bits[..LOG_WORD + shape.cols];
	let left = sumcheck::check(alg, script, None, rows_left, &part.bit_rounds, at_bits)?;
	let [bit_end] = script.absorb_elements(alg, &[part.bit_end]);
	// What the weights of the rows' bits are at the point: each claim's
	// own, read from the circuit there.
	let (bit, word) = (&mut spare.bit[..], &mut spare.word[..1 << shape.cols]);
	alg::eq_table(alg, &at_bits[..LOG_WORD], bit);
	alg::eq_table(alg, &at_bits[LOG_WORD..], word);
	let mut weight = alg.zero();
	let mut scales_of = spare.scales.iter();
	for (at, heard) in used().enumerate() {
		for side in 0..heard.kind.claims() {
			let scale = scales_of.next().expect("a scale for each claim");
			let form = heard.form(circuit, side, bus);
			let own = form.at(alg, circuit, Source::Row, bit, word);
			let before = form.at(alg, circuit, Source::Before, bit, word);
			let own = alg.mul(&of_rows[2 * at], &own);
			let both = alg.add_mul(&own, &of_rows[2 * at + 1], &before);
			weight = alg.add_mul(&weight, scale, &both);
		}
	}
	let made = alg.mul(&weight, &bit_end);
	alg.same(&made, &left)?;

	let at_program = &mut spare.at_program[..shape.program.map_or(0, |cols| LOG_WORD + cols)];
	let mut program_end = alg.zero();
	match shape.program {
		Some(cols) => {
			let rounds = &part.program_rounds;
			let left = sumcheck::check(alg, script, None, program_left, rounds, at_program)?;
			[program_end] = script.absorb_elements(alg, &[part.program_end]);
			let word = &mut spare.word[..1 << cols];
			alg::eq_table(alg, &at_program[..LOG_WORD], bit);
			alg::eq_table(alg, &at_program[LOG_WORD..], word);
			let mut weight = alg.zero();
			let mut scales_of = spare.scales.iter();
			for (heard, of_program) in used().zip(of_program.iter()) {
				for side in 0..heard.kind.claims() {
					let scale = scales_of.next().expect("a scale for each claim");
					let form = heard.form(circuit, side, bus);
					let own = form.at(alg, circuit, Source::Program, bit, word);
					let own = alg.mul(of_program, &own);
					weight = alg.add_mul(&weight, scale, &own);
				}
			}
			let made = alg.mul(&weight, &program_end);
			alg.same(&made, &left)?;
		}
		None if !part.program_rounds.is_empty() || part.program_end != F::ZERO => return None,
		None => {}
	}

	// To the elements: the sums that are sent are, under the weights of
	// the bits, the bits' polynomial at the point.
	if part.sums.len() != sums.len() || part.program_sums.len() != program_sums.len() {
		return None;
	}
	script.absorb_into(alg, &part.sums, sums);
	let of_bits = &mut spare.of_bits[..];
	alg::eq_table(alg, &at_bits[..LOG_BITS], of_bits);
	let made = alg::dot(alg, of_bits, sums);
	alg.same(&made, &bit_end)?;
	element.clear();
	element.extend_from_slice(&at_bits[LOG_BITS..]);
	element.extend_from_slice(zeta);
	program_element.clear();
	if shape.program.is_some() {
		script.absorb_into(alg, &part.program_sums, program_sums);
		alg::eq_table(alg, &at_program[..LOG_BITS], of_bits);
		let made = alg::dot(alg, of_bits, program_sums);
		alg.same(&made, &program_end)?;
		program_element.extend_from_slice(&at_program[LOG_BITS..]);
		program_element.extend_from_slice(zeta);
	}
	Some(())
}

/// What verifies proofs of tables of some circuits and numbers of rows,
/// over the field: its memory, made once.
pub struct Verifier<'c> {
	room: Room<'c, Field, Transcript>,
	commit: commit::Verifier,
}

impl<'c> Verifier<'c> {
	/// Room for verifying proofs of the tables `stated` says, made with
	/// `template`: of those circuits and numbers of rows, in that order.
	/// Allocates: made once.
	pub fn new(template: &Params, stated: &[Stated<'c>]) -> Self {
		let room = Room::new(template, stated, &mut Field);
		let commit = commit::Verifier::new(room.plan.params);
		Self { room, commit }
	}

	/// Whether `proof` shows the tables `stated` says to satisfy their
	/// circuits, and what they send on the bus to be what they receive:
	/// tables of the circuits and numbers of rows this was made for.
	/// `programs` is the root of the commitment to their programs, if any
	/// of the circuits has one. Nothing a proof holds can make this fail
	/// otherwise than by saying no.
	pub fn verify(
		&mut self,
		stated: &[Stated],
		programs: Option<&Hash>,
		proof: &Proof,
		transcript: &mut Transcript,
	) -> bool {
		if check(
			&mut Field,
			transcript,
			&mut self.room,
			stated,
			programs,
			proof,
		)
		.is_none()
		{
			return false;
		}
		let rest = self.room.rest().expect("what's left of a proof that held");
		let joiner = programs.zip(rest.joined.copied());
		let (at, value) = (rest.at, *rest.value);
		self.commit
			.verify(rest.root, joiner, at, value, &proof.opening, transcript)
	}
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::circuit::{Broken, Concrete, Ctx, Expr, Sum, Symbolic, balanced, compress};
	use crate::field::some_elements;
	use crate::multilinear;
	use crate::test_support::{FuzzRng, allocations_during};

	/// Parameters for a test: small, and with no work asked.
	pub(crate) fn small() -> Params {
		Params {
			variables: 0,
			log_rate: 1,
			arity: 2,
			last: 1,
			join: None,
			queries: 6,
			query_bits: 0,
			round_bits: 0,
		}
	}

	/// `count` words of no pattern, the same each time for a `seed`.
	fn words(seed: u8, count: usize) -> Vec<u32> {
		let mut rng = FuzzRng::new(u64::from(seed));
		(0..count).map(|_| rng.next() as u32).collect()
	}

	fn value_at(values: &[F], point: &[F]) -> F {
		multilinear::evaluate(values, point, &mut vec![F::ZERO; values.len() / 2 + 1])
	}

	/// A table that's kept whole: a circuit, its rows, its program and its
	/// public values.
	#[derive(Clone)]
	pub(crate) struct Whole {
		circuit: Circuit,
		words: Vec<u32>,
		program: Vec<u32>,
		public: Vec<u32>,
	}

	impl Whole {
		fn table(&self) -> Table<'_> {
			Table {
				circuit: &self.circuit,
				words: &self.words,
				program: &self.program,
				public: &self.public,
			}
		}

		/// A proof of this table alone, and the transcript as it leaves it.
		fn prove(&self) -> (Proof, Transcript) {
			prove_all(&small(), std::slice::from_ref(self))
		}

		/// Whether `proof` is taken for this table alone.
		fn takes(&self, proof: &Proof) -> bool {
			takes_all(&small(), std::slice::from_ref(self), proof)
		}
	}

	/// What's said of each of `wholes`.
	pub(crate) fn stated_of(wholes: &[Whole]) -> Vec<Stated<'_>> {
		wholes
			.iter()
			.map(|whole| Stated::of(&whole.table()))
			.collect()
	}

	/// The commitment to the programs of `wholes`, if any has one.
	fn programs(template: &Params, wholes: &[Whole]) -> Option<Joiner> {
		let tables: Vec<Table> = wholes.iter().map(Whole::table).collect();
		let any = wholes.iter().any(|whole| !whole.program.is_empty());
		any.then(|| commit_programs(template, &tables))
	}

	/// A proof of `wholes` together, and the transcript as it leaves it.
	pub(crate) fn prove_all(template: &Params, wholes: &[Whole]) -> (Proof, Transcript) {
		let tables: Vec<Table> = wholes.iter().map(Whole::table).collect();
		let stated = stated_of(wholes);
		let programs = programs(template, wholes);
		let mut prover = Prover::new(template, &stated);
		let mut proof = Proof::shaped(template, &stated);
		let mut transcript = Transcript::new(b"argument");
		prover.prove(&tables, programs.as_ref(), &mut transcript, &mut proof);
		(proof, transcript)
	}

	/// What checking `proof` for `wholes` together comes to, and the
	/// transcript as it leaves it.
	fn check_all(template: &Params, wholes: &[Whole], proof: &Proof) -> (bool, Transcript) {
		let stated = stated_of(wholes);
		let root = programs(template, wholes).map(|programs| programs.root());
		let mut verifier = Verifier::new(template, &stated);
		let mut transcript = Transcript::new(b"argument");
		let taken = verifier.verify(&stated, root.as_ref(), proof, &mut transcript);
		(taken, transcript)
	}

	/// Whether `proof` is taken for `wholes` together.
	pub(crate) fn takes_all(template: &Params, wholes: &[Whole], proof: &Proof) -> bool {
		check_all(template, wholes, proof).0
	}

	/// Rows of `circuit`, each `row` run with `free(at)` its free words.
	fn rows_of(
		circuit: &Circuit,
		rows: usize,
		free: impl Fn(usize) -> Vec<u32>,
		row: impl Fn(&mut Concrete),
	) -> Vec<u32> {
		let cols = 1 << circuit.log_cols;
		let mut all = vec![0; rows * cols];
		for (at, place) in all.chunks_exact_mut(cols).enumerate() {
			let free = free(at);
			let mut concrete = Concrete::new(place, &free, &[], &[], &[]);
			row(&mut concrete);
			concrete.finish();
		}
		all
	}

	/// A table of `rows` rows, each one compression of BLAKE3: with nothing
	/// but constraints.
	fn compressions(rows: usize) -> Whole {
		fn row<C: Ctx>(c: &mut C) {
			let cv: [C::V; 8] = std::array::from_fn(|_| c.free());
			let block: [C::V; 16] = std::array::from_fn(|_| c.free());
			let tail: [C::V; 4] = std::array::from_fn(|_| c.free());
			compress(c, &cv, &block, &tail);
		}
		let mut symbolic = Symbolic::new();
		row(&mut symbolic);
		let circuit = symbolic.finish(0, 0);
		let words = rows_of(&circuit, rows, |at| words(at as u8, 28), |c| row(c));
		Whole {
			circuit,
			words,
			program: Vec::new(),
			public: Vec::new(),
		}
	}

	/// A table of `rows` rows, each two additions: small, and with nothing
	/// but constraints.
	fn additions(rows: usize) -> Whole {
		fn row<C: Ctx>(c: &mut C) {
			let (a, b) = (c.free(), c.free());
			let sum = c.add(&a, &b);
			let turned = c.rotr(&sum, 3);
			c.add(&turned, &a);
		}
		let mut symbolic = Symbolic::new();
		row(&mut symbolic);
		let circuit = symbolic.finish(0, 0);
		let words = rows_of(
			&circuit,
			rows,
			|at| words(50u8.wrapping_add(at as u8), 2),
			|c| row(c),
		);
		Whole {
			circuit,
			words,
			program: Vec::new(),
			public: Vec::new(),
		}
	}

	/// What a row of the table below computes: with two free words and an
	/// element of four, a sum of the two with the row before's first, and
	/// what the program and the public value make of it.
	fn mixed_row<C: Ctx>(c: &mut C) -> [C::V; 4] {
		let element: [C::V; 4] = std::array::from_fn(|_| c.free());
		let (a, b) = (c.free(), c.free());
		let before = c.of(Source::Before, 4);
		let tag = c.of(Source::Program, 0);
		let public = c.of(Source::Public, 0);
		let sum = c.add(&a, &b);
		let more = c.add(&sum, &before);
		let masked = c.and(&more, &tag);
		let turned = c.rotr(&masked, 9);
		let mixed = c.xor(&turned, &public);
		c.checkpoint(&mixed);
		element
	}

	/// A table that uses all a circuit has: constraints, a multiplication,
	/// the bus, the row before, a program and a public value. A row's
	/// element squared is what its program holds; it sends its element
	/// under its program's first word, and receives the row before's under
	/// the public value. So what's sent is what's received when every
	/// program's first word is the public value.
	pub(crate) fn mixed_table(rows: usize, tags: &[u32]) -> Whole {
		let mut symbolic = Symbolic::new();
		let element = mixed_row(&mut symbolic);
		let at = symbolic.place(&element[0]);
		let own = Sum::of(Source::Row, at, 4);
		symbolic.mul(own.clone(), own.clone(), Sum::of(Source::Program, 4, 4));
		symbolic.send(vec![Sum::of(Source::Program, 0, 1), own]);
		let before = Sum::of(Source::Before, at, 4);
		symbolic.receive(vec![Sum::of(Source::Public, 0, 1), before]);
		let circuit = symbolic.finish(8, 1);
		assert_eq!(circuit.log_cols, 4);

		let public = vec![9u32];
		let free: Vec<Vec<u32>> = (0..rows)
			.map(|at| words(100u8.wrapping_add(at as u8), 6))
			.collect();
		let (mut all, mut program) = (vec![0; rows * 16], Vec::new());
		for (at, place) in all.as_chunks_mut::<16>().0.iter_mut().enumerate() {
			// The program: the number the row sends under, and its
			// element squared.
			let mut element = [F::ZERO];
			pack(&free[at][..4], &mut element);
			let squared = element[0].square();
			let squared = (0..4).map(|i| (squared.0 >> (32 * i)) as u32);
			let mut held = vec![tags[at % tags.len()], 0, 0, 0];
			held.extend(squared);
			// All that's read of the row before is its fifth word, which
			// is free.
			let mut before = vec![0u32; 5];
			before[4] = free[(at + rows - 1) % rows][4];
			let mut concrete = Concrete::new(place, &free[at], &before, &held, &public);
			mixed_row(&mut concrete);
			concrete.finish();
			program.extend(held);
		}
		Whole {
			circuit,
			words: all,
			program,
			public,
		}
	}

	/// A table whose rows each put a number and an element on the bus:
	/// those of `lists`, in the first rows, and nothing in the rest. They're
	/// sent if `sends`, and received if not.
	fn passing(sends: bool, lists: &[(u32, F)], rows: usize) -> Whole {
		let mut symbolic = Symbolic::new();
		let free: [Expr; 5] = std::array::from_fn(|_| symbolic.free());
		let at = symbolic.place(&free[0]);
		let list = vec![Sum::of(Source::Row, at + 4, 1), Sum::of(Source::Row, at, 4)];
		match sends {
			true => symbolic.send(list),
			false => symbolic.receive(list),
		}
		let circuit = symbolic.finish(0, 0);
		let mut all = vec![0u32; rows << circuit.log_cols];
		for (row, (number, element)) in all.as_chunks_mut::<8>().0.iter_mut().zip(lists) {
			for (i, word) in row[..4].iter_mut().enumerate() {
				*word = (element.0 >> (32 * i)) as u32;
			}
			row[4] = *number;
		}
		Whole {
			circuit,
			words: all,
			program: Vec::new(),
			public: Vec::new(),
		}
	}

	/// Two tables of which the first sends what the second receives, in
	/// another order: the first of twice the rows, half of which send
	/// nothing.
	fn passed() -> [Whole; 2] {
		let elements = some_elements(77, 4);
		let lists: Vec<(u32, F)> = (5..9).zip(elements).collect();
		let turned = [lists[2], lists[0], lists[3], lists[1]];
		[passing(true, &lists, 8), passing(false, &turned, 4)]
	}

	/// A table with no constraint, multiplication or list: its rows are
	/// committed to and opened, and that's all.
	fn nothing() -> Whole {
		Whole {
			circuit: Circuit {
				log_cols: 3,
				..Circuit::default()
			},
			words: words(1, 32),
			program: Vec::new(),
			public: Vec::new(),
		}
	}

	/// A table whose rows each receive a word, and which sends its public
	/// values, a list each, once: what's sent is what's received when the
	/// rows hold the public values, in any order.
	fn announced(public: &[u32], held: &[u32]) -> Whole {
		let mut symbolic = Symbolic::new();
		let free: [Expr; 4] = std::array::from_fn(|_| symbolic.free());
		let at = symbolic.place(&free[0]);
		symbolic.receive(vec![Sum::of(Source::Row, at, 1)]);
		for word in 0..public.len() {
			symbolic.send_public(vec![Sum::of(Source::Public, word, 1)]);
		}
		let circuit = symbolic.finish(0, public.len());
		let words = held.iter().flat_map(|word| [*word, 0, 0, 0]).collect();
		Whole {
			circuit,
			words,
			program: Vec::new(),
			public: public.to_vec(),
		}
	}

	/// A table whose rows each hold an element, its square and its cube,
	/// which three multiplications say: a number of them that's no power
	/// of two.
	fn cubes(rows: usize) -> Whole {
		let mut symbolic = Symbolic::new();
		let free: [Expr; 12] = std::array::from_fn(|_| symbolic.free());
		let at = symbolic.place(&free[0]);
		let [one, two, three] = [0, 4, 8].map(|by| Sum::of(Source::Row, at + by, 4));
		symbolic.mul(one.clone(), one.clone(), two.clone());
		symbolic.mul(one.clone(), two.clone(), three.clone());
		symbolic.mul(two, one, three);
		let circuit = symbolic.finish(0, 0);
		let mut words = Vec::new();
		for element in some_elements(rows as u64, rows) {
			let square = element.square();
			for power in [element, square, square * element] {
				words.extend((0..4).map(|i| (power.0 >> (32 * i)) as u32));
			}
			words.extend([0; 4]);
		}
		Whole {
			circuit,
			words,
			program: Vec::new(),
			public: Vec::new(),
		}
	}

	#[test]
	fn public_values_sent() {
		// What a table sends of its public values, once and by no row, the
		// verifier puts in itself: with what's received, the rows' lists.
		let whole = announced(&[7, 8, 9, 10], &[9, 7, 10, 8]);
		assert!(balanced(&[whole.table()]));
		let (proof, prover) = whole.prove();
		assert_eq!(
			check_all(&small(), std::slice::from_ref(&whole), &proof),
			(true, prover)
		);
		// Other public values aren't what the rows receive.
		let mut other = whole.clone();
		other.public[2] = 11;
		assert!(!other.takes(&proof));
		assert!(!other.takes(&other.prove().0));
		// Nor are values a row receives twice.
		let twice = announced(&[7, 8, 9, 10], &[9, 7, 9, 8]);
		assert!(!balanced(&[twice.table()]));
		assert!(!twice.takes(&twice.prove().0));
	}

	#[test]
	fn a_bus_of_one_list() {
		// A table of one row that sends one list, and another that
		// receives it: products of one element, with nothing to prove of
		// them.
		let lists = [(5, some_elements(3, 1)[0])];
		let pair = [passing(true, &lists, 1), passing(false, &lists, 1)];
		let (proof, prover) = prove_all(&small(), &pair);
		let bus = proof.parts[0].bus.as_ref().expect("a bus");
		assert!(bus.rounds.is_empty() && bus.ends.is_empty());
		assert_eq!(check_all(&small(), &pair, &proof), (true, prover));
		let other = [
			passing(true, &lists, 1),
			passing(false, &[(6, lists[0].1)], 1),
		];
		assert!(!takes_all(&small(), &other, &prove_all(&small(), &other).0));
	}

	#[test]
	fn multiplications_of_no_power_of_two() {
		// Three multiplications, and room for four: the fourth is of
		// nothing, and holds.
		for rows in [1, 4] {
			let whole = cubes(rows);
			assert_eq!(whole.table().broken(), None);
			assert!(whole.takes(&whole.prove().0), "{rows} rows");
			let mut broken = whole.clone();
			broken.words[9] ^= 1;
			assert!(matches!(
				broken.table().broken(),
				Some(Broken::Mul { row: 0, .. })
			));
			assert!(!broken.takes(&broken.prove().0), "{rows} rows");
		}
	}

	#[test]
	fn pack_makes_four_words_an_element() {
		// Four words to an element, the first the lowest.
		let mut packed = [F::ZERO; 2];
		pack(&[1, 2, 3, 4, 0xffff_ffff, 0, 0, 0x8000_0000], &mut packed);
		assert_eq!(packed[0], F(1 | 2 << 32 | 3 << 64 | 4 << 96));
		assert_eq!(packed[1], F(0xffff_ffff | 1 << 127));
		pack(&[], &mut []);
	}

	#[test]
	#[should_panic(expected = "words of another number")]
	fn packing_into_room_of_another_size() {
		pack(&[1, 2, 3, 4], &mut [F::ZERO; 2]);
	}

	#[test]
	fn the_row_before() {
		// The weights of a point, each moved to the row before: as a table,
		// and at a point by the two points alone.
		assert_eq!(next_at(&mut Field, &[], &[]), F::ONE);
		for variables in 1..6 {
			let at = some_elements(variables as u64, variables);
			let zeta = some_elements(variables as u64 + 50, variables);
			let rows = 1usize << variables;
			let mut table = vec![F::ZERO; rows];
			next_table(&at, &mut table);
			assert_eq!(
				next_at(&mut Field, &at, &zeta),
				value_at(&table, &zeta),
				"{variables} variables"
			);
			// At a row, it's the weight of the row after: and of the first
			// row, at the last.
			let mut own = vec![F::ZERO; rows];
			eq_table(&at, &mut own);
			for row in 0..rows {
				assert_eq!(table[row], own[(row + 1) % rows]);
			}
		}
	}

	#[test]
	fn each_polynomial_has_a_part() {
		// Each polynomial has a part of the whole, the largest first, and
		// each part begins at a multiple of its length.
		let layout = Layout::new(&[Some(3), None, Some(5), Some(3)], 0);
		assert_eq!(
			layout.at,
			[Some((32, 3)), None, Some((0, 5)), Some((40, 3))]
		);
		assert_eq!(layout.variables, 6);
		assert_eq!(layout.range(0), Some(32..40));
		assert_eq!(layout.range(1), None);
		assert_eq!(Layout::new(&[Some(3)], 0).variables, 3);
		assert_eq!(Layout::new(&[Some(3)], 5).variables, 5);
		assert_eq!(Layout::new(&[None, None], 2).at, [None, None]);
		// How much of a point is in a part is the polynomial that's one at
		// the part's corners and nothing at the others.
		let r = some_elements(4, 6);
		for (at, variables) in [(32, 3), (0, 5), (40, 3), (0, 6), (63, 0)] {
			let within = |corner: usize| F(u128::from(corner >> variables == at >> variables));
			let table: Vec<F> = (0..64).map(within).collect();
			assert_eq!(part_at(&mut Field, at, variables, &r), value_at(&table, &r));
		}
	}

	#[test]
	fn the_bits_of_rows_at_a_point() {
		// For each bit of a row, the sum over the rows of that bit under
		// the rows' weights: on one thread, and divided among several.
		crate::par::tests::started();
		for (rows, cols) in [(1, 4), (4, 4), (8, 8), (64, 1 << 9)] {
			let all = words(rows as u8, rows * cols);
			let weights = some_elements(cols as u64, rows);
			let mut bits = vec![F::ZERO; WORD * cols];
			bits_at(&weights, &all, cols, &mut bits);
			for (at, bit) in bits.iter().enumerate() {
				let (word, j) = (at / WORD, at % WORD);
				let mut sum = F::ZERO;
				for (row, weight) in weights.iter().enumerate() {
					if all[row * cols + word] >> j & 1 == 1 {
						sum += *weight;
					}
				}
				assert_eq!(*bit, sum, "{rows} rows of {cols}: bit {at}");
			}
		}
	}

	#[test]
	fn constraints_alone() {
		// Rows that are compressions, and smaller ones: nothing but
		// constraints. One row is a table with no variable for its rows.
		for whole in [compressions(2), additions(1), additions(8)] {
			assert_eq!(whole.table().broken(), None);
			let (proof, prover) = whole.prove();
			assert!(whole.takes(&proof), "{} rows", whole.table().rows());
			let part = &proof.parts[0];
			assert!(part.muls.is_none() && part.bus.is_none());
			assert!(part.program_rounds.is_empty() && part.program_sums.is_empty());
			// The verifier takes the same steps.
			let whole = std::slice::from_ref(&whole);
			assert_eq!(check_all(&small(), whole, &proof), (true, prover));
		}
	}

	#[test]
	fn everything_a_circuit_has() {
		// A table that uses all a circuit has.
		for rows in [2, 8] {
			let whole = mixed_table(rows, &[9]);
			assert_eq!(whole.table().broken(), None);
			assert!(balanced(&[whole.table()]));
			let (proof, prover) = whole.prove();
			assert!(whole.takes(&proof), "{rows} rows");
			let part = &proof.parts[0];
			assert!(part.constraints.is_some() && part.muls.is_some() && part.bus.is_some());
			assert_eq!((part.sums.len(), part.program_sums.len()), (128, 128));
			assert_eq!(proof.values.len(), 2);
			let whole = std::slice::from_ref(&whole);
			assert_eq!(check_all(&small(), whole, &proof), (true, prover));
		}
	}

	#[test]
	fn nothing_to_check() {
		// A circuit that says nothing of its rows: they're committed to and
		// opened, and that's all.
		let whole = nothing();
		let (proof, _) = whole.prove();
		assert!(whole.takes(&proof));
		assert!(proof.parts[0].row_rounds.is_empty() && proof.parts[0].row_ends.is_empty());
		let mut altered = proof.clone();
		altered.parts[0].row_rounds.push([F::ZERO; 2]);
		assert!(!whole.takes(&altered));
	}

	#[test]
	fn not_satisfied() {
		// Rows that don't satisfy the circuit are proven, and the proof is
		// refused: whichever kind of thing it is that's not so.
		let whole = mixed_table(4, &[9]);
		// A constraint: a word that's to be a sum.
		let mut broken = mixed_table(4, &[9]);
		broken.words[16 + 6] ^= 1 << 13;
		assert!(matches!(
			broken.table().broken(),
			Some(Broken::Constraint { row: 1, .. })
		));
		assert!(!broken.takes(&broken.prove().0));
		// A multiplication: an element whose square the program hasn't.
		// The bus is still balanced, as the same element is sent and
		// received.
		let mut broken = mixed_table(4, &[9]);
		broken.words[32] ^= 1;
		assert!(matches!(
			broken.table().broken(),
			Some(Broken::Mul { row: 2, .. })
		));
		assert!(balanced(&[broken.table()]));
		assert!(!broken.takes(&broken.prove().0));
		// The bus: a row that sends under a number nothing is received
		// under. Nothing else is broken.
		let broken = mixed_table(4, &[9, 9, 9, 8]);
		assert_eq!(broken.table().broken(), None);
		assert!(!balanced(&[broken.table()]));
		assert!(!broken.takes(&broken.prove().0));
		// And a proof of rows that do satisfy it isn't a proof for another
		// public value, another program, or other rows' worth.
		let (proof, _) = whole.prove();
		assert!(whole.takes(&proof));
		let mut other = mixed_table(4, &[9]);
		other.public[0] = 8;
		assert!(!other.takes(&proof));
		let mut other = mixed_table(4, &[9]);
		other.program[5] ^= 1;
		assert!(!other.takes(&proof));
		let more = mixed_table(8, &[9]);
		assert!(!more.takes(&Proof::shaped(
			&small(),
			&stated_of(std::slice::from_ref(&more))
		)));
	}

	#[test]
	fn several_tables() {
		// What one table sends, another receives: neither is proven by
		// itself, and the two are together.
		let pair = passed();
		let tables = [pair[0].table(), pair[1].table()];
		assert!(balanced(&tables));
		assert!(!balanced(&tables[..1]) && !balanced(&tables[1..]));
		for alone in &pair {
			assert!(!alone.takes(&alone.prove().0));
		}
		let (proof, prover) = prove_all(&small(), &pair);
		assert_eq!(check_all(&small(), &pair, &proof), (true, prover));
		assert_eq!(proof.parts.len(), 2);

		// With others that have nothing to do with them, of other sizes,
		// with a program and without: in any order.
		let [sender, receiver] = pair;
		let all = [
			additions(2),
			sender,
			mixed_table(4, &[9]),
			receiver,
			compressions(1),
		];
		let (proof, prover) = prove_all(&small(), &all);
		assert_eq!(check_all(&small(), &all, &proof), (true, prover));
		assert_eq!(proof.parts.len(), 5);
		assert_eq!(proof.values.len(), 2);
		// Each part is its own table's: the same proof isn't one for the
		// tables in another order.
		let mut turned = all;
		turned.swap(1, 3);
		assert!(!takes_all(&small(), &turned, &proof));
	}

	#[test]
	fn several_tables_not_satisfied() {
		// A list that's received and wasn't sent.
		let [sender, mut receiver] = passed();
		receiver.words[8] ^= 1;
		let pair = [sender, receiver];
		assert!(!balanced(&[pair[0].table(), pair[1].table()]));
		assert!(!takes_all(&small(), &pair, &prove_all(&small(), &pair).0));
		// One that's sent twice and received once.
		let [mut sender, receiver] = passed();
		let first: Vec<u32> = sender.words[..8].to_vec();
		sender.words[32..40].copy_from_slice(&first);
		let pair = [sender, receiver];
		assert!(!takes_all(&small(), &pair, &prove_all(&small(), &pair).0));
		// And a table among several that doesn't satisfy its own circuit,
		// the bus being as it should.
		let [sender, receiver] = passed();
		let mut broken = additions(4);
		broken.words[6] ^= 1;
		assert!(matches!(
			broken.table().broken(),
			Some(Broken::Constraint { row: 1, .. })
		));
		let all = [sender, broken, receiver];
		assert!(!takes_all(&small(), &all, &prove_all(&small(), &all).0));
	}

	#[test]
	fn nothing_of_several_tables_can_be_changed() {
		let [sender, receiver] = passed();
		let all = [sender, mixed_table(2, &[9]), receiver, mixed_table(4, &[9])];
		let (proof, _) = prove_all(&small(), &all);
		assert!(takes_all(&small(), &all, &proof));
		let refused = |what: &str, alter: &dyn Fn(&mut Proof)| {
			let mut altered = proof.clone();
			alter(&mut altered);
			assert!(!takes_all(&small(), &all, &altered), "{what}");
		};
		// Two programs, of unlike lengths, are one polynomial that joins:
		// and the tables' rows are one.
		assert_eq!(proof.values.len(), 2);
		for part in 0..4 {
			refused("the bits' value", &|p| p.parts[part].bit_end += F::ONE);
			refused("a sum", &|p| p.parts[part].sums[part] += F::ONE);
			refused("a sum over a row", &|p| p.parts[part].row_ends[0] += F::ONE);
			refused("a product", &|p| {
				p.parts[part].bus.as_mut().unwrap().products[1] += F::ONE
			});
		}
		for part in [1, 3] {
			refused("a program's value", &|p| {
				p.parts[part].program_end += F::ONE
			});
			refused("a program's sum", &|p| {
				p.parts[part].program_sums[100] += F::ONE
			});
		}
		// What two tables send and receive, each made wrong so the two
		// together still come to the same.
		refused("two products", &|p| {
			let by = F(3);
			p.parts[0].bus.as_mut().unwrap().products[0] *= by;
			p.parts[2].bus.as_mut().unwrap().products[1] *= by;
		});
		refused("parts in another order", &|p| p.parts.swap(1, 3));
		refused("a part fewer", &|p| {
			p.parts.pop();
		});
		refused("a part more", &|p| p.parts.push(proof.parts[0].clone()));
		refused("a value at the point", &|p| p.values[1] += F::ONE);
		// And a program of any one of them that's another.
		let [sender, receiver] = passed();
		let mut other = mixed_table(4, &[9]);
		other.program[9] ^= 1;
		let others = [sender, mixed_table(2, &[9]), receiver, other];
		assert!(!takes_all(&small(), &others, &proof));
	}

	#[test]
	fn nothing_of_a_proof_can_be_changed() {
		let whole = mixed_table(4, &[9]);
		let (proof, _) = whole.prove();
		assert!(whole.takes(&proof));
		let refused = |what: &str, alter: &dyn Fn(&mut Proof)| {
			let mut altered = proof.clone();
			alter(&mut altered);
			assert!(!whole.takes(&altered), "{what}");
		};
		refused("the root", &|p| p.root[0] ^= 1);
		for side in 0..3 {
			refused("a side of the constraints", &|p| {
				p.parts[0].constraints.as_mut().unwrap().ends[side] += F::ONE
			});
			refused("a side of the multiplications", &|p| {
				p.parts[0].muls.as_mut().unwrap().ends[side] += F::ONE
			});
		}
		for at in 0..proof.parts[0].constraints.as_ref().unwrap().rounds.len() {
			refused("a round of the constraints", &|p| {
				p.parts[0].constraints.as_mut().unwrap().rounds[at][0] += F::ONE
			});
		}
		for at in 0..proof.parts[0].muls.as_ref().unwrap().rounds.len() {
			refused("a round of the multiplications", &|p| {
				p.parts[0].muls.as_mut().unwrap().rounds[at][1] += F::ONE
			});
		}
		refused("a product", &|p| {
			p.parts[0].bus.as_mut().unwrap().products[0] += F::ONE
		});
		refused("both products", &|p| {
			let bus = p.parts[0].bus.as_mut().unwrap();
			bus.products[0] += F::ONE;
			bus.products[1] += F::ONE;
		});
		let bus = proof.parts[0].bus.as_ref().unwrap();
		for at in 0..bus.ends.len() {
			for (table, end) in [(0, 0), (1, 1)] {
				refused("an end of the bus", &|p| {
					p.parts[0].bus.as_mut().unwrap().ends[at][table][end] += F::ONE
				});
			}
		}
		for at in 0..bus.rounds.len() {
			refused("a round of the bus", &|p| {
				p.parts[0].bus.as_mut().unwrap().rounds[at][0] += F::ONE
			});
		}
		for at in 0..proof.parts[0].row_rounds.len() {
			refused("a round of the rows", &|p| {
				p.parts[0].row_rounds[at][0] += F::ONE
			});
		}
		for at in 0..proof.parts[0].row_ends.len() {
			refused("a sum over a row", &|p| p.parts[0].row_ends[at] += F::ONE);
		}
		for at in 0..proof.parts[0].bit_rounds.len() {
			refused("a round of the bits", &|p| {
				p.parts[0].bit_rounds[at][1] += F::ONE
			});
		}
		refused("the bits' value", &|p| p.parts[0].bit_end += F::ONE);
		for at in 0..proof.parts[0].program_rounds.len() {
			refused("a round of the program", &|p| {
				p.parts[0].program_rounds[at][0] += F::ONE
			});
		}
		refused("the program's value", &|p| p.parts[0].program_end += F::ONE);
		for at in [0, 1, 64, 127] {
			refused("a sum", &|p| p.parts[0].sums[at] += F::ONE);
			refused("a sum of the program", &|p| {
				p.parts[0].program_sums[at] += F::ONE
			});
		}
		refused("two sums", &|p| {
			p.parts[0].sums[3] += F(9);
			p.parts[0].sums[4] += F(9);
		});
		for at in 0..proof.point_rounds.len() {
			refused("a round to the point", &|p| p.point_rounds[at][0] += F::ONE);
		}
		refused("the rows' value", &|p| p.values[0] += F::ONE);
		refused("the program's value at the point", &|p| {
			p.values[1] += F::ONE
		});
		refused("the opening", &|p| p.opening.last[0] += F::ONE);
	}

	#[test]
	fn a_proof_of_another_shape() {
		// A proof that's not of the shape the circuit makes it is refused,
		// and not otherwise objected to.
		let whole = mixed_table(4, &[9]);
		let (proof, _) = whole.prove();
		let refused = |what: &str, alter: &dyn Fn(&mut Proof)| {
			let mut altered = proof.clone();
			alter(&mut altered);
			assert!(!whole.takes(&altered), "{what}");
		};
		refused("no constraints", &|p| p.parts[0].constraints = None);
		refused("no multiplications", &|p| p.parts[0].muls = None);
		refused("no bus", &|p| p.parts[0].bus = None);
		refused("a round of the constraints fewer", &|p| {
			p.parts[0].constraints.as_mut().unwrap().rounds.pop();
		});
		refused("a level of the bus fewer", &|p| {
			p.parts[0].bus.as_mut().unwrap().ends.pop();
		});
		refused("a round of the bus more", &|p| {
			p.parts[0].bus.as_mut().unwrap().rounds.push([F::ZERO; 2])
		});
		refused("a sum over a row fewer", &|p| {
			p.parts[0].row_ends.pop();
		});
		refused("a sum over a row more", &|p| {
			p.parts[0].row_ends.push(F::ZERO)
		});
		refused("no rounds of the rows", &|p| p.parts[0].row_rounds.clear());
		refused("no rounds of the bits", &|p| p.parts[0].bit_rounds.clear());
		refused("no rounds of the program", &|p| {
			p.parts[0].program_rounds.clear()
		});
		refused("a sum fewer", &|p| {
			p.parts[0].sums.pop();
		});
		refused("no sums of the program", &|p| {
			p.parts[0].program_sums.clear()
		});
		refused("a value fewer", &|p| {
			p.values.pop();
		});
		refused("a value more", &|p| p.values.push(F::ZERO));
		refused("no values", &|p| p.values.clear());
		refused("a round to the point fewer", &|p| {
			p.point_rounds.pop();
		});
		refused("a number more", &|p| p.nonces.push(0));
		refused("nothing", &|p| *p = Proof::default());

		// And of a circuit that has none of them, a proof that has.
		let plain = additions(2);
		let (plain_proof, _) = plain.prove();
		let refused = |what: &str, alter: &dyn Fn(&mut Proof)| {
			let mut altered = plain_proof.clone();
			alter(&mut altered);
			assert!(!plain.takes(&altered), "{what}");
		};
		refused("multiplications", &|p| {
			p.parts[0].muls = proof.parts[0].muls.clone()
		});
		refused("a bus", &|p| p.parts[0].bus = proof.parts[0].bus.clone());
		refused("rounds of a program", &|p| {
			p.parts[0].program_rounds.push([F::ZERO; 2])
		});
		refused("a program's value", &|p| p.parts[0].program_end = F::ONE);
		refused("sums of a program", &|p| {
			p.parts[0].program_sums = proof.parts[0].program_sums.clone()
		});
		refused("a value joined", &|p| p.values.push(F::ZERO));
		refused("no constraints", &|p| p.parts[0].constraints = None);
	}

	#[test]
	fn work_is_asked_for() {
		// With work asked for the challenges that want it.
		let whole = [mixed_table(2, &[9])];
		let mut template = small();
		template.round_bits = 125;
		let (proof, _) = prove_all(&template, &whole);
		// One for the bus, and one for ring switching.
		assert_eq!(proof.nonces.len(), 2);
		assert_eq!(Proof::nonces_of(&template, &stated_of(&whole)), 2);
		assert!(takes_all(&template, &whole, &proof));
		for at in 0..2 {
			let mut altered = proof.clone();
			altered.nonces[at] ^= 1 << 50;
			assert!(!takes_all(&template, &whole, &altered));
			let mut without = proof.clone();
			without.nonces.remove(at);
			assert!(!takes_all(&template, &whole, &without));
		}
		assert_eq!(Proof::nonces_of(&small(), &stated_of(&whole)), 0);
	}

	/// That `shaped` has the shape of `proof`, in all the tables and the
	/// parameters fix.
	fn same_shape(shaped: &Proof, proof: &Proof) {
		assert!(shaped.nonces.capacity() >= proof.nonces.len());
		assert_eq!(shaped.parts.len(), proof.parts.len());
		for (shaped, part) in shaped.parts.iter().zip(&proof.parts) {
			for (shaped, zero) in [
				(&shaped.constraints, &part.constraints),
				(&shaped.muls, &part.muls),
			] {
				let rounds = |zero: &Option<Zero>| zero.as_ref().map(|zero| zero.rounds.len());
				assert_eq!(rounds(shaped), rounds(zero));
			}
			let sizes =
				|bus: &Option<Bus>| bus.as_ref().map(|bus| (bus.rounds.len(), bus.ends.len()));
			assert_eq!(sizes(&shaped.bus), sizes(&part.bus));
			assert_eq!(shaped.row_rounds.len(), part.row_rounds.len());
			assert_eq!(shaped.row_ends.len(), part.row_ends.len());
			assert_eq!(shaped.bit_rounds.len(), part.bit_rounds.len());
			assert_eq!(shaped.program_rounds.len(), part.program_rounds.len());
			assert_eq!(shaped.sums.len(), part.sums.len());
			assert_eq!(shaped.program_sums.len(), part.program_sums.len());
		}
		assert_eq!(shaped.point_rounds.len(), proof.point_rounds.len());
		assert_eq!(shaped.values.len(), proof.values.len());
	}

	#[test]
	fn a_shaped_proof_has_a_proofs_shape() {
		// What stands in a proof's place has a proof's shape, and a proof
		// is made in it: for tables of every kind, with work asked and
		// without.
		let [sender, receiver] = passed();
		let mut worked = small();
		worked.round_bits = 125;
		worked.query_bits = 3;
		let sets = [
			vec![additions(2)],
			vec![mixed_table(4, &[9])],
			vec![nothing()],
			vec![
				sender,
				mixed_table(2, &[9]),
				receiver,
				additions(1),
				mixed_table(4, &[9]),
			],
		];
		for template in [small(), worked] {
			for set in &sets {
				let (proof, _) = prove_all(&template, set);
				let stated = stated_of(set);
				same_shape(&Proof::shaped(&template, &stated), &proof);
				assert_eq!(proof.nonces.len(), Proof::nonces_of(&template, &stated));
				assert!(takes_all(&template, set, &proof));
			}
		}
	}

	/// Proves and checks `firsts`, then `seconds` and then `firsts` again,
	/// with one prover and one verifier: each proof as if made by a prover
	/// made for it. The last proof is given.
	fn proven_in_one_room(template: &Params, firsts: &[Whole], seconds: &[Whole]) -> Proof {
		let stated = stated_of(firsts);
		let mut prover = Prover::new(template, &stated);
		let mut verifier = Verifier::new(template, &stated);
		let mut proof = Proof::shaped(template, &stated);
		for set in [firsts, seconds, firsts] {
			// The tables, of the circuits the prover was made for.
			let tables: Vec<Table> = set
				.iter()
				.zip(firsts)
				.map(|(whole, first)| Table {
					circuit: &first.circuit,
					..whole.table()
				})
				.collect();
			let programs = commit_programs(template, &tables);
			let mut transcript = Transcript::new(b"argument");
			prover.prove(&tables, Some(&programs), &mut transcript, &mut proof);
			assert_eq!(proof, prove_all(template, set).0);
			let stated: Vec<Stated> = tables.iter().map(Stated::of).collect();
			let mut transcript = Transcript::new(b"argument");
			assert!(verifier.verify(&stated, Some(&programs.root()), &proof, &mut transcript));
		}
		proof
	}

	/// `firsts`, with other rows of the same tables.
	fn others_of(firsts: &[Whole]) -> Vec<Whole> {
		let mut seconds = firsts.to_vec();
		// The same rows, each a row on: the last first.
		seconds[0].words.rotate_right(16);
		seconds[0].program.rotate_right(8);
		let (len, rows) = (seconds[1].words.len(), seconds[1].table().rows());
		seconds[1].words = additions(2 * rows).words[len..].to_vec();
		seconds
	}

	#[test]
	fn proven_again_in_the_same_room() {
		// A prover and a verifier made once prove and check again and
		// again: what one proof leaves is nothing to the next.
		let template = small();
		let firsts = [mixed_table(4, &[9]), additions(2)];
		let mut proof = proven_in_one_room(&template, &firsts, &others_of(&firsts));
		let stated = stated_of(&firsts);
		// And what's refused leaves nothing to be opened.
		let programs = programs(&template, &firsts).expect("a program");
		let mut room = Room::<Field, Transcript>::new(&template, &stated, &mut Field);
		let root = programs.root();
		let mut transcript = Transcript::new(b"argument");
		assert!(
			check(
				&mut Field,
				&mut transcript,
				&mut room,
				&stated,
				Some(&root),
				&proof
			)
			.is_some()
		);
		assert!(room.rest().is_some());
		assert_eq!(room.public(0), [F(9)]);
		// Rows of five variables, the program's of three.
		assert_eq!((room.params().variables, room.params().join), (5, Some(2)));
		proof.values[0] += F::ONE;
		let mut transcript = Transcript::new(b"argument");
		assert!(
			check(
				&mut Field,
				&mut transcript,
				&mut room,
				&stated,
				Some(&root),
				&proof
			)
			.is_none()
		);
		assert!(room.rest().is_none());
	}

	#[test]
	fn programs_far_smaller_than_their_polynomial() {
		// The programs' polynomial is of a variable more than the opening
		// sends: one small program is in a part of it, the rest nothing,
		// where folding writes. Proven again, it's nothing again.
		let mut template = small();
		template.last = 4;
		let firsts = [mixed_table(4, &[9]), additions(64)];
		let proof = proven_in_one_room(&template, &firsts, &others_of(&firsts));
		assert_eq!(proof.values.len(), 2);
	}

	#[test]
	fn what_begins_a_transcript() {
		// All a proof is of is taken in before any challenge: how many
		// tables, each one's rows and public values, and the commitments to
		// the programs and to the rows.
		let (two, four) = (mixed_table(2, &[9]), mixed_table(4, &[9]));
		let (two, four) = (Stated::of(&two.table()), Stated::of(&four.table()));
		let begun = |stated: &[Stated], programs: Option<&Hash>, root: &Hash| {
			let mut transcript = Transcript::new(b"argument");
			let mut words = [F::ZERO; 1];
			let public =
				|_: &mut Field, t: &mut Transcript, _, words: &[F]| t.absorb_elements(words);
			let count = stated.len();
			let given = begin(
				&mut Field,
				&mut transcript,
				count,
				|at| stated[at],
				programs,
				root,
				&mut words,
				public,
			);
			assert_eq!(given, *root);
			transcript.challenge()
		};
		let first = begun(&[two], Some(&[1; 32]), &[2; 32]);
		assert_eq!(first, begun(&[two], Some(&[1; 32]), &[2; 32]));
		let eight = Stated {
			public: &[8],
			..two
		};
		for other in [
			begun(&[four], Some(&[1; 32]), &[2; 32]),
			begun(&[two, two], Some(&[1; 32]), &[2; 32]),
			begun(&[eight], Some(&[1; 32]), &[2; 32]),
			begun(&[two], None, &[2; 32]),
			begun(&[two], Some(&[3; 32]), &[2; 32]),
			begun(&[two], Some(&[1; 32]), &[4; 32]),
		] {
			assert_ne!(first, other);
		}
	}

	#[test]
	#[should_panic(expected = "programs as large as the rows")]
	fn a_program_as_large_as_the_rows() {
		// One row of sixteen words, and a program of eight: with the least
		// the programs' polynomial is of, there's nowhere for it to join.
		Prover::new(&small(), &stated_of(&[mixed_table(1, &[9])]));
	}

	#[test]
	fn a_room_for_several_shapes() {
		// One prover, with room for proofs of three shapes, proves each in
		// turn as a prover made for it alone does: what a larger leaves in
		// the room is nothing to a smaller. And once each is shaped, nothing
		// allocates.
		let template = small();
		let shapes = [
			vec![mixed_table(4, &[9]), mixed_table(2, &[7]), additions(2)],
			vec![compressions(1)],
			vec![additions(32), mixed_table(16, &[5]), compressions(1)],
		];
		let stated: Vec<Vec<Stated>> = shapes.iter().map(|set| stated_of(set)).collect();
		let all: Vec<&[Stated]> = stated.iter().map(Vec::as_slice).collect();
		let mut prover = Prover::with_room(&template, &all);
		let mut proofs: Vec<Proof> = all.iter().map(|s| Proof::shaped(&template, s)).collect();
		let tables: Vec<Vec<Table>> = (shapes.iter())
			.map(|set| set.iter().map(Whole::table).collect())
			.collect();
		let programs: Vec<Option<Joiner>> =
			shapes.iter().map(|set| programs(&template, set)).collect();
		let mut prove = |at: usize, proofs: &mut [Proof]| {
			let mut transcript = Transcript::new(b"argument");
			let (tables, programs) = (&tables[at], programs[at].as_ref());
			prover.prove(tables, programs, &mut transcript, &mut proofs[at]);
		};
		for at in [2, 0, 1, 2, 0] {
			prove(at, &mut proofs);
			assert_eq!(proofs[at], prove_all(&template, &shapes[at]).0);
		}
		let n = allocations_during(|| {
			for at in [1, 2, 0] {
				prove(at, &mut proofs);
			}
		});
		assert_eq!(n, 0);
		assert_eq!(proofs[0], prove_all(&template, &shapes[0]).0);
	}

	#[test]
	fn a_room_for_one_circuit_of_two_sizes() {
		// Two shapes of one circuit, of other numbers of rows: each table is
		// proven as the one of its rows.
		let template = small();
		let (one, two) = (compressions(1), compressions(2));
		let circuit = &one.circuit;
		let tables = [
			one.table(),
			Table {
				circuit,
				..two.table()
			},
		];
		let stated = tables.map(|table| [Stated::of(&table)]);
		let mut prover = Prover::with_room(&template, &[&stated[0], &stated[1]]);
		for (at, whole) in [(1, &two), (0, &one), (1, &two)] {
			let mut proof = Proof::shaped(&template, &stated[at]);
			let mut transcript = Transcript::new(b"argument");
			prover.prove(&tables[at..=at], None, &mut transcript, &mut proof);
			assert_eq!(proof, whole.prove().0);
		}
	}

	#[test]
	#[should_panic(expected = "tables other than those planned for")]
	fn a_shape_with_no_room() {
		let template = small();
		let (one, other) = ([additions(2)], [additions(4)]);
		let mut prover = Prover::with_room(&template, &[&stated_of(&one)]);
		let mut proof = Proof::shaped(&template, &stated_of(&other));
		let mut transcript = Transcript::new(b"argument");
		prover.prove(&[other[0].table()], None, &mut transcript, &mut proof);
	}

	#[test]
	fn nothing_allocates() {
		// Once made, a prover proves and a verifier checks with what they
		// have.
		let [sender, receiver] = passed();
		let set = [sender, mixed_table(4, &[9]), receiver, compressions(1)];
		let template = small();
		let tables: Vec<Table> = set.iter().map(Whole::table).collect();
		let stated = stated_of(&set);
		let programs = programs(&template, &set).expect("a program");
		let root = programs.root();
		let mut prover = Prover::new(&template, &stated);
		let mut verifier = Verifier::new(&template, &stated);
		let mut proof = Proof::shaped(&template, &stated);
		let (mut first, mut second) = (Transcript::new(b"argument"), Transcript::new(b"argument"));
		let mut taken = false;
		let n = allocations_during(|| {
			prover.prove(&tables, Some(&programs), &mut first, &mut proof);
			taken = verifier.verify(&stated, Some(&root), &proof, &mut second);
		});
		assert!(taken);
		assert_eq!(n, 0);
		assert_eq!(first, second);
	}

	#[test]
	fn on_threads_tables_are_proven() {
		// Tables big enough that each step is divided among the threads.
		crate::par::tests::started();
		let set = [mixed_table(1 << 12, &[9]), additions(1 << 14)];
		let (proof, prover) = prove_all(&small(), &set);
		assert_eq!(check_all(&small(), &set, &proof), (true, prover));
		let mut altered = proof.clone();
		altered.parts[1].sums[5] += F::ONE;
		assert!(!takes_all(&small(), &set, &altered));
	}

	/// The field's arithmetic, with what's done by it counted: so what a
	/// check costs a verifier that's tables is known.
	#[derive(Default)]
	struct Counted {
		products: usize,
		sums: usize,
		same: usize,
	}

	impl Alg for Counted {
		type V = F;

		fn constant(&mut self, value: F) -> F {
			value
		}

		fn add(&mut self, a: &F, b: &F) -> F {
			self.sums += 1;
			*a + *b
		}

		fn mul(&mut self, a: &F, b: &F) -> F {
			self.products += 1;
			*a * *b
		}

		fn same(&mut self, a: &F, b: &F) -> Option<()> {
			self.same += 1;
			(a == b).then_some(())
		}

		fn bits(&mut self, _: &F) -> Option<[F; 32]> {
			None
		}
	}

	/// A transcript for that arithmetic: the one there is.
	struct Scripted(Transcript);

	impl Script<Counted> for Scripted {
		type Root = Hash;
		type Index = u64;

		fn absorb(&mut self, _: &mut Counted, bytes: &[u8]) {
			self.0.absorb(bytes);
		}

		fn absorb_root(&mut self, _: &mut Counted, root: &Hash) {
			self.0.absorb(root);
		}

		fn root(&mut self, _: &mut Counted, sent: &Hash) -> Hash {
			self.0.absorb(sent);
			*sent
		}

		fn ground(
			&mut self,
			_: &mut Counted,
			_: u32,
			_: impl FnOnce() -> Option<u64>,
		) -> Option<F> {
			Some(self.0.challenge())
		}

		fn index(&mut self, _: &mut Counted, bits: u32) -> u64 {
			self.0.index(bits)
		}

		fn absorb_into(&mut self, _: &mut Counted, sent: &[F], into: &mut [F]) {
			self.0.absorb_elements(sent);
			into.copy_from_slice(sent);
		}

		fn challenge(&mut self, _: &mut Counted) -> F {
			self.0.challenge()
		}
	}

	/// What the check of a table of two compressions takes, but for its
	/// opening: products, sums, and things found the same.
	const COUNTED: (usize, usize, usize) = (63_050, 120_283, 5);

	#[test]
	fn what_a_check_takes() {
		// The check is one code, whatever it's run over: over an arithmetic
		// that counts, it comes to the same and says what it took. All but
		// the opening, for a table of compressions: most of it is the
		// reading of the circuit, a product for each word a constraint
		// names.
		let whole = compressions(2);
		let (proof, _) = whole.prove();
		let stated = [Stated::of(&whole.table())];
		let mut counted = Counted::default();
		let mut room = Room::new(&small(), &stated, &mut counted);
		let mut transcript = Scripted(Transcript::new(b"argument"));
		let counted = &mut Counted::default();
		assert!(check(counted, &mut transcript, &mut room, &stated, None, &proof).is_some());
		let rest = room.rest().expect("what's left to open");
		let mut verifier = Room::<Field, Transcript>::new(&small(), &stated, &mut Field);
		let mut field = Transcript::new(b"argument");
		check(&mut Field, &mut field, &mut verifier, &stated, None, &proof).expect("checked");
		let theirs = verifier.rest().expect("what's left to open");
		assert_eq!(
			(rest.at, rest.value, rest.root),
			(theirs.at, theirs.value, theirs.root)
		);
		assert_eq!(transcript.0, field);
		assert_eq!(transcript.index(counted, 9), field.index(9));
		let done = (counted.products, counted.sums, counted.same);
		assert_eq!(done, COUNTED, "what a check takes has changed");
	}

	#[test]
	#[should_panic(expected = "public values that are read by their bits")]
	fn an_arithmetic_without_bits() {
		// A circuit whose constraints read a public value by its bits isn't
		// one an arithmetic without bits can check: it's told of, and not
		// taken for checked.
		let whole = [mixed_table(4, &[9])];
		let (proof, _) = prove_all(&small(), &whole);
		let stated = stated_of(&whole);
		let root = programs(&small(), &whole).map(|programs| programs.root());
		let mut counted = Counted::default();
		let mut room = Room::new(&small(), &stated, &mut counted);
		let mut transcript = Scripted(Transcript::new(b"argument"));
		check(
			&mut counted,
			&mut transcript,
			&mut room,
			&stated,
			root.as_ref(),
			&proof,
		);
	}

	/// Changes `proof` somewhere, by `rng`: an element, the root, a number,
	/// or a list made shorter or longer.
	fn altered(proof: &mut Proof, rng: &mut FuzzRng) {
		let bit = F(1 << rng.below(128));
		let element = |list: &mut Vec<F>, rng: &mut FuzzRng| {
			if !list.is_empty() {
				let at = rng.below(list.len());
				list[at] += bit;
			}
		};
		let round = |list: &mut Vec<Round>, rng: &mut FuzzRng| {
			if !list.is_empty() {
				let at = rng.below(list.len());
				list[at][rng.below(2)] += bit;
			}
		};
		let at = rng.below(proof.parts.len());
		let part = &mut proof.parts[at];
		match rng.below(12) {
			0 => proof.root[rng.below(32)] ^= 1 << rng.below(8),
			1 => element(&mut proof.values, rng),
			2 => round(&mut proof.point_rounds, rng),
			3 => match rng.below(4) {
				0 => proof.values.truncate(rng.below(3)),
				1 => proof.point_rounds.push([bit; 2]),
				2 => proof.parts.push(Part::default()),
				_ => proof.nonces.push(rng.next()),
			},
			4 => proof.opening.last.push(bit),
			5 => element(&mut part.row_ends, rng),
			6 => element(&mut part.sums, rng),
			7 => element(&mut part.program_sums, rng),
			8 => round(&mut part.row_rounds, rng),
			9 => match rng.below(3) {
				0 => round(&mut part.bit_rounds, rng),
				1 => part.bit_end += bit,
				_ => part.program_end += bit,
			},
			10 => match (&mut part.constraints, &mut part.muls, &mut part.bus) {
				(Some(zero), _, _) if rng.one_in(2) => zero.ends[rng.below(3)] += bit,
				(_, Some(zero), _) if rng.one_in(2) => round(&mut zero.rounds, rng),
				(_, _, Some(bus)) => {
					let at = rng.below(bus.ends.len() + 1);
					match bus.ends.get_mut(at) {
						Some(ends) => ends[rng.below(2)][rng.below(2)] += bit,
						None => bus.products[rng.below(2)] += bit,
					}
				}
				_ => part.row_ends.push(bit),
			},
			_ => match rng.below(4) {
				0 => part.row_ends.truncate(rng.below(4)),
				1 => part.sums.truncate(rng.below(BITS)),
				2 => part.bus = None,
				_ => part.program_rounds.clear(),
			},
		}
	}

	/// The sets of tables proofs of which are altered.
	pub(crate) fn sets() -> Vec<Vec<Whole>> {
		let [sender, receiver] = passed();
		vec![
			vec![mixed_table(4, &[9])],
			vec![sender, mixed_table(2, &[9]), receiver, mixed_table(4, &[9])],
			vec![compressions(1)],
			vec![additions(2), mixed_table(4, &[9]), nothing()],
		]
	}

	/// Whether a proof of `sets[of]`, altered by the seed `seed`, is
	/// refused: if it's not the proof itself.
	fn altered_is_refused(sets: &[Vec<Whole>], made: &[Proof], seed: u64) {
		let mut rng = FuzzRng::new(seed);
		let of = rng.below(sets.len());
		let mut proof = made[of].clone();
		for _ in 0..1 + rng.below(3) {
			altered(&mut proof, &mut rng);
		}
		for (set, made) in sets.iter().zip(made) {
			if takes_all(&small(), set, &proof) {
				assert_eq!(
					&proof, made,
					"seed {seed}: a proof that wasn't made is taken"
				);
			}
		}
	}

	#[test]
	fn nothing_made_is_taken_but_a_proof() {
		// A great many things that are nearly a proof that's taken: an
		// element changed, lists cut short or made longer. Nothing that's
		// not the very proof made is taken, for the tables it was made of
		// or any of the others here; and nothing brings the verifier to a
		// stop.
		let sets = sets();
		let made: Vec<Proof> = sets.iter().map(|set| prove_all(&small(), set).0).collect();
		for (set, proof) in sets.iter().zip(&made) {
			assert!(takes_all(&small(), set, proof));
		}
		// A few here: the fuzz job has many more. 63 and 97 are the first to
		// change the bus's products and to cut the rows' ends short.
		for seed in (0..50).chain([63, 97]) {
			altered_is_refused(&sets, &made, seed);
		}
	}

	#[test]
	#[ignore]
	#[cfg(not(coverage))]
	fn fuzz_argument() {
		let sets = sets();
		let made: Vec<Proof> = sets.iter().map(|set| prove_all(&small(), set).0).collect();
		crate::test_support::fuzz("fuzz_argument", |seed| {
			altered_is_refused(&sets, &made, seed)
		});
	}

	#[test]
	fn a_proof_is_of_what_was_stated() {
		// With a bit of what's stated turned, of a program or what's
		// public, a proof is taken no more.
		let mut sets = sets();
		let made: Vec<Proof> = sets.iter().map(|set| prove_all(&small(), set).0).collect();
		let mut rng = FuzzRng::new(0xa26);
		for n in 0..100 {
			let of = rng.below(sets.len());
			let table = rng.below(sets[of].len());
			let whole = &mut sets[of][table];
			let public = rng.one_in(2) && !whole.public.is_empty();
			let words = match public {
				true => &mut whole.public,
				false => &mut whole.program,
			};
			if words.is_empty() {
				continue;
			}
			let (at, bit) = (rng.below(words.len()), 1 << rng.below(32));
			words[at] ^= bit;
			assert!(!takes_all(&small(), &sets[of], &made[of]), "try {n}");
			let whole = &mut sets[of][table];
			match public {
				true => whole.public[at] ^= bit,
				false => whole.program[at] ^= bit,
			}
		}
	}

	#[test]
	#[should_panic(expected = "no table to prove")]
	fn no_tables() {
		Prover::new(&small(), &[]);
	}

	#[test]
	#[should_panic(expected = "more tables than a proof is of")]
	fn too_many_tables() {
		let set = vec![additions(1); TABLES_MOST + 1];
		Prover::new(&small(), &stated_of(&set));
	}

	#[test]
	#[should_panic(expected = "rows that are no power of two")]
	fn rows_no_power_of_two() {
		additions(3).prove();
	}

	#[test]
	#[should_panic(expected = "a row of less than an element")]
	fn a_narrow_row() {
		let whole = Whole {
			circuit: Circuit {
				log_cols: 1,
				..Circuit::default()
			},
			words: vec![0; 4],
			program: Vec::new(),
			public: Vec::new(),
		};
		whole.prove();
	}

	#[test]
	#[should_panic(expected = "no such program")]
	fn a_program_of_no_power_of_two() {
		let whole = Whole {
			circuit: Circuit {
				log_cols: 4,
				program_cols: 6,
				..Circuit::default()
			},
			words: vec![0; 32],
			program: vec![0; 12],
			public: Vec::new(),
		};
		whole.prove();
	}

	#[test]
	#[should_panic(expected = "not the public values")]
	fn public_values_of_another_number() {
		let mut whole = mixed_table(2, &[9]);
		whole.public.push(1);
		Prover::new(&small(), &stated_of(std::slice::from_ref(&whole)));
	}

	#[test]
	#[should_panic(expected = "not the public values")]
	fn proving_public_values_of_another_number() {
		let whole = [mixed_table(2, &[9])];
		let stated = stated_of(&whole);
		let mut proof = Proof::shaped(&small(), &stated);
		let programs = programs(&small(), &whole);
		let public = [9, 1];
		let table = Table {
			public: &public,
			..whole[0].table()
		};
		let mut transcript = Transcript::new(b"argument");
		Prover::new(&small(), &stated).prove(
			&[table],
			programs.as_ref(),
			&mut transcript,
			&mut proof,
		);
	}

	#[test]
	#[should_panic(expected = "public values sent to no row")]
	fn public_values_sent_alone() {
		let mut whole = additions(1);
		whole.circuit.public_sends.push(Vec::new());
		Prover::new(&small(), &stated_of(std::slice::from_ref(&whole)));
	}

	#[test]
	#[should_panic(expected = "a program, or none")]
	fn proving_without_the_program() {
		let whole = [mixed_table(2, &[9])];
		let stated = stated_of(&whole);
		let mut proof = Proof::shaped(&small(), &stated);
		let mut transcript = Transcript::new(b"argument");
		Prover::new(&small(), &stated).prove(
			&[whole[0].table()],
			None,
			&mut transcript,
			&mut proof,
		);
	}

	#[test]
	#[should_panic(expected = "a program, or none")]
	fn verifying_without_the_program() {
		let whole = [mixed_table(2, &[9])];
		let stated = stated_of(&whole);
		let mut transcript = Transcript::new(b"argument");
		Verifier::new(&small(), &stated).verify(&stated, None, &Proof::default(), &mut transcript);
	}

	#[test]
	#[should_panic(expected = "tables other than those planned for")]
	fn proving_other_tables() {
		let whole = [additions(2)];
		let mut proof = Proof::shaped(&small(), &stated_of(&whole));
		let other = additions(4);
		let mut transcript = Transcript::new(b"argument");
		let mut prover = Prover::new(&small(), &stated_of(&whole));
		prover.prove(&[other.table()], None, &mut transcript, &mut proof);
	}

	#[test]
	#[should_panic(expected = "tables other than those planned for")]
	fn proving_of_another_circuit() {
		let (whole, other) = ([additions(2)], additions(2));
		let mut proof = Proof::shaped(&small(), &stated_of(&whole));
		let mut transcript = Transcript::new(b"argument");
		let mut prover = Prover::new(&small(), &stated_of(&whole));
		prover.prove(&[other.table()], None, &mut transcript, &mut proof);
	}

	#[test]
	#[should_panic(expected = "tables other than those planned for")]
	fn proving_fewer_tables() {
		let whole = [additions(2), additions(1)];
		let mut proof = Proof::shaped(&small(), &stated_of(&whole));
		let mut transcript = Transcript::new(b"argument");
		let mut prover = Prover::new(&small(), &stated_of(&whole));
		prover.prove(&[whole[0].table()], None, &mut transcript, &mut proof);
	}

	#[test]
	#[should_panic(expected = "a proof of another shape")]
	fn proving_into_another_shape() {
		let whole = [additions(2)];
		let mut proof = Proof::default();
		let mut transcript = Transcript::new(b"argument");
		let mut prover = Prover::new(&small(), &stated_of(&whole));
		prover.prove(&[whole[0].table()], None, &mut transcript, &mut proof);
	}

	#[test]
	#[should_panic(expected = "tables other than those planned for")]
	fn checking_other_tables() {
		let whole = [additions(2)];
		let mut verifier = Verifier::new(&small(), &stated_of(&whole));
		let mut transcript = Transcript::new(b"argument");
		verifier.verify(
			&stated_of(&[additions(4)]),
			None,
			&Proof::default(),
			&mut transcript,
		);
	}

	#[test]
	#[should_panic(expected = "no program to commit to")]
	fn committing_to_no_program() {
		commit_programs(&small(), &[additions(1).table()]);
	}

	#[test]
	#[should_panic(expected = "bits of another number")]
	fn bits_into_room_of_another_size() {
		bits_at(&[F::ONE], &[0; 4], 4, &mut [F::ZERO; 4]);
	}
}
