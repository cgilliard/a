//! Checking a proof by tables: the verifier's arithmetic, its transcript
//! and the leaves it's shown, run so that they leave rows of the machine
//! ([`crate::machine`]) and of the hash table ([`crate::hashes`]) in place
//! of answers. A proof of those rows is a proof that the proof they came
//! from was checked. The reference's.
//!
//! # What is whose
//!
//! Everything that's hashed is in the hash table, and everything that's
//! computed with is in the machine: what's both goes from the one to the
//! other on the bus, under an address the two programs agree on. The
//! machine never has a value's bits. Where a query's place is needed as
//! bits (which entry of a leaf a value was folded to), the hash table shows
//! the place with one bit fewer and with one more, and a bit is what the
//! two differ by.
//!
//! # The programs
//!
//! Which rows there are, and what each reads and sends, goes by the shape
//! of the proof that's checked and by none of its values: so the two
//! programs are the same for every proof of that shape. They're made with
//! no proof at all, from what a proof's shape is to be ([`Compiler::new`]
//! and [`Compiler::finish`]): to have the programs of the tables that check
//! a kind of proof, no proof of that kind has to be made.
//!
//! # What the tables state
//!
//! The tables check some proof. Which, is their public values: the two
//! elements of the machine's are the halves of a hash ([`statement`]) of
//! what the proof that was checked is of, which is the root of the
//! programs it was checked against and the public values of its tables.
//! The hash table makes that hash, of the values the check itself took in,
//! and the machine finds it to be its public values. So a proof of the
//! tables says "a proof of that, for those programs, was checked", to
//! whoever works the hash out and holds the proof to it.
//!
//! # Memory
//!
//! A check is run twice over. The first time, from the shape, is setup: it
//! keeps all that's asked of the tables, which operation reads what and
//! which row sends what where, and lays it out once ([`Compiled`]). Each
//! time after, of a proof ([`Compiled::again`]), the same check comes to
//! the same operations and the same rows, so all that's kept is the values:
//! what the hash table sends the machine, and what each of its rows hashes.
//! Those go into room the first time made, and nothing allocates.

use crate::alg::{Alg, Field, Script};
use crate::argument::{self, Proof, Stated};
use crate::circuit::Circuit;
use crate::commit::{self, JOINER, Leaves, Opening, Opens, Params, Shown};
use crate::domain::{self, Domain, Hash};
use crate::field::F;
use crate::hashes::{self, Opened, Sent, Trace};
use crate::machine::{self, Assembly, Layout, NOTHING, OUTSIDE, OWN, Op, Ref};
use crate::merkle;
use crate::transcript::STEP;
use std::collections::BTreeMap;

/// A value of the arithmetic that makes tables: a constant, or what a row
/// of the machine gives or is sent. With each is the element it is, for the
/// proof in hand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sym {
	Const(F),
	Made(Ref, F),
}

impl Sym {
	/// The element it is.
	pub fn value(&self) -> F {
		match self {
			Sym::Const(value) | Sym::Made(_, value) => *value,
		}
	}
}

/// A root, as the tables have one: its two halves as values, and the hash
/// itself.
#[derive(Clone, Copy, Debug)]
pub struct Rooted {
	halves: [Sym; 2],
	digest: Hash,
}

impl Rooted {
	/// A root that's fixed for the tables: part of their programs.
	pub fn fixed(digest: &Hash) -> Self {
		Self {
			halves: halves(digest).map(Sym::Const),
			digest: *digest,
		}
	}

	/// A root the machine has as two values, `halves`, which are the halves
	/// of `digest`.
	pub fn held(halves: [Sym; 2], digest: Hash) -> Self {
		Self { halves, digest }
	}

	/// The two halves, as values.
	pub fn halves(&self) -> [Sym; 2] {
		self.halves
	}

	/// The hash itself.
	pub fn digest(&self) -> Hash {
		self.digest
	}
}

/// A place the transcript chose, as the tables have one: which query it is,
/// the address the hash table sends it at, and the place itself.
#[derive(Clone, Copy, Debug)]
pub struct Picked {
	number: usize,
	address: u32,
	value: u32,
}

/// The two halves of `digest`, as elements.
pub fn halves(digest: &Hash) -> [F; 2] {
	let (low, high) = digest.split_at(F::BYTES);
	let half = |bytes: &[u8]| F::from_bytes(bytes.try_into().expect("half a hash"));
	[half(low), half(high)]
}

/// The words of `element`, the lowest first.
fn words(element: F) -> [u32; 4] {
	std::array::from_fn(|i| (element.0 >> (32 * i)) as u32)
}

/// How many elements a step of a transcript takes in, at the most.
const EACH: usize = STEP / F::BYTES;

/// How many bits may be cut off a place, at the most: as many as a place
/// has.
const SHIFTS: usize = 32;

/// How many entries the leaves that a leaf before is folded into have, at
/// the most, as a power of two: so the place it's folded to is so many
/// bits.
const LEAF_MOST: usize = 8;

/// What the hash table is to do, in the order it does it, while the shape
/// is found. It's kept as this until all of the check has run, as what a
/// row sends isn't all known when the row is come to.
enum Event {
	Step {
		domain: Domain,
		fresh: Option<Hash>,
		data: Vec<u8>,
		/// The addresses: of the two halves of a fresh state, of each element
		/// taken in, of the two halves left, and of a place chosen, with how
		/// many bits it is and how many the state is worked for by.
		state: [u32; 2],
		taken: Vec<u32>,
		out: [u32; 2],
		pick: (u32, u32),
		grind: u32,
	},
	Opening {
		entries: Vec<u32>,
		index: u32,
		siblings: Vec<Hash>,
		take: u32,
		anywhere: bool,
		taken: Vec<u32>,
		root: [u32; 2],
	},
}

impl Event {
	/// How many rows of the hash table it is.
	fn rows(&self) -> usize {
		match self {
			Event::Step { data, .. } => (32 + data.len()).div_ceil(64),
			Event::Opening {
				entries, siblings, ..
			} => entries.len().div_ceil(16) + siblings.len(),
		}
	}
}

/// What's kept while the shape is found: all that's asked of the tables.
#[derive(Default)]
struct Kept {
	assembly: Assembly,
	/// The operations whose result is to be nothing.
	asserted: Vec<usize>,
	events: Vec<Event>,
	/// For each query, where the rows of its leaf in the first tree are
	/// among the events: and for each query and each number of bits cut off
	/// its place, those of the tree whose leaves are at that.
	first: BTreeMap<usize, usize>,
	at_shift: BTreeMap<(usize, usize), usize>,
	/// For each event of a leaf, where its place is shown to the machine and
	/// passed to the rows of other leaves, and with how many bits cut off:
	/// found after the event is.
	shows: BTreeMap<usize, Vec<(usize, u32)>>,
	passes: BTreeMap<usize, Vec<(usize, u32)>>,
}

/// Room for the leaves of an opening: as the field has them, and as the
/// tables do.
#[derive(Default)]
struct Native {
	queries: Vec<u64>,
	made: Vec<F>,
	entries: Vec<F>,
	places: Vec<usize>,
	known: Vec<(usize, F)>,
	whole: Vec<F>,
	hashes: Vec<(usize, Hash)>,
	level: Vec<merkle::Way>,
	ways: Vec<Hash>,
	words: Vec<u32>,
	folded: Vec<Sym>,
}

impl Native {
	/// Room for `queries` queries of leaves of `leaf` entries, in a tree of
	/// `height` levels: made while the shape is found, so it's there after.
	fn reserve(&mut self, queries: usize, leaf: usize, height: usize) {
		let reserve = |len: usize, wanted: usize| wanted.saturating_sub(len);
		macro_rules! room {
			($($field:ident: $wanted:expr),*) => {
				$(self.$field.reserve(reserve(self.$field.len(), $wanted));)*
			};
		}
		room!(
			queries: queries,
			made: queries,
			entries: queries * leaf,
			places: queries,
			known: queries,
			whole: queries * leaf,
			hashes: queries,
			level: queries,
			ways: queries * height,
			words: 4 * leaf,
			folded: leaf
		);
	}
}

/// The arithmetic that makes tables, and all that the transcript and the
/// leaves keep with it.
pub struct Compiler {
	/// What's kept while the shape is found: none, once it is.
	kept: Option<Kept>,
	/// How many operations of the machine there have been.
	ops: usize,
	/// What the hash table sends the machine: each value at its address,
	/// [`OUTSIDE`] and one, and up: as many as there were while the shape
	/// was found, at the most.
	outside: Vec<F>,
	most: usize,
	/// How many addresses have been given out of those the hash table uses
	/// within itself.
	within: u32,
	/// The transcript's state, and whether it has taken a step.
	state: Hash,
	begun: bool,
	/// How many places the transcript has chosen.
	picked: usize,
	/// The places the machine has been shown, each once: by query, and by
	/// how many bits are cut off.
	shown: Vec<Option<Sym>>,
	/// The rows of the hash table, once the shape is found.
	trace: Trace,
	native: Native,
}

impl Compiler {
	/// An arithmetic for the check of a proof whose transcript begins from
	/// the state `state`: run to find the shape of what's checked, so it
	/// keeps all that's asked of the tables. Allocates: made once.
	pub fn new(state: Hash) -> Self {
		Self {
			kept: Some(Kept::default()),
			ops: 0,
			outside: Vec::new(),
			most: usize::MAX,
			within: 0,
			state,
			begun: false,
			picked: 0,
			shown: Vec::new(),
			trace: Trace::with_room(0),
			native: Native::default(),
		}
	}

	/// Begins another check: its transcript is from the state `state`, and
	/// has nothing of the one before.
	pub fn begin(&mut self, state: Hash) {
		self.state = state;
		self.begun = false;
	}

	/// Whether the shape is still being found.
	fn setting_up(&self) -> bool {
		self.kept.is_some()
	}

	/// A value the hash table sends the machine: its address, and the value
	/// as the machine has it.
	fn send(&mut self, value: F) -> (u32, Sym) {
		assert!(self.outside.len() < self.most, "a check of another shape");
		self.outside.push(value);
		let address = OUTSIDE + self.outside.len() as u32;
		(address, Sym::Made(Ref::Outside(address), value))
	}

	/// An address for what one row of the hash table sends another.
	fn pass(&mut self) -> u32 {
		self.within += 1;
		assert!(
			self.within < NOTHING - OWN,
			"more places than there are addresses"
		);
		OWN + self.within
	}

	/// An operation of the machine: what it gives.
	fn row(&mut self, op: Op, value: F) -> Sym {
		self.ops += 1;
		let made = match &mut self.kept {
			Some(kept) => kept.assembly.push(op),
			None => Ref::Op(self.ops - 1),
		};
		Sym::Made(made, value)
	}

	/// A value as an operation reads it: what it's the result of, or the
	/// constant it is.
	fn read(value: &Sym) -> (Ref, F) {
		match value {
			Sym::Const(constant) => (Ref::None, *constant),
			Sym::Made(made, _) => (*made, F::ZERO),
		}
	}

	/// A step of the transcript, in `domain`, taking in `data`, whose
	/// elements are sent at the addresses `sent.data`: the state it leaves is
	/// given.
	fn step(&mut self, domain: Domain, data: &[u8], mut sent: Sent) -> Hash {
		// The first step begins from a state no row left: the hash table
		// sends it, and the machine finds it to be the state the programs
		// hold.
		let fresh = (!self.begun).then_some(self.state);
		if let Some(state) = fresh {
			for (half, address) in halves(&state).into_iter().zip(&mut sent.state) {
				let (at, value) = self.send(half);
				*address = at;
				self.same(&value, &Sym::Const(half));
			}
			self.begun = true;
		}
		self.state = match &mut self.kept {
			Some(kept) => {
				kept.events.push(Event::Step {
					domain,
					fresh,
					data: data.to_vec(),
					state: sent.state,
					taken: sent.data.to_vec(),
					out: sent.out,
					pick: sent.pick,
					grind: sent.grind,
				});
				domain::hash(domain, &[&self.state, data])
			}
			None => {
				// Each row's program is fixed: what's sent where is known.
				let hashed = Sent {
					pick: sent.pick,
					grind: sent.grind,
					..Sent::default()
				};
				self.trace.step(domain, fresh.as_ref(), data, &hashed)
			}
		};
		self.state
	}

	/// Takes `sent` into the transcript, as elements that are sent to the
	/// machine: the values of them, into `into`.
	fn absorb(&mut self, sent: &[F], into: &mut [Sym]) {
		assert!(sent.len() == into.len(), "room for another number");
		let mut parts = sent.chunks(EACH).zip(into.chunks_mut(EACH)).peekable();
		if parts.peek().is_none() {
			self.step(Domain::Absorb, &[], Sent::default());
		}
		while let Some((part, values)) = parts.next() {
			let mut bytes = [0u8; EACH * F::BYTES];
			let mut addresses = [0u32; EACH];
			for (at, element) in part.iter().enumerate() {
				bytes[at * F::BYTES..(at + 1) * F::BYTES].copy_from_slice(&element.to_bytes());
				(addresses[at], values[at]) = self.send(*element);
			}
			let domain = match parts.peek() {
				Some(_) => Domain::AbsorbMore,
				None => Domain::Absorb,
			};
			let sent = Sent {
				data: &addresses[..part.len()],
				..Sent::default()
			};
			self.step(domain, &bytes[..part.len() * F::BYTES], sent);
		}
	}

	/// The hash of the elements `data`, as a statement is hashed
	/// ([`hash_of`]): the hash table makes it. What's given is the hash, and
	/// into `into` the elements as the hash table sends them to the
	/// machine.
	///
	/// The elements are whatever whoever makes the rows gives: it's how a
	/// value comes to the machine that no check made. What they're to be, if
	/// anything, is for the machine to find ([`Alg::same`]).
	pub fn hash(&mut self, data: &[F], into: &mut [Sym]) -> Rooted {
		assert!(data.len() <= EACH, "more than is hashed in one step");
		assert!(data.len() == into.len(), "room for another number");
		// The hash begins from a state of nothing, which the machine finds
		// to be that.
		let mut sent = Sent::default();
		for address in &mut sent.state {
			let (at, value) = self.send(F::ZERO);
			*address = at;
			self.same(&value, &Sym::Const(F::ZERO));
		}
		let mut bytes = [0u8; EACH * F::BYTES];
		let mut addresses = [0u32; EACH];
		for (at, element) in data.iter().enumerate() {
			bytes[at * F::BYTES..(at + 1) * F::BYTES].copy_from_slice(&element.to_bytes());
			(addresses[at], into[at]) = self.send(*element);
		}
		let bytes = &bytes[..data.len() * F::BYTES];
		let digest = domain::hash(Domain::Statement, &[&[0; 32], bytes]);
		let mut out = [Sym::Const(F::ZERO); 2];
		for ((half, address), value) in halves(&digest).into_iter().zip(&mut sent.out).zip(&mut out)
		{
			(*address, *value) = self.send(half);
		}
		sent.data = &addresses[..data.len()];
		match &mut self.kept {
			Some(kept) => kept.events.push(Event::Step {
				domain: Domain::Statement,
				fresh: Some([0; 32]),
				data: bytes.to_vec(),
				state: sent.state,
				taken: sent.data.to_vec(),
				out: sent.out,
				pick: (0, 0),
				grind: 0,
			}),
			None => {
				let state = Some(&[0; 32]);
				self.trace
					.step(Domain::Statement, state, bytes, &Sent::default());
			}
		}
		Rooted {
			halves: out,
			digest,
		}
	}

	/// Has the tables state the hash `hash`: the machine finds it to be its
	/// public elements. The hash is given.
	pub fn state(&mut self, hash: &Rooted) -> Hash {
		for (which, half) in hash.halves.iter().enumerate() {
			let public = Sym::Made(Ref::Public(which), half.value());
			self.same(half, &public);
		}
		hash.digest
	}

	/// Finds the hash `name` to be a leaf of the tree whose root is `root`:
	/// at the place `place`, with the hashes `siblings` beside the way up
	/// from it, the lowest first. The hash table climbs the way, from a
	/// place nothing says, and the machine finds the top to be the root.
	/// What's given is the name as the machine has it.
	///
	/// A name that isn't in the tree leaves rows that don't hold.
	pub fn member(&mut self, name: &Hash, place: u32, siblings: &[Hash], root: &Rooted) -> Rooted {
		let mut taken = [0u32; 2];
		let mut entries = [Sym::Const(F::ZERO); 2];
		for ((half, address), entry) in halves(name).into_iter().zip(&mut taken).zip(&mut entries) {
			(*address, *entry) = self.send(half);
		}
		let mut top = merkle::leaf(&halves(name));
		for (level, sibling) in siblings.iter().enumerate() {
			top = match place >> level & 1 {
				0 => merkle::node(&top, sibling),
				_ => merkle::node(sibling, &top),
			};
		}
		let mut at_root = [0u32; 2];
		for ((half, address), held) in halves(&top).into_iter().zip(&mut at_root).zip(&root.halves)
		{
			let (at, value) = self.send(half);
			*address = at;
			self.same(&value, held);
		}
		let mut leaf = [0u32; 8];
		for (words, half) in leaf.as_chunks_mut::<4>().0.iter_mut().zip(halves(name)) {
			*words = self::words(half);
		}
		match &mut self.kept {
			Some(kept) => kept.events.push(Event::Opening {
				entries: leaf.to_vec(),
				index: place,
				siblings: siblings.to_vec(),
				take: 0,
				anywhere: true,
				taken: taken.to_vec(),
				root: at_root,
			}),
			None => {
				let opened = Opened {
					anywhere: true,
					..Opened::default()
				};
				self.trace.opening(&leaf, place, siblings, &opened);
			}
		}
		Rooted {
			halves: entries,
			digest: *name,
		}
	}

	/// Runs the check of `proof`, so that it leaves rows: a proof of the
	/// tables `stated` says, against the programs whose root is `programs`,
	/// on the transcript that was last begun, in the room `checking` made
	/// for proofs of that shape. What each table's public values were taken
	/// in as is then in `checking` ([`Checking::public`]).
	///
	/// With `proof`, the rows are of that proof. There's nothing if it's
	/// seen not to be one as the check runs: one that isn't, and isn't seen
	/// not to be, leaves rows that don't hold. With no proof, while the
	/// shape is found, the rows are of nothing, and are wanted for their
	/// programs.
	pub fn check(
		&mut self,
		checking: &mut Checking,
		stated: &[Stated],
		programs: Option<&Rooted>,
		proof: Option<&Proof>,
	) -> Option<()> {
		assert!(
			proof.is_some() || self.setting_up(),
			"a check of no proof, once the shape is found"
		);
		let (proof, mut leaves) = match proof {
			Some(proof) => (proof, Leafed(Some(&proof.opening))),
			None => (&checking.shaped, Leafed(None)),
		};
		let script = &mut Scripted;
		argument::check(self, script, &mut checking.room, stated, programs, proof)?;
		let rest = checking
			.room
			.rest()
			.expect("what's left of a proof that held");
		let joiner = programs.zip(rest.joined);
		let params = *checking.room.params();
		commit::check(
			self,
			script,
			&mut leaves,
			&params,
			&mut checking.opening,
			rest.root,
			joiner,
			rest.at,
			rest.value,
			&proof.opening,
		)
	}

	/// The tables the check has come to, when what they state is the hash
	/// `stated`: laid out once, with all that's asked of them, so that the
	/// same check of another proof can be run again into the same room
	/// ([`Compiled::again`]). Allocates: made once.
	pub fn finish(mut self, stated: Hash) -> Compiled {
		let kept = self
			.kept
			.take()
			.expect("a compiler that's finding the shape");
		// What nothing needs of the machine is left out: and of what the hash
		// table could send it, only what it reads is sent.
		let assembly = kept.assembly.pruned(&kept.asserted);
		let read = assembly.outside();
		let kept_at = |address: u32| match read.binary_search(&address) {
			Ok(_) => address,
			Err(_) => 0,
		};
		let rows = kept.events.iter().map(Event::rows).sum();
		let mut trace = Trace::with_room(rows);
		let none = Vec::new();
		for (at, event) in kept.events.iter().enumerate() {
			match event {
				Event::Step {
					domain,
					fresh,
					data,
					state,
					taken,
					out,
					pick,
					grind,
				} => {
					let taken: Vec<u32> = taken.iter().map(|&a| kept_at(a)).collect();
					let sent = Sent {
						state: state.map(kept_at),
						data: &taken,
						out: out.map(kept_at),
						pick: *pick,
						grind: *grind,
					};
					trace.step(*domain, fresh.as_ref(), data, &sent);
				}
				Event::Opening {
					entries,
					index,
					siblings,
					take,
					anywhere,
					taken,
					root,
				} => {
					let taken: Vec<u32> = taken.iter().map(|&a| kept_at(a)).collect();
					let passes = kept.passes.get(&at).unwrap_or(&none);
					let shows: Vec<(usize, u32)> = (kept.shows.get(&at).unwrap_or(&none))
						.iter()
						.copied()
						.filter(|&(_, a)| kept_at(a) != 0)
						.collect();
					let opened = Opened {
						take: *take,
						anywhere: *anywhere,
						entries: &taken,
						shows: &shows,
						passes,
						root: root.map(kept_at),
					};
					trace.opening(entries, *index, siblings, &opened);
				}
			}
		}
		trace.fix();
		self.trace = trace;
		self.most = self.outside.len();
		Compiled {
			layout: assembly.layout(),
			operations: assembly.len(),
			ops: self.ops,
			sent: self.outside.len(),
			stated,
			compiler: self,
		}
	}
}

impl Alg for Compiler {
	type V = Sym;

	fn constant(&mut self, value: F) -> Sym {
		Sym::Const(value)
	}

	fn add(&mut self, a: &Sym, b: &Sym) -> Sym {
		let value = a.value() + b.value();
		match (a, b) {
			(Sym::Const(_), Sym::Const(_)) => Sym::Const(value),
			(made, Sym::Const(constant)) | (Sym::Const(constant), made) if *constant == F::ZERO => {
				*made
			}
			(Sym::Made(made, _), Sym::Const(k)) | (Sym::Const(k), Sym::Made(made, _)) => {
				let op = Op {
					a: *made,
					k: *k,
					one: true,
					..Op::default()
				};
				self.row(op, value)
			}
			(Sym::Made(a, _), Sym::Made(d, _)) => {
				let op = Op {
					a: *a,
					d: *d,
					one: true,
					..Op::default()
				};
				self.row(op, value)
			}
		}
	}

	fn mul(&mut self, a: &Sym, b: &Sym) -> Sym {
		let value = a.value() * b.value();
		match (a, b) {
			(Sym::Const(_), Sym::Const(_)) => Sym::Const(value),
			(_, Sym::Const(k)) | (Sym::Const(k), _) if *k == F::ZERO => Sym::Const(F::ZERO),
			(made, Sym::Const(k)) | (Sym::Const(k), made) if *k == F::ONE => *made,
			(Sym::Made(made, _), Sym::Const(k)) | (Sym::Const(k), Sym::Made(made, _)) => {
				let op = Op {
					k: *k,
					b: *made,
					..Op::default()
				};
				self.row(op, value)
			}
			(Sym::Made(a, _), Sym::Made(b, _)) => {
				let op = Op {
					a: *a,
					b: *b,
					..Op::default()
				};
				self.row(op, value)
			}
		}
	}

	fn same(&mut self, a: &Sym, b: &Sym) -> Option<()> {
		// An operation that adds the two, whose result nothing reads: so it's
		// nothing, or the rows don't hold. Two constants are the same or not
		// for every proof, and aren't for a row to say.
		if let (Sym::Const(a), Sym::Const(b)) = (a, b) {
			return (a == b).then_some(());
		}
		let ((a, k), (d, more)) = (Self::read(a), Self::read(b));
		let op = Op {
			a,
			d,
			k: k + more,
			one: true,
			..Op::default()
		};
		self.row(op, F::ZERO);
		if let Some(kept) = &mut self.kept {
			kept.asserted.push(self.ops - 1);
		}
		Some(())
	}

	fn bits(&mut self, _: &Sym) -> Option<[Sym; 32]> {
		None
	}

	fn fused(&mut self, a: &Sym, d: &Sym, k: F, b: &Sym, c: &Sym) -> Sym {
		// An operation, where what's multiplied by is a result and what's
		// added is one or nothing: constants in the sum are the operation's
		// own. Otherwise it's sums and products, as they come.
		let added = match c {
			Sym::Made(made, _) => Some(*made),
			Sym::Const(constant) if *constant == F::ZERO => Some(Ref::None),
			Sym::Const(_) => None,
		};
		// What's multiplied by: a result, or one, which an operation has.
		let by = match b {
			Sym::Made(made, _) => Some((*made, false)),
			Sym::Const(constant) if *constant == F::ONE => Some((Ref::None, true)),
			Sym::Const(_) => None,
		};
		if let (Some((by, one)), Some(added)) = (by, added) {
			let value = (a.value() + d.value() + k) * b.value() + c.value();
			let ((first, more), (second, most)) = (Self::read(a), Self::read(d));
			let (first, second) = match first {
				Ref::None => (second, first),
				_ => (first, second),
			};
			// With no result in it at all, it's a constant.
			if (first, by, added) == (Ref::None, Ref::None, Ref::None) {
				return Sym::Const(value);
			}
			let op = Op {
				a: first,
				d: second,
				k: k + more + most,
				b: by,
				one,
				c: added,
			};
			return self.row(op, value);
		}
		let sum = self.add(a, d);
		let sum = self.add(&sum, &Sym::Const(k));
		self.add_mul(c, &sum, b)
	}

	fn add_mul(&mut self, a: &Sym, b: &Sym, c: &Sym) -> Sym {
		// One operation, where one can be all of it: a product of two
		// results, or of a result by a constant, with a result added.
		let value = a.value() + b.value() * c.value();
		let added = match a {
			Sym::Made(made, _) => Some(*made),
			Sym::Const(constant) if *constant == F::ZERO => Some(Ref::None),
			Sym::Const(_) => None,
		};
		let op = match (added, b, c) {
			(Some(added), Sym::Made(a, _), Sym::Made(b, _)) => Op {
				a: *a,
				b: *b,
				c: added,
				..Op::default()
			},
			(Some(added), Sym::Made(made, _), Sym::Const(k))
			| (Some(added), Sym::Const(k), Sym::Made(made, _))
				if *k != F::ZERO =>
			{
				Op {
					k: *k,
					b: *made,
					c: added,
					..Op::default()
				}
			}
			_ => {
				let product = self.mul(b, c);
				return self.add(a, &product);
			}
		};
		self.row(op, value)
	}
}

/// The transcript that makes rows of the hash table. All it keeps is with
/// the arithmetic.
pub struct Scripted;

impl Script<Compiler> for Scripted {
	type Root = Rooted;
	type Index = Picked;

	fn absorb(&mut self, alg: &mut Compiler, bytes: &[u8]) {
		// What's fixed for the kind of proof isn't hashed by any row: the
		// state it leaves is where the rows begin from, and is the
		// programs'.
		assert!(!alg.begun, "sizes that are taken in after something else");
		let mut left = bytes;
		while left.len() > STEP {
			alg.state = domain::hash(Domain::AbsorbMore, &[&alg.state, &left[..STEP]]);
			left = &left[STEP..];
		}
		alg.state = domain::hash(Domain::Absorb, &[&alg.state, left]);
	}

	fn absorb_root(&mut self, alg: &mut Compiler, root: &Rooted) {
		let mut taken = [Sym::Const(F::ZERO); 2];
		alg.absorb(&halves(&root.digest), &mut taken);
		for (taken, half) in taken.iter().zip(&root.halves) {
			alg.same(taken, half);
		}
	}

	fn root(&mut self, alg: &mut Compiler, sent: &Hash) -> Rooted {
		let mut taken = [Sym::Const(F::ZERO); 2];
		alg.absorb(&halves(sent), &mut taken);
		Rooted {
			halves: taken,
			digest: *sent,
		}
	}

	fn absorb_into(&mut self, alg: &mut Compiler, sent: &[F], into: &mut [Sym]) {
		alg.absorb(sent, into);
	}

	fn challenge(&mut self, alg: &mut Compiler) -> Sym {
		let state = domain::hash(Domain::Challenge, &[&alg.state]);
		let (address, value) = alg.send(halves(&state)[0]);
		let sent = Sent {
			out: [address, 0],
			..Sent::default()
		};
		alg.step(Domain::Challenge, &[], sent);
		value
	}

	fn ground(
		&mut self,
		alg: &mut Compiler,
		bits: u32,
		nonce: impl FnOnce() -> Option<u64>,
	) -> Option<Sym> {
		if bits == 0 {
			return Some(self.challenge(alg));
		}
		// The number is taken as it's sent: whether it does the work is for
		// the row to say, which doesn't hold if it doesn't.
		let nonce = nonce().unwrap_or(0).to_le_bytes();
		let state = domain::hash(Domain::Ground, &[&alg.state, &nonce]);
		let (address, value) = alg.send(halves(&state)[0]);
		let sent = Sent {
			out: [address, 0],
			grind: bits,
			..Sent::default()
		};
		alg.step(Domain::Ground, &nonce, sent);
		Some(value)
	}

	fn index(&mut self, alg: &mut Compiler, bits: u32) -> Picked {
		// A place is a word with its highest bit clear.
		assert!(bits < 32, "a place of more bits than a row has");
		let address = alg.pass();
		let sent = Sent {
			pick: (bits, address),
			..Sent::default()
		};
		let state = alg.step(Domain::Challenge, &[], sent);
		let low = u32::from_le_bytes([state[0], state[1], state[2], state[3]]);
		alg.picked += 1;
		Picked {
			number: alg.picked - 1,
			address,
			value: low & ((1 << bits) - 1),
		}
	}
}

/// What shows the leaves by rows of the hash table: from the opening as it
/// was sent, or from none, while the shape is found and every leaf is of
/// nothing.
pub struct Leafed<'a>(pub Option<&'a Opening>);

impl Opens<Compiler, Scripted> for Leafed<'_> {
	fn leaves(
		&mut self,
		alg: &mut Compiler,
		tree: &Leaves<Rooted>,
		queries: &[Picked],
		made: Option<&[Sym]>,
		out: &mut [Sym],
	) -> Option<()> {
		// The room is taken out while it's used, and put back however it
		// ends.
		let mut native = std::mem::take(&mut alg.native);
		let shown = self.shown(alg, &mut native, tree, queries, made, out);
		alg.native = native;
		shown
	}

	fn place(&mut self, alg: &mut Compiler, query: &Picked, shift: usize) -> Sym {
		assert!(shift < SHIFTS, "more bits cut off than a place has");
		let at = query.number * SHIFTS + shift;
		if alg.setting_up() && alg.shown.len() <= at {
			alg.shown.resize((query.number + 1) * SHIFTS, None);
		}
		let room = alg.shown.get(at).expect("a check of another shape");
		if let Some(shown) = room {
			return *shown;
		}
		// A row of the first tree's way up shows it: the row whose place is
		// the query's with so many bits cut off.
		let (address, value) = alg.send(F(u128::from(query.value >> shift)));
		if let Some(kept) = &mut alg.kept {
			let first = kept.first[&query.number];
			kept.shows.entry(first).or_default().push((shift, address));
		}
		alg.shown[at] = Some(value);
		value
	}
}

impl Leafed<'_> {
	/// [`Opens::leaves`], in the room `native`.
	fn shown(
		&mut self,
		alg: &mut Compiler,
		native: &mut Native,
		tree: &Leaves<Rooted>,
		queries: &[Picked],
		made: Option<&[Sym]>,
		out: &mut [Sym],
	) -> Option<()> {
		let leaf = 1usize << tree.leaf;
		let count = queries.len();
		if alg.setting_up() {
			native.reserve(count, leaf, tree.height);
		}
		// The leaves as they are, and each one's own way up: from what was
		// sent, which shows them together. With nothing sent, each is a leaf
		// of nothing, with nothing beside its way.
		native.entries.clear();
		native.entries.resize(count * leaf, F::ZERO);
		match self.0 {
			Some(opening) => {
				native.queries.clear();
				native
					.queries
					.extend(queries.iter().map(|query| u64::from(query.value)));
				native.made.clear();
				native
					.made
					.extend(made.iter().flat_map(|made| made.iter().map(Sym::value)));
				let of = Leaves {
					tree: tree.tree,
					root: &tree.root.digest,
					height: tree.height,
					leaf: tree.leaf,
					shift: tree.shift,
				};
				let mut shown = Shown {
					opening,
					places: &mut native.places,
					made: &mut native.known,
					whole: &mut native.whole,
					hashes: &mut native.hashes,
				};
				let made = made.map(|_| &native.made[..]);
				shown.leaves(&mut Field, &of, &native.queries, made, &mut native.entries)?;
				native.hashes.clear();
				let whole = native.whole.chunks_exact(leaf).map(merkle::leaf);
				native
					.hashes
					.extend(native.places.iter().copied().zip(whole));
				let given = match tree.tree {
					JOINER => &opening.joined_path,
					at => &opening.paths[at],
				};
				native.ways.clear();
				native
					.ways
					.resize(native.places.len() * tree.height, [0; 32]);
				let ways = merkle::ways(
					tree.height,
					&native.hashes,
					given,
					&mut native.level,
					&mut native.ways,
				);
				ways.expect("the hashes the leaves were shown by");
			}
			None => {
				native.places.clear();
				native
					.places
					.extend(queries.iter().map(|q| (q.value >> tree.shift) as usize));
				native.places.sort_unstable();
				native.places.dedup();
				native.ways.clear();
				native
					.ways
					.resize(native.places.len() * tree.height, [0; 32]);
			}
		}

		for (at, query) in queries.iter().enumerate() {
			let place = query.value >> tree.shift;
			let found = native.places.binary_search(&(place as usize));
			let way = found.expect("a place among those shown");
			let siblings = &native.ways[way * tree.height..(way + 1) * tree.height];
			// Where the leaf's rows take their place from: the place that was
			// chosen, for the first tree; and for another, what a row of the
			// first tree's way up passes on, where the place is cut down to
			// this tree's. The tree that joins takes it from the tree whose
			// leaves are where its own are.
			let take = match tree.tree {
				0 => query.address,
				other => {
					let address = alg.pass();
					if let Some(kept) = &mut alg.kept {
						let (from, bits) = match other {
							JOINER => (kept.at_shift[&(query.number, tree.shift)], 0),
							_ => (kept.first[&query.number], tree.shift),
						};
						kept.passes.entry(from).or_default().push((bits, address));
					}
					address
				}
			};
			let entries = &native.entries[at * leaf..(at + 1) * leaf];
			let values = &mut out[at * leaf..(at + 1) * leaf];
			let mut taken = Vec::new();
			for (entry, value) in entries.iter().zip(values.iter_mut()) {
				let (address, sent) = alg.send(*entry);
				*value = sent;
				if alg.setting_up() {
					taken.push(address);
				}
			}
			// The root the way comes to is the tree's.
			let mut root = [0u32; 2];
			let all = halves(&tree.root.digest)
				.into_iter()
				.zip(&mut root)
				.zip(&tree.root.halves);
			for ((half, address), held) in all {
				let (at, value) = alg.send(half);
				*address = at;
				alg.same(&value, held);
			}
			native.words.clear();
			native
				.words
				.extend(entries.iter().flat_map(|entry| words(*entry)));
			match &mut alg.kept {
				Some(kept) => {
					if tree.tree == 0 {
						kept.first.insert(query.number, kept.events.len());
					}
					if tree.tree != JOINER {
						kept.at_shift
							.insert((query.number, tree.shift), kept.events.len());
					}
					kept.events.push(Event::Opening {
						entries: native.words.clone(),
						index: place,
						siblings: siblings.to_vec(),
						take,
						anywhere: false,
						taken,
						root,
					});
				}
				None => {
					let opened = Opened::default();
					alg.trace.opening(&native.words, place, siblings, &opened);
				}
			}
			// The entry the leaf before was folded to is this leaf's, at the
			// place the query's bits say: the bits that were cut off to come
			// from that leaf to this.
			if let Some(made) = made {
				assert!(
					tree.leaf <= LEAF_MOST,
					"leaves of more entries than are folded"
				);
				let mut bits = [Sym::Const(F::ZERO); LEAF_MOST];
				let cut = tree.shift - tree.leaf..tree.shift;
				for (bit, at) in bits.iter_mut().zip(cut) {
					let low = self.place(alg, query, at);
					let high = self.place(alg, query, at + 1);
					*bit = alg.add_mul(&low, &Sym::Const(F(2)), &high);
				}
				native.folded.clear();
				native
					.folded
					.extend_from_slice(&out[at * leaf..(at + 1) * leaf]);
				let held = commit::evaluate(alg, &mut native.folded, &bits[..tree.leaf]);
				alg.same(&held, &made[at]);
			}
		}
		Some(())
	}
}

/// The room for checking proofs of one shape by tables: the verifier's,
/// over the arithmetic that makes them. Made once.
pub struct Checking<'c> {
	room: argument::Room<'c, Compiler, Scripted>,
	opening: commit::Room<Compiler, Scripted>,
	/// A proof of nothing, of the shape: what's checked while the shape is
	/// found.
	shaped: Proof,
}

impl<'c> Checking<'c> {
	/// Room for checking proofs of the tables `stated` says, made with
	/// `template`. Allocates: made once.
	pub fn new(template: &Params, stated: &[Stated<'c>]) -> Self {
		let alg = &mut Compiler::new([0; 32]);
		let room = argument::Room::new(template, stated, alg);
		let params = room.params();
		let opening = commit::Room::new(params, alg);
		let mut shaped = Proof::shaped(template, stated);
		shaped.opening = Opening::shaped(params);
		Self {
			room,
			opening,
			shaped,
		}
	}

	/// The public values of table `table` as the last check took them in: a
	/// value for each word.
	pub fn public(&self, table: usize) -> &[Sym] {
		self.room.public(table)
	}
}

/// The two tables a check came to: laid out, with the values of the last
/// time it was run.
pub struct Compiled {
	/// The arithmetic as it was left, for the check to be run again.
	compiler: Compiler,
	layout: Layout,
	/// How many operations the machine does once those nothing needs are
	/// left out; and how many there are before that, and values the hash
	/// table sends, every time the check is run.
	operations: usize,
	ops: usize,
	sent: usize,
	stated: Hash,
}

impl Compiled {
	/// How many rows of the machine do something, and of the hash table.
	pub fn used(&self) -> (usize, usize) {
		(self.layout.used(), self.compiler.trace.len())
	}

	/// How many rows the two tables have, as powers of two.
	pub fn log_rows(&self) -> (usize, usize) {
		(self.layout.log_rows(), self.compiler.trace.log_rows())
	}

	/// Has the two tables be of `2^machine` and `2^hashes` rows at the
	/// least.
	pub fn at_least(&mut self, machine: usize, hashes: usize) {
		self.layout.at_least(machine);
		self.compiler.trace.at_least(hashes);
	}

	/// How many operations the machine does: it has a row for each, and
	/// more only if there are more values from outside than those.
	pub fn operations(&self) -> usize {
		self.operations
	}

	/// What the tables state: the hash of what the proof that was checked is
	/// of ([`statement`]).
	pub fn stated(&self) -> Hash {
		self.stated
	}

	/// The machine's public values: what the tables state, as the words of
	/// two elements.
	pub fn public(&self) -> [u32; 8] {
		public(&self.stated)
	}

	/// The programs of the machine and of the hash table. Allocates: made
	/// once.
	pub fn programs(&self) -> (Vec<u32>, Vec<u32>) {
		(self.layout.program(), self.compiler.trace.program())
	}

	/// How much room the machine's rows want for what its operations come
	/// to ([`Compiled::rows`]).
	pub fn results(&self) -> usize {
		self.layout.ops()
	}

	/// Runs the check again, of another proof of the shape it was found
	/// from: `run` is what it was, run on the arithmetic from the
	/// transcript's state `state`, and gives what the tables state. There's
	/// nothing if the proof is seen not to be one. Nothing allocates.
	pub fn again(
		&mut self,
		state: Hash,
		run: impl FnOnce(&mut Compiler) -> Option<Hash>,
	) -> Option<()> {
		let compiler = &mut self.compiler;
		compiler.ops = 0;
		compiler.outside.clear();
		compiler.within = 0;
		compiler.begin(state);
		compiler.picked = 0;
		compiler.shown.fill(None);
		compiler.trace.clear();
		let stated = run(compiler)?;
		let whole = compiler.trace.whole();
		let same = (compiler.ops, compiler.outside.len()) == (self.ops, self.sent);
		assert!(whole && same, "a check of another shape");
		self.stated = stated;
		Some(())
	}

	/// Into `machine` and `hashes`, the rows of the two tables, of the
	/// circuit `hashing` is ([`hashes::circuit`]). `results` is room for
	/// what each operation comes to ([`Compiled::results`]).
	pub fn rows(
		&self,
		hashing: &Circuit,
		results: &mut [F],
		machine: &mut [u32],
		hashes: &mut [u32],
	) {
		let outside = &self.compiler.outside;
		let value = |address: u32| outside[(address - OUTSIDE - 1) as usize];
		self.layout
			.rows(value, halves(&self.stated), results, machine);
		self.compiler.trace.rows(hashing, hashes);
	}
}

/// The public values of the machine's table, when the tables state the hash
/// `stated`: its two halves, as the words of two elements.
pub fn public(stated: &Hash) -> [u32; 8] {
	let [low, high] = halves(stated).map(words);
	std::array::from_fn(|at| if at < 4 { low[at] } else { high[at - 4] })
}

/// The hash of the elements `data`, as a statement is hashed: in a domain
/// of its own, from a state of nothing.
pub fn hash_of(data: &[F]) -> Hash {
	assert!(data.len() <= EACH, "more than is hashed in one step");
	let mut bytes = [0u8; EACH * F::BYTES];
	for (to, element) in bytes.as_chunks_mut::<{ F::BYTES }>().0.iter_mut().zip(data) {
		*to = element.to_bytes();
	}
	domain::hash(
		Domain::Statement,
		&[&[0; 32], &bytes[..data.len() * F::BYTES]],
	)
}

/// What the tables that check a proof state, as a hash: of the root of the
/// programs the proof is checked against, if it has programs, and of the
/// public values of each of its tables, a word to an element. Whoever takes
/// a proof of such tables works this out, and holds the proof to it
/// ([`public`]).
pub fn statement(programs: Option<&Hash>, stated: &[Stated]) -> Hash {
	let mut data = [F::ZERO; EACH];
	let mut len = 0;
	for element in programs.iter().flat_map(|root| halves(root)) {
		data[len] = element;
		len += 1;
	}
	for word in stated.iter().flat_map(|table| table.public) {
		assert!(len < EACH, "more than is hashed in one step");
		data[len] = F(u128::from(*word));
		len += 1;
	}
	hash_of(&data[..len])
}

/// Runs the check of `proof` on `alg` and has the tables state what it was
/// of: a proof of the tables `stated` says, against the programs whose root
/// is `programs`, in the room `checking`. What's given is what the tables
/// state ([`statement`]). With no proof, while the shape is found, the
/// tables are of nothing.
pub fn checked(
	alg: &mut Compiler,
	checking: &mut Checking,
	stated: &[Stated],
	programs: Option<&Hash>,
	proof: Option<&Proof>,
) -> Option<Hash> {
	let root = programs.map(Rooted::fixed);
	alg.check(checking, stated, root.as_ref(), proof)?;
	// What the tables state: the programs' root, and each table's public
	// values, as the check had them.
	let mut values = [Sym::Const(F::ZERO); EACH];
	let mut len = 0;
	for half in root.iter().flat_map(|root| root.halves) {
		values[len] = half;
		len += 1;
	}
	for table in 0..stated.len() {
		for value in checking.public(table) {
			assert!(len < EACH, "more than is hashed in one step");
			values[len] = *value;
			len += 1;
		}
	}
	let mut data = [F::ZERO; EACH];
	for (element, value) in data.iter_mut().zip(&values[..len]) {
		*element = value.value();
	}
	let mut taken = [Sym::Const(F::ZERO); EACH];
	let hash = alg.hash(&data[..len], &mut taken[..len]);
	for (taken, value) in taken.iter().zip(&values[..len]) {
		alg.same(taken, value);
	}
	Some(alg.state(&hash))
}

/// The tables that check `proof`, found from its shape: a proof made with
/// `template` of the tables `stated` says, against the programs whose root
/// is `programs`, on a transcript that begins from `state`. With no proof,
/// they're of nothing, and are wanted for their programs, which are those
/// of every proof of this shape. Allocates: made once.
pub fn compile(
	checking: &mut Checking,
	stated: &[Stated],
	programs: Option<&Hash>,
	proof: Option<&Proof>,
	state: Hash,
) -> Option<Compiled> {
	let mut compiler = Compiler::new(state);
	let stated = checked(&mut compiler, checking, stated, programs, proof)?;
	Some(compiler.finish(stated))
}

/// The machine's circuit and the hash table's, as [`Compiled::rows`] are
/// made for.
pub fn circuits() -> (Circuit, Circuit) {
	(machine::circuit(), hashes::circuit())
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::argument::{Prover, Verifier, commit_programs};
	use crate::circuit::{Concrete, Ctx, Expr, Source, Sum, Symbolic, Table, balanced};
	use crate::field::some_elements;
	use crate::merkle::Tree;
	use crate::test_support::{FuzzRng, allocations_during};
	use crate::transcript::Transcript;
	use std::sync::OnceLock;

	/// Parameters for a test: small, and with no work asked.
	fn small() -> Params {
		Params {
			variables: 0,
			log_rate: 1,
			arity: 2,
			last: 1,
			join: None,
			queries: 3,
			query_bits: 0,
			round_bits: 0,
		}
	}

	/// The machine's circuit and the hash table's, made once for all the
	/// tests.
	fn shared() -> &'static (Circuit, Circuit) {
		static CIRCUITS: OnceLock<(Circuit, Circuit)> = OnceLock::new();
		CIRCUITS.get_or_init(circuits)
	}

	/// A table that's kept whole.
	struct Whole {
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

	/// A table of `rows` rows, each two additions of words of no pattern:
	/// nothing but constraints.
	fn additions(rows: usize, seed: u8) -> Whole {
		fn row<C: Ctx>(c: &mut C) {
			let (a, b) = (c.free(), c.free());
			let sum = c.add(&a, &b);
			let turned = c.rotr(&sum, 3);
			c.add(&turned, &a);
		}
		let mut symbolic = Symbolic::new();
		row(&mut symbolic);
		let circuit = symbolic.finish(0, 0);
		let mut rng = FuzzRng::new(u64::from(seed));
		let free: Vec<Vec<u32>> = (0..rows)
			.map(|_| vec![rng.next() as u32, rng.next() as u32])
			.collect();
		let words = rows_of(&circuit, rows, |at| free[at].clone(), |c| row(c));
		Whole {
			circuit,
			words,
			program: Vec::new(),
			public: Vec::new(),
		}
	}

	/// A table of the machine, of a small computation on two values that
	/// another table sends it, and that table: so, tables with a program,
	/// multiplications and a bus.
	fn computed(seed: u8) -> [Whole; 2] {
		let values = some_elements(u64::from(seed), 2);
		let (first, second) = (Ref::Outside(OUTSIDE + 7), Ref::Outside(OUTSIDE + 8));
		let mut assembly = Assembly::new();
		let product = assembly.push(Op {
			a: first,
			b: second,
			..Op::default()
		});
		let wanted = assembly.push(Op {
			k: values[0] * values[1],
			one: true,
			..Op::default()
		});
		assembly.push(Op {
			a: product,
			d: wanted,
			one: true,
			..Op::default()
		});
		let layout = assembly.layout();
		let value = |address: u32| values[(address - OUTSIDE - 7) as usize];
		let mut results = vec![F::ZERO; layout.ops()];
		let mut words = vec![0; 1 << (machine::LOG_COLS + layout.log_rows())];
		layout.rows(value, [F::ZERO; 2], &mut results, &mut words);
		let machine = Whole {
			circuit: machine::circuit(),
			words,
			program: layout.program(),
			public: vec![0; 8],
		};
		// The table that sends the two values: an element and a number a
		// row.
		let mut symbolic = Symbolic::new();
		let free: [Expr; 5] = std::array::from_fn(|_| symbolic.free());
		let at = symbolic.place(&free[0]);
		symbolic.send(vec![
			Sum::of(Source::Row, at + 4, 1),
			Sum::of(Source::Row, at, 4),
		]);
		let circuit = symbolic.finish(0, 0);
		let free = |at: usize| {
			let mut free = super::words(values[at]).to_vec();
			free.push(OUTSIDE + 7 + at as u32);
			free
		};
		let words = rows_of(&circuit, 2, free, |c| {
			for _ in 0..5 {
				c.free();
			}
		});
		let feeder = Whole {
			circuit,
			words,
			program: Vec::new(),
			public: Vec::new(),
		};
		[machine, feeder]
	}

	fn stated_of(wholes: &[Whole]) -> Vec<Stated<'_>> {
		wholes
			.iter()
			.map(|whole| Stated::of(&whole.table()))
			.collect()
	}

	/// A proof of `wholes`, the root of their programs if they have any, and
	/// the state its transcript began from.
	fn proven(wholes: &[Whole]) -> (Proof, Option<Hash>, Hash) {
		let tables: Vec<Table> = wholes.iter().map(Whole::table).collect();
		let stated = stated_of(wholes);
		let any = wholes.iter().any(|whole| !whole.program.is_empty());
		let programs = any.then(|| commit_programs(&small(), &tables));
		let mut transcript = Transcript::new(b"inner");
		let state = transcript.state();
		let mut proof = Proof::shaped(&small(), &stated);
		let mut prover = Prover::new(&small(), &stated);
		prover.prove(&tables, programs.as_ref(), &mut transcript, &mut proof);
		let root = programs.map(|programs| programs.root());
		let mut checking = Transcript::new(b"inner");
		let mut verifier = Verifier::new(&small(), &stated);
		assert!(verifier.verify(&stated, root.as_ref(), &proof, &mut checking));
		(proof, root, state)
	}

	/// The check of `proof` for `wholes`, as tables.
	fn compiled(
		wholes: &[Whole],
		proof: &Proof,
		root: Option<&Hash>,
		state: Hash,
	) -> Option<Compiled> {
		let stated = stated_of(wholes);
		let mut checking = Checking::new(&small(), &stated);
		compile(&mut checking, &stated, root, Some(proof), state)
	}

	/// The two tables' rows and programs, kept whole.
	struct Tables {
		machine: Vec<u32>,
		machine_program: Vec<u32>,
		hashes: Vec<u32>,
		hashes_program: Vec<u32>,
		public: Vec<u32>,
	}

	impl Tables {
		fn of(compiled: &Compiled) -> Self {
			let (machine_program, hashes_program) = compiled.programs();
			let (machine, hashes) = compiled.log_rows();
			let mut results = vec![F::ZERO; compiled.results()];
			let mut words = vec![0; 1 << (machine::LOG_COLS + machine)];
			let mut hashed = vec![0; 1 << (hashes::LOG_COLS + hashes)];
			compiled.rows(&shared().1, &mut results, &mut words, &mut hashed);
			Self {
				machine: words,
				machine_program,
				hashes: hashed,
				hashes_program,
				public: compiled.public().to_vec(),
			}
		}

		fn both(&self) -> [Table<'_>; 2] {
			let (machine, hashing) = shared();
			[
				Table {
					circuit: machine,
					words: &self.machine,
					program: &self.machine_program,
					public: &self.public,
				},
				Table {
					circuit: hashing,
					words: &self.hashes,
					program: &self.hashes_program,
					public: &[],
				},
			]
		}
	}

	/// Whether the tables satisfy their circuits, and what they send is
	/// what they receive.
	fn holds(compiled: &Compiled) -> bool {
		let tables = Tables::of(compiled);
		let both = tables.both();
		both.iter().all(|table| table.broken().is_none()) && balanced(&both)
	}

	/// A value that's the result of an operation, and is `value`.
	fn made(alg: &mut Compiler, value: F) -> Sym {
		let op = Op {
			k: value,
			one: true,
			..Op::default()
		};
		alg.row(op, value)
	}

	/// What `alg` came to, stating `stated`.
	fn finished(alg: &mut Compiler, stated: Hash) -> Compiled {
		std::mem::replace(alg, Compiler::new([0; 32])).finish(stated)
	}

	#[test]
	fn the_arithmetic() {
		// Each thing the arithmetic does comes to what the field's does, as
		// operations or as a constant: and the rows hold.
		let alg = &mut Compiler::new([0; 32]);
		let [x, y, z] = [F(0x1234_5678), F(0xffff_0000_ffff), F(77)];
		let (a, b, c) = (made(alg, x), made(alg, y), made(alg, z));
		let (k, nothing, one) = (alg.constant(F(9)), alg.zero(), alg.one());
		let mut all = Vec::new();
		let mut held = |value: Sym, expected: F| {
			assert_eq!(value.value(), expected);
			all.push((value, expected));
		};
		// Sums.
		assert_eq!(alg.add(&k, &one), Sym::Const(F(9) + F::ONE));
		assert_eq!(alg.add(&a, &nothing), a);
		assert_eq!(alg.add(&nothing, &a), a);
		held(alg.add(&a, &k), x + F(9));
		held(alg.add(&k, &a), x + F(9));
		held(alg.add(&a, &b), x + y);
		// Products.
		assert_eq!(alg.mul(&k, &k), Sym::Const(F(9) * F(9)));
		assert_eq!(alg.mul(&a, &nothing), Sym::Const(F::ZERO));
		assert_eq!(alg.mul(&nothing, &a), Sym::Const(F::ZERO));
		assert_eq!(alg.mul(&a, &one), a);
		assert_eq!(alg.mul(&one, &a), a);
		held(alg.mul(&a, &k), x * F(9));
		held(alg.mul(&k, &a), x * F(9));
		held(alg.mul(&a, &b), x * y);
		held(alg.square(&b), y * y);
		held(alg.scale(&c, F(3)), z * F(3));
		// A product with something added: in one operation, where it can
		// be.
		let before = alg.ops;
		held(alg.add_mul(&c, &a, &b), z + x * y);
		held(alg.add_mul(&c, &a, &k), z + x * F(9));
		held(alg.add_mul(&c, &k, &a), z + x * F(9));
		held(alg.add_mul(&nothing, &a, &b), x * y);
		assert_eq!(alg.ops, before + 4);
		// And in two, or none, where it can't.
		held(alg.add_mul(&k, &a, &b), F(9) + x * y);
		assert_eq!(alg.add_mul(&c, &a, &nothing), c);
		assert_eq!(alg.add_mul(&k, &k, &k), Sym::Const(F(9) + F(9) * F(9)));
		held(alg.add_mul(&c, &k, &k), z + F(9) * F(9));
		assert_eq!(alg.ops, before + 4 + 2 + 1);
		// All an operation does, in one: and where it can't be one, still
		// what it is.
		let before = alg.ops;
		held(alg.fused(&a, &b, F(5), &c, &a), (x + y + F(5)) * z + x);
		held(alg.fused(&a, &k, F(5), &c, &nothing), (x + F(9) + F(5)) * z);
		held(alg.fused(&nothing, &a, F::ZERO, &c, &b), x * z + y);
		held(
			alg.fused(&k, &one, F(5), &c, &b),
			(F(9) + F::ONE + F(5)) * z + y,
		);
		held(alg.fused(&a, &a, F(5), &c, &nothing), F(5) * z);
		// Multiplied by one, it's three added: and of constants, a constant.
		held(alg.fused(&a, &b, F::ZERO, &one, &c), x + y + z);
		assert_eq!(alg.ops, before + 6);
		assert_eq!(
			alg.fused(&k, &one, F(5), &one, &nothing),
			Sym::Const(F(9) + F::ONE + F(5))
		);
		held(alg.fused(&a, &b, F(5), &k, &c), (x + y + F(5)) * F(9) + z);
		held(alg.fused(&a, &b, F(5), &c, &k), (x + y + F(5)) * z + F(9));
		// Constants are the same or not for every proof.
		assert_eq!(alg.same(&k, &k), Some(()));
		assert_eq!(alg.same(&k, &one), None);
		assert!(alg.bits(&a).is_none());

		// Each result is found to be what it should: and the rows hold.
		for (value, expected) in &all {
			assert_eq!(alg.same(value, &Sym::Const(*expected)), Some(()));
		}
		assert_eq!(alg.same(&a, &a), Some(()));
		let tables = Tables::of(&finished(alg, [0; 32]));
		let machine = tables.both()[0];
		assert!(machine.broken().is_none() && balanced(&[machine]));

		// One that's found to be what it isn't: the rows don't.
		let a = made(alg, x);
		assert_eq!(alg.same(&a, &Sym::Const(x + F::ONE)), Some(()));
		let tables = Tables::of(&finished(alg, [0; 32]));
		assert!(!balanced(&[tables.both()[0]]));
	}

	#[test]
	fn the_transcript() {
		// The transcript, as rows: every value it gives is the transcript's
		// own, and the two tables hold.
		let begin = Transcript::new(b"steps");
		let root = [0x3c; 32];
		let sent = some_elements(8, 70);
		let run = |nonce: Option<u64>| {
			let mut native = begin.clone();
			let alg = &mut Compiler::new(begin.state());
			let script = &mut Scripted;
			// What's fixed, at the start; then elements, more than one step
			// holds; a root that's sent, and one that's fixed.
			native.absorb(&[7; 1000]);
			Script::absorb(script, alg, &[7; 1000]);
			native.absorb_elements(&sent);
			let mut taken = vec![Sym::Const(F::ZERO); sent.len()];
			script.absorb_into(alg, &sent, &mut taken);
			let values: Vec<F> = taken.iter().map(Sym::value).collect();
			assert_eq!(values, sent);
			native.absorb(&root);
			let rooted = script.root(alg, &root);
			native.absorb(&root);
			script.absorb_root(alg, &rooted);
			native.absorb(&[0x11; 32]);
			script.absorb_root(alg, &Rooted::fixed(&[0x11; 32]));
			// Nothing at all, taken in: a step all the same.
			native.absorb_elements(&[]);
			script.absorb_into(alg, &[], &mut []);
			// Challenges: one that's had for nothing, one that's worked for,
			// and a place.
			let challenge = script.challenge(alg);
			assert_eq!(challenge.value(), native.challenge());
			let (found, worked) = native.clone().grind(6);
			let number = nonce.unwrap_or(found);
			let ground = script.ground(alg, 6, || Some(number)).unwrap();
			if nonce.is_none() {
				native.ground(6, found);
				assert_eq!(ground.value(), worked);
				let free = script.ground(alg, 0, || None).unwrap();
				assert_eq!(free.value(), native.challenge());
				let picked = script.index(alg, 11);
				assert_eq!(u64::from(picked.value), native.index(11));
				assert_eq!((picked.number, alg.picked), (0, 1));
				assert_eq!(alg.state, native.state());
			}
			// What the machine reads of it, it's sent: all the elements, and
			// the challenges.
			for value in taken.iter().chain(&[challenge, ground]) {
				alg.same(value, &Sym::Const(value.value()));
			}
			finished(alg, [0; 32])
		};
		// A place nothing takes is on the bus with nowhere to go: all else is
		// as it should be.
		let tables = Tables::of(&run(None));
		assert!(tables.both().iter().all(|table| table.broken().is_none()));
		assert!(!balanced(&tables.both()));
		// And a number that doesn't do the work leaves rows that don't hold.
		let mut native = begin.clone();
		native.absorb(&[7; 1000]);
		native.absorb_elements(&sent);
		native.absorb(&root);
		native.absorb(&root);
		native.absorb(&[0x11; 32]);
		native.absorb_elements(&[]);
		native.challenge();
		let wrong = (0..)
			.find(|n| native.clone().ground(6, *n).is_none())
			.unwrap();
		let tables = Tables::of(&run(Some(wrong)));
		assert!(tables.both()[1].broken().is_some());
	}

	#[test]
	#[should_panic(expected = "sizes that are taken in after something else")]
	fn sizes_taken_in_late() {
		let alg = &mut Compiler::new([0; 32]);
		Scripted.challenge(alg);
		Script::absorb(&mut Scripted, alg, &[1]);
	}

	#[test]
	#[should_panic(expected = "a place of more bits than a row has")]
	fn a_place_of_32_bits() {
		Scripted.index(&mut Compiler::new([0; 32]), 32);
	}

	#[test]
	fn a_proof_is_checked() {
		// A proof is checked by tables: of a table of nothing but
		// constraints, and of tables with all else there is.
		let plain = [additions(4, 1)];
		let (proof, root, state) = proven(&plain);
		let checked = compiled(&plain, &proof, root.as_ref(), state).unwrap();
		assert!(holds(&checked));
		let (machine, hashes) = checked.used();
		assert!(machine > 100 && hashes > 20, "{machine} and {hashes}");

		let all = computed(1);
		let (proof, root, state) = proven(&all);
		let checked = compiled(&all, &proof, root.as_ref(), state).unwrap();
		assert!(holds(&checked));
	}

	#[test]
	fn the_programs_are_of_the_shape() {
		// The programs of the tables that check a proof are made from the
		// proof's shape, with no proof: and are those a proof makes.
		for (wholes, plain) in [
			(vec![additions(4, 7)], true),
			(computed(7).into_iter().collect(), false),
		] {
			let (proof, root, state) = proven(&wholes);
			let stated = stated_of(&wholes);
			let mut checking = Checking::new(&small(), &stated);
			let from_proof =
				compile(&mut checking, &stated, root.as_ref(), Some(&proof), state).unwrap();
			let from_shape = compile(&mut checking, &stated, root.as_ref(), None, state).unwrap();
			assert_eq!(from_shape.programs(), from_proof.programs());
			assert_eq!(from_shape.used(), from_proof.used());
			assert_eq!(from_shape.operations(), from_proof.operations());
			// The tables of no proof are of nothing: they don't hold.
			assert!(!plain || !holds(&from_shape));
		}
	}

	#[test]
	fn again_of_another_proof() {
		// Found from the shape, the tables are run again of a proof into the
		// same room: they're as they'd be if found from it, and nothing
		// allocates. A proof that isn't one, run between, leaves the room as
		// good.
		let wholes = computed(3);
		let (proof, root, state) = proven(&wholes);
		let stated = stated_of(&wholes);
		let mut checking = Checking::new(&small(), &stated);
		let mut compiled = compile(&mut checking, &stated, root.as_ref(), None, state).unwrap();
		let from_proof = self::compiled(&wholes, &proof, root.as_ref(), state).unwrap();
		let (machine, hashes) = compiled.log_rows();
		let mut results = vec![F::ZERO; compiled.results()];
		let mut words = vec![0; 1 << (machine::LOG_COLS + machine)];
		let mut hashed = vec![0; 1 << (hashes::LOG_COLS + hashes)];
		let root = root.as_ref();
		let mut bad = proof.clone();
		bad.parts[0].sums[3] += F::ONE;
		// (Made when it's first asked for.)
		shared();
		for _ in 0..2 {
			let n = allocations_during(|| {
				let run =
					|alg: &mut Compiler| checked(alg, &mut checking, &stated, root, Some(&bad));
				assert!(compiled.again(state, run).is_none());
				let run =
					|alg: &mut Compiler| checked(alg, &mut checking, &stated, root, Some(&proof));
				assert!(compiled.again(state, run).is_some());
				compiled.rows(&shared().1, &mut results, &mut words, &mut hashed);
			});
			assert_eq!(n, 0);
			let expected = Tables::of(&from_proof);
			assert_eq!((&words, &hashed), (&expected.machine, &expected.hashes));
			assert_eq!(compiled.stated(), from_proof.stated());
			assert!(holds(&compiled));
		}
	}

	#[test]
	#[should_panic(expected = "a check of another shape")]
	fn again_of_another_shape() {
		let wholes = [additions(4, 2)];
		let (proof, root, state) = proven(&wholes);
		let stated = stated_of(&wholes);
		let mut checking = Checking::new(&small(), &stated);
		let mut compiled = compile(&mut checking, &stated, root.as_ref(), None, state).unwrap();
		// The check, and then a hash more.
		let _ = compiled.again(state, |alg| {
			let stated = checked(alg, &mut checking, &stated, root.as_ref(), Some(&proof));
			alg.hash(&[F::ONE], &mut [Sym::Const(F::ZERO)]);
			stated
		});
	}

	#[test]
	#[should_panic(expected = "a check of no proof, once the shape is found")]
	fn again_of_no_proof() {
		let wholes = [additions(4, 2)];
		let (_, root, state) = proven(&wholes);
		let stated = stated_of(&wholes);
		let mut checking = Checking::new(&small(), &stated);
		let mut compiled = compile(&mut checking, &stated, root.as_ref(), None, state).unwrap();
		let _ = compiled.again(state, |alg| {
			checked(alg, &mut checking, &stated, root.as_ref(), None)
		});
	}

	#[test]
	fn the_tables_state_what_was_checked() {
		// What the tables state is the hash of what was checked: of the
		// programs' root and the public values. The machine's public values
		// are that, and nothing else.
		let wholes = computed(9);
		let (proof, root, state) = proven(&wholes);
		let checked = compiled(&wholes, &proof, root.as_ref(), state).unwrap();
		let stated = stated_of(&wholes);
		assert_eq!(checked.stated(), statement(root.as_ref(), &stated));
		let made = Tables::of(&checked);
		assert_eq!(made.public, public(&checked.stated()));
		assert!(made.both()[0].broken().is_none());
		// Another root, or other public values, is another hash.
		assert_ne!(statement(None, &stated), checked.stated());
		let mut other = stated.clone();
		let more = [1u32; 8];
		other[0].public = &more;
		assert_ne!(statement(root.as_ref(), &other), checked.stated());
		// Each of what's hashed is held to be what was checked: a row of the
		// machine for each.
		assert_eq!(checked.used(), STATED, "what a check takes has changed");
	}

	/// How many rows the check of `computed(9)` takes, stating it.
	const STATED: (usize, usize) = (24_623, 366);

	#[test]
	#[should_panic(expected = "more than is hashed in one step")]
	fn a_hash_of_much() {
		let data = [F::ONE; EACH + 1];
		Compiler::new([0; 32]).hash(&data, &mut [Sym::Const(F::ZERO); EACH + 1]);
	}

	#[test]
	#[should_panic(expected = "more than is hashed in one step")]
	fn a_statement_of_much() {
		hash_of(&[F::ONE; EACH + 1]);
	}

	#[test]
	fn a_hash() {
		// A hash of what whoever makes the rows gives: the machine has the
		// elements and the hash, and can hold either to anything.
		let data = some_elements(60, 5);
		let made = |data: &[F], held: F| {
			let alg = &mut Compiler::new([0; 32]);
			let mut taken = [Sym::Const(F::ZERO); 5];
			let hash = alg.hash(data, &mut taken);
			assert_eq!(hash.digest(), hash_of(data));
			assert_eq!(
				hash.halves().map(|half| half.value()),
				halves(&hash_of(data))
			);
			assert_eq!(taken.map(|taken| taken.value()), data);
			alg.same(&taken[3], &Sym::Const(held)).unwrap();
			let digest = alg.state(&hash);
			finished(alg, digest)
		};
		let good = made(&data, data[3]);
		assert!(holds(&good));
		assert_eq!(good.stated(), hash_of(&data));
		assert_eq!(good.public(), public(&hash_of(&data)));
		// The machine's public values are what's stated, and nothing else.
		let mut tables = Tables::of(&good);
		for word in [0, 3, 4, 7] {
			tables.public[word] ^= 1;
			assert!(!balanced(&tables.both()), "word {word}");
			tables.public[word] ^= 1;
		}
		// An element that isn't what it's held to be.
		assert!(!holds(&made(&data, data[3] + F::ONE)));
		// One program, whatever's hashed.
		let mut other = data.clone();
		other[0] += F::ONE;
		let made = made(&other, data[3]);
		assert!(holds(&made));
		assert_eq!(made.programs(), good.programs());
		assert_ne!(made.stated(), good.stated());
	}

	/// A tree of `2^height` names, and the way up from the one at `place`:
	/// the names, the root, and the hashes beside the way.
	fn named(height: usize, place: usize) -> (Vec<Hash>, Hash, Vec<Hash>) {
		let names: Vec<Hash> = (0..1u8 << height).map(|at| [at + 1; 32]).collect();
		let word: Vec<F> = names.iter().flat_map(halves).collect();
		let mut tree = Tree::with_room(height);
		tree.build(&word, 2);
		let mut siblings = Vec::new();
		tree.open(&[place], &mut [0], &mut siblings);
		(names, tree.root(), siblings)
	}

	#[test]
	fn a_name_of_a_tree() {
		// A name is found to be in a tree, from whichever place it's at: by
		// one program.
		let tables = |name: &Hash, place: u32, siblings: &[Hash], root: &Hash| {
			let alg = &mut Compiler::new([0; 32]);
			// The root comes to the machine as something hashed.
			let mut taken = [Sym::Const(F::ZERO); 2];
			alg.hash(&halves(root), &mut taken);
			let root = Rooted::held(taken, *root);
			let held = alg.member(name, place, siblings, &root);
			assert_eq!(held.digest(), *name);
			// The name is read: it's found to be itself.
			let read = alg.add(&held.halves()[0], &held.halves()[1]);
			let sum = halves(name)[0] + halves(name)[1];
			alg.same(&read, &Sym::Const(sum)).unwrap();
			finished(alg, [0; 32])
		};
		let mut programs = Vec::new();
		for place in [0usize, 5, 7] {
			let (names, root, siblings) = named(3, place);
			let made = tables(&names[place], place as u32, &siblings, &root);
			assert!(holds(&made), "place {place}");
			programs.push(made.programs());
			// Another name at that place, or that name at another place, or
			// another root: the rows don't hold.
			assert!(!holds(&tables(&[99; 32], place as u32, &siblings, &root)));
			let other = place as u32 ^ 1;
			assert!(!holds(&tables(&names[place], other, &siblings, &root)));
			assert!(!holds(&tables(
				&names[place],
				place as u32,
				&siblings,
				&[9; 32]
			)));
		}
		assert!(programs.windows(2).all(|two| two[0] == two[1]));
		// A tree of one name is that name's leaf.
		let (names, root, siblings) = named(0, 0);
		assert!(siblings.is_empty());
		assert!(holds(&tables(&names[0], 0, &siblings, &root)));

		// Found from the shape, and again at each place into the same room:
		// as the tables found from that place are.
		let (names, root, siblings) = named(3, 0);
		let mut compiled = tables(&names[0], 0, &siblings, &root);
		for place in [5usize, 7, 0] {
			let (names, root, siblings) = named(3, place);
			let name = &names[place];
			compiled
				.again([0; 32], |alg| {
					let mut taken = [Sym::Const(F::ZERO); 2];
					alg.hash(&halves(&root), &mut taken);
					let held =
						alg.member(name, place as u32, &siblings, &Rooted::held(taken, root));
					let read = alg.add(&held.halves()[0], &held.halves()[1]);
					let sum = Sym::Const(halves(name)[0] + halves(name)[1]);
					alg.same(&read, &sum).expect("a value, held to a constant");
					Some([0; 32])
				})
				.unwrap();
			let alone = tables(name, place as u32, &siblings, &root);
			let (again, expected) = (Tables::of(&compiled), Tables::of(&alone));
			assert_eq!(
				(again.machine, again.hashes),
				(expected.machine, expected.hashes)
			);
		}
	}

	#[test]
	fn two_checks() {
		// Two proofs checked by one pair of tables, each on a transcript of
		// its own.
		let (first, second) = (computed(7), vec![additions(4, 9)]);
		let (proof_a, root_a, state) = proven(&first);
		let (proof_b, root_b, _) = proven(&second);
		assert!(root_b.is_none());
		let (stated_a, stated_b) = (stated_of(&first), stated_of(&second));
		let mut checking_a = Checking::new(&small(), &stated_a);
		let mut checking_b = Checking::new(&small(), &stated_b);
		let mut both = |a: Option<&Proof>, b: Option<&Proof>| {
			let alg = &mut Compiler::new(state);
			let root = root_a.as_ref().map(Rooted::fixed);
			alg.check(&mut checking_a, &stated_a, root.as_ref(), a)?;
			alg.begin(state);
			alg.check(&mut checking_b, &stated_b, None, b)?;
			Some(finished(alg, [0; 32]))
		};
		let mut made = both(Some(&proof_a), Some(&proof_b)).unwrap();
		assert!(holds(&made));
		// More rows than either check alone: and as many as are asked.
		let alone = compiled(&first, &proof_a, root_a.as_ref(), state).unwrap();
		assert!(made.used().0 > alone.used().0 && made.used().1 > alone.used().1);
		assert_eq!(made.log_rows(), (16, 9));
		made.at_least(17, 10);
		assert_eq!(made.log_rows(), (17, 10));
		made.at_least(0, 0);
		assert_eq!(made.log_rows(), (16, 9));
		// From the shapes, the same programs.
		assert_eq!(both(None, None).unwrap().programs(), made.programs());
		// Either proof spoiled: here, it's seen not to be one as the check
		// runs (a_proof_that_isnt_one).
		let mut bad = proof_b.clone();
		bad.values[0] += F::ONE;
		assert!(both(Some(&proof_a), Some(&bad)).is_none());
		let mut bad = proof_a.clone();
		bad.values[0] += F::ONE;
		assert!(both(Some(&bad), Some(&proof_b)).is_none());
	}

	#[test]
	fn the_programs_go_by_the_shape() {
		// The programs go by the shape of what's checked, and by none of its
		// values: another proof of other rows has the same.
		let programs = |seed: u8| {
			let whole = [additions(4, seed)];
			let (proof, root, state) = proven(&whole);
			let checked = compiled(&whole, &proof, root.as_ref(), state).unwrap();
			(checked.programs(), checked.used())
		};
		let (first, used) = programs(1);
		let (second, _) = programs(2);
		assert_eq!(first, second);
		assert_eq!(used, USED, "what a check takes has changed");
	}

	/// How many rows of the machine and of the hash table the check of a
	/// small proof takes: kept here so that a change is seen.
	const USED: (usize, usize) = (18_595, 108);

	/// That the check of `proof`, changed by `alter`, is seen to fail as it
	/// runs, or leaves rows that don't hold. Most changes are seen: what's
	/// taken in is the transcript's, so the queries are other than those the
	/// leaves were opened at, and the leaves are shown as the field has them.
	/// But in a tree as small as a test's, other queries may come to leaves
	/// that were opened all the same.
	fn refused(
		whole: &[Whole],
		proof: &Proof,
		root: Option<&Hash>,
		state: Hash,
		alter: &dyn Fn(&mut Proof),
	) {
		let mut altered = proof.clone();
		alter(&mut altered);
		let checked = compiled(whole, &altered, root, state);
		assert!(checked.is_none_or(|checked| !holds(&checked)));
	}

	#[test]
	fn a_proof_that_isnt_one() {
		// A proof that isn't one is seen not to be as the check runs, or
		// leaves rows that don't hold: for a thing of each kind a proof has.
		let whole = [additions(4, 3)];
		let (proof, root, state) = proven(&whole);
		let root = root.as_ref();
		refused(&whole, &proof, root, state, &|p| {
			p.parts[0].sums[5] += F::ONE
		});
		refused(&whole, &proof, root, state, &|p| {
			p.opening.leaves[0][0] += F::ONE
		});
		refused(&whole, &proof, root, state, &|p| {
			p.opening.paths[0][0][0] ^= 1
		});
		refused(&whole, &proof, root, state, &|p| {
			p.opening.paths[0].pop();
		});
		// One whose queries come to the leaves that were opened: its rows
		// don't hold.
		let mut altered = proof.clone();
		altered.opening.last[1] += F::ONE;
		let checked = compiled(&whole, &altered, root, state).expect("the leaves opened");
		assert!(!holds(&checked));
		refused(&whole, &proof, root, state, &|p| {
			p.opening.last[1] += F::ONE
		});
		// Of another shape: a part too few, or an entry of a leaf.
		refused(&whole, &proof, root, state, &|p| {
			p.parts.pop();
		});
		refused(&whole, &proof, root, state, &|p| {
			p.opening.leaves[0].pop();
		});
		// And the proof is of the transcript it was made on.
		let other = Transcript::new(b"other").state();
		refused(&whole, &proof, root, other, &|_| {});
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_checks_at_full_size() {
		// What it takes to check one proof of the two tables, at the sizes
		// the tables that check a proof come to, at the main network's
		// level: counted with no proof made.
		let template = Params::proven(0, 2, 124);
		let (machine, hashing) = shared();
		let public = [0u32; 8];
		for (at, (machine_rows, hash_rows)) in [(18, 15), (19, 16)].into_iter().enumerate() {
			let stated = [
				Stated {
					circuit: machine,
					rows: machine_rows,
					public: &public,
				},
				Stated {
					circuit: hashing,
					rows: hash_rows,
					public: &[],
				},
			];
			let mut checking = Checking::new(&template, &stated);
			let checked = compile(&mut checking, &stated, Some(&[0; 32]), None, [0; 32]).unwrap();
			let (used, operations) = (checked.used(), checked.operations());
			println!(
				"2^{machine_rows} and 2^{hash_rows} rows: {} of the machine ({operations} operations), {} of hashing",
				used.0, used.1
			);
			assert_eq!(used, FULL[at], "what a check takes has changed");
		}
	}

	/// How many rows of the machine and of the hash table the check of one
	/// proof takes, at the main network's level: of a proof of a machine of
	/// `2^18` rows with a hash table of `2^15`, and of one of twice each.
	#[cfg(not(coverage))]
	const FULL: [(usize, usize); 2] = [(184_600, 16_800), (191_526, 17_835)];

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_every_part_of_a_proof() {
		let whole = [additions(4, 3)];
		let (proof, root, state) = proven(&whole);
		let root = root.as_ref();
		let each: [&dyn Fn(&mut Proof); 9] = [
			&|p| p.root[0] ^= 1,
			&|p| p.parts[0].constraints.as_mut().unwrap().ends[1] += F::ONE,
			&|p| p.parts[0].constraints.as_mut().unwrap().rounds[2][0] += F::ONE,
			&|p| p.parts[0].row_ends[0] += F::ONE,
			&|p| p.parts[0].bit_end += F::ONE,
			&|p| p.point_rounds[0][1] += F::ONE,
			&|p| p.values[0] += F::ONE,
			&|p| p.opening.rounds[0] += F::ONE,
			&|p| p.opening.last[1] += F::ONE,
		];
		for alter in each {
			refused(&whole, &proof, root, state, alter);
		}
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_a_proof_that_a_proof_was_checked() {
		// The two tables the check of a proof leaves, proven together: a
		// proof that a proof was checked.
		let whole = [additions(4, 5)];
		let (proof, root, state) = proven(&whole);
		let checked = compiled(&whole, &proof, root.as_ref(), state).unwrap();
		let tables = Tables::of(&checked);
		let both = tables.both();
		let programs = commit_programs(&small(), &both);
		let stated = [Stated::of(&both[0]), Stated::of(&both[1])];
		let mut outer = Proof::shaped(&small(), &stated);
		let mut transcript = Transcript::new(b"outer");
		Prover::new(&small(), &stated).prove(&both, Some(&programs), &mut transcript, &mut outer);
		let takes = |stated: &[Stated]| {
			let mut transcript = Transcript::new(b"outer");
			let mut verifier = Verifier::new(&small(), stated);
			verifier.verify(stated, Some(&programs.root()), &outer, &mut transcript)
		};
		assert!(takes(&stated));
		// It's a proof that this proof was checked, and no other: to whoever
		// holds it to what was checked.
		let held = public(&statement(root.as_ref(), &stated_of(&whole)));
		assert_eq!(stated[0].public, held);
		let other = public(&statement(Some(&[1; 32]), &stated_of(&whole)));
		let wrong = Stated {
			public: &other,
			..stated[0]
		};
		assert!(!takes(&[wrong, stated[1]]));
	}
}
