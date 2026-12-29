//! The proof of a chain: one proof, of all its blocks, which goes on a
//! leaf at a time. The reference's.
//!
//! # Wrapped, then stepped
//!
//! A block's proof is a leaf, or several one after another, each beginning
//! where the one before ends ([`crate::block_proof`]). A chain's first leaf
//! is wrapped ([`crate::node`]), and each after it, of that block and of
//! every block after, is a **step** from the chain's proof as it was: a
//! node that checks the leaf and that proof, and finds the leaf to begin
//! where the proof ends. So a chain's proof states where the chain begins
//! and how far it has come with its last leaf in: part way through a block,
//! how far the block has come ([`crate::reach::Within`]); after its last,
//! how far the chain has come, which is what the block's header states.
//!
//! # Joined
//!
//! A step needs the proof before it, so a block of a thousand leaves would
//! be a thousand proofs one after another, however many machines there were.
//! So any run of leaves may have a proof of its own: a leaf is wrapped by
//! itself, whichever kind it is, and two runs that follow each other are
//! **joined** ([`Chaining::join`]). A block's leaves are then proven at
//! once, and joined two by two, in as many rounds as the number of them has
//! bits, and the block's proof is joined to the chain's. Our own miner makes
//! blocks of a few leaves, and only steps. Either way it's one proof, of the
//! same size, and goes on by a step or a join.
//!
//! # The set
//!
//! What a chain's proof may be a proof of: a wrap of each kind of leaf, a
//! step by each kind of leaf, and the join. Their names are the set
//! ([`Set`]) that every node of a chain's proof is held to. Whoever takes a
//! chain's proof has the set, and finds the proof to be of a program in it,
//! stating it, from where the chain begins to how far the header they have
//! says it has come. A run that begins part way through a block is no
//! chain's: what it begins from is hashed in another domain than how far a
//! chain has come, and nobody takes it for where the chain begins.
//!
//! # Memory
//!
//! What a chain's proof is made with is made once: the kinds of leaves and
//! the nodes ([`Chain`]), and room for proving every leaf and every node
//! in, as much as the largest wants ([`Chaining`]). A step is laid out the
//! first time a leaf of its kind is taken, as laying one out takes a
//! couple of seconds and most kinds may never be, and kept, and so is the
//! join: after that, nothing allocates. (A wrap is let go after, as our own
//! miner makes one in a chain's life.) The set's names are had, not made: a
//! node laid out is held to its name.
//!
//! # Checking
//!
//! Whoever only checks a chain's proof lays nothing out: they have the
//! set's names ([`MAIN`], the main network's), and room for checking a
//! node's proof ([`Checking`]). The names are what laying the nodes out
//! makes ([`Chain::names`]), and a test holds them to it: a change to a
//! circuit or a node is a change to the names, and to what's in consensus.

use crate::argument::{Proof, Stated, TABLES_MOST, commit_programs_of};
use crate::block_proof::{self, Circuits, Leaf as Of, table};
use crate::circuit::Table;
use crate::commit::{Joiner, Params};
use crate::domain::Hash;
use crate::node::{self, Child, Leaf, Node, Nodes, Said, Set, Verifying, digest};
use crate::proven;
#[cfg(test)]
use crate::reach::Reach;
use crate::transcript::Transcript;

/// How high the set of a chain's programs is: room for thirty-two.
pub const SET: usize = 5;

/// The most bytes a chain's proof on the main network may be, its name in
/// ([`Chained::write`]): of the queries falling as badly as they may, which
/// they're as unlikely to as to anything. About 419,000 as they fall. A
/// test holds it to what the room of the main network's nodes has.
pub const PROOF_MOST: usize = 440_746;

/// The main network's set: of each kind of leaf, in the order
/// [`block_proof::Proving::leaves`] has them, the name of its wrap and of the
/// step by it; and then the join's. What [`Chain::names`] makes of
/// [`main_nodes`] and the main network's blocks.
pub const MAIN: [Hash; 11] = [
	// The wrap of the root's leaf.
	[
		0x8c, 0xba, 0x99, 0x83, 0x73, 0x1e, 0x23, 0x01, 0xbf, 0x0f, 0x23, 0x25, 0x2f, 0x82, 0xdc,
		0x96, 0xe7, 0x55, 0xab, 0x89, 0xbc, 0x75, 0xa4, 0xd3, 0x04, 0xd3, 0xb7, 0xbc, 0xb3, 0x22,
		0x05, 0xbc,
	],
	// The step by the root's leaf.
	[
		0xd5, 0x42, 0xb6, 0x0e, 0x9f, 0xd6, 0xab, 0xa2, 0x3c, 0xb4, 0x91, 0xc6, 0xcb, 0xbf, 0xb2,
		0x0c, 0xc6, 0x6c, 0x80, 0xdf, 0xe9, 0x12, 0x19, 0x09, 0x22, 0x81, 0xb6, 0xc7, 0x69, 0x7a,
		0x1f, 0x9f,
	],
	// The wrap of the leaf of a part of every kind of item but policies'.
	[
		0x91, 0x73, 0x52, 0x16, 0x1b, 0xed, 0xdb, 0x5e, 0x6f, 0xbf, 0x25, 0xbe, 0x14, 0x67, 0x96,
		0x07, 0xa9, 0xee, 0xf3, 0x1e, 0xfa, 0x0a, 0xeb, 0xf2, 0x8a, 0x78, 0x11, 0xb4, 0xe8, 0x17,
		0xd4, 0x14,
	],
	// The step by the leaf of a part of every kind of item but policies'.
	[
		0x14, 0x74, 0x47, 0x11, 0x30, 0xc1, 0x41, 0x7f, 0xe3, 0x35, 0xa7, 0xac, 0xba, 0x35, 0xcb,
		0x22, 0xb1, 0x36, 0x08, 0x5b, 0xdc, 0xa8, 0x6a, 0x59, 0x9b, 0x59, 0xee, 0x60, 0x9e, 0xbd,
		0x56, 0x4b,
	],
	// The wrap of the leaf of a part of outputs only.
	[
		0x42, 0xf3, 0xaf, 0xa4, 0x2f, 0x7a, 0x43, 0x1b, 0x26, 0xc3, 0x5f, 0x0d, 0xf8, 0x99, 0xe0,
		0x88, 0x81, 0x3a, 0x4e, 0x1e, 0x02, 0xd6, 0xff, 0x52, 0xd9, 0xc9, 0x44, 0x53, 0x5e, 0xc5,
		0xe6, 0x54,
	],
	// The step by the leaf of a part of outputs only.
	[
		0xd7, 0xe0, 0x4c, 0xd0, 0xae, 0xdd, 0xe1, 0xe5, 0x70, 0x84, 0xac, 0x00, 0x51, 0x10, 0xeb,
		0x3f, 0x3c, 0x59, 0x43, 0xa7, 0x8a, 0x4f, 0x23, 0xfb, 0x4e, 0x77, 0x3c, 0x6a, 0xe1, 0x88,
		0xad, 0x85,
	],
	// The wrap of the leaf of a part of one signer's inputs.
	[
		0x69, 0xaf, 0x71, 0x4e, 0xf2, 0xd0, 0xac, 0x50, 0x82, 0x15, 0xf5, 0x26, 0x2e, 0xf1, 0xa3,
		0x4a, 0x39, 0xcf, 0x1e, 0x77, 0x68, 0xbd, 0x59, 0xa8, 0x13, 0x91, 0xb6, 0xee, 0xf9, 0x14,
		0x94, 0x43,
	],
	// The step by the leaf of a part of one signer's inputs.
	[
		0x3d, 0xe5, 0x84, 0xa0, 0xc1, 0x0a, 0xa1, 0x27, 0xe3, 0xe5, 0x25, 0x66, 0xd1, 0xc1, 0x85,
		0xad, 0x11, 0xed, 0x65, 0xc8, 0x5b, 0xc6, 0xc0, 0xab, 0xbf, 0x1e, 0x11, 0xfc, 0x56, 0x40,
		0x02, 0xd0,
	],
	// The wrap of the leaf of a part of policies.
	[
		0xe2, 0x3a, 0xc4, 0x9a, 0x48, 0x7f, 0x2e, 0x48, 0x50, 0xa6, 0xa3, 0xa6, 0x73, 0x77, 0x30,
		0x00, 0xef, 0xba, 0x95, 0x5b, 0x91, 0x3a, 0x3a, 0xab, 0xe1, 0x4c, 0xc8, 0x89, 0x20, 0x7f,
		0x00, 0xe1,
	],
	// The step by the leaf of a part of policies.
	[
		0x5a, 0xf8, 0x05, 0xfc, 0x88, 0x6e, 0xb1, 0x72, 0x94, 0x29, 0x5e, 0x3e, 0x41, 0xa9, 0x1c,
		0xf7, 0xc6, 0x69, 0xb1, 0x19, 0x74, 0x8b, 0x37, 0x3d, 0x0d, 0xa1, 0x57, 0xf0, 0x3f, 0xd7,
		0x36, 0xd7,
	],
	// The join.
	[
		0xc4, 0x49, 0x45, 0x2c, 0x73, 0x98, 0x4f, 0x28, 0x3c, 0x2d, 0x35, 0xce, 0x4f, 0x09, 0x5f,
		0x70, 0x3a, 0x6a, 0x81, 0xad, 0x0a, 0x60, 0x12, 0x76, 0x11, 0x8e, 0xf6, 0xe6, 0xbb, 0x8b,
		0x26, 0x96,
	],
];

/// The main network's nodes: proven at 124 bits, with the code's rate a
/// quarter, of `2^19` rows of the machine and `2^16` of hashing, for the
/// set [`SET`]. Allocates: made once.
pub fn main_nodes() -> Nodes {
	Nodes::new(Params::proven(0, 2, 124), 19, 16, SET)
}

/// What the transcript of a leaf's proof begins from.
pub const LEAF: &[u8] = b"block";

/// How many words a leaf's public values are: where it begins and ends.
const WORDS: usize = 16;

/// Public values of nothing, for a leaf's shape.
const NOTHING: [u32; WORDS] = [0; WORDS];

/// A kind of leaf: what's said of its tables (of public values of nothing),
/// and the commitment to their programs if any has one.
pub struct Shape<'c> {
	pub stated: Vec<Stated<'c>>,
	pub programs: Option<Joiner>,
}

impl Shape<'_> {
	/// Whether `tables` are of this kind.
	fn fits(&self, tables: &[Table]) -> bool {
		let fits = |(stated, table): (&Stated, &Table)| {
			std::ptr::eq(stated.circuit, table.circuit) && 1 << stated.rows == table.rows()
		};
		tables.len() == self.stated.len() && self.stated.iter().zip(tables).all(fits)
	}
}

/// What a chain's proof is made of: its nodes, and the kinds of leaves it
/// takes in. Made once.
pub struct Chain<'c> {
	nodes: Nodes,
	shapes: Vec<Shape<'c>>,
}

impl<'c> Chain<'c> {
	/// A chain of the nodes `nodes`, whose leaves are of the kinds
	/// `shapes`, proven with the nodes' parameters.
	pub fn new(nodes: Nodes, shapes: Vec<Shape<'c>>) -> Self {
		Self { nodes, shapes }
	}

	/// A chain of blocks of the circuits `circuits`: of a leaf of each room
	/// `rooms` has ([`block_proof::Proving::leaves`]), at its most rows, in
	/// that order; with the nodes `nodes`. Allocates: made once.
	pub fn of_blocks(nodes: Nodes, circuits: &'c Circuits, rooms: &block_proof::Proving) -> Self {
		let shape = |of: Of| {
			let most = rooms.most_of(of);
			let stated: Vec<Stated> = (circuits.of(of).zip(most).enumerate())
				.map(|(at, (circuit, rows))| Stated {
					circuit,
					rows,
					public: if at == table::ROOT { &NOTHING } else { &[] },
				})
				.collect();
			// The root's leaf alone has tables with programs.
			let programs = [&circuits.text[..], &circuits.cache];
			let programs =
				(of == Of::Root).then(|| commit_programs_of(nodes.template(), &stated, &programs));
			Shape { stated, programs }
		};
		let shapes = rooms.leaves().map(shape).collect();
		Self { nodes, shapes }
	}

	/// The kind of each leaf, as a node checks it.
	fn kinds(&self) -> Vec<Leaf<'_>> {
		let template = self.nodes.template();
		(self.shapes.iter())
			.map(|shape| Leaf {
				template,
				stated: &shape.stated,
				programs: shape.programs.as_ref().map(Joiner::root),
				state: Transcript::new(LEAF).state(),
			})
			.collect()
	}

	/// The set's names: of each kind of leaf, the name of its wrap and of
	/// the step by it; and the join's. Each node is laid out to be named, and
	/// let go after. Allocates, and takes some time.
	pub fn names(&self) -> Vec<Hash> {
		let nodes = &self.nodes;
		let of_leaves = (self.kinds().into_iter())
			.flat_map(|kind| [nodes.wrap(kind).name(), nodes.step(kind, nodes).name()]);
		let join = std::iter::once_with(|| nodes.join([nodes; 2]).name());
		of_leaves.chain(join).collect()
	}
}

/// A chain's proof, with the leaves it has taken in, or that of any run of
/// leaves: the name of the program it's a proof of, what it states, and the
/// proof.
pub struct Chained {
	/// The name: of none, before its first leaf.
	pub name: Option<Hash>,
	pub said: Said,
	pub proof: Proof,
}

impl Chained {
	/// Room for a chain's proof of the nodes `nodes`, of no leaf yet: one
	/// that begins a run, or to read one received into. Allocates: made
	/// once.
	pub fn of(nodes: &Nodes) -> Self {
		Self {
			name: None,
			said: Said::default(),
			proof: nodes.shaped(),
		}
	}

	/// It, as a step or a join is given it: nothing, if it's of no leaf.
	fn child(&self) -> Option<Child<'_>> {
		Some(Child {
			proof: &self.proof,
			name: self.name?,
			begin: self.said.begin,
			end: self.said.end,
		})
	}

	/// How many bytes it is as it's sent and kept ([`Chained::write`]).
	pub fn bytes(&self) -> usize {
		32 + proven::len(&self.proof)
	}

	/// The most bytes a chain's proof read into this room may be.
	pub fn most(&self) -> usize {
		32 + proven::most(&self.proof)
	}

	/// Writes it after what `out` has, which is to have room for it, as
	/// it's sent and kept: the name, and then the proof ([`proven`]). What
	/// it states isn't written: whoever takes it has it from the headers.
	/// Of a chain with a leaf in. Nothing allocates.
	pub fn write(&self, out: &mut Vec<u8>) {
		let name = self.name.expect("a chain's proof of no leaf");
		assert!(
			out.capacity() - out.len() >= self.bytes(),
			"no room for the proof"
		);
		out.extend_from_slice(&name);
		proven::write(&self.proof, out);
	}
}

/// What checks a chain's proofs: the set, and room for checking a node's
/// proof. Lays nothing out. Made once.
pub struct Checking<'n> {
	set: Set,
	verifying: Verifying<'n>,
}

impl<'n> Checking<'n> {
	/// Room for checking proofs of chains of the nodes `nodes`, whose set's
	/// names are `names` ([`Chain::names`]; the main network's are
	/// [`MAIN`]). Allocates: made once.
	pub fn new(nodes: &'n Nodes, names: &[Hash]) -> Self {
		Self {
			set: Set::new(SET, names),
			verifying: Verifying::new(nodes),
		}
	}

	/// The set: the names of the programs a chain's proof may be of.
	pub fn set(&self) -> &Set {
		&self.set
	}

	/// Into `into` (room for a chain's proof, [`Chained::of`]), the chain's
	/// proof that `bytes` are
	/// ([`Chained::write`]), if it's one from `begin` to `end`: so a step may
	/// be taken from it. Whether it is: if not, `into` is of no leaf.
	/// Nothing allocates.
	pub fn received(&mut self, bytes: &[u8], begin: &Hash, end: &Hash, into: &mut Chained) -> bool {
		into.name = None;
		into.said = Said::default();
		let Some((name, proof)) = bytes.split_first_chunk::<32>() else {
			return false;
		};
		if proven::read(proof, &mut into.proof).is_none() {
			return false;
		}
		into.name = Some(*name);
		if !self.verify(into, begin, end) {
			into.name = None;
			return false;
		}
		into.said = Said {
			set: self.set.root(),
			begin: *begin,
			end: *end,
		};
		true
	}

	/// Whether `chained` is a chain's proof, from `begin` to `end`: of a
	/// program in the set, and stating it. Nothing allocates.
	pub fn verify(&mut self, chained: &Chained, begin: &Hash, end: &Hash) -> bool {
		let said = Said {
			set: self.set.root(),
			begin: *begin,
			end: *end,
		};
		let known = chained.name.filter(|name| self.set.has(name));
		known.is_some_and(|name| self.verifying.verify(&name, &said, &chained.proof))
	}
}

/// What makes and checks a chain's proofs: the set of their names, each
/// kind of step laid out as it's first taken, and room for proving. Made
/// once.
pub struct Chaining<'p> {
	nodes: &'p Nodes,
	shapes: &'p [Shape<'p>],
	/// The kind of each leaf, as a node checks it.
	kinds: Vec<Leaf<'p>>,
	/// The names of each kind's wrap and of the step by it, and the join's.
	named: Vec<[Hash; 2]>,
	joins: Hash,
	/// The step by each kind, and the join, once one's been taken.
	steps: Vec<Option<Node<'p>>>,
	join: Option<Node<'p>>,
	checking: Checking<'p>,
	proving: node::Proving<'p>,
	/// Room for the proof of a leaf of each kind.
	leaves: Vec<Proof>,
}

impl<'p> Chaining<'p> {
	/// Room for making the chain `chain`'s proofs, whose set's names are
	/// `names`, in the order [`Chain::names`] makes them (the main
	/// network's are [`MAIN`]): nothing is laid out. Allocates: made once.
	pub fn new(chain: &'p Chain<'p>, names: &[Hash]) -> Self {
		let nodes = &chain.nodes;
		let template = nodes.template();
		let shapes = &chain.shapes[..];
		let (named, joins) = names.as_chunks::<2>();
		assert!(
			(named.len(), joins.len()) == (shapes.len(), 1),
			"names of another chain"
		);
		let others: Vec<&[Stated]> = shapes.iter().map(|shape| &shape.stated[..]).collect();
		Self {
			nodes,
			shapes,
			kinds: chain.kinds(),
			named: named.to_vec(),
			joins: joins[0],
			steps: shapes.iter().map(|_| None).collect(),
			join: None,
			checking: Checking::new(nodes, names),
			proving: node::Proving::with_room(nodes, &others),
			leaves: (shapes.iter())
				.map(|shape| Proof::shaped(template, &shape.stated))
				.collect(),
		}
	}

	/// The set: the names of the programs a chain's proof may be of.
	pub fn set(&self) -> &Set {
		self.checking.set()
	}

	/// The name of the wrap of a leaf of the kind `kind` (in the order the
	/// chain has them), and of the step by one.
	pub fn names(&self, kind: usize) -> [Hash; 2] {
		self.named[kind]
	}

	/// Room for a chain's proof, of no leaf yet: one that begins a chain, or
	/// any run of leaves. Allocates: made once.
	pub fn chained(&self) -> Chained {
		Chained::of(self.nodes)
	}

	/// Takes the leaf whose tables are `tables` (a block's, as
	/// [`block_proof::Proving::tables`] gives them, full or ended) into the
	/// chain's proof
	/// `chained`: the leaf is proven, and then a node that checks it, a wrap
	/// if `chained` is of no leaf yet and otherwise a step from it, into
	/// `chained`'s place. There's nothing, and `chained` is as it was, if a
	/// proof is seen not to be one as the node's check runs: what isn't as it
	/// should be, and isn't seen not to be, leaves a proof that isn't taken.
	/// Nothing allocates, but as a run is begun, when its wrap is laid out,
	/// and let go after; and the first time a step by a leaf of its kind is
	/// taken, when the step is laid out, and kept. A node laid out is held
	/// to its name: one of other names is a mistake of the caller's.
	pub fn take(&mut self, tables: &[Table], chained: &mut Chained) -> Option<()> {
		let kind = self.shapes.iter().position(|shape| shape.fits(tables));
		let kind = kind.expect("a leaf of no kind the chain has");
		let shape = &self.shapes[kind];
		let proof = &mut self.leaves[kind];
		let mut transcript = Transcript::new(LEAF);
		let programs = shape.programs.as_ref();
		(self.proving.prover()).prove(tables, programs, &mut transcript, proof);
		let stated: [Stated; TABLES_MOST] =
			std::array::from_fn(|at| Stated::of(&tables[at.min(tables.len() - 1)]));
		let stated = &stated[..tables.len()];
		let set = self.checking.set.root();
		let public = stated[0].public;
		let [wraps, steps] = self.named[kind];
		// A wrap, laid out for the run's first leaf, and let go after.
		let mut laid = None;
		let (node, named, begin, checked) = match chained.name {
			None => {
				let wrap = laid.insert(self.nodes.wrap(self.kinds[kind]));
				assert!(wrap.name() == wraps, "a wrap not of its name");
				let checked = wrap.wrapped(stated, proof, &set);
				(wrap, wraps, digest(&public[..WORDS / 2]), checked)
			}
			Some(_) => {
				let child = chained.child()?;
				let step = step_of(self.nodes, &mut self.steps[kind], self.kinds[kind], steps);
				let checked = step.stepped(&self.checking.set, &child, stated, proof);
				(step, steps, child.begin, checked)
			}
		};
		checked?;
		self.proving.prove(node, &mut chained.proof);
		let end = digest(&public[WORDS / 2..]);
		chained.name = Some(named);
		chained.said = Said { set, begin, end };
		Some(())
	}

	/// Joins to `chained`, a run of leaves' proof, that of the run after it,
	/// `next`: one proof of both, into `chained`'s place. There's nothing,
	/// and `chained` is as it was, if either is of no leaf, or is seen not to
	/// be a proof as the join's check runs: runs that don't meet, or what
	/// else isn't as it should be and isn't seen not to be, leave a proof
	/// that isn't taken. Nothing allocates, but the first time, when the join
	/// is laid out, and kept. It's for whoever proves a block's leaves on
	/// many machines: our own miner only steps.
	pub fn join(&mut self, chained: &mut Chained, next: &Chained) -> Option<()> {
		let children = [chained.child()?, next.child()?];
		let [begin, end] = [children[0].begin, children[1].end];
		let join = join_of(self.nodes, &mut self.join, self.joins);
		join.joined(&self.checking.set, &children)?;
		self.proving.prove(join, &mut chained.proof);
		let set = self.checking.set.root();
		chained.name = Some(self.joins);
		chained.said = Said { set, begin, end };
		Some(())
	}

	/// Whether `chained` is a chain's proof, from `begin` to `end`: of a
	/// program in the set, and stating it. Nothing allocates.
	pub fn verify(&mut self, chained: &Chained, begin: &Hash, end: &Hash) -> bool {
		self.checking.verify(chained, begin, end)
	}

	/// [`Checking::received`], by its set.
	pub fn received(&mut self, bytes: &[u8], begin: &Hash, end: &Hash, into: &mut Chained) -> bool {
		self.checking.received(bytes, begin, end, into)
	}

	/// Every step laid out now, as if a leaf of each kind had been taken.
	#[cfg(test)]
	pub(crate) fn lay_out(&mut self) {
		for kind in 0..self.steps.len() {
			let [_, named] = self.named[kind];
			step_of(self.nodes, &mut self.steps[kind], self.kinds[kind], named);
		}
	}
}

/// The step by a leaf of the kind `kind`, laid out into `step` if it isn't
/// yet, and held to its name `named`.
fn step_of<'p, 's>(
	nodes: &'p Nodes,
	step: &'s mut Option<Node<'p>>,
	kind: Leaf<'p>,
	named: Hash,
) -> &'s mut Node<'p> {
	step.get_or_insert_with(|| {
		let step = nodes.step(kind, nodes);
		assert!(step.name() == named, "a step not of its name");
		step
	})
}

/// The join of two nodes, laid out into `join` if it isn't yet, and held to
/// its name `named`.
fn join_of<'p, 's>(
	nodes: &'p Nodes,
	join: &'s mut Option<Node<'p>>,
	named: Hash,
) -> &'s mut Node<'p> {
	join.get_or_insert_with(|| {
		let join = nodes.join([nodes; 2]);
		assert!(join.name() == named, "a join not of its name");
		join
	})
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::circuit::{Circuit, Concrete, Ctx, Symbolic};
	use crate::commit::Params;
	use crate::recursion::public;
	use crate::test_support::{FuzzRng, allocations_during};

	/// Parameters for a test: small, and with no work asked.
	pub(crate) fn small() -> Params {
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

	/// The circuit of a leaf that says nothing but where it begins and ends:
	/// a row is two additions of words of no pattern.
	fn row<C: Ctx>(c: &mut C) {
		let (a, b) = (c.free(), c.free());
		let sum = c.add(&a, &b);
		let turned = c.rotr(&sum, 3);
		c.add(&turned, &a);
	}

	fn circuit() -> Circuit {
		let mut symbolic = Symbolic::new();
		row(&mut symbolic);
		symbolic.finish(0, WORDS)
	}

	/// A hash for a place in a run of leaves.
	fn at(place: u8) -> Hash {
		[place.wrapping_mul(37).wrapping_add(1); 32]
	}

	/// A leaf of `2^rows` rows that begins at `begin` and ends at `end`: its
	/// rows and its public values.
	fn leaf(circuit: &Circuit, rows: usize, begin: u8, end: u8) -> (Vec<u32>, Vec<u32>) {
		let mut rng = FuzzRng::new(u64::from(begin));
		let cols = 1 << circuit.log_cols;
		let mut words = vec![0; cols << rows];
		for place in words.chunks_exact_mut(cols) {
			let free = [rng.next() as u32, rng.next() as u32];
			let mut concrete = Concrete::new(place, &free, &[], &[], &[]);
			row(&mut concrete);
			concrete.finish();
		}
		let stated = public(&at(begin)).into_iter().chain(public(&at(end)));
		(words, stated.collect())
	}

	/// The kind of the tests' leaves of `2^rows` rows.
	fn shape(circuit: &Circuit, rows: usize) -> Shape<'_> {
		let stated = vec![Stated {
			circuit,
			rows,
			public: &NOTHING,
		}];
		Shape {
			stated,
			programs: None,
		}
	}

	/// Joins `runs`, each of which follows the one before, two by two till
	/// there's one, with `join`: which, and in how many rounds. No join of a
	/// round needs another of it, so a round takes as long as one, with as
	/// many machines.
	pub(crate) fn joined<T>(mut runs: Vec<T>, mut join: impl FnMut(&mut T, &T)) -> (T, usize) {
		let mut rounds = 0;
		while runs.len() > 1 {
			let mut left = runs.into_iter();
			let pairs = std::iter::from_fn(|| {
				let mut first = left.next()?;
				if let Some(second) = left.next() {
					join(&mut first, &second);
				}
				Some(first)
			});
			runs = pairs.collect();
			rounds += 1;
		}
		(runs.pop().unwrap(), rounds)
	}

	#[test]
	fn a_full_block_in_rounds() {
		// How many proofs of a block have to be made one after another, with
		// as many machines as it has leaves: a leaf's, its wrap's, a join's
		// for each round, and the join's to the chain. It goes by the number
		// of digits of the number of leaves, so the largest block there may
		// be, of the payments its bytes hold, is proven in a small part of
		// the time between blocks. By steps it would be all its leaves.
		use crate::block_proof::{Leaves, PART_ROOMS, ROOT_ROOM};
		use crate::state_tree::OUTPUT;
		use crate::transaction::{Draft, Input, Transaction, output};
		use crate::{block_body::SPEND, state::MAX_BODY};
		let (from, to) = ([1; 32], [2; 32]);
		let coin = output(&from, 100, &[0; 4]);
		let paid = [output(&to, 60, &[0; 4]), output(&from, 30, &[0; 4])];
		let payment = Draft::new(&[(from, Input::of(3, &coin))], &paid).unwrap();
		let payment = Transaction::read(payment.as_bytes()).unwrap();
		let mut leaves = Leaves::new(ROOT_ROOM, &PART_ROOMS);
		for _ in 0..MAX_BODY / (SPEND + 2 * OUTPUT) {
			leaves.add(&payment);
		}
		// 16,755 payments: 15 in the root's leaf, for its signers, and 16 in
		// each part.
		let leaves = leaves.count();
		assert_eq!(leaves, 1 + (16_755 - 15usize).div_ceil(16));
		// Each joined to the one after it, from the first to the last.
		let runs = (0..leaves).map(|leaf| (leaf, leaf + 1)).collect();
		let (run, rounds) = joined(runs, |first: &mut (usize, usize), second| {
			assert_eq!(first.1, second.0);
			first.1 = second.1;
		});
		assert_eq!((run, rounds), ((0, leaves), 11));
		// One that's its own run is no join.
		assert_eq!(joined(vec![7], |_, _| unreachable!()), (7, 0));
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_the_kinds_of_a_block() {
		// A chain of blocks has a kind of leaf for the root's and for each
		// part's room, each at its most rows: of which the root's alone has
		// programs.
		use crate::block_proof::tests::{LITTLE, PARTS, circuits};
		let circuits = circuits();
		let rooms =
			block_proof::Proving::with_rooms(&crate::network::DEV, circuits, LITTLE, &PARTS);
		let chain = Chain::of_blocks(Nodes::new(small(), 4, 2, SET), circuits, &rooms);
		let leaves: Vec<Of> = rooms.leaves().collect();
		assert_eq!(leaves, [Of::Root, Of::Part(0), Of::Part(1)]);
		for (shape, of) in chain.shapes.iter().zip(leaves) {
			let rows: Vec<usize> = shape.stated.iter().map(|stated| stated.rows).collect();
			assert_eq!(rows, rooms.most_of(of)[..rows.len()]);
			let circuits: Vec<*const Circuit> = circuits.of(of).map(std::ptr::from_ref).collect();
			let stated = shape
				.stated
				.iter()
				.map(|stated| std::ptr::from_ref(stated.circuit));
			assert!(stated.eq(circuits));
			let publics: Vec<usize> = shape
				.stated
				.iter()
				.map(|stated| stated.public.len())
				.collect();
			assert_eq!(publics[0], WORDS);
			assert!(publics[1..].iter().all(|len| *len == 0));
			assert_eq!(shape.programs.is_some(), of == Of::Root);
		}
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_the_main_names() {
		// The main network's set is what laying out its nodes makes, of its
		// blocks' leaves: so it's a change to the names, and a test that
		// fails until they're changed too, to change a circuit or a node.
		use crate::block_proof::{PART_ROOMS, Proving, ROOT_ROOM};
		crate::par::tests::started();
		let network = crate::network::MAIN;
		let circuits = Circuits::new(&network, crate::work::Params::MAIN);
		let rooms = Proving::with_rooms(&network, &circuits, ROOT_ROOM, &PART_ROOMS);
		let chain = Chain::of_blocks(main_nodes(), &circuits, &rooms);
		assert_eq!(chain.names(), MAIN);
		// A wrap and a step for each kind of leaf, and the join: each
		// different, and the set has room for more.
		assert_eq!(MAIN.len(), 2 * chain.shapes.len() + 1);
		assert!((0..MAIN.len()).all(|i| (0..i).all(|j| MAIN[i] != MAIN[j])));
		const { assert!(MAIN.len() < 1 << SET) };
	}

	#[test]
	fn checking_the_main_network() {
		// Whoever only checks has the main network's names, and room for
		// checking a node's proof: of a chain of no leaf, nothing is taken.
		let nodes = main_nodes();
		assert_eq!(*nodes.template(), Params::proven(0, 2, 124));
		let mut checking = Checking::new(&nodes, &MAIN);
		assert!(MAIN.iter().all(|name| checking.set().has(name)));
		// The most bytes its proof may be: what the room has.
		assert_eq!(Chained::of(&nodes).most(), PROOF_MOST);
		assert!(!checking.verify(&Chained::of(&nodes), &[0; 32], &[0; 32]));
	}

	#[test]
	fn the_kind_of_a_leaf() {
		// Tables are of a kind when they're of its circuits and rows.
		let (circuit, other) = (circuit(), circuit());
		let shape = shape(&circuit, 2);
		let (words, public) = leaf(&circuit, 2, 1, 2);
		let table = |circuit, words| Table {
			circuit,
			words,
			program: &[],
			public: &public,
		};
		assert!(shape.fits(&[table(&circuit, &words)]));
		assert!(!shape.fits(&[table(&other, &words)]));
		assert!(!shape.fits(&[table(&circuit, &words[..words.len() / 2])]));
		assert!(!shape.fits(&[table(&circuit, &words), table(&circuit, &words)]));
	}

	#[test]
	fn a_chain_and_its_kinds() {
		// A kind of leaf for each shape, as a node checks it: of the chain's
		// template, the shape's tables, and the state a leaf's transcript
		// begins from. Nothing laid out.
		let circuit = circuit();
		let shapes = vec![shape(&circuit, 2), shape(&circuit, 3)];
		let chain = Chain::new(Nodes::new(small(), 17, 11, SET), shapes);
		let kinds = chain.kinds();
		assert_eq!(kinds.len(), 2);
		for (kind, shape) in kinds.iter().zip(&chain.shapes) {
			assert_eq!(kind.template, chain.nodes.template());
			assert_eq!(kind.stated.len(), 1);
			assert_eq!(kind.stated[0].rows, shape.stated[0].rows);
			assert!(kind.programs.is_none());
			assert_eq!(kind.state, Transcript::new(LEAF).state());
		}
	}

	#[test]
	fn what_is_received_and_not_taken() {
		// Whoever only checks lays nothing out. Bytes that are no chain's
		// proof, cut short, aren't read; and a proof read whole, of a name
		// in the set, that isn't one, isn't taken: and the room is then of
		// no leaf, whatever it was of.
		let nodes = main_nodes();
		let mut checking = Checking::new(&nodes, &MAIN);
		let mut sent = Chained::of(&nodes);
		sent.name = Some(MAIN[1]);
		let mut bytes = Vec::with_capacity(sent.most());
		sent.write(&mut bytes);
		assert_eq!(bytes.len(), sent.bytes());
		let mut into = Chained::of(&nodes);
		for len in [0, 31, 32, 33, bytes.len() - 1] {
			into.name = Some([9; 32]);
			assert!(!checking.received(&bytes[..len], &[1; 32], &[2; 32], &mut into));
			assert_eq!((into.name, into.said), (None, Said::default()));
		}
		into.name = Some([9; 32]);
		assert!(!checking.received(&bytes, &[1; 32], &[2; 32], &mut into));
		assert_eq!(into.name, None);
		assert!(into.proof == sent.proof);
		// Nor, of the name, is the proof as it is.
		assert!(!checking.verify(&sent, &[1; 32], &[2; 32]));
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_a_chain_of_leaves() {
		// A chain of the tests' leaves, of two kinds. Its first leaf is
		// wrapped, and each after is a step from the proof before: which
		// states where the chain began, and how far it has come. In nodes of
		// the least size that takes a join of two of its own.
		crate::par::tests::started();
		let circuit = circuit();
		let shapes = vec![shape(&circuit, 2), shape(&circuit, 3)];
		let chain = Chain::new(Nodes::new(small(), 18, 12, SET), shapes);
		let names = chain.names();
		let mut chaining = Chaining::new(&chain, &names);
		let [begins, first] = chaining.names(0);
		let [alone, second] = chaining.names(1);
		assert_eq!(names[..4], [begins, first, alone, second]);
		assert_eq!(names.len(), 5);
		assert!(names.iter().all(|name| chaining.set().has(name)));
		assert!((0..5).all(|i| (0..i).all(|j| names[i] != names[j])));
		let leaves = [(2, 1, 2), (3, 2, 3), (2, 3, 4), (3, 4, 5)]
			.map(|(rows, begin, end)| leaf(&circuit, rows, begin, end));
		let tables = leaves.each_ref().map(|(words, public)| Table {
			circuit: &circuit,
			words,
			program: &[],
			public,
		});
		let mut chained = chaining.chained();
		// Of no leaf, nothing is taken.
		assert!(!chaining.verify(&chained, &at(1), &at(1)));
		// The first, wrapped.
		chaining.take(&[tables[0]], &mut chained).unwrap();
		let set = chaining.set().root();
		let said = |end| Said {
			set,
			begin: at(1),
			end: at(end),
		};
		assert_eq!((chained.name, chained.said), (Some(begins), said(2)));
		assert!(chaining.verify(&chained, &at(1), &at(2)));
		assert!(!chaining.verify(&chained, &at(1), &at(3)));
		// A step by a leaf of the second kind, and by one of the first: each
		// laid out as it's first taken. After that, nothing is allocated.
		chaining.take(&[tables[1]], &mut chained).unwrap();
		assert_eq!((chained.name, chained.said), (Some(second), said(3)));
		let n = allocations_during(|| chaining.take(&[tables[2]], &mut chained).unwrap());
		assert!(n > 0);
		assert_eq!((chained.name, chained.said), (Some(first), said(4)));
		assert!(chaining.verify(&chained, &at(1), &at(4)));
		let n = allocations_during(|| chaining.take(&[tables[3]], &mut chained).unwrap());
		assert_eq!(n, 0);
		assert_eq!((chained.name, chained.said), (Some(second), said(5)));
		assert!(chaining.verify(&chained, &at(1), &at(5)));
		assert!(!chaining.verify(&chained, &at(2), &at(5)));
		// Whoever only checks has the names, and lays nothing out.
		let mut checking = Checking::new(&chain.nodes, &names);
		assert_eq!(checking.set().root(), set);
		assert!(checking.verify(&chained, &at(1), &at(5)));
		assert!(!checking.verify(&chained, &at(2), &at(5)));
		let n = allocations_during(|| assert!(checking.verify(&chained, &at(1), &at(5))));
		assert_eq!(n, 0);
		// With the names in another order, it's another set.
		let mut other = Checking::new(&chain.nodes, &[first, begins, alone, second, names[4]]);
		assert!(!other.verify(&chained, &at(1), &at(5)));
		// As it's sent: the name and the proof, read by whoever only checks
		// into room of their own, with nothing allocated.
		let mut bytes = Vec::with_capacity(chained.most());
		chained.write(&mut bytes);
		assert_eq!(bytes.len(), chained.bytes());
		let mut received = chaining.chained();
		let taken = || assert!(checking.received(&bytes, &at(1), &at(5), &mut received));
		assert_eq!(allocations_during(taken), 0);
		assert_eq!((received.name, received.said), (chained.name, chained.said));
		assert!(received.proof == chained.proof);
		// Not of a chain from elsewhere, nor cut short, nor of another name:
		// and then of no leaf.
		assert!(!checking.received(&bytes, &at(2), &at(5), &mut received));
		assert_eq!((received.name, received.said), (None, Said::default()));
		for len in [0, 31, 32, bytes.len() - 1] {
			assert!(!checking.received(&bytes[..len], &at(1), &at(5), &mut received));
		}
		let mut renamed = bytes.clone();
		renamed[0] ^= 1;
		assert!(!checking.received(&renamed, &at(1), &at(5), &mut received));
		assert_eq!(received.name, None);
		// And a step taken from one received, by the prover.
		assert!(chaining.received(&bytes, &at(1), &at(5), &mut received));
		let (words, public) = leaf(&circuit, 2, 5, 6);
		let table = Table {
			circuit: &circuit,
			words: &words,
			program: &[],
			public: &public,
		};
		chaining.take(&[table], &mut received).unwrap();
		assert_eq!(received.name, Some(first));
		assert!(chaining.verify(&received, &at(1), &at(6)));
		// Of a name not in the set: not taken.
		let unnamed = Chained {
			name: Some([7; 32]),
			..chained
		};
		assert!(!chaining.verify(&unnamed, &at(1), &at(4)));
		// Nor a proof of a program that isn't in the set, though it states
		// all it should: one that only states it.
		let forged = node::tests::stating_only(&chain.nodes, &said(4));
		let mut proof = chain.nodes.shaped();
		node::Proving::new(&chain.nodes).prove(&forged, &mut proof);
		let forged = Chained {
			name: Some(forged.name()),
			said: said(4),
			proof,
		};
		assert!(!chaining.verify(&forged, &at(1), &at(4)));
		let mut chained = unnamed;
		chained.name = Some(second);
		// A leaf that doesn't begin where the chain ends: the proof made
		// isn't taken.
		let (words, public) = leaf(&circuit, 2, 6, 7);
		let table = Table {
			circuit: &circuit,
			words: &words,
			program: &[],
			public: &public,
		};
		chaining.take(&[table], &mut chained).unwrap();
		assert!(!chaining.verify(&chained, &at(1), &at(7)));
		// Nor a step from a chain's proof that isn't one: seen as the check
		// runs.
		let mut spoiled = chaining.chained();
		spoiled.name = Some(first);
		spoiled.said = said(4);
		assert!(chaining.take(&[tables[0]], &mut spoiled).is_none());
		assert_eq!(spoiled.said, said(4));
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_runs_of_leaves_joined() {
		// Leaves proven each by itself, of either kind, and joined: the proof
		// is as good as one that took them in one after another, and goes on
		// as that does, by a step or a join. And what isn't one run after
		// another, or isn't a proof, isn't taken once it's joined.
		crate::par::tests::started();
		let circuit = circuit();
		let shapes = vec![shape(&circuit, 2), shape(&circuit, 3)];
		let chain = Chain::new(Nodes::new(small(), 18, 12, SET), shapes);
		let names = chain.names();
		let mut chaining = Chaining::new(&chain, &names);
		let joins = names[4];
		// The leaf from `place` to the one after it.
		let kinds = [2, 3, 3, 2, 3, 2];
		let leaves = std::array::from_fn::<_, 6, _>(|place| {
			let begin = place as u8 + 1;
			leaf(&circuit, kinds[place], begin, begin + 1)
		});
		let tables = leaves.each_ref().map(|(words, public)| Table {
			circuit: &circuit,
			words,
			program: &[],
			public,
		});
		let mut alone = |place: usize| {
			let mut run = chaining.chained();
			chaining.take(&[tables[place]], &mut run).unwrap();
			let wrap = chaining.names(kinds[place] - 2)[0];
			assert_eq!(run.name, Some(wrap));
			run
		};
		let runs: Vec<Chained> = (0..5).map(&mut alone).collect();
		let (third, last) = (alone(2), alone(5));
		// Each is a run's proof, from where it begins: and of nothing else.
		let (begin, end) = (at(2), at(3));
		assert!(chaining.verify(&runs[1], &begin, &end));
		assert!(!chaining.verify(&runs[1], &at(1), &end));
		// All of them, two by two.
		let (mut chained, rounds) = joined(runs, |first, second| {
			let (begin, end) = (first.said.begin, second.said.end);
			chaining.join(first, second).unwrap();
			assert_eq!(first.name, Some(joins));
			assert!(chaining.verify(first, &begin, &end));
		});
		assert_eq!(rounds, 3);
		let set = chaining.set().root();
		let said = |begin, end| Said {
			set,
			begin: at(begin),
			end: at(end),
		};
		assert_eq!(chained.said, said(1, 6));
		assert!(chaining.verify(&chained, &at(1), &at(6)));
		assert!(!chaining.verify(&chained, &at(1), &at(5)));
		assert!(!chaining.verify(&chained, &at(2), &at(6)));
		// As it's sent, and taken by whoever only checks: of the length any is.
		let mut checking = Checking::new(&chain.nodes, &names);
		let mut bytes = Vec::with_capacity(chained.most());
		chained.write(&mut bytes);
		let mut received = chaining.chained();
		assert!(checking.received(&bytes, &at(1), &at(6), &mut received));
		// It goes on by a step, as our own miner takes it, with nothing
		// allocated once the step's laid out; and by another join.
		chaining.lay_out();
		let step = || chaining.take(&[tables[5]], &mut received).unwrap();
		assert_eq!(allocations_during(step), 0);
		assert_eq!(received.name, Some(chaining.names(0)[1]));
		assert!(checking.verify(&received, &at(1), &at(7)));
		let join = || chaining.join(&mut chained, &last).unwrap();
		assert_eq!(allocations_during(join), 0);
		assert_eq!((chained.name, chained.said), (Some(joins), said(1, 7)));
		assert!(checking.verify(&chained, &at(1), &at(7)));
		// Runs that don't follow each other: one that was passed over, and one
		// that's in already. Whatever's made isn't taken.
		for (next, end) in [(&last, 7), (&third, 4)] {
			let mut run = chaining.chained();
			chaining.take(&[tables[0]], &mut run).unwrap();
			if chaining.join(&mut run, next).is_some() {
				assert!(!chaining.verify(&run, &at(1), &at(end)));
			}
		}
		// Of no leaf, on either side: nothing, and as it was.
		let none = chaining.chained();
		assert!(chaining.join(&mut chained, &none).is_none());
		assert_eq!(chained.said, said(1, 7));
		let mut none = none;
		assert!(chaining.join(&mut none, &last).is_none());
		assert_eq!(none.name, None);
		// Nor of a proof that isn't one, or of a program not in the set:
		// seen as the check runs.
		let mut spoiled = chaining.chained();
		(spoiled.name, spoiled.said) = (Some(joins), said(6, 7));
		assert!(chaining.join(&mut received, &spoiled).is_none());
		spoiled.name = Some([7; 32]);
		assert!(chaining.join(&mut received, &spoiled).is_none());
		assert!(checking.verify(&received, &at(1), &at(7)));
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_a_chain_of_blocks() {
		// A chain's proof of two blocks: the first in parts, a signed
		// payment and the reward in two leaves, wrapped and then stepped by
		// the part; the second of a reward alone, a step by the root's leaf.
		// Each proof states where the chain began and how far it has come:
		// and the last block's leaf is taken in with nothing allocated (the
		// tests' state allocates as it changes, and the first leaf as the
		// wrap is laid out for it).
		use crate::block_proof::Proving;
		use crate::block_proof::tests::{
			LITTLE, PARTS, SMALL, State, came, circuits, header, paid, spend,
		};
		use crate::coins::new_coins;
		use crate::network::DEV;
		use crate::sphincs::SecretKey;
		use crate::state_tree::tests::Model;
		use crate::transaction::{Draft, Signed, Transaction};
		crate::par::tests::started();
		let key: SecretKey = SecretKey::from_seeds([1; 16], [3; 16], [5; 16]);
		let address = key.public_key().to_bytes();
		let unspent: Model = [(3, paid(&address, 100))].into();
		let came = Reach {
			state: State::of(&unspent).root(),
			..came()
		};
		let mut payment = spend(&unspent, &[3], &[paid(&address, 60), paid(&address, 40)]);
		assert!(payment.sign(&DEV, &key));
		let coins = new_coins(came.height + 1).unwrap();
		let first = [payment, Draft::new(&[], &[paid(&address, coins)]).unwrap()];
		let coins = new_coins(came.height + 2).unwrap();
		let second = [Draft::new(&[], &[paid(&address, coins)]).unwrap()];
		let read: Vec<Transaction> = (first.iter().chain(&second))
			.map(|draft| Transaction::read(draft.as_bytes()).unwrap())
			.collect();
		let signed: Vec<Signed> = read.iter().map(|read| read.verify(&DEV).unwrap()).collect();
		let circuits = circuits();
		let mut proving = Proving::with_rooms(&DEV, circuits, LITTLE, &PARTS);
		let chain = Chain::of_blocks(Nodes::new(small(), 19, 13, SET), circuits, &proving);
		let names = chain.names();
		let mut chaining = Chaining::new(&chain, &names);
		// Every step laid out, as after a leaf of each kind: so a block after
		// the first, which wraps, allocates nothing.
		chaining.lay_out();
		let mut chained = chaining.chained();
		let mut state = State::of(&unspent);
		// The leaves of each block, in room made for them.
		let mut leaves = Vec::with_capacity(4);
		let mut block = |came, signed: &[Signed], chained: &mut Chained, leaves: &mut Vec<Of>| {
			leaves.clear();
			let mut allocated = 0;
			let mut take = |proving: &mut Proving| {
				leaves.push(proving.leaf());
				let taken = || chaining.take(&proving.tables(circuits), chained).unwrap();
				allocated += allocations_during(taken);
			};
			let trees = state.trees();
			proving
				.begin(came, &header(came, &SMALL), &trees, state.paths())
				.unwrap();
			for transaction in signed {
				proving
					.transaction_in_parts(transaction, state.paths(), &mut take)
					.unwrap();
			}
			let after = proving.end().unwrap();
			take(&mut proving);
			(after, allocated)
		};
		let (after, _) = block(&came, &signed[..2], &mut chained, &mut leaves);
		assert_eq!(leaves, [Of::Root, Of::Part(0)]);
		let (last, allocated) = block(&after, &signed[2..], &mut chained, &mut leaves);
		assert_eq!(allocated, 0);
		assert_eq!(leaves, [Of::Root]);
		assert_eq!(last.height, came.height + 2);
		drop(block);
		assert_eq!(chained.name, Some(chaining.names(0)[1]));
		assert!(chaining.verify(&chained, &came.hash(), &last.hash()));
		assert!(!chaining.verify(&chained, &came.hash(), &after.hash()));
		assert!(!chaining.verify(&chained, &after.hash(), &last.hash()));
		// As it's sent, and received.
		let mut bytes = Vec::with_capacity(chained.most());
		chained.write(&mut bytes);
		let mut received = chaining.chained();
		assert!(chaining.received(&bytes, &came.hash(), &last.hash(), &mut received));
		assert!(received.proof == chained.proof);
		assert!(!chaining.received(&bytes, &came.hash(), &after.hash(), &mut received));
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_a_chain_of_a_block_of_policies() {
		// A block that spends from policies by ways of each kind, signed by
		// their keys, and proven: its leaves taken in, one after another, by
		// a step for each kind of part.
		use crate::block_proof::Proving;
		use crate::block_proof::tests::{
			PARTS_WITH_POLICIES, Policies, ROOM, SMALL, came, circuits, header, policies,
		};
		use crate::network::DEV;
		use crate::sphincs::SecretKey;
		use crate::transaction::{Signed, Transaction};
		crate::par::tests::started();
		let keys = [1, 2, 3].map(|of| SecretKey::from_seeds([of; 16], [3; 16], [5; 16]));
		let addresses = (keys.each_ref()).map(|key: &SecretKey| key.public_key().to_bytes());
		let Policies {
			mut drafts,
			mut state,
		} = policies(&came(), addresses, false);
		for draft in &mut drafts {
			for key in &keys {
				draft.sign(&DEV, key);
			}
		}
		let came = Reach {
			state: state.root(),
			..came()
		};
		let read: Vec<Transaction> = (drafts.iter())
			.map(|draft| Transaction::read(draft.as_bytes()).unwrap())
			.collect();
		let signed: Vec<Signed> = read.iter().map(|read| read.verify(&DEV).unwrap()).collect();
		let circuits = circuits();
		let mut proving = Proving::with_rooms(&DEV, circuits, ROOM, &PARTS_WITH_POLICIES);
		let chain = Chain::of_blocks(Nodes::new(small(), 19, 13, SET), circuits, &proving);
		let names = chain.names();
		let mut chaining = Chaining::new(&chain, &names);
		let mut chained = chaining.chained();
		let mut leaves = Vec::new();
		let mut take = |proving: &mut Proving| {
			leaves.push(proving.leaf());
			let tables = proving.tables(circuits);
			assert!(tables.iter().all(|table| table.broken().is_none()));
			chaining.take(&tables, &mut chained).unwrap();
		};
		let trees = state.trees();
		proving
			.begin(&came, &header(&came, &SMALL), &trees, &mut state)
			.unwrap();
		for transaction in &signed {
			proving
				.transaction_in_parts(transaction, &mut state, &mut take)
				.unwrap();
		}
		let after = proving.end().unwrap();
		take(&mut proving);
		let policies = Of::Policies(2);
		let kinds = [
			Of::Root,
			policies,
			Of::Part(0),
			policies,
			policies,
			policies,
		];
		assert_eq!(leaves, kinds);
		assert_eq!(after.state, state.root());
		assert!(chaining.verify(&chained, &came.hash(), &after.hash()));
		assert!(!chaining.verify(&chained, &came.hash(), &came.hash()));
	}

	#[test]
	#[should_panic(expected = "names of another chain")]
	fn names_of_another_chain() {
		// A wrap's and a step's for each kind, and the join's: five here.
		let circuit = circuit();
		let shapes = vec![shape(&circuit, 2), shape(&circuit, 3)];
		let chain = Chain::new(Nodes::new(small(), 17, 11, SET), shapes);
		let _ = Chaining::new(&chain, &[[1; 32]; 3]);
	}

	#[test]
	#[should_panic(expected = "names of another chain")]
	fn names_with_no_join() {
		let circuit = circuit();
		let shapes = vec![shape(&circuit, 2), shape(&circuit, 3)];
		let chain = Chain::new(Nodes::new(small(), 17, 11, SET), shapes);
		let _ = Chaining::new(&chain, &[[1; 32]; 4]);
	}

	/// The tests' chain of one kind of leaf, whose set's names are its own but
	/// for `wrong`: its first leaf, its second, and a join.
	fn misnamed(wrong: usize) {
		let circuit = circuit();
		let chain = Chain::new(Nodes::new(small(), 18, 12, SET), vec![shape(&circuit, 2)]);
		let mut names = chain.names();
		names[wrong][0] ^= 1;
		let mut chaining = Chaining::new(&chain, &names);
		let mut chained = chaining.chained();
		for (begin, end) in [(1, 2), (2, 3)] {
			let (words, public) = leaf(&circuit, 2, begin, end);
			let table = Table {
				circuit: &circuit,
				words: &words,
				program: &[],
				public: &public,
			};
			chaining.take(&[table], &mut chained).unwrap();
		}
		// (The join's laid out before it looks at what it's given.)
		let mut run = chaining.chained();
		(run.name, run.said) = (chained.name, chained.said);
		let _ = chaining.join(&mut run, &chained);
	}

	#[test]
	#[should_panic(expected = "a wrap not of its name")]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_a_wrap_not_of_its_name() {
		misnamed(0);
	}

	#[test]
	#[should_panic(expected = "a step not of its name")]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_a_step_not_of_its_name() {
		misnamed(1);
	}

	#[test]
	#[should_panic(expected = "a join not of its name")]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_a_join_not_of_its_name() {
		misnamed(2);
	}

	#[test]
	#[should_panic(expected = "a leaf of no kind the chain has")]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_a_leaf_of_no_kind() {
		let circuit = circuit();
		let chain = Chain::new(Nodes::new(small(), 17, 11, SET), vec![shape(&circuit, 2)]);
		let mut chaining = Chaining::new(&chain, &[[1; 32], [2; 32], [3; 32]]);
		let (words, public) = leaf(&circuit, 3, 1, 2);
		let table = Table {
			circuit: &circuit,
			words: &words,
			program: &[],
			public: &public,
		};
		let _ = chaining.take(&[table], &mut chaining.chained());
	}
}
