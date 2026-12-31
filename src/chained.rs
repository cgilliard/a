//! The proof of a chain: one proof, of all its blocks, which goes on a
//! block at a time.
//!
//! # Wrapped, then stepped
//!
//! A block's proof is a leaf, or several ([`crate::block_proof`]). A chain's
//! first leaf, the root's of its first block, is wrapped ([`crate::node`]), and
//! the root's of every block after is a **step** from the chain's proof as it
//! was: a node that checks the leaf and that proof, and finds the leaf to begin
//! where the proof ends. So a chain's proof states where the chain begins and
//! how far it has come with its last leaf in: part way through a block, how far
//! the block has come ([`crate::reach::Within`]); after its last, how far the
//! chain has come, which is what the block's header states.
//!
//! # Tied
//!
//! What a block has more of than its root's leaf holds, is of transactions
//! proven ahead: they're in leaves that know no block, and each is wrapped by
//! itself. A state's leaf does to the state what such a run lists, and a
//! **tie** checks the two: it's then a proof of some of the block, as if it had
//! been one leaf.
//!
//! # Joined
//!
//! Two runs that follow each other are **joined** ([`Chaining::join`]):
//! two runs of transactions ahead, or two of a block's own, whatever they're
//! made of. So any leaves may be proven at once, on as many machines as there
//! are, and joined two by two, in as many rounds as the number of them has
//! bits. And all that's of transactions alone, their leaves, the wraps and the
//! joins of those, can be done before the block they'll be in is known.
//!
//! Our own miner does one thing at a time ([`Chaining::take`]): a step by the
//! root's leaf; and then for each leaf ahead, its wrap, the state's leaf, their
//! tie, and the join of that to the chain's proof. It's one proof, of the same
//! size, however it's made.
//!
//! # The set
//!
//! What a chain's proof may be a proof of: a wrap of a root's leaf, a step by
//! one, a wrap of each kind of leaf ahead, a tie of each kind of the state's,
//! and the join. Their names are the set ([`Set`]) that every node of a chain's
//! proof is held to. Whoever takes a chain's proof has the set, and finds the
//! proof to be of a program in it, stating it, from where the chain begins to
//! how far the header they have says it has come. A run that begins part way
//! through a block is no chain's: what it begins from is hashed in another
//! domain than how far a chain has come, and nobody takes it for where the
//! chain begins. Nor does a run of transactions ahead, whose ends are hashed in
//! one more, follow a block's, or a block's one of them.
//!
//! # Memory
//!
//! What a chain's proof is made with is made once: the kinds of leaves and
//! the nodes ([`Chain`]), and room for proving every leaf and every node
//! in, as much as the largest wants ([`Chaining`]). A node is laid out the
//! first time a leaf of its kind is taken, as laying one out takes a
//! couple of seconds and most kinds may never be, and kept: after that, nothing
//! allocates. (The wrap of a root's leaf is let go after, as a miner makes one
//! in a chain's life.) The set's names are had, not made: a node laid out is
//! held to its name.
//!
//! # Checking
//!
//! Whoever only checks a chain's proof lays nothing out: they have the
//! set's names ([`MAIN`], the main network's), and room for checking a
//! node's proof ([`Checking`]). The names are what laying the nodes out
//! makes ([`Chain::names`]), and a test holds them to it: a change to a
//! circuit or a node is a change to the names, and to what's in consensus.

use crate::argument::{Proof, Stated, TABLES_MOST, commit_programs_of};
use crate::block_proof::{Circuits, Leaf as Of, Rooms, table};
use crate::circuit::Table;
use crate::commit::{Joiner, Params};
use crate::domain::Hash;
use crate::node::{self, Child, Leaf, Node, Nodes, Said, Set, Verifying, digest};
use crate::proven;
use crate::transcript::Transcript;

/// How high the set of a chain's programs is: room for thirty-two.
pub const SET: usize = 5;

/// The most bytes a chain's proof on the main network may be, its name in
/// ([`Chained::write`]): of the queries falling as badly as they may, which
/// they're as unlikely to as to anything. About 419,000 as they fall. A
/// test holds it to what the room of the main network's nodes has.
pub const PROOF_MOST: usize = 440_746;

/// The main network's set, of each kind of leaf in the order
/// [`Rooms::leaves`] has them: the names of the wrap of the root's and of the
/// step by it, of the wrap of each ahead, and of the tie of each of the
/// state's; and then the join's. What [`Chain::names`] makes of
/// [`main_nodes`] and the main network's blocks.
pub const MAIN: [Hash; 11] = [
	// The wrap of the root's leaf.
	[
		0x5e, 0xb8, 0x01, 0x43, 0x4e, 0x7b, 0x86, 0xc0, 0x70, 0x50, 0x17, 0x76, 0x18, 0xa4, 0xc0,
		0x05, 0xbe, 0xe7, 0x65, 0x21, 0x27, 0xda, 0x80, 0x2b, 0xc8, 0xc2, 0xb3, 0x06, 0x58, 0x68,
		0x3f, 0x8f,
	],
	// The step by the root's leaf.
	[
		0x22, 0xb7, 0x03, 0x7c, 0x8b, 0x6a, 0x4a, 0xdb, 0xa0, 0xcf, 0x7f, 0x93, 0x2b, 0x0d, 0xfa,
		0x40, 0x48, 0xa7, 0x05, 0xc2, 0xd5, 0xa3, 0xec, 0x3f, 0xce, 0x6a, 0xe3, 0x89, 0xad, 0xdf,
		0xdf, 0x66,
	],
	// The wrap of a leaf ahead, of payments and names.
	[
		0xa0, 0xbe, 0x8b, 0x8f, 0x95, 0x28, 0xfc, 0x2c, 0xac, 0xb5, 0x2b, 0xf1, 0x5b, 0xfa, 0xf6,
		0xde, 0xa9, 0xe1, 0x72, 0x3f, 0xe0, 0xed, 0x52, 0xd8, 0x01, 0xd9, 0x84, 0x50, 0x89, 0xdc,
		0x30, 0x32,
	],
	// Of a larger.
	[
		0x81, 0x47, 0xe8, 0x8a, 0xaa, 0x88, 0x79, 0xb3, 0xd6, 0x12, 0xf5, 0x7c, 0xb3, 0xc9, 0x7c,
		0x2e, 0x83, 0x5f, 0x53, 0x11, 0x24, 0xe3, 0x36, 0xe3, 0x15, 0xb4, 0xe0, 0xe2, 0xf3, 0xea,
		0x9c, 0x54,
	],
	// Of a few signers' many inputs and outputs.
	[
		0x33, 0xcf, 0x1a, 0x9a, 0x5f, 0x0c, 0xf7, 0xd1, 0xbb, 0x95, 0xa4, 0xdf, 0xcf, 0x1a, 0x91,
		0xf5, 0x9b, 0x83, 0x16, 0xb9, 0x83, 0x7a, 0x85, 0x7f, 0xfb, 0x8a, 0x92, 0xfe, 0x1a, 0x3b,
		0xf1, 0x38,
	],
	// Of policies.
	[
		0xef, 0x66, 0x0b, 0x95, 0xae, 0x89, 0x57, 0x5a, 0x7f, 0x25, 0xd6, 0xeb, 0xc8, 0xf0, 0x6c,
		0x2d, 0x2f, 0xe6, 0x05, 0x7c, 0xb8, 0x46, 0x2b, 0x32, 0x90, 0xf5, 0x77, 0x7c, 0xb0, 0xf5,
		0xd3, 0xff,
	],
	// Of more of them.
	[
		0x46, 0xbd, 0x82, 0x0f, 0x1c, 0xe1, 0x3f, 0xa4, 0x0e, 0x16, 0x2c, 0x43, 0xcf, 0x06, 0x40,
		0x2c, 0xab, 0x02, 0x13, 0x9e, 0x61, 0x81, 0x83, 0xfc, 0x87, 0x03, 0xad, 0x9f, 0x1d, 0x4b,
		0xea, 0x13,
	],
	// The tie of a state's leaf, of the smallest room.
	[
		0x92, 0x5c, 0x07, 0xda, 0xa6, 0xf5, 0x6a, 0xec, 0x95, 0x30, 0x5d, 0x0a, 0x45, 0xb5, 0xee,
		0x03, 0x62, 0x07, 0x3e, 0x05, 0xc2, 0x11, 0xae, 0xe2, 0x56, 0xf3, 0x8f, 0x2e, 0x7c, 0x0e,
		0xda, 0x16,
	],
	// Of the larger.
	[
		0xc2, 0x62, 0xbb, 0x0b, 0x45, 0x3f, 0x53, 0x01, 0x2f, 0xc1, 0xb4, 0x8d, 0x61, 0x19, 0xbf,
		0x19, 0xb4, 0xa6, 0x59, 0x78, 0x19, 0x05, 0xf6, 0x62, 0x29, 0x52, 0xdc, 0x9a, 0x38, 0xf6,
		0x6c, 0x71,
	],
	// Of the largest.
	[
		0x1b, 0x02, 0xa8, 0x1a, 0xb8, 0x5c, 0x21, 0xf4, 0x80, 0x25, 0xfa, 0x98, 0x07, 0x66, 0x74,
		0x14, 0x55, 0x8f, 0xb6, 0xb4, 0xfb, 0x3e, 0x58, 0x97, 0xde, 0xa3, 0xe2, 0xa0, 0x2c, 0x81,
		0x94, 0xf6,
	],
	// The join.
	[
		0xc4, 0x49, 0x45, 0x2c, 0x73, 0x98, 0x4f, 0x28, 0x3c, 0x2d, 0x35, 0xce, 0x4f, 0x09, 0x5f,
		0x70, 0x3a, 0x6a, 0x81, 0xad, 0x0a, 0x60, 0x12, 0x76, 0x11, 0x8e, 0xf6, 0xe6, 0xbb, 0x8b,
		0x26, 0x96,
	],
];

/// Of those, what our own miner makes ([`crate::block_proof::OUR_ROOMS`]).
pub const OURS: [Hash; 6] = [MAIN[0], MAIN[1], MAIN[2], MAIN[5], MAIN[7], MAIN[10]];

/// The main network's nodes: proven at 124 bits, with the code's rate a
/// quarter, of `2^19` rows of the machine and `2^16` of hashing, for the
/// set [`SET`]. Allocates: made once.
pub fn main_nodes() -> Nodes {
	Nodes::new(Params::proven(0, 2, 124), 19, 16, SET)
}

/// What the transcript of a leaf's proof begins from.
pub const LEAF: &[u8] = b"block";

/// How many words a leaf's public values are: where it begins and ends. And
/// those of one that's tied: where the run it's tied to does, too.
const WORDS: usize = 16;
const TIED: usize = 2 * WORDS;

/// Public values of nothing, for a leaf's shape.
const NOTHING: [u32; TIED] = [0; TIED];

/// How a leaf of some kind is taken into a proof of more.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Taken {
	/// By a step, from the chain's proof: or wrapped, if there's none yet. The
	/// root's of a block.
	Stepped,
	/// Wrapped, a run of its own. One ahead.
	Wrapped,
	/// Tied to the run whose list it does. A state's.
	Tied,
}

/// A kind of leaf: how it's taken, what's said of its tables (of public values
/// of nothing), and the commitment to their programs if any has one.
pub struct Shape<'c> {
	pub taken: Taken,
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

	/// A chain of blocks of the circuits `circuits`: of a leaf of each of
	/// `rooms`, at its most rows, in their order ([`Rooms::leaves`]); with the
	/// nodes `nodes`. Allocates: made once.
	pub fn of_blocks(nodes: Nodes, circuits: &'c Circuits, rooms: &Rooms) -> Self {
		let shape = |of: Of| {
			let most = rooms.most_of(circuits, of);
			let (taken, public) = match of {
				Of::Root => (Taken::Stepped, &NOTHING[..WORDS]),
				Of::Ahead(_) | Of::AheadPolicies(_) => (Taken::Wrapped, &NOTHING[..WORDS]),
				Of::State(_) => (Taken::Tied, &NOTHING[..]),
			};
			let stated: Vec<Stated> = (circuits.of(of).zip(most).enumerate())
				.map(|(at, (circuit, rows))| Stated {
					circuit,
					rows,
					public: if at == table::ROOT { public } else { &[] },
				})
				.collect();
			// The root's leaf alone has tables with programs.
			let programs = [&circuits.text[..], &circuits.cache];
			let programs =
				(of == Of::Root).then(|| commit_programs_of(nodes.template(), &stated, &programs));
			Shape {
				taken,
				stated,
				programs,
			}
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

	/// The names of what it's made of: for each kind of leaf, of its wrap and of
	/// the step by it, or of its wrap alone, or of its tie; and the join's. Each
	/// node is laid out to be named, and let go after. Allocates, and takes some
	/// time.
	pub fn names(&self) -> Vec<Hash> {
		let nodes = &self.nodes;
		let of_leaves = self.kinds().into_iter().zip(&self.shapes);
		let of_leaves = of_leaves.flat_map(|(kind, shape)| {
			let first = match shape.taken {
				Taken::Stepped | Taken::Wrapped => nodes.wrap(kind).name(),
				Taken::Tied => nodes.tie(kind, nodes).name(),
			};
			let steps = shape.taken == Taken::Stepped;
			[Some(first), steps.then(|| nodes.step(kind, nodes).name())]
		});
		let join = std::iter::once_with(|| Some(nodes.join([nodes; 2]).name()));
		of_leaves.chain(join).flatten().collect()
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

	/// It, as a step, a tie or a join is given it: nothing, if it's of no leaf.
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
	/// names are `names` ([`Chain::names`], of every room there is; the main
	/// network's are [`MAIN`]). Allocates: made once.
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
/// kind of node laid out as it's first wanted, and room for proving. Made
/// once.
pub struct Chaining<'p> {
	nodes: &'p Nodes,
	shapes: &'p [Shape<'p>],
	/// The kind of each leaf, as a node checks it.
	kinds: Vec<Leaf<'p>>,
	/// The names of the wrap of each kind that has one, of the node each is
	/// taken in by after ([`node_of`]), and the join's.
	wraps: Vec<Option<Hash>>,
	named: Vec<Hash>,
	joins: Hash,
	/// The node each kind is taken in by, and the join, once one's been wanted.
	laid: Vec<Option<Node<'p>>>,
	join: Option<Node<'p>>,
	checking: Checking<'p>,
	proving: node::Proving<'p>,
	/// Room for the proof of a leaf of each kind.
	leaves: Vec<Proof>,
	/// The run that a block's next leaf is tied to ([`Chaining::take`]): lent
	/// out only while it's worked on.
	run: Option<Chained>,
}

impl<'p> Chaining<'p> {
	/// Room for making the chain `chain`'s proofs, held to the set of the names
	/// `set`: `names` are those of them that the chain is made of, in the order
	/// [`Chain::names`] makes them. (The main network's are [`MAIN`], and our
	/// own miner's [`OURS`].) Nothing is laid out. Allocates: made once.
	pub fn new(chain: &'p Chain<'p>, set: &[Hash], names: &[Hash]) -> Self {
		let nodes = &chain.nodes;
		let template = nodes.template();
		let shapes = &chain.shapes[..];
		let steps = |shape: &&Shape| shape.taken == Taken::Stepped;
		assert!(
			names.len() == shapes.len() + shapes.iter().filter(steps).count() + 1,
			"names of another chain"
		);
		let mut left = names.iter().copied();
		let mut next = || left.next().expect("as many as there are");
		let (mut wraps, mut named) = (Vec::new(), Vec::new());
		for shape in shapes {
			wraps.push((shape.taken == Taken::Stepped).then(&mut next));
			named.push(next());
		}
		let joins = next();
		let others: Vec<&[Stated]> = shapes.iter().map(|shape| &shape.stated[..]).collect();
		Self {
			nodes,
			shapes,
			kinds: chain.kinds(),
			wraps,
			named,
			joins,
			laid: shapes.iter().map(|_| None).collect(),
			join: None,
			checking: Checking::new(nodes, set),
			proving: node::Proving::with_room(nodes, &others),
			leaves: (shapes.iter())
				.map(|shape| Proof::shaped(template, &shape.stated))
				.collect(),
			run: Some(Chained::of(nodes)),
		}
	}

	/// The set: the names of the programs a chain's proof may be of.
	pub fn set(&self) -> &Set {
		self.checking.set()
	}

	/// Room for a chain's proof, of no leaf yet: one that begins a chain, or
	/// any run of leaves. Allocates: made once.
	pub fn chained(&self) -> Chained {
		Chained::of(self.nodes)
	}

	/// Takes the next of a block's leaves, whose tables are `tables`, into the
	/// chain's proof `chained`: in the order that
	/// [`crate::block_proof::Proving`] gives them. The root's is a step
	/// ([`Chaining::step`]). One ahead is wrapped, and kept; the state's after it
	/// is tied to that, and the two joined to `chained`.
	///
	/// There's nothing if a proof is seen not to be one as a node's check runs:
	/// what isn't as it should be, and isn't seen not to be, leaves a proof that
	/// isn't taken. Nothing allocates, but as a node is laid out: the first time
	/// it's wanted, when it's held to its name. (One of other names is a mistake
	/// of the caller's.)
	pub fn take(&mut self, tables: &[Table], chained: &mut Chained) -> Option<()> {
		let taken = self.shapes[self.kind_of(tables)].taken;
		if taken == Taken::Stepped {
			return self.step(tables, chained);
		}
		let mut run = self.run.take().expect("given back");
		let done = match taken {
			Taken::Wrapped => self.wrap(tables, &mut run),
			_ => self
				.tie(tables, &mut run)
				.and_then(|()| self.join(chained, &run)),
		};
		self.run = Some(run);
		done
	}

	/// Which kind of leaf `tables` are.
	fn kind_of(&self, tables: &[Table]) -> usize {
		let kind = self.shapes.iter().position(|shape| shape.fits(tables));
		kind.expect("a leaf of no kind the chain has")
	}

	/// The leaf whose tables are `tables`, proven, in the room for one of its
	/// kind: which that is.
	fn leaf(&mut self, tables: &[Table]) -> usize {
		let kind = self.kind_of(tables);
		let programs = self.shapes[kind].programs.as_ref();
		let mut transcript = Transcript::new(LEAF);
		let prover = self.proving.prover();
		prover.prove(tables, programs, &mut transcript, &mut self.leaves[kind]);
		kind
	}

	/// The leaf whose tables are `tables`, a run of its own, into `into`:
	/// proven, and wrapped. The wrap of a root's leaf is laid out for it, and let
	/// go after. As [`Chaining::take`].
	pub fn wrap(&mut self, tables: &[Table], into: &mut Chained) -> Option<()> {
		let kind = self.leaf(tables);
		let (nodes, leaf) = (self.nodes, self.kinds[kind]);
		let mut once = None;
		let (wrap, named) = match self.wraps[kind] {
			Some(named) => {
				let wrap = once.insert(nodes.wrap(leaf));
				assert!(wrap.name() == named, "a wrap not of its name");
				(wrap, named)
			}
			None => {
				let shape = &self.shapes[kind];
				assert!(shape.taken == Taken::Wrapped, "a leaf that's tied");
				let named = self.named[kind];
				(
					node_of(nodes, &mut self.laid[kind], leaf, shape.taken, named),
					named,
				)
			}
		};
		let set = self.checking.set.root();
		let stated = Said {
			set,
			..said(tables[0].public)
		};
		into.name = None;
		wrap.wrapped(&stated_of(tables)[..tables.len()], &self.leaves[kind], &set)?;
		self.proving.prove(wrap, &mut into.proof);
		(into.name, into.said) = (Some(named), stated);
		Some(())
	}

	/// The root's leaf of a block, whose tables are `tables`, taken into the
	/// chain's proof `chained`: proven, and then a node that checks it, a wrap if
	/// `chained` is of no leaf yet and otherwise a step from it, into `chained`'s
	/// place. As [`Chaining::take`]: if there's nothing, `chained` is as it was,
	/// or of no leaf still.
	pub fn step(&mut self, tables: &[Table], chained: &mut Chained) -> Option<()> {
		if chained.name.is_none() {
			return self.wrap(tables, chained);
		}
		let kind = self.leaf(tables);
		let shape = &self.shapes[kind];
		assert!(shape.taken == Taken::Stepped, "a leaf that isn't a root's");
		let named = self.named[kind];
		let (leaf, laid) = (self.kinds[kind], &mut self.laid[kind]);
		let step = node_of(self.nodes, laid, leaf, shape.taken, named);
		let (set, stated) = (&self.checking.set, stated_of(tables));
		let child = chained.child()?;
		let begin = child.begin;
		step.stepped(set, &child, &stated[..tables.len()], &self.leaves[kind])?;
		self.proving.prove(step, &mut chained.proof);
		chained.name = Some(named);
		chained.said = Said {
			begin,
			set: set.root(),
			..said(tables[0].public)
		};
		Some(())
	}

	/// The state's leaf whose tables are `tables`, which does what the run whose
	/// proof is `run` lists: proven, and tied to it. Into `run`'s place, a proof
	/// of what it does: some of a block. As [`Chaining::take`]: if there's
	/// nothing, `run` is as it was.
	pub fn tie(&mut self, tables: &[Table], run: &mut Chained) -> Option<()> {
		let kind = self.leaf(tables);
		let shape = &self.shapes[kind];
		assert!(shape.taken == Taken::Tied, "a leaf that isn't a state's");
		let named = self.named[kind];
		let (leaf, laid) = (self.kinds[kind], &mut self.laid[kind]);
		let tie = node_of(self.nodes, laid, leaf, shape.taken, named);
		let (set, stated) = (&self.checking.set, stated_of(tables));
		let child = run.child()?;
		tie.tied(set, &child, &stated[..tables.len()], &self.leaves[kind])?;
		self.proving.prove(tie, &mut run.proof);
		run.name = Some(named);
		run.said = Said {
			set: set.root(),
			..said(tables[0].public)
		};
		Some(())
	}

	/// Joins to `chained`, a run of leaves' proof, that of the run after it,
	/// `next`: one proof of both, into `chained`'s place. There's nothing,
	/// and `chained` is as it was, if either is of no leaf, or is seen not to
	/// be a proof as the join's check runs: runs that don't meet, or what
	/// else isn't as it should be and isn't seen not to be, leave a proof
	/// that isn't taken. Nothing allocates, but the first time, when the join
	/// is laid out, and kept.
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

	/// Every node laid out now, as if a leaf of each kind had been taken.
	#[cfg(test)]
	pub(crate) fn lay_out(&mut self) {
		for (kind, laid) in self.laid.iter_mut().enumerate() {
			let taken = self.shapes[kind].taken;
			node_of(self.nodes, laid, self.kinds[kind], taken, self.named[kind]);
		}
		join_of(self.nodes, &mut self.join, self.joins);
	}
}

/// Where a leaf whose public values are `public` says it begins and ends, and
/// no set.
fn said(public: &[u32]) -> Said {
	Said {
		begin: digest(&public[..WORDS / 2]),
		end: digest(&public[WORDS / 2..WORDS]),
		..Said::default()
	}
}

/// What's said of `tables`: the first so many of these.
fn stated_of<'t>(tables: &[Table<'t>]) -> [Stated<'t>; TABLES_MOST] {
	std::array::from_fn(|at| Stated::of(&tables[at.min(tables.len() - 1)]))
}

/// The node that a leaf of the kind `kind` is `taken` in by, laid out into
/// `laid` if it isn't yet, and held to its name `named`.
fn node_of<'p, 's>(
	nodes: &'p Nodes,
	laid: &'s mut Option<Node<'p>>,
	kind: Leaf<'p>,
	taken: Taken,
	named: Hash,
) -> &'s mut Node<'p> {
	laid.get_or_insert_with(|| {
		let node = match taken {
			Taken::Stepped => nodes.step(kind, nodes),
			Taken::Wrapped => nodes.wrap(kind),
			Taken::Tied => nodes.tie(kind, nodes),
		};
		assert!(node.name() == named, "a node not of its name");
		node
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
	use crate::block_proof;
	use crate::circuit::{Circuit, Concrete, Ctx, Symbolic};
	use crate::commit::Params;
	use crate::reach::Reach;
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
		circuit_of(WORDS)
	}

	/// Of `public` public words.
	fn circuit_of(public: usize) -> Circuit {
		let mut symbolic = Symbolic::new();
		row(&mut symbolic);
		symbolic.finish(0, public)
	}

	/// A hash for a place in a run of leaves.
	fn at(place: u8) -> Hash {
		[place.wrapping_mul(37).wrapping_add(1); 32]
	}

	/// A leaf of `2^rows` rows that begins at `begin` and ends at `end`: its
	/// rows and its public values.
	fn leaf(circuit: &Circuit, rows: usize, begin: u8, end: u8) -> (Vec<u32>, Vec<u32>) {
		leaf_of(circuit, rows, &[begin, end])
	}

	/// One that states each of `places`.
	fn leaf_of(circuit: &Circuit, rows: usize, places: &[u8]) -> (Vec<u32>, Vec<u32>) {
		let mut rng = FuzzRng::new(u64::from(places[0]));
		let cols = 1 << circuit.log_cols;
		let mut words = vec![0; cols << rows];
		for place in words.chunks_exact_mut(cols) {
			let free = [rng.next() as u32, rng.next() as u32];
			let mut concrete = Concrete::new(place, &free, &[], &[], &[]);
			row(&mut concrete);
			concrete.finish();
		}
		let stated = places.iter().flat_map(|place| public(&at(*place)));
		(words, stated.collect())
	}

	/// The table of a leaf of `circuit`.
	#[cfg(not(coverage))]
	fn table_of<'a>(circuit: &'a Circuit, (words, public): &'a (Vec<u32>, Vec<u32>)) -> Table<'a> {
		Table {
			circuit,
			words,
			program: &[],
			public,
		}
	}

	/// The kind of the tests' leaves of `2^rows` rows, each a step.
	fn shape(circuit: &Circuit, rows: usize) -> Shape<'_> {
		shape_of(circuit, rows, Taken::Stepped)
	}

	/// Of those that are `taken` so.
	fn shape_of(circuit: &Circuit, rows: usize, taken: Taken) -> Shape<'_> {
		let stated = vec![Stated {
			circuit,
			rows,
			public: &NOTHING[..circuit.public_words],
		}];
		Shape {
			taken,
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
		// How many proofs of the largest block there may be, of the payments its
		// bytes hold, have to be made one after another once it's known, with as
		// many machines as there's use for: a state's leaf's, its tie's, and a
		// join's for each round. All else is done by then. It goes by the number of
		// digits of the number of leaves.
		use crate::block_proof::{AHEAD_ROOMS, Leaves, ROOMS, ROOT_ROOM, STATE_ROOMS};
		use crate::shared::{self, LEVELS};
		use crate::state_tree::OUTPUT;
		use crate::transaction::{Draft, Input, Transaction, output};
		use crate::{block_body::SPEND, state::MAX_BODY};
		let (from, to) = ([1; 32], [2; 32]);
		let coin = output(&from, 100, &[0; 16]);
		let paid = [output(&to, 60, &[0; 16]), output(&from, 30, &[0; 16])];
		let payment = Draft::new(&[(from, Input::of(3, &coin))], &paid).unwrap();
		let payment = Transaction::read(payment.as_bytes()).unwrap();
		let all = MAX_BODY / (SPEND + 2 * OUTPUT);
		let mut leaves = Leaves::new(&ROOMS);
		(0..all).for_each(|_| leaves.add(&payment));
		// 13,347 payments: 15 in the root's leaf, for its signers, and 64 in each
		// ahead, whose list a leaf of the state's does.
		let (first, ahead) = (ROOT_ROOM.signers, &AHEAD_ROOMS[0]);
		let lists = (13_347 - first).div_ceil(ahead.signers);
		assert_eq!((all, lists), (13_347, 209));
		assert_eq!(leaves.count(), 1 + 2 * lists);
		// Before the block: runs of the leaves ahead, as many in each as the
		// largest room of the state's has room for: by the blocks of their lists, of
		// which a payment climbed from takes five, and a leaf one more; and by the
		// tree's nodes that change above the twelfth level, two hashes each. (Up to
		// there each coin was climbed ahead, and none's near another. Above it, no
		// level has more nodes than it has.)
		let room = STATE_ROOMS[2];
		let of = ahead.signers;
		let takes = |leaves: usize| {
			let (spent, made) = (leaves * of, 2 * leaves * of + 1);
			let above = (13..=LEVELS).map(|level| spent.min(1 << (LEVELS - level)));
			let nodes = above.sum::<usize>() + shared::most(0, made);
			let blocks = leaves * (5 * of + 1);
			let hashes = 2 * nodes + blocks + crate::part::ASKS;
			blocks <= room.blocks && nodes <= room.nodes && hashes <= room.hashes
		};
		let each = (1..).take_while(|leaves| takes(*leaves)).last().unwrap();
		assert_eq!(each, 93);
		// Each joined to the one after it, from the first to the last.
		let runs = |leaves: usize| {
			let runs = (0..leaves).map(|leaf| (leaf, leaf + 1)).collect();
			let (run, rounds) = joined(runs, |first: &mut (usize, usize), second| {
				assert_eq!(first.1, second.0);
				first.1 = second.1;
			});
			assert_eq!(run, (0, leaves));
			rounds
		};
		assert_eq!(runs(each), 7);
		// After it: three of the state's, tied, and joined with the root's.
		let states = lists.div_ceil(each);
		assert_eq!((states, runs(1 + states)), (3, 2));
		// One that's its own run is no join.
		assert_eq!(joined(vec![7], |_, _| unreachable!()), (7, 0));
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_the_kinds_of_a_block() {
		// A chain of blocks has a kind of leaf for each room, at its most rows: of
		// which the root's alone has programs, and is a step; one ahead is
		// wrapped; and the state's says what it's tied to.
		use crate::block_proof::tests::{POLICY_ROOMS, circuits};
		let (circuits, rooms) = (circuits(), POLICY_ROOMS);
		let chain = Chain::of_blocks(Nodes::new(small(), 4, 2, SET), circuits, &rooms);
		let leaves: Vec<Of> = rooms.leaves().collect();
		let policies = Of::AheadPolicies(2);
		let kinds = [Of::Root, Of::Ahead(0), Of::Ahead(1), policies, Of::State(0)];
		assert_eq!(leaves, kinds);
		for (shape, of) in chain.shapes.iter().zip(leaves) {
			let rows: Vec<usize> = shape.stated.iter().map(|stated| stated.rows).collect();
			assert_eq!(rows, rooms.most_of(circuits, of)[..rows.len()]);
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
			let (taken, public) = match of {
				Of::Root => (Taken::Stepped, 16),
				Of::Ahead(_) | Of::AheadPolicies(_) => (Taken::Wrapped, 16),
				Of::State(_) => (Taken::Tied, 32),
			};
			assert_eq!((shape.taken, publics[0]), (taken, public));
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
		use crate::block_proof::ROOMS;
		crate::par::tests::started();
		let network = crate::network::MAIN;
		let circuits = Circuits::new(&network, crate::work::Params::MAIN);
		let chain = Chain::of_blocks(main_nodes(), &circuits, &ROOMS);
		assert_eq!(chain.names(), MAIN);
		// A wrap for each kind of leaf but the state's, a step for the root's, a
		// tie for each of the state's, and the join: each different, and the set has
		// room for more.
		assert_eq!(MAIN.len(), chain.shapes.len() + 2);
		assert!((0..MAIN.len()).all(|i| (0..i).all(|j| MAIN[i] != MAIN[j])));
		const { assert!(MAIN.len() < 1 << SET) };
	}

	#[test]
	fn our_names() {
		// Those of the main network's that our own miner makes: of each of its
		// rooms, the names of that room among all there are.
		use crate::block_proof::{OUR_ROOMS, ROOMS};
		let main = crate::work::Params::MAIN;
		let circuits = Circuits::new(&crate::network::MAIN, main);
		let kinds: Vec<_> = (ROOMS.leaves())
			.map(|of| (block_proof::tables_of(of), ROOMS.most_of(&circuits, of)))
			.collect();
		// (The root's has two, and comes first.)
		let mut ours = vec![MAIN[0]];
		for of in OUR_ROOMS.leaves() {
			let own = (block_proof::tables_of(of), OUR_ROOMS.most_of(&circuits, of));
			let mut found = (0..kinds.len()).filter(|at| kinds[*at] == own);
			ours.push(MAIN[1 + found.next().unwrap()]);
			assert_eq!(found.next(), None);
		}
		ours.push(MAIN[MAIN.len() - 1]);
		assert_eq!(ours, OURS);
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
		let mut chaining = Chaining::new(&chain, &names, &names);
		let [begins, first, alone, second, _] = names[..] else {
			panic!("{}", names.len());
		};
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
		let mut chaining = Chaining::new(&chain, &names, &names);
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
			assert_eq!(run.name, Some(names[2 * (kinds[place] - 2)]));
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
		assert_eq!(received.name, Some(names[1]));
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
	fn slow_runs_tied() {
		// Two blocks, of leaves of each kind: the root's, each ahead with the
		// state's after it that does its list, and then the next's root's. Taken one
		// after another, as our own miner does; and in runs, as whoever knows the
		// transactions before the block does.
		crate::par::tests::started();
		let (circuit, tied) = (circuit(), circuit_of(TIED));
		let shapes = vec![
			shape(&circuit, 2),
			shape_of(&circuit, 3, Taken::Wrapped),
			shape_of(&tied, 2, Taken::Tied),
		];
		let chain = Chain::new(Nodes::new(small(), 18, 12, SET), shapes);
		let names = chain.names();
		let [begins, steps, wraps, ties, joins] = names[..] else {
			panic!("{}", names.len());
		};
		// (With another in the set, which these are not made of.)
		let mut set = names.clone();
		set.insert(1, [9; 32]);
		let mut chaining = Chaining::new(&chain, &set, &names);
		chaining.lay_out();
		let root = |begin| leaf(&circuit, 2, begin, begin + 1);
		let ahead = |begin| leaf(&circuit, 3, begin, begin + 1);
		let state = |places: [u8; 4]| leaf_of(&tied, 2, &places);
		let leaves = [
			(&circuit, root(1)),
			(&circuit, ahead(11)),
			(&tied, state([2, 3, 11, 12])),
			(&circuit, ahead(12)),
			(&tied, state([3, 4, 12, 13])),
			(&circuit, root(4)),
		];
		let mut chained = chaining.chained();
		// (Nothing changes the chain's proof until a list is done.)
		let made = [
			(begins, 2),
			(begins, 2),
			(joins, 3),
			(joins, 3),
			(joins, 4),
			(steps, 5),
		];
		for (at_leaf, ((circuit, leaf), (name, end))) in leaves.iter().zip(made).enumerate() {
			let tables = [table_of(circuit, leaf)];
			let take = || chaining.take(&tables, &mut chained).unwrap();
			// (The first wrap is laid out for it.)
			assert_eq!(allocations_during(take) > 0, at_leaf == 0);
			assert_eq!((chained.name, chained.said.end), (Some(name), at(end)));
			assert!(chaining.verify(&chained, &at(1), &at(end)));
		}
		// As runs: those ahead joined, and one of the state's for both.
		let mut wrapped = [ahead(11), ahead(12)].map(|leaf| {
			let mut run = chaining.chained();
			let tables = [table_of(&circuit, &leaf)];
			chaining.wrap(&tables, &mut run).unwrap();
			assert_eq!(run.name, Some(wraps));
			run
		});
		let [run, next] = &mut wrapped;
		chaining.join(run, next).unwrap();
		assert!(chaining.verify(run, &at(11), &at(13)));
		let mut first = chaining.chained();
		let of = root(1);
		let tables = [table_of(&circuit, &of)];
		chaining.step(&tables, &mut first).unwrap();
		let mut did = |places: [u8; 4], run: &Chained| {
			let of = state(places);
			let mut did = chaining.chained();
			(did.name, did.said) = (run.name, run.said);
			did.proof.clone_from(&run.proof);
			let tables = [table_of(&tied, &of)];
			let tied = chaining.tie(&tables, &mut did);
			tied.is_some_and(|()| {
				assert_eq!(did.name, Some(ties));
				chaining.verify(&did, &at(places[0]), &at(places[1]))
			})
			.then_some(did)
		};
		let done = did([2, 4, 11, 13], run).unwrap();
		// Of the run it says, from where it begins to where it ends, and no other.
		for places in [[2, 4, 12, 13], [2, 4, 11, 12], [2, 4, 1, 2]] {
			assert!(did(places, run).is_none(), "{places:?}");
		}
		assert!(did([2, 4, 11, 13], next).is_none());
		assert!(did([2, 4, 11, 13], &first).is_none());
		chaining.join(&mut first, &done).unwrap();
		assert!(chaining.verify(&first, &at(1), &at(4)));
		// Of no run, nothing is tied, nor taken in.
		let of = state([2, 4, 11, 13]);
		let mut none = chaining.chained();
		assert!(chaining.tie(&[table_of(&tied, &of)], &mut none).is_none());
		assert_eq!(none.name, None);
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_a_chain_of_blocks() {
		// A chain's proof of two blocks: the first a signed payment, more than the
		// root's leaf has room for, and the reward; the second of a reward alone, a
		// step by the root's leaf. Each proof states where the chain began and how
		// far it has come: and the last block's leaf is taken in with nothing
		// allocated (the tests' state allocates as it changes, and the first leaf as
		// the wrap is laid out for it).
		use crate::block_proof::tests::{
			LITTLE_ROOMS, SMALL, State, all_of, came, circuits, header, paid, spend,
		};
		use crate::block_proof::{Proving, Rooms};
		use crate::coins::new_coins;
		use crate::network::DEV;
		use crate::sphincs::SecretKey;
		use crate::state_tree::tests::Model;
		use crate::transaction::{Draft, Transaction};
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
		let read = Transaction::read(payment.as_bytes()).unwrap();
		assert!(read.verify(&DEV).is_ok());
		let coins = new_coins(came.height + 1).unwrap();
		let first = [payment, Draft::new(&[], &[paid(&address, coins)]).unwrap()];
		let coins = new_coins(came.height + 2).unwrap();
		let second = [Draft::new(&[], &[paid(&address, coins)]).unwrap()];
		let circuits = circuits();
		// (One room ahead, as that's all it goes in.)
		let rooms = Rooms {
			ahead: &LITTLE_ROOMS.ahead[..1],
			..LITTLE_ROOMS
		};
		let mut proving = Proving::with_rooms(&DEV, circuits, &rooms);
		let chain = Chain::of_blocks(Nodes::new(small(), 19, 13, SET), circuits, &rooms);
		let names = chain.names();
		let mut chaining = Chaining::new(&chain, &names, &names);
		// Every node laid out, as after a leaf of each kind: so a block after
		// the first, which wraps, allocates nothing.
		chaining.lay_out();
		let mut chained = chaining.chained();
		let mut state = State::of(&unspent);
		// The leaves of each block, in room made for them.
		let mut leaves = Vec::with_capacity(4);
		let mut block = |came, drafts: &[Draft], chained: &mut Chained, leaves: &mut Vec<Of>| {
			leaves.clear();
			let mut allocated = 0;
			let mut take = |proving: &mut Proving| {
				leaves.push(proving.leaf());
				let taken = || chaining.take(&proving.tables(circuits), chained).unwrap();
				allocated += allocations_during(taken);
			};
			let trees = state.trees();
			let header = header(came, &SMALL);
			proving.begin(came, &header, &trees, &mut state).unwrap();
			let after = all_of(&mut proving, drafts, &mut state, &mut take).unwrap();
			(after, allocated)
		};
		let (after, _) = block(&came, &first, &mut chained, &mut leaves);
		assert_eq!(leaves, [Of::Root, Of::Ahead(0), Of::State(0)]);
		let (last, allocated) = block(&after, &second, &mut chained, &mut leaves);
		assert_eq!(allocated, 0);
		assert_eq!(leaves, [Of::Root]);
		assert_eq!(last.height, came.height + 2);
		assert_eq!(chained.name, Some(names[1]));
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

	/// The tests' block of policies after `came`, signed by their keys.
	#[cfg(not(coverage))]
	fn signed_policies(came: &Reach) -> crate::block_proof::tests::Policies {
		use crate::sphincs::SecretKey;
		let keys = [1, 2, 3].map(|of| SecretKey::from_seeds([of; 16], [3; 16], [5; 16]));
		let addresses = (keys.each_ref()).map(|key: &SecretKey| key.public_key().to_bytes());
		let mut block = crate::block_proof::tests::policies(came, addresses, false);
		for draft in &mut block.drafts {
			for key in &keys {
				draft.sign(&crate::network::DEV, key);
			}
		}
		block
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_transactions_proven_ahead_of_their_block() {
		// Policies, of an age, of a channel's state and of a lock, and a name's
		// update, signed by their keys, and proven with nothing known of their
		// block: each leaf by itself, wrapped, and then joined two by two into one
		// proof. It states how far the run of them had come and
		// has, so what they do is the list whose hash is in that, and no other.
		//
		// Then the block they're put in, two higher than they were proven as if in:
		// its root's leaf, and one of the state's that does all of the list, and
		// pays the reward. The chain's proof is of the two, and no transaction is
		// proven again.
		use crate::ahead::Ahead;
		use crate::block_proof::tests::{
			POLICY_ROOMS, Policies, SMALL, WIDE, came, circuits, header, signed,
		};
		use crate::block_proof::{Proving, Rooms};
		use crate::network::DEV;
		use crate::transaction::Transaction;
		crate::par::tests::started();
		let from = Ahead::begin(came().height + 1, came().next);
		let Policies { drafts, mut state } = signed_policies(&came());
		let run = &drafts[..2];
		for draft in run {
			let read = Transaction::read(draft.as_bytes()).unwrap();
			assert!(read.verify(&DEV).is_ok());
		}
		let circuits = circuits();
		let rooms = Rooms {
			state: &[WIDE],
			..POLICY_ROOMS
		};
		let chain = Chain::of_blocks(Nodes::new(small(), 19, 13, SET), circuits, &rooms);
		let names = chain.names();
		let mut chaining = Chaining::new(&chain, &names, &names);
		let (mut parts, mut list) = (Vec::new(), Vec::new());
		let mut take = |proving: &mut Proving| {
			list.extend_from_slice(proving.listed());
			let tables = proving.tables(circuits);
			assert!(tables.iter().all(|table| table.broken().is_none()));
			let mut part = chaining.chained();
			chaining.wrap(&tables, &mut part).unwrap();
			parts.push(part);
		};
		let ahead = Rooms {
			root: None,
			state: &[],
			..rooms
		};
		let mut proving = Proving::with_rooms(&DEV, circuits, &ahead);
		proving.begin_ahead(&from);
		for draft in run {
			let signed = signed(draft);
			proving.transaction(&signed, &mut state, &mut take).unwrap();
		}
		let to = proving.end_ahead().unwrap();
		take(&mut proving);
		assert_eq!(parts.len(), 3);
		let (mut whole, rounds) = joined(parts, |first, second| {
			chaining.join(first, second).unwrap();
		});
		assert_eq!(rounds, 2);
		assert!(chaining.verify(&whole, &from.hash(), &to.hash()));
		// Not of another list, nor as if in an earlier block.
		let other = Ahead {
			list: [1; 32],
			..to
		};
		assert!(!chaining.verify(&whole, &from.hash(), &other.hash()));
		let earlier = Ahead::begin(came().height, came().next);
		assert!(!chaining.verify(&whole, &earlier.hash(), &to.hash()));
		// The block.
		let came = Reach {
			height: came().height + 2,
			next: came().next + 70,
			state: state.root(),
			..came()
		};
		let coins = crate::coins::new_coins(came.height + 1).unwrap();
		let reward = crate::block_proof::tests::paid(&[7; 32], coins);
		let block = Rooms {
			ahead: &[],
			..rooms
		};
		let mut proving = Proving::with_rooms(&DEV, circuits, &block);
		let (trees, header) = (state.trees(), header(&came, &SMALL));
		(proving.begin(&came, &header, &trees, &mut state)).unwrap();
		let (within, during) = proving.end_root();
		let mut chained = chaining.chained();
		(chaining.step(&proving.tables(circuits), &mut chained)).unwrap();
		proving.begin_state(0, &within, &during, &from);
		for entry in &list {
			proving.entry(entry, &mut state).unwrap();
		}
		let end = proving.end_state(&to, Some(&reward), true, &mut state);
		let (within, _) = end.unwrap();
		let after = Reach {
			height: came.height + 1,
			next: within.next,
			state: state.root(),
			tip: header.id(),
		};
		(chaining.tie(&proving.tables(circuits), &mut whole)).unwrap();
		chaining.join(&mut chained, &whole).unwrap();
		assert!(chaining.verify(&chained, &came.hash(), &after.hash()));
		assert!(!chaining.verify(&chained, &came.hash(), &came.hash()));
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_a_chain_of_a_block_of_policies() {
		// A block that spends from policies, one that binds what's made and two that
		// three keys sign, proven as our own miner does: leaves ahead, and after each
		// the state's that does its list, taken in one after another.
		use crate::block_proof::Proving;
		use crate::block_proof::tests::{
			POLICY_ROOMS, Policies, SMALL, all_of, came, circuits, header,
		};
		use crate::network::DEV;
		use crate::transaction::Transaction;
		crate::par::tests::started();
		let Policies { drafts, mut state } = signed_policies(&came());
		let drafts = &drafts[2..];
		let came = Reach {
			state: state.root(),
			..came()
		};
		for draft in drafts {
			let read = Transaction::read(draft.as_bytes()).unwrap();
			assert!(read.verify(&DEV).is_ok());
		}
		let (circuits, rooms) = (circuits(), POLICY_ROOMS);
		let mut proving = Proving::with_rooms(&DEV, circuits, &rooms);
		let chain = Chain::of_blocks(Nodes::new(small(), 19, 13, SET), circuits, &rooms);
		let names = chain.names();
		let mut chaining = Chaining::new(&chain, &names, &names);
		let mut chained = chaining.chained();
		let mut leaves = Vec::new();
		let mut take = |proving: &mut Proving| {
			leaves.push(proving.leaf());
			let tables = proving.tables(circuits);
			assert!(tables.iter().all(|table| table.broken().is_none()));
			chaining.take(&tables, &mut chained).unwrap();
		};
		let (trees, header) = (state.trees(), header(&came, &SMALL));
		proving.begin(&came, &header, &trees, &mut state).unwrap();
		let after = all_of(&mut proving, drafts, &mut state, &mut take).unwrap();
		// (The one that binds and the first of the others have a leaf together.)
		let (policies, does) = (Of::AheadPolicies(2), Of::State(0));
		let kinds = [Of::Root, policies, does, policies, does];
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
		let _ = Chaining::new(&chain, &[[1; 32]; 3], &[[1; 32]; 3]);
	}

	#[test]
	#[should_panic(expected = "names of another chain")]
	fn names_with_no_join() {
		let circuit = circuit();
		let shapes = vec![shape(&circuit, 2), shape(&circuit, 3)];
		let chain = Chain::new(Nodes::new(small(), 17, 11, SET), shapes);
		let _ = Chaining::new(&chain, &[[1; 32]; 4], &[[1; 32]; 4]);
	}

	/// The tests' chain of one kind of leaf, whose set's names are its own but
	/// for `wrong`: its first leaf, its second, and a join.
	#[cfg(not(coverage))]
	fn misnamed(wrong: usize) {
		let circuit = circuit();
		let chain = Chain::new(Nodes::new(small(), 18, 12, SET), vec![shape(&circuit, 2)]);
		let mut names = chain.names();
		names[wrong][0] ^= 1;
		let mut chaining = Chaining::new(&chain, &names, &names);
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
	#[should_panic(expected = "a node not of its name")]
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
		let names = [[1; 32], [2; 32], [3; 32]];
		let mut chaining = Chaining::new(&chain, &names, &names);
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
