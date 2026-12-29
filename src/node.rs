//! Nodes: proofs that check proofs. A proof of many leaves is made by
//! checking each leaf in a node (a **wrap**), and then two nodes in one (a
//! **join**), again and again, until one node is left. A chain's proof goes
//! on a block at a time by a **step**: a node and a leaf, checked in one. And
//! what a run of leaves lists is done by a leaf that a **tie** checks with it.
//!
//! # One shape
//!
//! A node is a proof of a machine and a hash table ([`crate::recursion`])
//! of fixed numbers of rows, with fixed parameters ([`Nodes`]). The rows
//! are enough to check two such proofs: so a join's children are nodes, a
//! join is a node, and one join does for every level of any tree. (A join
//! may also be made for children of another size than its own,
//! [`Nodes::join`]: it's then another program.)
//!
//! # What a node states
//!
//! Three hashes ([`Said`]), hashed into the machine's two public elements:
//!
//! - the **set**: the root of the tree of programs the node, and every node
//!   under it, was held to;
//! - where the run of leaves under it **begins**;
//! - where it **ends**.
//!
//! What a beginning and an end are is the leaf's to say: for a block, how
//! far the chain had come before it and how far it has come with it
//! ([`crate::reach`]). A node only carries them, and a join or a step holds
//! one's end to be the next's beginning.
//!
//! # Names, and the set
//!
//! A program's name is the root of its commitment: for a node, of the
//! machine's program and the hash table's together. A node's tables go by
//! what it checks and by nothing a proof holds, so a wrap of one kind of
//! leaf has one name, a step one, and the join one.
//!
//! The set is a Merkle tree of the names a join, a step or a tie takes
//! ([`Set`]).
//! A node doesn't have the set in its program: it's given the root by
//! whoever makes its rows, finds each child's name to be under it, finds
//! each child to have stated the same root, and states it. So a node's own
//! name can be in the set it checks against; and whoever takes the node at
//! the top holds the root it states to be the one they know.
//!
//! # The wrap
//!
//! A wrap checks one proof, of a leaf, which may be of any tables. The
//! leaf's shape and the root of its programs are in the wrap's own program,
//! so the wrap's name says which kind of leaf it took. The leaf's public
//! values are sixteen words, of its first table: where it begins and where
//! it ends. The wrap states them, with a set it's given and does nothing
//! with: it's for the node over it to find that the wrap is in that set.
//!
//! # The step
//!
//! A step checks a node and a leaf that begins where the node ends: the
//! node is a chain's proof as it was, and the leaf a block's. It finds the
//! node's name to be in the set, and states the set, the node's beginning
//! and the leaf's end. So the first block of a chain is wrapped, and each
//! after it is a step from the proof before.
//!
//! # The tie
//!
//! A tie checks a node and a leaf too, but the leaf doesn't come after what the
//! node is of: it says what that comes to. The node is of a run of
//! transactions proven ahead of their block ([`crate::ahead`]), and the leaf
//! does what they list to the state ([`crate::part`]). So the leaf states two
//! runs, thirty-two words: where the block had come to and has, and where the
//! node's begins and ends. The tie finds the node to state the second, and
//! states the set and the first: it's a node of the block's own run, to be
//! joined to the rest of it.
//!
//! # The join
//!
//! A join is given, of each of two nodes, its name and the three hashes it
//! states. It finds each proof to verify against its name and to state the
//! hash of the three; each name to be in the set; both sets to be the one;
//! and the first's end to be the second's beginning. It states the set, the
//! first's beginning and the second's end.
//!
//! # Memory
//!
//! Each kind of node is laid out once, from the shapes of what it checks
//! ([`Node`]), with its name and the commitment to its programs; each time
//! after, of proofs, its rows go into that room ([`Node::wrapped`],
//! [`Node::stepped`], [`Node::tied`], [`Node::joined`]), and are proven in room
//! every kind shares ([`Proving`]). Nothing allocates after setup.

use crate::alg::Alg;
use crate::argument::{Proof, Prover, Stated, Verifier, commit_programs_of};
use crate::circuit::{Circuit, Table};
use crate::commit::{Joiner, Params};
use crate::domain::Hash;
use crate::field::F;
use crate::merkle::Tree;
use crate::recursion::{
	Checking, Compiled, Compiler, Rooted, Sym, circuits, halves, hash_of, public,
};
use crate::transcript::Transcript;
use std::sync::OnceLock;

/// What the transcript of a node's proof begins from.
const WHAT: &[u8] = b"node";

/// How many words a hash is.
const WORDS: usize = 8;

/// What every node is like: the parameters it's proven with, how many rows
/// its two tables have, and how high the set is.
pub struct Nodes {
	template: Params,
	machine: usize,
	hashes: usize,
	set: usize,
	circuits: (Circuit, Circuit),
	/// Public values of nothing, for room made for any.
	nothing: [u32; 2 * WORDS],
}

/// What a node states.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Said {
	pub set: Hash,
	pub begin: Hash,
	pub end: Hash,
}

impl Said {
	/// The three hashes, as the six elements that are hashed.
	fn elements(&self) -> [F; 6] {
		let [set, begin, end] = [self.set, self.begin, self.end].map(|hash| halves(&hash));
		[set[0], set[1], begin[0], begin[1], end[0], end[1]]
	}

	/// The hash of the three: what the machine's public elements are.
	pub fn hash(&self) -> Hash {
		hash_of(&self.elements())
	}
}

/// The set of the programs a join, a step or a tie takes: a tree of their
/// names.
pub struct Set {
	names: Vec<Hash>,
	tree: Tree,
}

impl Set {
	/// The set of `names`, as a tree of `2^height` leaves: those no name is
	/// at are of a name of nothing, which no program has. Allocates: made
	/// once.
	pub fn new(height: usize, names: &[Hash]) -> Self {
		assert!(
			names.len() <= 1 << height,
			"more names than the set has places"
		);
		let mut all = names.to_vec();
		all.resize(1 << height, [0; 32]);
		let word: Vec<F> = all.iter().flat_map(halves).collect();
		let mut tree = Tree::with_room(height);
		tree.build(&word, 2);
		Self {
			names: names.to_vec(),
			tree,
		}
	}

	/// The root: what a node states of the set.
	pub fn root(&self) -> Hash {
		self.tree.root()
	}

	/// Whether `name` is in the set.
	pub fn has(&self, name: &Hash) -> bool {
		self.names.contains(name)
	}

	/// Where `name` is in the set, and into `siblings` the hashes beside the
	/// way up from it: nothing, if it isn't in the set. With room for as
	/// many as the set is high, nothing allocates.
	pub fn way(&self, name: &Hash, siblings: &mut Vec<Hash>) -> Option<u32> {
		let place = self.names.iter().position(|held| held == name)?;
		siblings.clear();
		self.tree.open(&[place], &mut [0], siblings);
		Some(place as u32)
	}
}

/// A kind of leaf: what a proof of it is made with and of, and the state
/// its transcript begins from. The public values of the first table are
/// where the leaf begins and where it ends, eight words each, and no other
/// table has any. One that a tie takes has eight more of each: those of the
/// run it's tied to.
#[derive(Clone, Copy)]
pub struct Leaf<'a> {
	pub template: &'a Params,
	pub stated: &'a [Stated<'a>],
	pub programs: Option<Hash>,
	pub state: Hash,
}

impl Leaf<'_> {
	/// That `stated` is of this kind and says where it begins and ends, of
	/// each of `runs` runs, and no more.
	fn holds_for(&self, stated: &[Stated], runs: usize) {
		let words = stated.iter().map(|table| table.public.len());
		let own = std::iter::once(2 * WORDS * runs);
		assert!(
			words.eq(own.chain(std::iter::repeat_n(0, stated.len() - 1))),
			"a leaf that doesn't say where it begins and ends, and no more"
		);
		let shape = |table: &Stated| (table.circuit as *const Circuit, table.rows);
		assert!(
			stated.iter().map(shape).eq(self.stated.iter().map(shape)),
			"a leaf of another kind"
		);
	}
}

/// A node, as a join, a step or a tie is given it: its proof, its name, and where
/// it begins and ends.
#[derive(Clone, Copy)]
pub struct Child<'a> {
	pub proof: &'a Proof,
	pub name: Hash,
	pub begin: Hash,
	pub end: Hash,
}

/// The hash whose words are `words`.
pub(crate) fn digest(words: &[u32]) -> Hash {
	let mut digest = [0; 32];
	for (four, word) in digest.as_chunks_mut::<4>().0.iter_mut().zip(words) {
		*four = word.to_le_bytes();
	}
	digest
}

/// The elements whose words are `words`, four to an element, each word of
/// which the machine has as a value: into `out`, one for each four.
fn elements(alg: &mut Compiler, words: &[Sym], out: &mut [Sym]) {
	assert!(words.len() == 4 * out.len(), "words of other elements");
	for (four, whole) in words.as_chunks::<4>().0.iter().zip(out) {
		*whole = four[0];
		for (at, word) in four.iter().enumerate().skip(1) {
			let moved = Sym::Const(F(1 << (32 * at)));
			*whole = alg.add_mul(whole, &moved, word);
		}
	}
}

/// What kind a node is, and so what it checks.
#[derive(Clone, Copy)]
enum Kind<'n> {
	Wrap(Leaf<'n>),
	Step(Leaf<'n>, &'n Nodes),
	Tie(Leaf<'n>, &'n Nodes),
	Join([&'n Nodes; 2]),
}

/// One kind of node, laid out: its tables, the room for checking what it
/// checks, its name and its programs.
pub struct Node<'n> {
	nodes: &'n Nodes,
	kind: Kind<'n>,
	compiled: Compiled,
	checking: Vec<Checking<'n>>,
	siblings: Vec<Hash>,
	programs: (Vec<u32>, Vec<u32>),
	/// The commitment to its programs: made when it's first asked for its
	/// name or a proof, and kept.
	committed: OnceLock<Joiner>,
}

impl Nodes {
	/// Nodes that are proven with `template`, of `2^machine` rows of the
	/// machine and `2^hashes` of hashing, for sets of `2^set` names.
	/// Allocates: made once.
	pub fn new(template: Params, machine: usize, hashes: usize, set: usize) -> Self {
		Self {
			template,
			machine,
			hashes,
			set,
			circuits: circuits(),
			nothing: [0; 2 * WORDS],
		}
	}

	/// The parameters a node is proven with.
	pub fn template(&self) -> &Params {
		&self.template
	}

	/// Room for a node's proof. Allocates: made once.
	pub fn shaped(&self) -> Proof {
		Proof::shaped(&self.template, &self.stated(&self.nothing[..WORDS]))
	}

	/// The state the transcript of a node's proof begins from.
	pub fn state() -> Hash {
		Transcript::new(WHAT).state()
	}

	/// What's said of a node's two tables, when the machine's public values
	/// are `public`.
	pub fn stated<'a>(&'a self, public: &'a [u32]) -> [Stated<'a>; 2] {
		let machine = Stated {
			circuit: &self.circuits.0,
			rows: self.machine,
			public,
		};
		let hashes = Stated {
			circuit: &self.circuits.1,
			rows: self.hashes,
			public: &[],
		};
		[machine, hashes]
	}

	/// The tables of a node, from the rows its checks left: of the node's
	/// size, which they must go in.
	fn finish(&self, compiler: Compiler, stated: Hash) -> Compiled {
		let mut compiled = compiler.finish(stated);
		compiled.at_least(self.machine, self.hashes);
		assert!(
			compiled.log_rows() == (self.machine, self.hashes),
			"more rows than a node has: {:?}",
			compiled.used()
		);
		compiled
	}

	/// The room for checking a node of the kind `self`.
	fn checking(&self) -> Checking<'_> {
		Checking::new(&self.template, &self.stated(&self.nothing[..WORDS]))
	}

	/// The tables of a kind of node, from shapes alone, and the room for
	/// running them again.
	fn laid<'n>(&'n self, kind: Kind<'n>) -> (Compiled, Vec<Checking<'n>>, Vec<Hash>) {
		let mut siblings = Vec::with_capacity(self.set);
		let (state, mut checking) = match kind {
			Kind::Wrap(leaf) => (leaf.state, vec![Checking::new(leaf.template, leaf.stated)]),
			Kind::Step(leaf, from) | Kind::Tie(leaf, from) => {
				let leaf = Checking::new(leaf.template, leaf.stated);
				(Self::state(), vec![from.checking(), leaf])
			}
			Kind::Join(kinds) => (Self::state(), kinds.map(Nodes::checking).into()),
		};
		let mut compiler = Compiler::new(state);
		let stated = self
			.run(
				&mut compiler,
				kind,
				&mut checking,
				&mut siblings,
				Shown::Nothing,
			)
			.expect("a check of nothing");
		(self.finish(compiler, stated), checking, siblings)
	}

	/// A kind of node, laid out. Allocates: made once.
	fn node<'n>(&'n self, kind: Kind<'n>) -> Node<'n> {
		let (compiled, checking, siblings) = self.laid(kind);
		Node {
			nodes: self,
			kind,
			programs: compiled.programs(),
			compiled,
			checking,
			siblings,
			committed: OnceLock::new(),
		}
	}

	/// The wrap of a leaf of the kind `leaf`. Allocates: made once.
	pub fn wrap<'n>(&'n self, leaf: Leaf<'n>) -> Node<'n> {
		leaf.holds_for(leaf.stated, 1);
		self.node(Kind::Wrap(leaf))
	}

	/// The step by a leaf of the kind `leaf`, from a node of the kind
	/// `from`: for a chain's proof, these nodes, though a chain's first
	/// steps may be from smaller ones. A step from another kind is another
	/// program. Allocates: made once.
	pub fn step<'n>(&'n self, leaf: Leaf<'n>, from: &'n Nodes) -> Node<'n> {
		leaf.holds_for(leaf.stated, 1);
		self.node(Kind::Step(leaf, from))
	}

	/// The tie of a leaf of the kind `leaf` to a node of the kind `from`: for a
	/// block's proof, these nodes. Allocates: made once.
	pub fn tie<'n>(&'n self, leaf: Leaf<'n>, from: &'n Nodes) -> Node<'n> {
		leaf.holds_for(leaf.stated, 2);
		self.node(Kind::Tie(leaf, from))
	}

	/// The join of two nodes that are each of the kind `kinds` gives for
	/// it, which need not be this kind: a tree may have smaller nodes lower
	/// down. A join for other kinds of children is another program.
	/// Allocates: made once.
	pub fn join<'n>(&'n self, kinds: [&'n Nodes; 2]) -> Node<'n> {
		self.node(Kind::Join(kinds))
	}

	/// Runs what a node of the kind `kind` checks on `alg`, of what's
	/// `shown` or of nothing, with `checking` the room for each check and
	/// `siblings` for a way up the set. What's given is what the tables
	/// state. There's nothing if a name isn't in the set, or a proof is seen
	/// not to be one as its check runs.
	fn run(
		&self,
		alg: &mut Compiler,
		kind: Kind,
		checking: &mut [Checking],
		siblings: &mut Vec<Hash>,
		shown: Shown,
	) -> Option<Hash> {
		match (kind, shown) {
			(Kind::Wrap(leaf), Shown::Nothing) => {
				wrap(alg, &leaf, &mut checking[0], leaf.stated, None)
			}
			(Kind::Wrap(leaf), Shown::Wrap(stated, proof, set)) => {
				wrap(alg, &leaf, &mut checking[0], stated, Some((proof, set)))
			}
			(Kind::Step(leaf, from), Shown::Nothing | Shown::Step(..)) => {
				self.with_leaf(alg, (&leaf, from, false), checking, siblings, shown)
			}
			(Kind::Tie(leaf, from), Shown::Nothing | Shown::Tie(..)) => {
				self.with_leaf(alg, (&leaf, from, true), checking, siblings, shown)
			}
			(Kind::Join(kinds), Shown::Nothing) => {
				self.join_of_two(alg, kinds, checking, siblings, None)
			}
			(Kind::Join(kinds), Shown::Join(set, children)) => {
				self.join_of_two(alg, kinds, checking, siblings, Some((set, children)))
			}
			_ => panic!("what's shown isn't of this kind of node"),
		}
	}

	/// Finds the node `child` (or one of nothing) to be in the set and to
	/// state what it's said to: of the kind `kind`, checked in `checking`.
	/// What's given is the three hashes it states, as the machine has them.
	fn child(
		&self,
		alg: &mut Compiler,
		kind: &Nodes,
		checking: &mut Checking,
		siblings: &mut Vec<Hash>,
		set: Option<&Set>,
		child: Option<&Child>,
	) -> Option<[Sym; 6]> {
		// What the node states: the three hashes are given, and their hash
		// is made.
		let said = Said {
			set: set.map_or([0; 32], Set::root),
			begin: child.map_or([0; 32], |child| child.begin),
			end: child.map_or([0; 32], |child| child.end),
		};
		let mut had = [Sym::Const(F::ZERO); 6];
		let hash = alg.hash(&said.elements(), &mut had);
		// Its name is in the set it states.
		let root = Rooted::held([had[0], had[1]], said.set);
		let (name, place) = match set.zip(child) {
			Some((set, child)) => (child.name, set.way(&child.name, siblings)?),
			None => {
				siblings.clear();
				siblings.resize(self.set, [0; 32]);
				([0; 32], 0)
			}
		};
		assert!(siblings.len() == self.set, "a set of another height");
		let name = alg.member(&name, place, siblings, &root);
		// Its proof verifies against its name, and states the hash of the
		// three.
		let public = public(&said.hash());
		alg.begin(Self::state());
		let proof = child.map(|child| child.proof);
		alg.check(checking, &kind.stated(&public), Some(&name), proof)?;
		let mut checked = [Sym::Const(F::ZERO); 2];
		elements(alg, checking.public(0), &mut checked);
		for (whole, half) in checked.iter().zip(hash.halves()) {
			alg.same(whole, &half);
		}
		Some(had)
	}

	/// What a step checks, or if it `ties`, a tie: a node of the kind `from`,
	/// and a leaf of the kind `leaf`. See [`Nodes::run`].
	fn with_leaf(
		&self,
		alg: &mut Compiler,
		(leaf, from, ties): (&Leaf, &Nodes, bool),
		checking: &mut [Checking],
		siblings: &mut Vec<Hash>,
		shown: Shown,
	) -> Option<Hash> {
		let (stated, set, child, proof) = match shown {
			Shown::Step(stated, set, child, proof) | Shown::Tie(stated, set, child, proof) => {
				(stated, Some(set), Some(child), Some(proof))
			}
			_ => (leaf.stated, None, None, None),
		};
		leaf.holds_for(stated, 1 + usize::from(ties));
		let (node, leafs) = checking.split_at_mut(1);
		let had = self.child(alg, from, &mut node[0], siblings, set, child)?;
		// The leaf: its proof verifies against the program that's this
		// node's own to know, and where it begins and ends is as the check
		// took it in.
		alg.begin(leaf.state);
		let programs = leaf.programs.as_ref().map(Rooted::fixed);
		alg.check(&mut leafs[0], stated, programs.as_ref(), proof)?;
		let mut ends = [Sym::Const(F::ZERO); 8];
		let ends = &mut ends[..if ties { 8 } else { 4 }];
		elements(alg, leafs[0].public(0), ends);
		let public = stated[0].public;
		let (begin, begins) = match ties {
			// The node is of the run the leaf says, from beginning to end: and
			// what's stated is where the leaf begins.
			true => {
				for at in 0..4 {
					alg.same(&had[2 + at], &ends[4 + at]);
				}
				(digest(&public[..WORDS]), [ends[0], ends[1]])
			}
			// The node ends where the leaf begins: and what's stated is where
			// the node does.
			false => {
				for at in 0..2 {
					alg.same(&had[4 + at], &ends[at]);
				}
				let begin = child.map_or([0; 32], |child| child.begin);
				(begin, [had[2], had[3]])
			}
		};
		// Then the set, and the leaf's end.
		let said = Said {
			set: set.map_or([0; 32], Set::root),
			begin,
			end: digest(&public[WORDS..2 * WORDS]),
		};
		let held = [had[0], had[1], begins[0], begins[1], ends[2], ends[3]];
		Some(stating(alg, &said, &held))
	}

	/// What a join checks: see [`Nodes::run`].
	fn join_of_two(
		&self,
		alg: &mut Compiler,
		kinds: [&Nodes; 2],
		checking: &mut [Checking],
		siblings: &mut Vec<Hash>,
		shown: Option<(&Set, &[Child; 2])>,
	) -> Option<Hash> {
		let set = shown.map(|(set, _)| set);
		let mut had = [[Sym::Const(F::ZERO); 6]; 2];
		for which in 0..2 {
			let child = shown.map(|(_, children)| &children[which]);
			had[which] = self.child(
				alg,
				kinds[which],
				&mut checking[which],
				siblings,
				set,
				child,
			)?;
		}
		// One set: and the first ends where the second begins.
		for at in 0..2 {
			alg.same(&had[0][at], &had[1][at]);
			alg.same(&had[0][4 + at], &had[1][2 + at]);
		}
		// What the join states: the set, the first's beginning, and the
		// second's end.
		let said = Said {
			set: set.map_or([0; 32], Set::root),
			begin: shown.map_or([0; 32], |(_, children)| children[0].begin),
			end: shown.map_or([0; 32], |(_, children)| children[1].end),
		};
		let held = [
			had[0][0], had[0][1], had[0][2], had[0][3], had[1][4], had[1][5],
		];
		Some(stating(alg, &said, &held))
	}
}

/// What's shown to a node of each kind, or nothing, while it's laid out.
#[derive(Clone, Copy)]
enum Shown<'a> {
	Nothing,
	Wrap(&'a [Stated<'a>], &'a Proof, &'a Hash),
	Step(&'a [Stated<'a>], &'a Set, &'a Child<'a>, &'a Proof),
	Tie(&'a [Stated<'a>], &'a Set, &'a Child<'a>, &'a Proof),
	Join(&'a Set, &'a [Child<'a>; 2]),
}

/// Has the tables state `said`, whose six elements the machine has as
/// `held`: what's given is what they state.
fn stating(alg: &mut Compiler, said: &Said, held: &[Sym; 6]) -> Hash {
	let mut taken = [Sym::Const(F::ZERO); 6];
	let hash = alg.hash(&said.elements(), &mut taken);
	for (taken, held) in taken.iter().zip(held) {
		alg.same(taken, held);
	}
	alg.state(&hash)
}

/// What a wrap checks: the leaf of the kind `leaf`, whose tables are
/// `stated`, by its proof, with the set it's to state. See [`Nodes::run`].
fn wrap(
	alg: &mut Compiler,
	leaf: &Leaf,
	checking: &mut Checking,
	stated: &[Stated],
	shown: Option<(&Proof, &Hash)>,
) -> Option<Hash> {
	leaf.holds_for(stated, 1);
	let programs = leaf.programs.as_ref().map(Rooted::fixed);
	let proof = shown.map(|(proof, _)| proof);
	alg.check(checking, stated, programs.as_ref(), proof)?;
	// Where the leaf begins and ends, as the check took it in: a value to a
	// word, which are made the halves of the two hashes.
	let mut ends = [Sym::Const(F::ZERO); 4];
	elements(alg, checking.public(0), &mut ends);
	// What the wrap states: the set, which is whatever was given, and the
	// two hashes, which are the leaf's.
	let said = Said {
		set: shown.map_or([0; 32], |(_, set)| *set),
		begin: digest(&stated[0].public[..WORDS]),
		end: digest(&stated[0].public[WORDS..]),
	};
	let mut taken = [Sym::Const(F::ZERO); 6];
	let hash = alg.hash(&said.elements(), &mut taken);
	for (taken, held) in taken[2..].iter().zip(&ends) {
		alg.same(taken, held);
	}
	Some(alg.state(&hash))
}

impl<'n> Node<'n> {
	/// The name of its program: which goes by what it checks, and by
	/// nothing a proof holds. The first time, its programs are committed
	/// to: allocates, once.
	pub fn name(&self) -> Hash {
		self.committed().root()
	}

	/// The commitment to its programs, made the first time it's asked for.
	fn committed(&self) -> &Joiner {
		self.committed.get_or_init(|| {
			let nodes = self.nodes;
			let stated = nodes.stated(&nodes.nothing[..WORDS]);
			commit_programs_of(
				&nodes.template,
				&stated,
				&[&self.programs.0, &self.programs.1],
			)
		})
	}

	/// The tables, as the last time they were made.
	pub fn compiled(&self) -> &Compiled {
		&self.compiled
	}

	/// Runs its check again, of what's `shown`: from the state its first
	/// check begins from.
	fn again(&mut self, shown: Shown) -> Option<()> {
		let (nodes, kind) = (self.nodes, self.kind);
		let state = match kind {
			Kind::Wrap(leaf) => leaf.state,
			_ => Nodes::state(),
		};
		let (checking, siblings) = (&mut self.checking, &mut self.siblings);
		self.compiled
			.again(state, |alg| nodes.run(alg, kind, checking, siblings, shown))
	}

	/// The wrap's tables of a leaf, whose tables are `stated`, by its proof
	/// `proof`, stating the set `set`. There's nothing if the proof is seen
	/// not to be one as the check runs: one that isn't, and isn't seen not
	/// to be, leaves rows that don't hold. Nothing allocates.
	pub fn wrapped(&mut self, stated: &[Stated], proof: &Proof, set: &Hash) -> Option<()> {
		self.again(Shown::Wrap(stated, proof, set))
	}

	/// The step's tables from the node `child`, of the set `set`, by a
	/// leaf whose tables are `stated` and whose proof is `proof`, which
	/// begins where the node ends. There's nothing if the node's name isn't
	/// in the set, or a proof is seen not to be one as its check runs: what
	/// isn't as it should be, and isn't seen not to be, leaves rows that
	/// don't hold. Nothing allocates.
	pub fn stepped(
		&mut self,
		set: &Set,
		child: &Child,
		stated: &[Stated],
		proof: &Proof,
	) -> Option<()> {
		self.again(Shown::Step(stated, set, child, proof))
	}

	/// The tie's tables of a leaf whose tables are `stated` and whose proof is
	/// `proof`, and the node `child`, of the set `set`, which is of the run the
	/// leaf says. There's nothing, or rows that don't hold, as from a step.
	/// Nothing allocates.
	pub fn tied(
		&mut self,
		set: &Set,
		child: &Child,
		stated: &[Stated],
		proof: &Proof,
	) -> Option<()> {
		self.again(Shown::Tie(stated, set, child, proof))
	}

	/// The join's tables of the two nodes `children`, the first of which
	/// ends where the second begins, of the set `set`. There's nothing if a
	/// name isn't in the set, or a proof is seen not to be one as its check
	/// runs: what isn't as it should be, and isn't seen not to be, leaves
	/// rows that don't hold. Nothing allocates.
	pub fn joined(&mut self, set: &Set, children: &[Child; 2]) -> Option<()> {
		self.again(Shown::Join(set, children))
	}
}

/// The room for proving nodes of one shape: every kind's tables are of the
/// same circuits and numbers of rows. Made once. It may be room for proofs
/// of other shapes too, one at a time ([`Proving::with_room`]): as a
/// chain's leaves are proven, each before the node that takes it in.
pub struct Proving<'n> {
	nodes: &'n Nodes,
	prover: Prover<'n>,
	results: Vec<F>,
	machine: Vec<u32>,
	hashes: Vec<u32>,
}

impl<'n> Proving<'n> {
	/// Room for proving `nodes`. Allocates: made once.
	pub fn new(nodes: &'n Nodes) -> Self {
		Self::with_room(nodes, &[])
	}

	/// Room for proving `nodes`, and proofs of the shapes `others`, made
	/// with the nodes' parameters ([`Proving::prover`]): only as much as the
	/// largest wants. Allocates: made once.
	pub fn with_room(nodes: &'n Nodes, others: &[&[Stated<'n>]]) -> Self {
		let stated = nodes.stated(&nodes.nothing[..WORDS]);
		let all: Vec<&[Stated]> = std::iter::once(&stated[..])
			.chain(others.iter().copied())
			.collect();
		Self {
			nodes,
			prover: Prover::with_room(&nodes.template, &all),
			results: Vec::with_capacity(1 << nodes.machine),
			machine: vec![0; 1 << (crate::machine::LOG_COLS + nodes.machine)],
			hashes: vec![0; 1 << (crate::hashes::LOG_COLS + nodes.hashes)],
		}
	}

	/// The prover, for proofs of the other shapes it has room for.
	pub fn prover(&mut self) -> &mut Prover<'n> {
		&mut self.prover
	}

	/// The tables of `node` as they were last made, proven into `proof`, a
	/// node's ([`Nodes::shaped`]): to be checked against the node's name.
	/// Nothing allocates, once the node has its name.
	pub fn prove(&mut self, node: &Node, proof: &mut Proof) {
		assert!(
			std::ptr::eq(node.nodes, self.nodes),
			"a node of other nodes"
		);
		let compiled = &node.compiled;
		self.results.resize(compiled.results(), F::ZERO);
		let circuits = &self.nodes.circuits;
		compiled.rows(
			&circuits.1,
			&mut self.results,
			&mut self.machine,
			&mut self.hashes,
		);
		let public = compiled.public();
		let tables = [
			Table {
				circuit: &circuits.0,
				words: &self.machine,
				program: &node.programs.0,
				public: &public,
			},
			Table {
				circuit: &circuits.1,
				words: &self.hashes,
				program: &node.programs.1,
				public: &[],
			},
		];
		let mut transcript = Transcript::new(WHAT);
		self.prover
			.prove(&tables, Some(node.committed()), &mut transcript, proof);
	}
}

/// The room for verifying proofs of nodes of one shape. Made once.
pub struct Verifying<'n> {
	nodes: &'n Nodes,
	verifier: Verifier<'n>,
}

impl<'n> Verifying<'n> {
	/// Room for verifying proofs of `nodes`. Allocates: made once.
	pub fn new(nodes: &'n Nodes) -> Self {
		Self {
			nodes,
			verifier: Verifier::new(&nodes.template, &nodes.stated(&nodes.nothing[..WORDS])),
		}
	}

	/// Whether `proof` is a proof of a node whose program's name is `name`,
	/// and which states `said`.
	pub fn verify(&mut self, name: &Hash, said: &Said, proof: &Proof) -> bool {
		let public = public(&said.hash());
		let stated = self.nodes.stated(&public);
		let mut transcript = Transcript::new(WHAT);
		self.verifier
			.verify(&stated, Some(name), proof, &mut transcript)
	}
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::circuit::{Concrete, Ctx, Symbolic, balanced};
	use crate::merkle;
	use crate::test_support::{FuzzRng, allocations_during};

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

	/// The circuit of a leaf that says nothing but where it begins and ends:
	/// a row is two additions of words of no pattern.
	fn row<C: Ctx>(c: &mut C) {
		let (a, b) = (c.free(), c.free());
		let sum = c.add(&a, &b);
		let turned = c.rotr(&sum, 3);
		c.add(&turned, &a);
	}

	fn circuit() -> Circuit {
		circuit_of(1)
	}

	/// Such a leaf's, that says where each of `runs` runs begins and ends.
	fn circuit_of(runs: usize) -> Circuit {
		let mut symbolic = Symbolic::new();
		row(&mut symbolic);
		symbolic.finish(0, 2 * WORDS * runs)
	}

	/// A hash for a place in a run of leaves.
	fn at(place: u8) -> Hash {
		[place.wrapping_mul(37).wrapping_add(1); 32]
	}

	/// A leaf of four rows that begins at `begin` and ends at `end`: its
	/// rows and its public values.
	fn leaf(circuit: &Circuit, begin: u8, end: u8) -> (Vec<u32>, Vec<u32>) {
		leaf_of(circuit, &[begin, end])
	}

	/// A leaf that states each of `places`.
	fn leaf_of(circuit: &Circuit, places: &[u8]) -> (Vec<u32>, Vec<u32>) {
		let mut rng = FuzzRng::new(u64::from(places[0]));
		let cols = 1 << circuit.log_cols;
		let mut words = vec![0; 4 * cols];
		for place in words.chunks_exact_mut(cols) {
			let free = [rng.next() as u32, rng.next() as u32];
			let mut concrete = Concrete::new(place, &free, &[], &[], &[]);
			row(&mut concrete);
			concrete.finish();
		}
		let stated = places.iter().flat_map(|place| public(&at(*place)));
		(words, stated.collect())
	}

	/// The proof of a leaf, made with `template`.
	fn proven(template: &Params, circuit: &Circuit, words: &[u32], stated: &[u32]) -> Proof {
		let table = Table {
			circuit,
			words,
			program: &[],
			public: stated,
		};
		let said = [Stated::of(&table)];
		let mut proof = Proof::shaped(template, &said);
		let mut transcript = Transcript::new(b"leaf");
		Prover::new(template, &said).prove(&[table], None, &mut transcript, &mut proof);
		let mut checking = Transcript::new(b"leaf");
		assert!(Verifier::new(template, &said).verify(&said, None, &proof, &mut checking));
		proof
	}

	/// The kind of the tests' leaves, when one states `stated`.
	fn kind<'a>(stated: &'a [Stated<'a>], template: &'a Params) -> Leaf<'a> {
		Leaf {
			template,
			stated,
			programs: None,
			state: Transcript::new(b"leaf").state(),
		}
	}

	/// The two tables of `compiled`, as `nodes` has them.
	struct Tables {
		machine: Vec<u32>,
		hashes: Vec<u32>,
		programs: (Vec<u32>, Vec<u32>),
		public: [u32; 8],
	}

	impl Tables {
		fn of(nodes: &Nodes, compiled: &Compiled) -> Self {
			let mut results = vec![F::ZERO; compiled.results()];
			let mut machine = vec![0; 1 << (crate::machine::LOG_COLS + nodes.machine)];
			let mut hashes = vec![0; 1 << (crate::hashes::LOG_COLS + nodes.hashes)];
			compiled.rows(&nodes.circuits.1, &mut results, &mut machine, &mut hashes);
			Self {
				machine,
				hashes,
				programs: compiled.programs(),
				public: compiled.public(),
			}
		}

		fn both<'a>(&'a self, nodes: &'a Nodes) -> [Table<'a>; 2] {
			[
				Table {
					circuit: &nodes.circuits.0,
					words: &self.machine,
					program: &self.programs.0,
					public: &self.public,
				},
				Table {
					circuit: &nodes.circuits.1,
					words: &self.hashes,
					program: &self.programs.1,
					public: &[],
				},
			]
		}
	}

	/// Whether the tables of `node` satisfy their circuits, and what they
	/// send is what they receive.
	fn holds(node: &Node) -> bool {
		let tables = Tables::of(node.nodes, node.compiled());
		let both = tables.both(node.nodes);
		both.iter().all(|table| table.broken().is_none()) && balanced(&both)
	}

	#[test]
	fn what_a_node_states() {
		// What a node states is a hash of the three, each in its place.
		let said = Said {
			set: [1; 32],
			begin: [2; 32],
			end: [3; 32],
		};
		let all = [said.set, said.begin, said.end].concat();
		let bytes: Vec<u8> = said.elements().iter().flat_map(|e| e.to_bytes()).collect();
		assert_eq!(bytes, all);
		let others = [
			Said {
				set: [4; 32],
				..said
			},
			Said {
				begin: [4; 32],
				..said
			},
			Said {
				end: [4; 32],
				..said
			},
			Said {
				begin: said.end,
				end: said.begin,
				..said
			},
		];
		assert!(others.iter().all(|other| other.hash() != said.hash()));
		assert_eq!(digest(&public(&said.hash())), said.hash());
	}

	#[test]
	fn the_set() {
		// Each name of a set has a way up to its root: and no other has.
		let names: Vec<Hash> = (1..=5).map(|at| [at; 32]).collect();
		let set = Set::new(3, &names);
		let mut siblings = Vec::with_capacity(3);
		for (at, name) in names.iter().enumerate() {
			let n =
				allocations_during(|| assert_eq!(set.way(name, &mut siblings), Some(at as u32)));
			assert_eq!((n, siblings.len()), (0, 3));
			let leaf = merkle::leaf(&halves(name));
			assert!(merkle::verify(&set.root(), 3, &mut [(at, leaf)], &siblings));
		}
		assert!(set.way(&[6; 32], &mut siblings).is_none());
		assert!(set.way(&[0; 32], &mut siblings).is_none());
		// Another name, or the names in another order, is another set.
		let mut other = names.clone();
		other.swap(0, 1);
		assert_ne!(Set::new(3, &other).root(), set.root());
		assert_ne!(Set::new(3, &names[..4]).root(), set.root());
		assert_ne!(Set::new(4, &names).root(), set.root());
		// A set of one name, with no way to climb.
		let alone = Set::new(0, &names[..1]);
		assert_eq!(alone.way(&names[0], &mut siblings), Some(0));
		assert!(siblings.is_empty());
		assert_eq!(alone.root(), merkle::leaf(&halves(&names[0])));
	}

	#[test]
	#[should_panic(expected = "more names than the set has places")]
	fn a_set_too_full() {
		Set::new(1, &[[1; 32], [2; 32], [3; 32]]);
	}

	#[test]
	fn a_wrap() {
		// A wrap of a leaf: tables of the node's size that hold, and state
		// the set that was given and where the leaf begins and ends. Laid
		// out from the kind alone, and made of each leaf after into that
		// room.
		let (nodes, template) = (Nodes::new(small(), 15, 7, 2), small());
		let circuit = circuit();
		let (words, stated) = leaf(&circuit, 3, 4);
		let proof = proven(&template, &circuit, &words, &stated);
		let shape = [Stated {
			circuit: &circuit,
			rows: 2,
			public: &nodes.nothing,
		}];
		let mut node = nodes.wrap(kind(&shape, &template));
		let said = [Stated {
			public: &stated,
			..shape[0]
		}];
		let set = [9; 32];
		node.wrapped(&said, &proof, &set).unwrap();
		assert!(holds(&node));
		assert_eq!(node.compiled().log_rows(), (15, 7));
		let states = Said {
			set,
			begin: at(3),
			end: at(4),
		};
		assert_eq!(node.compiled().stated(), states.hash());
		assert_eq!(node.compiled().public(), public(&states.hash()));
		// Of another leaf of this kind, for another set: the same program.
		let (other_words, other_stated) = leaf(&circuit, 5, 6);
		let other_proof = proven(&template, &circuit, &other_words, &other_stated);
		let other_said = [Stated {
			public: &other_stated,
			..shape[0]
		}];
		node.wrapped(&other_said, &other_proof, &[8; 32]).unwrap();
		let other = Said {
			set: [8; 32],
			begin: at(5),
			end: at(6),
		};
		assert_eq!(node.compiled().stated(), other.hash());
		// A leaf that's said to end elsewhere than its proof is of: seen as
		// the check runs.
		assert!(node.wrapped(&other_said, &proof, &set).is_none());
	}

	#[test]
	#[should_panic(expected = "a leaf that doesn't say where it begins and ends")]
	fn a_leaf_that_doesnt_say() {
		let mut symbolic = Symbolic::new();
		row(&mut symbolic);
		let circuit = symbolic.finish(0, 0);
		let shape = [Stated {
			circuit: &circuit,
			rows: 2,
			public: &[],
		}];
		let template = small();
		Nodes::new(small(), 15, 8, 2).wrap(kind(&shape, &template));
	}

	#[test]
	#[should_panic(expected = "a leaf of another kind")]
	fn a_leaf_of_another_kind() {
		let (circuit, template) = (circuit(), small());
		let shape = [Stated {
			circuit: &circuit,
			rows: 3,
			public: &[0; 2 * WORDS],
		}];
		let said = [Stated {
			rows: 2,
			..shape[0]
		}];
		kind(&shape, &template).holds_for(&said, 1);
	}

	#[test]
	#[should_panic(expected = "a leaf that doesn't say where it begins and ends")]
	fn a_leaf_that_says_nothing_of_another_run() {
		// One that a step takes, given to a tie.
		let (circuit, template) = (circuit(), small());
		let shape = [Stated {
			circuit: &circuit,
			rows: 2,
			public: &[0; 2 * WORDS],
		}];
		let nodes = Nodes::new(small(), 15, 8, 2);
		nodes.tie(kind(&shape, &template), &nodes);
	}

	#[test]
	#[should_panic(expected = "more rows than a node has")]
	fn a_node_too_small() {
		let circuit = circuit();
		let shape = [Stated {
			circuit: &circuit,
			rows: 2,
			public: &[0; 2 * WORDS],
		}];
		let template = small();
		Nodes::new(small(), 10, 8, 2).wrap(kind(&shape, &template));
	}

	#[test]
	fn the_lists_of_a_node() {
		// What the bus of a node goes by, and doesn't itself check: a list is
		// one element on it, each of its own under a power of a challenge, so
		// a list and the same list with nothing after it are one. That's
		// sound where every list is as long as every other, as every list of
		// a node's two tables is: a place and what's there.
		let nodes = Nodes::new(small(), 4, 2, 0);
		for circuit in [&nodes.circuits.0, &nodes.circuits.1] {
			let lists = [&circuit.sends, &circuit.receives, &circuit.public_sends];
			let lists = lists.into_iter().flatten();
			assert!(lists.clone().count() > 0);
			assert!(lists.into_iter().all(|list| list.len() == 2));
		}
	}

	/// A node of tables that check nothing, and only state `said`.
	pub(crate) fn stating_only<'n>(nodes: &'n Nodes, said: &Said) -> Node<'n> {
		let mut compiler = Compiler::new([0; 32]);
		let mut taken = [Sym::Const(F::ZERO); 6];
		let hash = compiler.hash(&said.elements(), &mut taken);
		let stated = compiler.state(&hash);
		let compiled = nodes.finish(compiler, stated);
		Node {
			nodes,
			kind: Kind::Join([nodes, nodes]),
			programs: compiled.programs(),
			compiled,
			checking: Vec::new(),
			siblings: Vec::new(),
			committed: OnceLock::new(),
		}
	}

	#[test]
	fn a_node_proven() {
		// A node's proof is checked against its name and what it states:
		// here of tables that check nothing, and only state.
		let nodes = Nodes::new(small(), 4, 2, 0);
		let said = Said {
			set: [1; 32],
			begin: [2; 32],
			end: [3; 32],
		};
		let made = stating_only(&nodes, &said);
		assert!(holds(&made));
		assert_eq!(made.compiled().log_rows(), (4, 2));
		let mut proving = Proving::new(&nodes);
		let mut verifying = Verifying::new(&nodes);
		let mut proof = nodes.shaped();
		proving.prove(&made, &mut proof);
		let name = made.name();
		assert!(verifying.verify(&name, &said, &proof));
		// It's a proof of that and nothing else, for that program and no
		// other.
		let other = Said {
			end: [4; 32],
			..said
		};
		assert!(!verifying.verify(&name, &other, &proof));
		assert!(!verifying.verify(&[7; 32], &said, &proof));
		// The name is the program's, whatever's stated.
		assert_eq!(stating_only(&nodes, &other).name(), name);
		// Nodes of another size aren't these.
		let larger = Nodes::new(small(), 5, 2, 0);
		assert!(!Verifying::new(&larger).verify(&name, &said, &proof));
	}

	#[test]
	fn a_leaf_and_a_node_in_one_room() {
		// One room, for a node's proofs and a leaf's: each proven in it, one
		// after the other, is as a room of its own proves it.
		let nodes = Nodes::new(small(), 4, 2, 0);
		let circuit = circuit();
		let (words, public) = leaf(&circuit, 1, 2);
		let table = Table {
			circuit: &circuit,
			words: &words,
			program: &[],
			public: &public,
		};
		let stated = [Stated::of(&table)];
		let mut proving = Proving::with_room(&nodes, &[&stated]);
		let said = Said::default();
		let made = stating_only(&nodes, &said);
		let (mut proof, mut leafs) = (nodes.shaped(), Proof::shaped(&nodes.template, &stated));
		for _ in 0..2 {
			proving.prove(&made, &mut proof);
			let mut transcript = Transcript::new(b"leaf");
			proving
				.prover()
				.prove(&[table], None, &mut transcript, &mut leafs);
		}
		assert!(Verifying::new(&nodes).verify(&made.name(), &said, &proof));
		assert_eq!(leafs, proven(&nodes.template, &circuit, &words, &public));
	}

	#[test]
	#[should_panic(expected = "a node of other nodes")]
	fn a_node_of_other_nodes() {
		let (nodes, other) = (Nodes::new(small(), 4, 2, 0), Nodes::new(small(), 4, 2, 0));
		let mut proof = other.shaped();
		Proving::new(&other).prove(&stating_only(&nodes, &Said::default()), &mut proof);
	}

	#[test]
	#[should_panic(expected = "what's shown isn't of this kind of node")]
	fn shown_to_another_kind() {
		let nodes = Nodes::new(small(), 4, 2, 0);
		let mut made = stating_only(&nodes, &Said::default());
		let (circuit, template) = (circuit(), small());
		let (words, stated) = leaf(&circuit, 1, 2);
		let proof = proven(&template, &circuit, &words, &stated);
		let said = [Stated {
			circuit: &circuit,
			rows: 2,
			public: &stated,
		}];
		let _ = made.wrapped(&said, &proof, &[0; 32]);
	}

	/// A join of nodes as small as nodes go, of a set they're in, with
	/// proofs of the two of them stating what `said` gives: which `children`
	/// are, and `nodes` joins.
	struct Joining {
		nodes: Nodes,
		children: Nodes,
		name: Hash,
		set: Set,
	}

	impl Joining {
		fn new() -> Self {
			let (nodes, children) = (Nodes::new(small(), 18, 11, 2), Nodes::new(small(), 4, 2, 0));
			let name = stating_only(&children, &Said::default()).name();
			let set = Set::new(2, &[[5; 32], name]);
			Self {
				nodes,
				children,
				name,
				set,
			}
		}

		/// What's stated of a run from `begin` to `end`, of the set.
		fn said(&self, begin: u8, end: u8) -> Said {
			Said {
				set: self.set.root(),
				begin: at(begin),
				end: at(end),
			}
		}

		/// A proof of a child that states `said`.
		fn prove(&self, said: &Said) -> Proof {
			let mut proof = self.children.shaped();
			let node = stating_only(&self.children, said);
			Proving::new(&self.children).prove(&node, &mut proof);
			proof
		}

		/// The child of the proof `proof`, said to state `said`.
		fn child<'a>(&self, proof: &'a Proof, said: &Said) -> Child<'a> {
			Child {
				proof,
				name: self.name,
				begin: said.begin,
				end: said.end,
			}
		}
	}

	#[test]
	fn a_join() {
		// A join of two nodes, the first of which ends where the second
		// begins: tables that hold and state the set, the first's beginning
		// and the second's end.
		let joining = Joining::new();
		let (first, second) = (joining.said(1, 2), joining.said(2, 3));
		let proofs = [joining.prove(&first), joining.prove(&second)];
		let mut join = joining.nodes.join([&joining.children; 2]);
		let both = [
			joining.child(&proofs[0], &first),
			joining.child(&proofs[1], &second),
		];
		let n = allocations_during(|| join.joined(&joining.set, &both).unwrap());
		assert_eq!(n, 0);
		assert_eq!(join.compiled().stated(), joining.said(1, 3).hash());
		// That its rows hold is for the slow tests: their checks take long
		// at a join's size.
		// A name that isn't in the set: seen as the check runs.
		let unnamed = [
			both[0],
			Child {
				name: [6; 32],
				..both[1]
			},
		];
		assert!(join.joined(&joining.set, &unnamed).is_none());
		// A proof that isn't one: seen as the check runs.
		let mut spoiled = proofs[1].clone();
		spoiled.parts[0].sums[0] += F::ONE;
		let both = [both[0], joining.child(&spoiled, &second)];
		assert!(join.joined(&joining.set, &both).is_none());
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_a_join_holds() {
		// A join's rows hold: and what isn't as a join takes it leaves rows
		// that don't hold, if it isn't seen as the check runs.
		let joining = Joining::new();
		let (first, second) = (joining.said(1, 2), joining.said(2, 3));
		let proofs = [joining.prove(&first), joining.prove(&second)];
		let mut join = joining.nodes.join([&joining.children; 2]);
		let both = [
			joining.child(&proofs[0], &first),
			joining.child(&proofs[1], &second),
		];
		join.joined(&joining.set, &both).unwrap();
		assert!(holds(&join));
		let mut refused = |said: Said, proven: &Said| {
			let proof = joining.prove(proven);
			let both = [
				joining.child(&proofs[0], &first),
				joining.child(&proof, &said),
			];
			assert!(
				join.joined(&joining.set, &both)
					.is_none_or(|_| !holds(&join))
			);
		};
		// Nodes that don't meet.
		refused(joining.said(4, 5), &joining.said(4, 5));
		// A node said to be other than its proof is of.
		refused(joining.said(2, 4), &second);
		// A node of another set.
		let other = Said {
			set: Set::new(2, &[joining.name]).root(),
			..second
		};
		refused(other, &other);
	}

	#[test]
	fn a_step() {
		// A step from a node by a leaf that begins where the node ends:
		// tables that state the set, the node's beginning and the leaf's end.
		// From a node as small as nodes go.
		let joining = Joining::new();
		let (circuit, template) = (circuit(), small());
		let shape = [Stated {
			circuit: &circuit,
			rows: 2,
			public: &[0; 2 * WORDS],
		}];
		let mut step = joining
			.nodes
			.step(kind(&shape, &template), &joining.children);
		let said = joining.said(1, 2);
		let proof = joining.prove(&said);
		let (words, stated) = leaf(&circuit, 2, 3);
		let leafs = proven(&template, &circuit, &words, &stated);
		let leaf_said = [Stated {
			public: &stated,
			..shape[0]
		}];
		let child = joining.child(&proof, &said);
		let n = allocations_during(|| {
			step.stepped(&joining.set, &child, &leaf_said, &leafs)
				.unwrap()
		});
		assert_eq!(n, 0);
		assert_eq!(step.compiled().stated(), joining.said(1, 3).hash());
		// A name that isn't in the set: seen as the check runs.
		let unnamed = Child {
			name: [6; 32],
			..child
		};
		assert!(
			step.stepped(&joining.set, &unnamed, &leaf_said, &leafs)
				.is_none()
		);
		// A leaf's proof that isn't one: seen as the check runs.
		let mut spoiled = leafs.clone();
		spoiled.parts[0].sums[0] += F::ONE;
		assert!(
			step.stepped(&joining.set, &child, &leaf_said, &spoiled)
				.is_none()
		);
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_a_step_holds() {
		// A step's rows hold: and a leaf that doesn't begin where the node
		// ends leaves rows that don't, if it isn't seen as the check runs.
		let joining = Joining::new();
		let (circuit, template) = (circuit(), small());
		let shape = [Stated {
			circuit: &circuit,
			rows: 2,
			public: &[0; 2 * WORDS],
		}];
		let mut step = joining
			.nodes
			.step(kind(&shape, &template), &joining.children);
		let said = joining.said(1, 2);
		let proof = joining.prove(&said);
		let child = joining.child(&proof, &said);
		let mut stepped = |begin| {
			let (words, stated) = leaf(&circuit, begin, 3);
			let leafs = proven(&template, &circuit, &words, &stated);
			let leaf_said = [Stated {
				public: &stated,
				..shape[0]
			}];
			step.stepped(&joining.set, &child, &leaf_said, &leafs)
				.is_some_and(|_| holds(&step))
		};
		assert!(stepped(2));
		assert!(!stepped(4));
		// The step's name goes by the kind of leaf, and the kind of node it's
		// from: and is no join's.
		let join = joining.nodes.join([&joining.children; 2]);
		assert_ne!(step.name(), join.name());
		let wider = [Stated {
			rows: 3,
			..shape[0]
		}];
		let other = joining
			.nodes
			.step(kind(&wider, &template), &joining.children);
		assert_ne!(step.name(), other.name());
	}

	#[test]
	fn a_tie() {
		// A tie of a node to a leaf that says what the node's run comes to: tables
		// that state the set, and where the leaf begins and ends.
		let joining = Joining::new();
		let (circuit, template) = (circuit_of(2), small());
		let shape = [Stated {
			circuit: &circuit,
			rows: 2,
			public: &[0; 4 * WORDS],
		}];
		let mut tie = joining
			.nodes
			.tie(kind(&shape, &template), &joining.children);
		let said = joining.said(1, 2);
		let proof = joining.prove(&said);
		let (words, stated) = leaf_of(&circuit, &[5, 6, 1, 2]);
		let leafs = proven(&template, &circuit, &words, &stated);
		let leaf_said = [Stated {
			public: &stated,
			..shape[0]
		}];
		let child = joining.child(&proof, &said);
		let n = allocations_during(|| {
			tie.tied(&joining.set, &child, &leaf_said, &leafs).unwrap();
		});
		assert_eq!(n, 0);
		assert_eq!(tie.compiled().stated(), joining.said(5, 6).hash());
		// A name that isn't in the set, or a leaf's proof that isn't one: seen as
		// the check runs.
		let unnamed = Child {
			name: [6; 32],
			..child
		};
		let refused = tie.tied(&joining.set, &unnamed, &leaf_said, &leafs);
		assert!(refused.is_none());
		let mut spoiled = leafs.clone();
		spoiled.parts[0].sums[0] += F::ONE;
		let refused = tie.tied(&joining.set, &child, &leaf_said, &spoiled);
		assert!(refused.is_none());
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_a_tie_holds() {
		// A tie's rows hold: and a leaf that's of another run than the node, from
		// where it begins to where it ends, leaves rows that don't, if it isn't
		// seen as the check runs.
		let joining = Joining::new();
		let (circuit, template) = (circuit_of(2), small());
		let shape = [Stated {
			circuit: &circuit,
			rows: 2,
			public: &[0; 4 * WORDS],
		}];
		let mut tie = joining
			.nodes
			.tie(kind(&shape, &template), &joining.children);
		let said = joining.said(1, 2);
		let proof = joining.prove(&said);
		let child = joining.child(&proof, &said);
		let mut tied = |places: [u8; 4]| {
			let (words, stated) = leaf_of(&circuit, &places);
			let leafs = proven(&template, &circuit, &words, &stated);
			let leaf_said = [Stated {
				public: &stated,
				..shape[0]
			}];
			tie.tied(&joining.set, &child, &leaf_said, &leafs)
				.is_some_and(|_| holds(&tie))
		};
		assert!(tied([5, 6, 1, 2]));
		for other in [[5, 6, 4, 2], [5, 6, 1, 4], [1, 2, 5, 6], [5, 6, 2, 1]] {
			assert!(!tied(other), "{other:?}");
		}
		// Its name is no join's.
		let join = joining.nodes.join([&joining.children; 2]);
		assert_ne!(tie.name(), join.name());
	}

	/// The nodes of the tests of joins: of a size a join of two such goes
	/// in, and so of two of the smaller.
	#[cfg(not(coverage))]
	fn nodes() -> Nodes {
		Nodes::new(small(), 18, 12, 2)
	}

	#[test]
	fn the_join_from_its_shape() {
		// The join's tables, from the shapes of two nodes alone: they go in a
		// node. Of nodes as small as nodes go, which check nothing: what a
		// check takes is nearly all the verifier's arithmetic, whatever the
		// size.
		let (nodes, children) = (Nodes::new(small(), 18, 11, 2), Nodes::new(small(), 4, 2, 0));
		let (made, checking, siblings) = nodes.laid(Kind::Join([&children, &children]));
		assert_eq!(made.log_rows(), (18, 11));
		assert_eq!((checking.len(), siblings.capacity()), (2, 2));
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_the_join_from_its_shape() {
		// Of two of its own size.
		let nodes = nodes();
		let (made, ..) = nodes.laid(Kind::Join([&nodes, &nodes]));
		assert_eq!(made.log_rows(), (18, 12));
		assert_eq!(made.used(), JOIN, "what a join takes has changed");
	}

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_nodes_at_full_size() {
		// What a wrap and a step of a small block take, and a join, at the
		// main network's level and the chain's size of node: counted from
		// shapes alone. The block: two inputs, three outputs and the reward.
		// Each goes in a node of that size.
		use crate::block_proof::{self, Circuits, Room};
		let network = crate::network::MAIN;
		let circuits = Circuits::new(&network, crate::work::Params::MAIN);
		let room = Room {
			transactions: 2,
			signers: 1,
			inputs: 2,
			outputs: 4,
			signatures: 1,
			..Room::NONE
		};
		let most = block_proof::Proving::with_room(&network, &circuits, room).most();
		let nothing = [0; 2 * WORDS];
		let root = block_proof::Leaf::Root;
		let stated: Vec<Stated> = (circuits.of(root).zip(most).enumerate())
			.map(|(at, (circuit, rows))| Stated {
				circuit,
				rows,
				public: if at == block_proof::table::ROOT {
					&nothing
				} else {
					&[]
				},
			})
			.collect();
		let template = Params::proven(0, 2, 124);
		let leaf = Leaf {
			template: &template,
			stated: &stated,
			programs: Some([0; 32]),
			state: Transcript::new(b"block").state(),
		};
		let nodes = Nodes::new(template, 19, 16, 5);
		let kinds = [
			Kind::Wrap(leaf),
			Kind::Step(leaf, &nodes),
			Kind::Join([&nodes; 2]),
		];
		let used = kinds.map(|kind| {
			let (laid, ..) = nodes.laid(kind);
			(laid.used(), laid.operations())
		});
		for (name, (used, operations)) in ["wrap", "step", "join"].iter().zip(used) {
			println!(
				"{name}: {} of the machine ({operations} operations), {} of hashing",
				used.0, used.1
			);
		}
		assert_eq!(
			used.map(|(used, _)| used),
			FULL,
			"what a node takes has changed"
		);
	}

	/// How many rows of the machine and of the hash table a wrap, a step and
	/// a join take at full size: of `2^19` and `2^16`.
	#[cfg(not(coverage))]
	const FULL: [(usize, usize); 3] = [(315_119, 19_679), (506_647, 37_519), (383_062, 35_682)];

	#[test]
	#[ignore = "slow: has its own CI job"]
	#[cfg(not(coverage))]
	fn slow_nodes_of_every_leaf() {
		// A node by each kind of leaf of a block, at the main network's level and
		// rooms: a step by the root's, a wrap of each ahead, and a tie by each of
		// the state's. Each goes in a node of the chain's size.
		use crate::block_proof::{Circuits, Leaf as Of, ROOMS};
		let network = crate::network::MAIN;
		let circuits = Circuits::new(&network, crate::work::Params::MAIN);
		let template = Params::proven(0, 2, 124);
		let nodes = Nodes::new(template, 19, 16, 5);
		let nothing = [0; 4 * WORDS];
		let used = |of: Of| {
			let most = ROOMS.most_of(&circuits, of);
			let public = match of {
				Of::State(_) => &nothing[..],
				_ => &nothing[..2 * WORDS],
			};
			let stated: Vec<Stated> = (circuits.of(of).zip(most).enumerate())
				.map(|(at, (circuit, rows))| Stated {
					circuit,
					rows,
					public: if at == 0 { public } else { &[] },
				})
				.collect();
			let leaf = Leaf {
				template: &template,
				stated: &stated,
				programs: (of == Of::Root).then_some([0; 32]),
				state: Transcript::new(b"block").state(),
			};
			let (laid, ..) = nodes.laid(match of {
				Of::Root => Kind::Step(leaf, &nodes),
				Of::Ahead(_) | Of::AheadPolicies(_) => Kind::Wrap(leaf),
				Of::State(_) => Kind::Tie(leaf, &nodes),
			});
			laid.used()
		};
		let leaves: Vec<Of> = ROOMS.leaves().collect();
		let used: Vec<(usize, usize)> = std::thread::scope(|scope| {
			let used = &used;
			let each: Vec<_> = (leaves.iter())
				.map(|of| scope.spawn(move || used(*of)))
				.collect();
			each.into_iter().map(|one| one.join().unwrap()).collect()
		});
		for (of, used) in leaves.iter().zip(&used) {
			println!("{of:?}: {} of the machine, {} of hashing", used.0, used.1);
		}
		assert!(used.iter().all(|used| used.0 < 1 << 19 && used.1 < 1 << 16));
		assert_eq!(used, NODES, "what a node takes has changed");
	}

	/// How many rows of the machine and of the hash table a node by each kind of
	/// leaf takes: a step by the root's, wraps of those ahead, and ties.
	#[cfg(not(coverage))]
	const NODES: [(usize, usize); 9] = [
		(517_444, 38_294),
		(304_582, 16_947),
		(319_813, 20_721),
		(298_125, 16_572),
		(323_296, 17_053),
		(334_772, 20_004),
		(432_381, 32_672),
		(448_068, 36_369),
		(452_586, 37_274),
	];

	/// How many rows of the machine and of the hash table a join of two of
	/// the tests' nodes takes.
	#[cfg(not(coverage))]
	const JOIN: (usize, usize) = (192_646, 3_788);
}
