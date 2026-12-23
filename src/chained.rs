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
//! # The set
//!
//! What a chain's proof may be a proof of: a wrap of each kind of leaf a
//! chain may begin with (the root's), and a step by each kind of leaf.
//! Their names are the set ([`Set`]) that every node of a chain's proof is
//! held to. Whoever takes a chain's proof has the set, and finds the proof
//! to be of a program in it, stating it, from where the chain begins to how
//! far the header they have says it has come.
//!
//! # Memory
//!
//! What a chain's proof is made with is made once: the kinds of leaves and
//! the nodes ([`Chain`]); each kind of node laid out with its name, and
//! room for proving every leaf and every node in, as much as the largest
//! wants ([`Chaining`]). After that, nothing allocates.

use crate::argument::{Proof, Stated, TABLES_MOST, commit_programs_of};
use crate::block_proof::{self, Circuits, Leaf as Of, table};
use crate::circuit::Table;
use crate::commit::Joiner;
use crate::domain::Hash;
use crate::node::{self, Child, Leaf, Node, Nodes, Said, Set, Verifying, digest};
#[cfg(test)]
use crate::reach::Reach;
use crate::transcript::Transcript;

/// How high the set of a chain's programs is: room for thirty-two.
pub const SET: usize = 5;

/// What the transcript of a leaf's proof begins from.
pub const LEAF: &[u8] = b"block";

/// How many words a leaf's public values are: where it begins and ends.
const WORDS: usize = 16;

/// Public values of nothing, for a leaf's shape.
const NOTHING: [u32; WORDS] = [0; WORDS];

/// A kind of leaf: what's said of its tables (of public values of nothing),
/// the commitment to their programs if any has one, and whether a chain may
/// begin with it.
pub struct Shape<'c> {
	pub stated: Vec<Stated<'c>>,
	pub programs: Option<Joiner>,
	pub begins: bool,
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
	/// that order; with the nodes `nodes`. A chain begins with the root's
	/// leaf, and with no part. Allocates: made once.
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
			let begins = of == Of::Root;
			let programs = [&circuits.text[..], &circuits.cache];
			let programs = begins.then(|| commit_programs_of(nodes.template(), &stated, &programs));
			Shape {
				stated,
				programs,
				begins,
			}
		};
		let shapes = rooms.leaves().map(shape).collect();
		Self { nodes, shapes }
	}
}

/// A chain's proof, with the leaves it has taken in: the name of the
/// program it's a proof of, what it states, and the proof.
pub struct Chained {
	/// The name: of none, before a chain's first leaf.
	pub name: Option<Hash>,
	pub said: Said,
	pub proof: Proof,
}

/// What makes and checks a chain's proofs: each kind of node laid out, the
/// set of their names, and room for proving. Made once.
pub struct Chaining<'p> {
	nodes: &'p Nodes,
	shapes: &'p [Shape<'p>],
	/// The kind of each leaf, as a node checks it.
	kinds: Vec<Leaf<'p>>,
	/// The name of each kind's wrap, if a chain begins with it.
	begins: Vec<Option<Hash>>,
	steps: Vec<Node<'p>>,
	set: Set,
	proving: node::Proving<'p>,
	verifying: Verifying<'p>,
	/// Room for the proof of a leaf of each kind.
	leaves: Vec<Proof>,
}

impl<'p> Chaining<'p> {
	/// The chain `chain`'s nodes laid out, and named: a wrap of each kind
	/// of leaf a chain begins with, and a step by each kind. Only the steps
	/// are kept laid out, as a chain is begun once: a wrap is laid out again
	/// then, and let go after ([`Chaining::take`]). Allocates: made once, and takes some
	/// time, as every node is laid out.
	pub fn new(chain: &'p Chain<'p>) -> Self {
		let nodes = &chain.nodes;
		let template = nodes.template();
		let kind = |shape: &'p Shape<'p>| Leaf {
			template,
			stated: &shape.stated,
			programs: shape.programs.as_ref().map(Joiner::root),
			state: Transcript::new(LEAF).state(),
		};
		let shapes = &chain.shapes[..];
		let kinds: Vec<Leaf> = shapes.iter().map(kind).collect();
		let wrap =
			|(shape, kind): (&Shape, &Leaf<'p>)| shape.begins.then(|| nodes.wrap(*kind).name());
		let begins: Vec<Option<Hash>> = shapes.iter().zip(&kinds).map(wrap).collect();
		let steps: Vec<Node> = kinds.iter().map(|kind| nodes.step(*kind, nodes)).collect();
		// Each kind's wrap, if it has one, and its step.
		let names = (begins.iter().zip(&steps))
			.flat_map(|(wrap, step)| wrap.iter().copied().chain([step.name()]));
		let names: Vec<Hash> = names.collect();
		let others: Vec<&[Stated]> = shapes.iter().map(|shape| &shape.stated[..]).collect();
		Self {
			nodes,
			shapes,
			kinds,
			begins,
			steps,
			set: Set::new(SET, &names),
			proving: node::Proving::with_room(nodes, &others),
			verifying: Verifying::new(nodes),
			leaves: (shapes.iter())
				.map(|shape| Proof::shaped(template, &shape.stated))
				.collect(),
		}
	}

	/// The set: the names of the programs a chain's proof may be of.
	pub fn set(&self) -> &Set {
		&self.set
	}

	/// The name of the wrap of a leaf of the kind `kind` (in the order the
	/// chain has them), and of the step by one.
	pub fn names(&self, kind: usize) -> (Option<Hash>, Hash) {
		(self.begins[kind], self.steps[kind].name())
	}

	/// Room for a chain's proof, of no leaf yet: one that begins a chain.
	/// Allocates: made once.
	pub fn chained(&self) -> Chained {
		Chained {
			name: None,
			said: Said::default(),
			proof: self.nodes.shaped(),
		}
	}

	/// Takes the leaf whose tables are `tables` (a block's, as
	/// [`block_proof::Proving::tables`] gives them, full or ended) into the
	/// chain's proof
	/// `chained`: the leaf is proven, and then a node that checks it, a wrap
	/// if `chained` is of no leaf yet and otherwise a step from it, into
	/// `chained`'s place. There's nothing, and `chained` is as it was, if a
	/// chain doesn't begin with a leaf of that kind, or a proof is seen not
	/// to be one as the node's check runs: what isn't as it should be, and
	/// isn't seen not to be, leaves a proof that isn't taken. Nothing
	/// allocates, but as a chain is begun: its wrap is laid out then, and
	/// let go after.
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
		let set = self.set.root();
		let public = stated[0].public;
		// A wrap, laid out for the chain's first leaf, and let go after.
		let mut laid = None;
		let (node, named, begin, checked) = match chained.name {
			None => {
				let named = self.begins[kind]?;
				let wrap = laid.insert(self.nodes.wrap(self.kinds[kind]));
				let checked = wrap.wrapped(stated, proof, &set);
				(wrap, named, digest(&public[..WORDS / 2]), checked)
			}
			Some(name) => {
				let child = Child {
					proof: &chained.proof,
					name,
					begin: chained.said.begin,
					end: chained.said.end,
				};
				let step = &mut self.steps[kind];
				let checked = step.stepped(&self.set, &child, stated, proof);
				let named = step.name();
				(step, named, chained.said.begin, checked)
			}
		};
		checked?;
		self.proving.prove(node, &mut chained.proof);
		let end = digest(&public[WORDS / 2..]);
		chained.name = Some(named);
		chained.said = Said { set, begin, end };
		Some(())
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

#[cfg(test)]
mod tests {
	use super::*;
	use crate::circuit::{Circuit, Concrete, Ctx, Symbolic};
	use crate::commit::Params;
	use crate::recursion::public;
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
	fn shape(circuit: &Circuit, rows: usize, begins: bool) -> Shape<'_> {
		let stated = vec![Stated {
			circuit,
			rows,
			public: &NOTHING,
		}];
		Shape {
			stated,
			programs: None,
			begins,
		}
	}

	#[test]
	#[cfg_attr(not(coverage), ignore = "slow: has its own CI job")]
	fn slow_the_kinds_of_a_block() {
		// A chain of blocks has a kind of leaf for the root's and for each
		// part's room, each at its most rows: and begins with the root's
		// alone, which alone has programs.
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
			assert_eq!(shape.begins, of == Of::Root);
			assert_eq!(shape.programs.is_some(), of == Of::Root);
		}
	}

	#[test]
	fn the_kind_of_a_leaf() {
		// Tables are of a kind when they're of its circuits and rows.
		let (circuit, other) = (circuit(), circuit());
		let shape = shape(&circuit, 2, true);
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
	#[cfg_attr(not(coverage), ignore = "slow: has its own CI job")]
	fn slow_a_chain_of_leaves() {
		// A chain of the tests' leaves: of two kinds, the first of which a
		// chain begins with. Its first leaf is wrapped, and each after is a
		// step from the proof before: which states where the chain began, and
		// how far it has come. In nodes of the least size that takes a step
		// from its own.
		crate::par::tests::started();
		let circuit = circuit();
		let shapes = vec![shape(&circuit, 2, true), shape(&circuit, 3, false)];
		let chain = Chain::new(Nodes::new(small(), 17, 11, SET), shapes);
		let mut chaining = Chaining::new(&chain);
		let (begins, first) = chaining.names(0);
		let (none, second) = chaining.names(1);
		let begins = begins.unwrap();
		assert_eq!(none, None);
		let names = [begins, first, second];
		assert!(names.iter().all(|name| chaining.set().has(name)));
		assert!(names[0] != names[1] && names[1] != names[2] && names[0] != names[2]);
		let leaves = [(2, 1, 2), (3, 2, 3), (2, 3, 4)]
			.map(|(rows, begin, end)| leaf(&circuit, rows, begin, end));
		let tables = leaves.each_ref().map(|(words, public)| Table {
			circuit: &circuit,
			words,
			program: &[],
			public,
		});
		let mut chained = chaining.chained();
		// A chain begins with no leaf of the second kind.
		assert!(chaining.take(&[tables[1]], &mut chained).is_none());
		assert_eq!(chained.name, None);
		assert!(!chaining.verify(&chained, &at(2), &at(3)));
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
		// A step by a leaf of the second kind, and by one of the first, with
		// nothing allocated.
		chaining.take(&[tables[1]], &mut chained).unwrap();
		assert_eq!((chained.name, chained.said), (Some(second), said(3)));
		let n = allocations_during(|| chaining.take(&[tables[2]], &mut chained).unwrap());
		assert_eq!(n, 0);
		assert_eq!((chained.name, chained.said), (Some(first), said(4)));
		assert!(chaining.verify(&chained, &at(1), &at(4)));
		assert!(!chaining.verify(&chained, &at(2), &at(4)));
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
		chained.name = Some(first);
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
		let mut chaining = Chaining::new(&chain);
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
			proving.begin(came, &header(came, &SMALL)).unwrap();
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
		assert_eq!(chained.name, Some(chaining.names(0).1));
		assert!(chaining.verify(&chained, &came.hash(), &last.hash()));
		assert!(!chaining.verify(&chained, &came.hash(), &after.hash()));
		assert!(!chaining.verify(&chained, &after.hash(), &last.hash()));
	}

	#[test]
	#[should_panic(expected = "a leaf of no kind the chain has")]
	#[cfg_attr(not(coverage), ignore = "slow: has its own CI job")]
	fn slow_a_leaf_of_no_kind() {
		let circuit = circuit();
		let chain = Chain::new(
			Nodes::new(small(), 17, 11, SET),
			vec![shape(&circuit, 2, true)],
		);
		let mut chaining = Chaining::new(&chain);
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
