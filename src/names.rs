//! The tree of names: every name registered, and its record, on the pages of
//! the state's file, as the outputs are (see `state_tree`, whose pages and
//! changes it shares).
//!
//! 127 levels ([`name::HEIGHT`]), a name at the place its hash says
//! ([`Name::place`]): the hash of nothing where no name is, and where one is,
//! the hash of its record. Two names whose hashes begin with the same 127
//! bits have one place, and the second can't be had: that's as likely as two
//! keys being one. The root of this tree is in the state a header names.
//!
//! # The commitments
//!
//! A block has one commitment at the most, so they're kept by the height of
//! their block, in [`name::SLOTS`] slots: a tree of its own, of 9 levels
//! ([`Slots`]), the slot of a commitment of height `h` being `h % SLOTS`.
//! Each holds the commitment and its height ([`Kept`]). The block at `h`
//! writes its slot, with its commitment or with nothing: what was there,
//! of `h - SLOTS`, is past its time, so it goes with nobody doing anything.
//! A reveal takes its commitment out.
//!
//! The names' part of the state is the hash of the two roots ([`digest`]).

use crate::domain::{self, Domain, Hash};
use crate::error::{Code, Error};
use crate::name::{self, RECORD, SLOTS};
use crate::state_tree::{RootOf, Shape, TreeOf};

/// A record as the tree holds it: its bytes ([`name::Record::to_bytes`]).
pub type Held = [u8; RECORD];

/// The shape of the tree of names.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Names;

impl Shape for Names {
	type Key = u128;
	type Value = Held;
	const HEIGHT: u32 = name::HEIGHT;
	const ZERO: Held = [0; RECORD];

	fn leaf(value: &Held) -> Hash {
		name::hash_of(value)
	}

	fn node(left: &Hash, right: &Hash) -> Hash {
		domain::hash(Domain::NamesNode, &[left, right])
	}

	fn missing(_: u128) -> Error {
		Error::new(Code::NameNotRegistered)
	}

	fn exists(_: u128) -> Error {
		Error::new(Code::NameTaken)
	}
}

/// What it takes to work with trees of names.
pub type NamesTree = TreeOf<Names>;
/// The root of a tree of names.
pub type NamesRoot = RootOf<Names>;

/// A commitment as its slot keeps it: the hash, and the height of its block
/// (four bytes, the lowest first).
pub type Kept = [u8; 36];

/// What a slot keeps of the commitment `commitment`, of the block at `height`.
pub fn kept(commitment: &Hash, height: u32) -> Kept {
	let mut kept = [0; 36];
	kept[..32].copy_from_slice(commitment);
	kept[32..].copy_from_slice(&height.to_le_bytes());
	kept
}

/// The commitment `kept` is, and the height of its block.
pub fn of_kept(kept: &Kept) -> (Hash, u32) {
	let (hash, height) = kept.split_at(32);
	(
		hash.try_into().unwrap(),
		u32::from_le_bytes(height.try_into().unwrap()),
	)
}

/// The shape of the tree of the commitments' slots.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Slots;

/// Levels of the tree of slots: enough for `SLOTS` of them.
pub const SLOTS_HEIGHT: u32 = u32::BITS - (SLOTS - 1).leading_zeros();
const _: () = assert!(SLOTS <= 1 << SLOTS_HEIGHT && SLOTS > 1 << (SLOTS_HEIGHT - 1));

impl Shape for Slots {
	type Key = u64;
	type Value = Kept;
	const HEIGHT: u32 = SLOTS_HEIGHT;
	const ZERO: Kept = [0; 36];

	fn leaf(value: &Kept) -> Hash {
		domain::hash(Domain::Slot, &[value])
	}

	fn node(left: &Hash, right: &Hash) -> Hash {
		domain::hash(Domain::SlotsNode, &[left, right])
	}

	fn missing(_: u64) -> Error {
		Error::new(Code::CommitmentMissing)
	}

	fn exists(_: u64) -> Error {
		Error::new(Code::CommitmentMissing)
	}
}

/// What it takes to work with trees of slots.
pub type SlotsTree = TreeOf<Slots>;
/// The root of a tree of slots.
pub type SlotsRoot = RootOf<Slots>;

/// The roots of an empty tree of names, and of slots.
pub fn empty_roots() -> [Hash; 2] {
	let empty = |levels: u32, node: Domain| {
		(0..levels).fold([0; 32], |below, _| domain::hash(node, &[&below, &below]))
	};
	[
		empty(name::HEIGHT, Domain::NamesNode),
		empty(SLOTS_HEIGHT, Domain::SlotsNode),
	]
}

/// The names' part of the state: of the roots of the names and the slots.
pub fn digest(names: &Hash, slots: &Hash) -> Hash {
	domain::hash(Domain::NamesState, &[names, slots])
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::name::{Name, Record};
	use crate::page_file::{self, PageFile, Transaction};
	use crate::state_tree::{Change, EditOf};
	use crate::test_support::temp_dir;
	use std::collections::BTreeMap;
	use std::fs::File;

	fn record(name: &str, owner: u8) -> Record {
		Record {
			name: Name::new(name).unwrap(),
			owner: [owner; 32],
			value: [2; 32],
			data: [3; 32],
		}
	}

	/// The tree's hash worked out from nothing: each place's hash, and the
	/// halves above, but only where something is.
	fn hash_of(model: &BTreeMap<u128, Held>, base: u128, height: u32) -> Hash {
		let tree = NamesTree::new();
		let end = base + (1u128 << height);
		let inside: Vec<_> = model.range(base..end).map(|(k, v)| (*k, *v)).collect();
		tree.records_hash(base, height, &inside)
	}

	#[test]
	fn names_are_registered_and_updated_in_their_tree() {
		let path = temp_dir("names-tree").join("state.dat");
		page_file::create(&path, b"TABSTATE").unwrap();
		let mut file: PageFile<File> = page_file::open(&path, b"TABSTATE").unwrap();
		let tree = NamesTree::new();
		let mut root = NamesRoot::default();
		let mut model = BTreeMap::new();
		let empty = tree.hash(&root);
		assert_eq!(empty, tree.empty(name::HEIGHT));
		// Many names, in a few blocks: enough for nodes.
		let names: Vec<String> = (0..3000).map(|i| format!("name_{i}")).collect();
		for chunk in names.chunks(700) {
			let mut adds: Vec<(u128, Held)> = (chunk.iter())
				.map(|n| (Name::new(n).unwrap().place(), record(n, 1).to_bytes()))
				.collect();
			adds.sort_by_key(|a| a.0);
			let values: Vec<Held> = adds.iter().map(|a| a.1).collect();
			let edits: Vec<EditOf<u128>> = (0..adds.len())
				.map(|i| EditOf {
					position: adds[i].0,
					change: Change::Add(i as u32),
				})
				.collect();
			let mut txn = file.begin().unwrap();
			let mut gone = |_: &mut Transaction<File>, _, _: &Held| Ok(());
			root = tree
				.update(&mut txn, &root, &edits, &values, &mut gone)
				.unwrap();
			txn.commit(&[]).unwrap();
			model.extend(adds);
		}
		assert_eq!(tree.hash(&root), hash_of(&model, 0, name::HEIGHT));
		let alice = Name::new("name_17").unwrap();
		let found = tree.get(&file, &root, alice.place()).unwrap();
		assert_eq!(found, Some(record("name_17", 1).to_bytes()));
		assert_eq!(
			tree.get(&file, &root, Name::new("bob").unwrap().place())
				.unwrap(),
			None
		);
		// An update replaces the record, and is told what it was.
		let new = record("name_17", 9);
		let edits = [EditOf {
			position: alice.place(),
			change: Change::Set(0),
		}];
		let mut txn = file.begin().unwrap();
		let mut was = Vec::new();
		let mut gone = |_: &mut Transaction<File>, at, held: &Held| {
			was.push((at, *held));
			Ok(())
		};
		root = tree
			.update(&mut txn, &root, &edits, &[new.to_bytes()], &mut gone)
			.unwrap();
		txn.commit(&[]).unwrap();
		assert_eq!(was, [(alice.place(), record("name_17", 1).to_bytes())]);
		model.insert(alice.place(), new.to_bytes());
		assert_eq!(tree.hash(&root), hash_of(&model, 0, name::HEIGHT));
		// The way up from a name comes to the root.
		let mut path = [[0; 32]; name::HEIGHT as usize];
		tree.path_into(&file, &root, alice.place(), &mut path)
			.unwrap();
		let mut hash = new.hash();
		for (height, beside) in path.iter().enumerate() {
			hash = match alice.place() >> height & 1 {
				0 => Names::node(&hash, beside),
				_ => Names::node(beside, &hash),
			};
		}
		assert_eq!(hash, tree.hash(&root));
		// A name taken can't be revealed again, and one not registered can't
		// be updated.
		let fails = |file: &mut PageFile<File>, change, at, code: Code| {
			let mut txn = file.begin().unwrap();
			let mut gone = |_: &mut Transaction<File>, _, _: &Held| Ok(());
			let edits = [EditOf {
				position: at,
				change,
			}];
			let values = [record("x", 1).to_bytes()];
			let made = tree.update(&mut txn, &root, &edits, &values, &mut gone);
			assert_eq!(*made.unwrap_err().code(), code);
		};
		fails(&mut file, Change::Add(0), alice.place(), Code::NameTaken);
		let bob = Name::new("bob").unwrap().place();
		fails(&mut file, Change::Set(0), bob, Code::NameNotRegistered);
		let mut check = file.check().unwrap();
		assert_eq!(tree.check(&file, &root, &mut check, true).unwrap(), 3000);
		check.finish().unwrap();
	}
}
