//! A block that our own miner can't make, made as a pool will make its own:
//! with the main network's circuits, sizes and security, and taken by what
//! every node takes a block by.
//!
//! Our miner is for small blocks: it proves a part after another, once it has
//! the block. A pool can't do with that. So the network has to take blocks whose
//! transactions were proven before anybody knew the block (`docs/proof.md`,
//! "Proving transactions before the block is known"), and adding it after launch
//! would be a fork. There's no pool in this repository to need it, so this is
//! what does: were it lost, or a circuit's name left out of the ones nodes know,
//! this fails.
//!
//! It's from outside the crate, by what's public in it, as a pool's software
//! will be:
//!
//! 1. **As payments come,** they're proven, 64 to a part, with the lowest levels
//!    of the state climbed from the coins they spend. The parts are joined.
//! 2. **Another miner's block comes.** It has one of the payments, and spends a
//!    coin next to what another spends.
//! 3. **The pool's block is made:** its header and its work, with nothing proven
//!    of it yet. Then the final step: the first part, and a state part that does
//!    all that was proven before but the payment that's gone.
//! 4. **A node takes it,** and our own miner mines the next one.
//!
//! The block is about the least that is of all that: 127 payments, where our
//! miner makes up to 79 unless told otherwise, and a state part of a size it
//! doesn't have. Slow, so ignored; CI has a job for it. To run it:
//!
//! ```text
//! cargo test --release --test pool -- --ignored --nocapture
//! ```
//!
//! What it measures is in lines `POOL <what>: <value>`. No time fails it.

use std::collections::VecDeque;
use std::fs::{self, File};
use std::path::PathBuf;
use std::thread;
use std::time::Instant;
use tabminer::ahead::Ahead;
use tabminer::block_bytes::MOST;
use tabminer::block_check::{Rules, Tip, check};
use tabminer::block_proof::{
	AHEAD_ROOMS, Circuits, Leaves, OUR_ROOMS, Proving, ROOMS, Rooms, STATE_ROOMS, Ways,
};
use tabminer::chained::{Chain, Chained, Chaining, Checking, MAIN as NAMES, OURS, main_nodes};
use tabminer::coins::new_coins;
use tabminer::config::NodeConfig;
use tabminer::domain::Hash;
use tabminer::genesis::{Genesis, genesis};
use tabminer::header::Header;
use tabminer::list::Entry;
use tabminer::logic::{Change, Named, Of};
use tabminer::mine::{Making, Miner, Paths, Provers, search};
use tabminer::name::Record;
use tabminer::network::MAIN;
use tabminer::par;
use tabminer::reach::{Reach, Trees};
use tabminer::shared::LEVELS;
use tabminer::slots::Slot;
use tabminer::sphincs::SecretKey;
use tabminer::state::{self, MAX_CHANGES, State};
use tabminer::target::{Schedule, Target};
use tabminer::transaction::{Address, Draft, Input, Signed, Transaction, output};

/// The rooms of the pool: the first part, as every block has; one of the parts
/// ahead; and the second of the state's, which our own miner hasn't.
const POOLS: Rooms<'static> = Rooms {
	root: ROOMS.root,
	ahead: AHEAD_ROOMS.split_at(1).0,
	state: STATE_ROOMS.split_at(1).1.split_at(1).0,
};
/// Of those, what proves payments as they come: it has no room for the state's
/// parts, or it would go on to do each list as soon as it has it, as our miner
/// does. And what proves the rest, once there's a block.
const BEFORE: Rooms<'static> = Rooms {
	root: None,
	state: &[],
	..POOLS
};
const AFTER: Rooms<'static> = Rooms {
	ahead: &[],
	..POOLS
};
/// The names of its nodes, of those the network has: the first part's wrap and
/// step, the part ahead's wrap, the state part's tie, and the join.
const POOLS_NAMES: [Hash; 5] = [NAMES[0], NAMES[1], NAMES[2], TIE, NAMES[10]];
const TIE: Hash = NAMES[8];

/// Two parts of payments, each spending two coins and making two.
const PAYMENTS: usize = 2 * AHEAD_ROOMS[0].transactions;
/// The coins there are at first, at every position from the first; and how far
/// apart the payments' are, with other people's between.
const COINS: u64 = 1 << 14;
const APART: u64 = COINS / (2 * PAYMENTS as u64);
/// How many levels the pool climbs from each: up to a node that has none of the
/// other payments' under it.
const CLIMBED: usize = APART.ilog2() as usize;
const EACH: u64 = 1_000;

/// The payment that's in the other miner's block; and the one that spends a coin
/// next to what the block spends too, so all that was climbed from it is of no
/// use.
const GONE: usize = 3;
const STALE: usize = 70;

fn report(what: &str, value: impl std::fmt::Display) {
	println!("POOL {what}: {value}");
}

fn secs(since: Instant) -> String {
	format!("{:.1} s", since.elapsed().as_secs_f64())
}

/// A directory of its own, removed after.
struct Dir(PathBuf);

impl Drop for Dir {
	fn drop(&mut self) {
		let _ = fs::remove_dir_all(&self.0);
	}
}

/// A node, as far as taking a block goes: its state on disk, the last header,
/// and what checks a chain's proof, by the network's names. It has nothing of
/// whoever made the block but its bytes.
struct Node<'n> {
	state: State<File>,
	rules: Rules,
	header: Header,
	times: Vec<u64>,
	checking: Checking<'n>,
	/// The chain's proof, as it came in the last block.
	chained: Chained,
	spent: Vec<u64>,
}

impl Node<'_> {
	/// Whether it takes the block of `bytes`: checked as the node checks any, and
	/// applied, which holds the state after it to the header's.
	fn takes(&mut self, bytes: &[u8]) -> bool {
		let tip = Tip {
			header: self.header,
			times: &self.times,
			next: self.state.next_position(),
		};
		let (checking, chained) = (&mut self.checking, &mut self.chained);
		let proof =
			|proof: &[u8], begin: &Hash, end: &Hash| checking.received(proof, begin, end, chained);
		let now = self.header.time + 600;
		let checked = check(&self.rules, &tip, now, bytes, &mut self.spent, proof);
		let Ok(checked) = checked else {
			return false;
		};
		self.state.apply(checked.change).unwrap();
		self.header = checked.header;
		self.times.push(self.header.time);
		true
	}
}

fn copy(of: &Chained) -> Chained {
	Chained {
		name: of.name,
		said: of.said,
		proof: of.proof.clone(),
	}
}

/// What a block after `header` holds of its miner's, who is paid at `to`.
fn making(header: &Header, to: &Address) -> Making {
	Making {
		to: *to,
		memo: [0; 16],
		time: header.time + 600,
		aux: [0; 32],
	}
}

/// The state, as the pool's prover asks for it: before a block, for what's proven
/// ahead; and as the changes of a state part leave it, whose paths were read.
struct Asked<'a> {
	state: &'a State<File>,
	paths: Paths,
}

impl Ways for Asked<'_> {
	fn output(&mut self, change: &Change) -> [Hash; LEVELS] {
		self.paths.next(change).0
	}

	fn named(&mut self, named: &Named, path: &mut [Hash]) {
		// (The block's own slot, and nothing else: no payment has a name.)
		assert!(named.of == Of::Slots, "a name");
		let slot = u32::try_from(named.place).unwrap();
		path.copy_from_slice(&self.state.slot_path(slot).unwrap());
	}

	fn record(&mut self, _: u128) -> Option<Record> {
		None
	}

	fn slot(&mut self, slot: u32) -> Option<Slot> {
		self.state.slot(slot).unwrap()
	}

	fn climb(&mut self, position: u64, path: &mut [Hash; LEVELS]) -> usize {
		*path = self.state.path(position).unwrap();
		CLIMBED
	}
}

/// What the pool has of some payments, proven with no block in mind: how far
/// their run had come before them and has with them, what they do, and the proof.
struct Run {
	from: Ahead,
	to: Ahead,
	entries: Vec<Entry>,
	proof: Chained,
}

/// Of each entry of `entries`, the number of the transaction that it's of: which
/// begins after the end of the one before.
fn numbered(entries: &[Entry]) -> Vec<usize> {
	let mut number = 0;
	let mut ended = false;
	let mut begun = false;
	let each = entries.iter().map(|entry| {
		let ends = matches!(entry, Entry::End { .. });
		if ended && !ends && begun {
			number += 1;
		}
		begun |= !ends;
		ended = ends;
		number
	});
	each.collect()
}

/// `drafts`, each signed with `key`, on all of the machine's cores.
fn signed(drafts: &mut [Draft], key: &SecretKey) {
	let threads = thread::available_parallelism().map_or(1, |cores| cores.get());
	thread::scope(|scope| {
		for some in drafts.chunks_mut(drafts.len().div_ceil(threads)) {
			scope.spawn(|| {
				some.iter_mut()
					.for_each(|draft| assert!(draft.sign(&MAIN, key)))
			});
		}
	});
}

fn verified(draft: &Draft) -> Signed<'_> {
	let read = Transaction::read(draft.as_bytes()).unwrap();
	read.verify(&MAIN).unwrap()
}

/// A block of `transactions` after `node`'s last, made as our own miner makes
/// one, and taken.
fn mined<'c>(
	node: &mut Node,
	transactions: &[Signed],
	(circuits, proving, chaining): (&'c Circuits, &mut Proving, &mut Chaining<'c>),
) {
	let begun = Instant::now();
	let tip = Tip {
		header: node.header,
		times: &node.times,
		next: node.state.next_position(),
	};
	let making = making(&node.header, &[9; 32]);
	let mut miner = Miner::new(MAIN, 16);
	let made = miner.header(&tip, &node.state, transactions, &making);
	let mut header = made.unwrap();
	assert!(search(&node.rules.work, &Target::MOST, &mut header, 0, 1));
	let mut chained = copy(&node.chained);
	let provers = Provers {
		circuits,
		proving,
		chaining,
	};
	(miner.prove((&tip, &node.state), transactions, provers, &mut chained)).unwrap();
	let mut bytes = Vec::with_capacity(MOST);
	miner.write(&header, &chained, &mut bytes);
	assert!(node.takes(&bytes));
	report("a block of our own miner's", secs(begun));
}

#[test]
#[ignore = "slow: has its own CI job"]
fn a_block_that_only_a_pool_can_make() {
	let dir = Dir(std::env::temp_dir().join(format!("tabminer-{}-pool", std::process::id())));
	fs::create_dir_all(&dir.0).unwrap();
	let begun = Instant::now();
	report("threads", par::start_all() + 1);

	// The chain begins with everybody's coins, and the main network's work.
	let key: SecretKey = SecretKey::from_seeds([1; 16], [3; 16], [5; 16]);
	let ours = key.public_key().to_bytes();
	let theirs = [9; 32];
	let coin = output(&ours, EACH, &[0; 16]);
	let path = dir.0.join("state.dat");
	state::create(&path).unwrap();
	let mut state = state::open(&path).unwrap();
	state.fill(COINS, |at| at, |_| coin).unwrap();
	let network = Genesis {
		schedule: Schedule::main(Target::MOST, Target::MOST),
		next: state.next_position(),
		state: state.hash(),
		..genesis()
	};
	let first = network.first();
	let nodes = main_nodes();
	let mut node = Node {
		state,
		rules: network.rules(),
		header: first,
		times: vec![first.time],
		checking: Checking::new(&nodes, &NAMES),
		chained: Chained::of(&nodes),
		spent: Vec::with_capacity(MAX_CHANGES),
	};

	let circuits = Circuits::new(&MAIN, network.work);
	let chain = Chain::of_blocks(main_nodes(), &circuits, &POOLS);
	let mut chaining = Chaining::new(&chain, &NAMES, &POOLS_NAMES);

	// The payments, and one more, of the coin next to the first that one of them
	// spends.
	let pays = |from: &[u64], to: &[(Address, u64)]| {
		let from: Vec<_> = from
			.iter()
			.map(|at| (ours, Input::of(*at, &coin)))
			.collect();
		let to: Vec<_> = to
			.iter()
			.map(|(to, value)| output(to, *value, &[0; 16]))
			.collect();
		Draft::new(&from, &to).unwrap()
	};
	let mut drafts: Vec<Draft> = (0..PAYMENTS as u64)
		.map(|at| {
			let coins = [2 * at * APART, (2 * at + 1) * APART];
			pays(&coins, &[(theirs, 1_500), (ours, 2 * EACH - 1_500)])
		})
		.collect();
	drafts.push(pays(&[2 * STALE as u64 * APART + 1], &[(theirs, EACH)]));
	signed(&mut drafts, &key);
	let all: Vec<Signed> = drafts.iter().map(verified).collect();
	let (payments, beside) = all.split_at(PAYMENTS);
	report("ready", secs(begun));

	// 1. The pool proves the payments as they come. It has no block for them: only
	// the height and the position that any later one has at the least.
	let begun = Instant::now();
	let mut proving = Proving::with_rooms(&MAIN, &circuits, &BEFORE);
	let mut runs: VecDeque<Run> = VecDeque::new();
	let mut came = Ahead::begin(node.header.height + 1, node.state.next_position());
	let mut asked = Asked {
		state: &node.state,
		paths: Paths::new(0),
	};
	let mut take = |proving: &mut Proving| {
		let from = came;
		came = *proving.run();
		let entries = proving.listed().to_vec();
		let mut proof = chaining.chained();
		let tables = proving.tables(&circuits);
		chaining.wrap(&tables, &mut proof).unwrap();
		runs.push_back(Run {
			from,
			to: came,
			entries,
			proof,
		});
	};
	proving.begin_ahead(&Ahead::begin(
		node.header.height + 1,
		node.state.next_position(),
	));
	for payment in payments {
		proving.transaction(payment, &mut asked, &mut take).unwrap();
	}
	proving.end_ahead().unwrap();
	take(&mut proving);
	drop(proving);
	assert_eq!(runs.len(), 2);
	report("two parts of payments, before any block", secs(begun));
	let begun = Instant::now();
	let mut run = runs.pop_front().unwrap();
	for next in runs {
		assert_eq!(run.to, next.from);
		chaining.join(&mut run.proof, &next.proof).unwrap();
		run.to = next.to;
		run.entries.extend(next.entries);
	}
	report("joined, before any block", secs(begun));
	let climbs = |entry: &&Entry| matches!(entry, Entry::Spent { climbed: Some(climbed), .. } if climbed.levels as usize == CLIMBED);
	assert_eq!(run.entries.iter().filter(climbs).count(), 2 * PAYMENTS);

	// 2. Another miner's block comes, made as our own miner makes one.
	let mut proving = Proving::with_rooms(&MAIN, &circuits, &AFTER);
	let others = [all[GONE], beside[0]];
	mined(&mut node, &others, (&circuits, &mut proving, &mut chaining));
	assert_eq!(node.state.get(2 * GONE as u64 * APART).unwrap(), None);

	// 3. The pool's own block: all that was proven, but the payment that's gone.
	let kept: Vec<Signed> = (payments.iter().enumerate())
		.filter_map(|(at, payment)| (at != GONE).then_some(*payment))
		.collect();
	// It's one our own miner doesn't make.
	let mut leaves = Leaves::new(&OUR_ROOMS);
	kept.iter()
		.for_each(|signed| leaves.add(&signed.transaction()));
	assert!(leaves.count() > NodeConfig::DEFAULT_MINE_LEAVES);
	assert!(!OURS.contains(&TIE));
	// The template, and its work, before anything of the block is proven.
	let mut miner = Miner::new(MAIN, 4 * PAYMENTS + 2);
	let (tip, times) = (node.header, node.times.clone());
	let next = node.state.next_position();
	let making = making(&tip, &ours);
	let at = Tip {
		header: tip,
		times: &times,
		next,
	};
	let mut header = miner.header(&at, &node.state, &kept, &making).unwrap();
	assert!(search(&network.work, &Target::MOST, &mut header, 0, 1));

	// The final step: the first part, of the header before and none of the payments;
	let begun = Instant::now();
	let left = new_coins(header.height).unwrap();
	let reward = output(&making.to, left, &making.memo);
	let numbers = numbered(&run.entries);
	assert_eq!(numbers.last(), Some(&(PAYMENTS - 1)));
	let mut makes = next..;
	let mut changed: Vec<u64> = (run.entries.iter().zip(&numbers))
		.filter(|(_, number)| **number != GONE)
		.filter_map(|(entry, _)| match entry {
			Entry::Spent { position, .. } => Some(*position),
			Entry::Made { .. } => makes.next(),
			_ => None,
		})
		.collect();
	changed.extend(makes.next());
	assert_eq!(changed.len(), 4 * kept.len() + 1);
	let mut asked = Asked {
		state: &node.state,
		paths: Paths::new(changed.len()),
	};
	asked.paths.read(&node.state, changed.into_iter()).unwrap();
	let came = Reach {
		height: tip.height,
		next,
		state: tip.state,
		tip: tip.before,
	};
	let [outputs, names, slots] = node.state.roots();
	let trees = Trees::of(&outputs, &names, &slots);
	proving.begin(&came, &tip, &trees, &mut asked).unwrap();
	let (within, during) = proving.end_root();
	let mut chained = copy(&node.chained);
	chaining
		.step(&proving.tables(&circuits), &mut chained)
		.unwrap();
	report("the final step's first part", secs(begun));
	let part = Instant::now();
	// the state part, which does what the payments' proof lists, tied to it;
	proving.begin_state(0, &within, &during, &run.from);
	let mut last = None;
	for (entry, number) in run.entries.iter().zip(&numbers) {
		if *number == GONE && last != Some(GONE) {
			proving.leave_out();
		}
		last = Some(*number);
		proving.entry(entry, &mut asked).unwrap();
	}
	let ended = proving.end_state(&run.to, Some(&reward), true, &mut asked);
	let (within, _) = ended.unwrap();
	assert_eq!(
		(within.height, within.next),
		(header.height, next + 2 * kept.len() as u64 + 1)
	);
	assert_eq!(within.trees.state(), header.state);
	chaining
		.tie(&proving.tables(&circuits), &mut run.proof)
		.unwrap();
	assert_eq!(run.proof.name, Some(TIE));
	report("its state part", secs(part));
	let part = Instant::now();
	// and the two joined, which is the chain's proof with the block.
	chaining.join(&mut chained, &run.proof).unwrap();
	report("its join", secs(part));
	report("the final step", secs(begun));

	// 4. A node takes it, by its bytes alone. (Not with a bit of its proof another.)
	let mut bytes = Vec::with_capacity(MOST);
	miner.write(&header, &chained, &mut bytes);
	report(
		"the block",
		format!("{} payments, {} bytes", kept.len(), bytes.len()),
	);
	let mut false_one = bytes.clone();
	*false_one.last_mut().unwrap() ^= 1;
	assert!(!node.takes(&false_one));
	assert_eq!(node.header, tip);
	let begun = Instant::now();
	assert!(node.takes(&bytes));
	report(
		"checked and applied",
		format!("{:.1} ms", begun.elapsed().as_secs_f64() * 1e3),
	);
	assert_eq!((node.header, node.state.hash()), (header, header.state));
	// And our own miner goes on from it.
	mined(&mut node, &[], (&circuits, &mut proving, &mut chaining));
	assert_eq!(node.header.height, 3);
}
