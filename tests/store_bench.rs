//! How long the chain's storage takes at the size of a chain that has run for
//! years. Slow, and needs a lot of disk, so ignored; CI has a job for it. To
//! run it:
//!
//! ```text
//! cargo test --release --test store_bench -- --ignored --nocapture
//! ```
//!
//! `TABMINER_BENCH_OUTPUTS` says how many unspent outputs there are: 2 million
//! if not set, and 180 million in CI, about as many as Bitcoin has. Each takes
//! about 70 bytes of disk, under `target/tmp`, removed after.
//! `TABMINER_BENCH_READERS` says how many threads read pages ahead (see
//! `read_ahead`); 0 is without.
//!
//! Every result is a line `BENCH <what>: <value>`. Times differ from machine
//! to machine and run to run, so none fails the test; what does is a state
//! that isn't right at the end.
//!
//! There's no state tree yet. `Tree` stands in for it: it reads and writes
//! the pages the tree would, but doesn't hash outputs into a state root or
//! keep an undo record. So these are times for the page file alone.
//!
//! It's not a unit test because those have smaller sizes compiled in.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};
use tabminer::error::Error;
use tabminer::page_file::{self, Check, PageFile, PageRef, Transaction};
use tabminer::read_ahead::ReadAhead;
use tabminer::space_map::Area;

const MAGIC: &[u8; 8] = b"TABBENCH";

/// What a block has room for besides its proof, in bytes.
const BLOCK: usize = 1_600_000;
const INPUT: usize = 6;
const OUTPUT: usize = 60;

/// An output in a leaf: which of the leaf's positions it's at, and itself.
const RECORD: usize = 1 + OUTPUT;
/// The most outputs in a leaf. The leaves made first have half to all of it.
const LEAF: usize = 64;
/// A node's children, and what it has for each: a reference and a hash.
const CHILDREN: usize = 16;
const CHILD: usize = 16 + 32;
/// Pages are read ahead for this many changes at a time. The more, the fewer
/// times a hard disk goes over the file, but the more of it the OS has to keep
/// in memory: 4 KB or so for each.
const BATCH: usize = 1 << 19;
/// Threads that read ahead, if `TABMINER_BENCH_READERS` doesn't say.
const READERS: usize = 16;
/// The pages a block reads and writes, for `hard_disk`.
#[derive(Default)]
struct Log {
	/// Read together, each lot once the one before is there.
	reads: Vec<Vec<PageRef>>,
	written: Vec<PageRef>,
}

thread_local! {
	/// Kept only while there's one here.
	static LOG: RefCell<Option<Log>> = const { RefCell::new(None) };
}

fn log(add: impl FnOnce(&mut Log)) {
	LOG.with_borrow_mut(|log| log.as_mut().map(add));
}

/// Writes a leaf, or a node at a higher level.
fn write(
	txn: &mut Transaction<'_, fs::File>,
	level: usize,
	contents: &[u8],
) -> Result<PageRef, Error> {
	let page = match level {
		0 => txn.write(contents)?,
		_ => txn.write_index(contents)?,
	};
	log(|log| log.written.push(page));
	Ok(page)
}

/// How many seconds an ordinary hard disk would take for these reads and
/// writes, with none of the file in memory: each lot of reads, then the blocks
/// written in part, then the writes. It's worked out, not measured: the disk
/// goes over the file once for each, passing over short gaps and seeking past
/// long ones.
fn hard_disk(log: &Log, file_end: u64) -> [f64; 3] {
	/// What OSes keep in memory.
	const BLOCK: u64 = 4096;
	/// Bytes a second, and the seconds to move and wait for the right spot.
	const RATE: f64 = 150e6;
	const SEEK: f64 = 0.008;
	let sweep = |blocks: &BTreeSet<u64>| {
		let mut time = 0.0;
		let mut at = 0;
		for block in blocks {
			let gap = (block - at) * BLOCK;
			time += (gap as f64 / RATE).min(SEEK) + BLOCK as f64 / RATE;
			at = block + 1;
		}
		time
	};
	let unit = page_file::UNIT as u64;
	let units = |page: &PageRef| {
		let start = page.offset() / unit;
		start..start + (page.len() as u64).div_ceil(unit)
	};
	let per_block = BLOCK / unit;
	let mut there = BTreeSet::new();
	let mut reads = 0.0;
	for lot in &log.reads {
		let blocks = lot.iter().flat_map(units).map(|unit| unit / per_block);
		let blocks: BTreeSet<u64> = blocks.filter(|b| !there.contains(b)).collect();
		reads += sweep(&blocks);
		there.extend(blocks);
	}
	let mut written: BTreeMap<u64, u64> = BTreeMap::new();
	for unit in log.written.iter().flat_map(units) {
		*written.entry(unit / per_block).or_default() += 1;
	}
	let in_part = written.iter().filter(|(block, units)| {
		**units < per_block && !there.contains(*block) && **block * BLOCK < file_end
	});
	let in_part = in_part.map(|(block, _)| *block).collect();
	[
		reads,
		sweep(&in_part),
		sweep(&written.into_keys().collect()),
	]
}

/// Which outputs a block spends.
#[derive(Clone, Copy)]
enum Spent {
	/// Any, however old, all as likely.
	Any,
	/// Mostly recent ones, as in real blocks: as many a day to ten days old as
	/// ten to a hundred days, and so on.
	Recent,
}

/// More than the levels of nodes there can be.
const MAX_LEVELS: usize = 16;

/// What it spends, how many outputs that is, and how many it adds.
type Block = (Spent, usize, usize);

/// Repeatable pseudo-random numbers (splitmix64).
struct Rng(u64);

impl Rng {
	fn below(&mut self, n: usize) -> usize {
		self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
		let mut z = self.0;
		z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
		z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
		((z ^ (z >> 31)) % n as u64) as usize
	}
}

type Node = [u8; CHILDREN * CHILD];

fn child(node: &Node, i: usize) -> Option<PageRef> {
	let bytes = node[i * CHILD..][..16].try_into().unwrap();
	let page = PageRef::from_bytes(bytes);
	(page.len() > 0).then_some(page)
}

fn set_child(node: &mut Node, i: usize, page: PageRef) {
	node[i * CHILD..][..16].copy_from_slice(&page.to_bytes());
}

/// Leaves by number, under nodes of 16 children.
struct Tree {
	root: PageRef,
	/// Levels of nodes above the leaves.
	levels: usize,
	leaves: usize,
}

/// Reads ahead what a batch of changes needs.
struct Warmer {
	ahead: ReadAhead,
	/// The nodes of one level, and of the next, each with its first leaf.
	level: Vec<(PageRef, usize)>,
	next: Vec<(PageRef, usize)>,
	/// The pages to read of the next level, in the order they're in the file.
	fetch: Vec<PageRef>,
}

impl Warmer {
	fn new(path: &Path, readers: usize, most: usize) -> Self {
		let most = most.min(BATCH);
		Self {
			ahead: ReadAhead::start(path, readers).unwrap(),
			level: Vec::with_capacity(most),
			next: Vec::with_capacity(most),
			fetch: Vec::with_capacity(most),
		}
	}

	/// Has the pages at and below `page` that `edits` changes read, a level
	/// at a time: the nodes of each say where those of the next are.
	fn warm(
		&mut self,
		txn: &mut Transaction<'_, fs::File>,
		level: usize,
		page: PageRef,
		first: usize,
		edits: &[usize],
	) -> Result<(), Error> {
		self.level.clear();
		self.level.push((page, first));
		let mut node = [0; CHILDREN * CHILD];
		for level in (1..=level).rev() {
			let size = CHILDREN.pow(level as u32 - 1);
			let mut edits = edits;
			self.next.clear();
			self.fetch.clear();
			for (page, first) in &self.level {
				txn.read(*page, &mut node)?;
				// Edits before this node are of leaves that aren't there yet.
				edits = &edits[edits.partition_point(|e| e < first)..];
				while let Some(next) = edits.first()
					&& (next - first) / size < CHILDREN
				{
					let i = (next - first) / size;
					let start = first + i * size;
					edits = &edits[edits.partition_point(|e| *e < start + size)..];
					if let Some(page) = child(&node, i) {
						self.fetch.push(page);
						if level > 1 {
							self.next.push((page, start));
						}
					}
				}
			}
			self.fetch.sort_unstable_by_key(PageRef::offset);
			log(|log| log.reads.push(self.fetch.clone()));
			self.ahead.fetch(&self.fetch);
			// About as many new pages are written, of the same sizes.
			let (area, len) = match level {
				1 => (Area::Main, LEAF * RECORD * 3 / 4),
				_ => (Area::Index, node.len()),
			};
			txn.read_space_ahead(&self.ahead, area, self.fetch.len(), len);
			std::mem::swap(&mut self.level, &mut self.next);
		}
		Ok(())
	}
}

impl Tree {
	/// Writes a tree of `outputs` outputs, in commits of about 1 GB.
	fn build(file: &mut PageFile<fs::File>, outputs: usize) -> Result<Self, Error> {
		let mut rng = Rng(1);
		let records = [7; LEAF * RECORD];
		// For each level, the node being filled, and its children so far.
		let mut open = [([0; CHILDREN * CHILD], 0); MAX_LEVELS];
		let mut txn = file.begin()?;
		let (mut made, mut leaves) = (0, 0);
		while made < outputs {
			let n = (LEAF / 2 + 1 + rng.below(LEAF / 2)).min(outputs - made);
			let mut page = txn.write(&records[..n * RECORD])?;
			made += n;
			leaves += 1;
			for (node, children) in &mut open {
				set_child(node, *children, page);
				*children += 1;
				if *children < CHILDREN {
					break;
				}
				page = txn.write_index(node)?;
				(*node, *children) = ([0; CHILDREN * CHILD], 0);
			}
			if leaves % 300_000 == 0 {
				txn.commit(b"")?;
				txn = file.begin()?;
			}
		}
		// The nodes not full yet, up to one that has all the others below it.
		// It has room for the leaves the blocks add.
		let mut below: Option<PageRef> = None;
		let mut level = 0;
		loop {
			let (node, children) = &mut open[level];
			if let Some(page) = below {
				set_child(node, *children, page);
				*children += 1;
			}
			level += 1;
			// (A node with nothing in it is left out.)
			if *children > 0 {
				below = Some(txn.write_index(node)?);
			}
			if CHILDREN.pow(level as u32) > leaves + 20_000 {
				break;
			}
		}
		let root = below.expect("there are outputs");
		txn.commit(&root.to_bytes())?;
		Ok(Self {
			root,
			levels: level,
			leaves,
		})
	}

	/// Spends `spends` outputs, adds `outputs` at the end, and
	/// commits. `edits` has room for them. Returns how long that took, and the
	/// commit alone.
	fn apply(
		&mut self,
		file: &mut PageFile<fs::File>,
		warmer: Option<&mut Warmer>,
		rng: &mut Rng,
		edits: &mut Vec<usize>,
		(spent, spends, outputs): Block,
	) -> Result<[Duration; 2], Error> {
		edits.clear();
		edits.extend((0..spends).map(|_| match spent {
			Spent::Any => rng.below(self.leaves),
			Spent::Recent => {
				let part = rng.below(1 << 32) as f64 / (1u64 << 32) as f64;
				let age = (self.leaves as f64).powf(part) as usize;
				self.leaves - age.clamp(1, self.leaves)
			}
		}));
		let end = self.leaves + outputs.div_ceil(LEAF);
		edits.extend(self.leaves..end);
		assert!(end <= CHILDREN.pow(self.levels as u32));

		// As the block's lists: in order already.
		edits.sort_unstable();
		let start = Instant::now();
		let mut txn = file.begin()?;
		let root = update(&mut txn, warmer, self.levels, Some(self.root), 0, edits)?;
		let committing = Instant::now();
		txn.commit(&root.to_bytes())?;
		let times = [start.elapsed(), committing.elapsed()];
		self.root = root;
		self.leaves = end;
		Ok(times)
	}
}

/// Rewrites the part of the tree at `page`, whose first leaf is `first`, with
/// one output less in a leaf for each time it's in `edits`. If there's no such
/// leaf, it's added. `warmer` is there until this part has been read ahead.
fn update(
	txn: &mut Transaction<'_, fs::File>,
	warmer: Option<&mut Warmer>,
	level: usize,
	page: Option<PageRef>,
	first: usize,
	edits: &[usize],
) -> Result<PageRef, Error> {
	if level == 0 {
		let mut leaf = [9; LEAF * RECORD];
		let mut len = leaf.len();
		if let Some(page) = page {
			txn.read(page, &mut leaf)?;
			// A leaf keeps its last output, so that none has to be removed.
			len = page.len().saturating_sub(edits.len() * RECORD).max(RECORD);
			txn.free(page)?;
		}
		return write(txn, 0, &leaf[..len]);
	}
	let mut warmer = warmer;
	if edits.len() <= BATCH
		&& let (Some(page), Some(warmer)) = (page, warmer.take())
	{
		warmer.warm(txn, level, page, first, edits)?;
	}
	let mut node = [0; CHILDREN * CHILD];
	if let Some(page) = page {
		txn.read(page, &mut node)?;
		txn.free(page)?;
	}
	let size = CHILDREN.pow(level as u32 - 1);
	let mut edits = edits;
	while let Some(next) = edits.first() {
		let i = (next - first) / size;
		let start = first + i * size;
		let (here, rest) = edits.split_at(edits.partition_point(|e| *e < start + size));
		let new = update(
			txn,
			warmer.as_deref_mut(),
			level - 1,
			child(&node, i),
			start,
			here,
		)?;
		set_child(&mut node, i, new);
		edits = rest;
	}
	write(txn, level, &node)
}

/// Marks everything at and below `page`; returns how many outputs there are.
fn walk(
	file: &PageFile<fs::File>,
	check: &mut Check<'_, fs::File>,
	level: usize,
	page: PageRef,
) -> Result<usize, Error> {
	check.mark(page)?;
	if level == 0 {
		return Ok(page.len() / RECORD);
	}
	let mut node = [0; CHILDREN * CHILD];
	file.read(page, &mut node)?;
	let mut outputs = 0;
	for page in (0..CHILDREN).filter_map(|i| child(&node, i)) {
		outputs += walk(file, check, level - 1, page)?;
	}
	Ok(outputs)
}

/// The file, removed at the end even if the test fails.
struct TestFile(PathBuf);

impl Drop for TestFile {
	fn drop(&mut self) {
		let _ = fs::remove_file(&self.0);
	}
}

/// Has the OS drop its copy of the file from memory, so it's read from disk.
/// Only GNU's `dd` can ask for that: false where there's none.
fn drop_from_cache(path: &Path) -> bool {
	let mut of = std::ffi::OsString::from("of=");
	of.push(path);
	Command::new("dd")
		.arg(of)
		.args(["oflag=nocache", "conv=notrunc,fdatasync", "count=0"])
		.stdin(Stdio::null())
		.stderr(Stdio::null())
		.status()
		.is_ok_and(|status| status.success())
}

/// The most memory this process has used, in KB, where the OS says so in a
/// file.
fn memory() -> Option<usize> {
	let status = fs::read_to_string("/proc/self/status").ok()?;
	let line = status.lines().find_map(|l| l.strip_prefix("VmHWM:"))?;
	line.split_whitespace().next()?.parse().ok()
}

fn report(what: &str, value: impl std::fmt::Display) {
	println!("BENCH {what}: {value}");
}

/// Applies `count` blocks and reports the times.
fn blocks(what: &str, count: usize, size: Block, mut apply: impl FnMut(Block) -> [Duration; 2]) {
	let mut times: Vec<[Duration; 2]> = (0..count).map(|_| apply(size)).collect();
	times.sort();
	let ([median, commit], [longest, _]) = (times[count / 2], times[count - 1]);
	report(
		what,
		format!("median {median:.3?} (commit {commit:.3?}), longest {longest:.3?}"),
	);
}

#[test]
#[ignore = "slow, and needs a lot of disk"]
fn store_at_scale() {
	let outputs = match std::env::var("TABMINER_BENCH_OUTPUTS") {
		Ok(n) => n.parse().expect("TABMINER_BENCH_OUTPUTS is a number"),
		Err(_) => 2_000_000,
	};
	assert!(outputs > 0);
	// On the disk the project is on: the temp directory may be in memory.
	let path = Path::new(env!("CARGO_TARGET_TMPDIR"))
		.join(format!("store_bench-{}.dat", std::process::id()));
	let path = TestFile(path);
	let path = path.0.as_path();
	report("outputs", outputs);

	page_file::create(path, MAGIC).unwrap();
	let mut file = page_file::open(path, MAGIC).unwrap();
	let start = Instant::now();
	let mut tree = Tree::build(&mut file, outputs).unwrap();
	report("build", format!("{:.1?}", start.elapsed()));
	let mb = |bytes: u64| bytes as f64 / 1e6;
	report("file when built", format!("{:.0} MB", mb(file.space().1)));

	// What a block of payments has, each with one input and two outputs, and
	// the most any block can spend: it has to have an output.
	let payments = BLOCK / (INPUT + 2 * OUTPUT);
	let recent = (Spent::Recent, payments, 2 * payments);
	let payments = (Spent::Any, payments, 2 * payments);
	let spends = (Spent::Any, (BLOCK - OUTPUT) / INPUT, 1);
	let mut rng = Rng(2);
	let mut edits = Vec::with_capacity(spends.1 + LEAF);
	let readers = match std::env::var("TABMINER_BENCH_READERS") {
		Ok(n) => n.parse().expect("TABMINER_BENCH_READERS is a number"),
		Err(_) => READERS,
	};
	report("threads reading ahead", readers);
	let mut warmer = (readers > 0).then(|| Warmer::new(path, readers, spends.1 + LEAF));
	let mut apply = |file: &mut PageFile<fs::File>, size| {
		tree.apply(file, warmer.as_mut(), &mut rng, &mut edits, size)
			.unwrap()
	};
	blocks("full block, recent payments", 10, recent, |size| {
		apply(&mut file, size)
	});
	blocks("full block, payments", 10, payments, |size| {
		apply(&mut file, size)
	});
	blocks("full block, one output", 3, spends, |size| {
		apply(&mut file, size)
	});
	drop(file);

	let open = |what: &str| {
		let start = Instant::now();
		let file = page_file::open(path, MAGIC).unwrap();
		report(what, format!("{:.1?}", start.elapsed()));
		file
	};
	drop(open("open"));
	let cold = drop_from_cache(path);
	let mut file = if cold {
		let mut file = open("open, not cached");
		// As after a restart. The first has to read the disk for what it
		// writes over in part too; those after use the space the one before
		// left.
		blocks(
			"first full block, payments, not cached",
			1,
			payments,
			|size| apply(&mut file, size),
		);
		blocks("the ones after it", 5, payments, |size| {
			apply(&mut file, size)
		});
		file
	} else {
		page_file::open(path, MAGIC).unwrap()
	};
	// The next block has whatever the last one left in memory.
	apply(&mut file, payments);
	let (used, length) = file.space();
	let space = format!("{:.0} MB, {:.0} MB in use", mb(length), mb(used));
	report("file after the blocks", space);

	let start = Instant::now();
	let mut check = file.check().unwrap();
	let left = walk(&file, &mut check, tree.levels, tree.root).unwrap();
	check.finish().unwrap();
	report("walk of the whole tree", format!("{:.1?}", start.elapsed()));
	// Every leaf keeps an output.
	assert!(left >= tree.leaves);
	if let Some(kb) = memory() {
		let mb = kb as f64 / 1024.0;
		report(
			"most memory used, all of the process",
			format!("{mb:.1} MB"),
		);
	}

	if readers == 0 {
		return;
	}
	for (what, size) in [
		("recent payments", recent),
		("payments", payments),
		("one output", spends),
	] {
		LOG.set(Some(Log::default()));
		let end = file.space().1;
		tree.apply(&mut file, warmer.as_mut(), &mut rng, &mut edits, size)
			.unwrap();
		let log = LOG.take().unwrap();
		let count: usize = log.reads.iter().map(Vec::len).sum();
		let [read, in_part, write] = hard_disk(&log, end);
		let total = read + in_part + write;
		report(
			&format!("full block, {what}, on a hard disk (worked out)"),
			format!(
				"{total:.0} s: reads {read:.0} s ({count} pages), \
				 blocks written in part {in_part:.0} s, writes {write:.0} s"
			),
		);
	}
}
