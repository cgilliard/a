//! How long the chain's state takes to change at the size of a chain that has
//! run for years. Slow, and needs a lot of disk, so ignored; CI has a job for
//! it. To run it:
//!
//! ```text
//! cargo test --release --test store_bench -- --ignored --nocapture
//! ```
//!
//! `TABMINER_BENCH_OUTPUTS` says how many unspent outputs there are: 2 million
//! if not set, and 180 million in CI, about as many as Bitcoin has. Each takes
//! about 70 bytes of disk, under `target/tmp`, removed after.
//! `TABMINER_BENCH_EVER` says how many outputs there have been for each that's
//! unspent, so how far apart they are: 18 if not set, as Bitcoin has after 17 years.
//! After 1,000 years of full blocks it's 7,500 with as many unspent: each is then in a
//! piece of the state of its own.
//! `TABMINER_BENCH_READERS` says how many threads read pages ahead (see
//! `read_ahead`); 0 is without. `TABMINER_BENCH_PASTS` says how many pasts
//! (see `past`) are kept while the blocks are taken, as a node that serves
//! the state at a sync point does: 2 if not set, the most.
//!
//! Every result is a line `BENCH <what>: <value>`. Times differ from machine
//! to machine and run to run, so none fails the test; what does is a state
//! that isn't right.
//!
//! It's all of what a node does to apply a block it has checked: the state
//! tree with its hashes, the undo record, and the commit.
//!
//! It's not a unit test because those have smaller sizes compiled in.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs::{self, File};
use std::io;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::thread;
use std::time::{Duration, Instant};
use tabminer::page_file::Disk;
use tabminer::past::PASTS;
use tabminer::state::{self, MAX_BODY, READERS, Reader, State, StateChange, Verified};
use tabminer::state_tree::{HEIGHT, OUTPUT, Output};

/// What a block has room for besides its proof, in bytes: the most a body
/// may be, so the most changes a block may have.
const BLOCK: usize = MAX_BODY;
const INPUT: usize = 6;
/// How many outputs there have been for each that's unspent, if it isn't told.
const EVER: usize = 18;

/// The bytes of the file a block reads and writes, for `hard_disk`: offsets
/// and lengths.
#[derive(Default)]
struct Log {
	reads: Vec<(u64, usize)>,
	writes: Vec<(u64, usize)>,
}

/// What the time of some blocks went on, on the thread that applies them. (Most of
/// the leaves are read and made on others, which it waits for: see
/// `state_tree::ahead`.)
#[derive(Clone, Copy, Default)]
struct Spending {
	/// In the disk's calls, on this thread.
	read: Duration,
	write: Duration,
	sync: Duration,
	/// This thread was running on a processor, in the disk's calls too. Zero
	/// where the OS doesn't say.
	running: Duration,
}

thread_local! {
	static SPENDING: RefCell<Spending> = RefCell::default();
}

/// What's read and written, by any thread: kept only while `LOGGED`.
static LOG: Mutex<Log> = Mutex::new(Log {
	reads: Vec::new(),
	writes: Vec::new(),
});
static LOGGED: AtomicBool = AtomicBool::new(false);

fn log(add: impl FnOnce(&mut Log)) {
	if LOGGED.load(Relaxed) {
		add(&mut LOG.lock().unwrap());
	}
}

/// Runs `f` and adds how long it took to one of `SPENDING`.
fn timed<T>(which: fn(&mut Spending) -> &mut Duration, f: impl FnOnce() -> T) -> T {
	let start = Instant::now();
	let result = f();
	SPENDING.with_borrow_mut(|s| *which(s) += start.elapsed());
	result
}

/// How long `f` took. Adds how long this thread was running on a processor
/// meanwhile to `SPENDING`, where the OS says so in a file.
fn measured(f: impl FnOnce()) -> Duration {
	let running = || -> Option<Duration> {
		let stat = fs::read_to_string("/proc/thread-self/schedstat").ok()?;
		let nanos = stat.split(' ').next()?.parse().ok()?;
		Some(Duration::from_nanos(nanos))
	};
	let before = running();
	let start = Instant::now();
	f();
	let time = start.elapsed();
	if let (Some(before), Some(after)) = (before, running()) {
		SPENDING.with_borrow_mut(|s| s.running += after - before);
	}
	time
}

/// The file, with what's read and written logged. (What's read ahead isn't,
/// but the same is read here after.)
struct Logged(File);

impl Disk for Logged {
	fn read_at(&self, buf: &mut [u8], offset: u64) -> io::Result<()> {
		log(|log| log.reads.push((offset, buf.len())));
		timed(|s| &mut s.read, || self.0.read_at(buf, offset))
	}

	fn write_at(&mut self, data: &[u8], offset: u64) -> io::Result<()> {
		log(|log| log.writes.push((offset, data.len())));
		timed(|s| &mut s.write, || self.0.write_at(data, offset))
	}

	fn sync(&mut self) -> io::Result<()> {
		timed(|s| &mut s.sync, || Disk::sync(&mut self.0))
	}

	fn size(&self) -> io::Result<u64> {
		self.0.size()
	}
}

fn open(path: &Path, readers: usize) -> State<Logged> {
	let file = File::options().read(true).write(true).open(path).unwrap();
	state::open_on(Logged(file), path, readers).unwrap()
}

/// How many seconds an ordinary hard disk would take for these reads and
/// writes, with none of the file in memory: the reads, then the blocks written
/// in part, then the writes. It's worked out, not measured: the disk goes over
/// the file once for each lot, passing over short gaps and seeking past long
/// ones.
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
	let blocks =
		|(offset, len): &(u64, usize)| offset / BLOCK..(offset + *len as u64).div_ceil(BLOCK);
	// The nodes are read a level at a time, then the leaves at once. The nodes
	// are the ones before the first that's read again. Each has up to 16 below
	// it, so lots of 16 times as many each are about the levels.
	let mut seen = HashSet::new();
	let again = log.reads.iter().position(|read| !seen.insert(read.0));
	let (mut nodes, leaves) = log.reads.split_at(again.unwrap_or(0));
	let mut lots = Vec::new();
	let mut size = 1;
	while !nodes.is_empty() {
		let (lot, rest) = nodes.split_at(size.min(nodes.len()));
		lots.push(lot);
		nodes = rest;
		size *= 16;
	}
	lots.push(leaves);
	let mut there = BTreeSet::new();
	let mut reads = 0.0;
	for lot in lots {
		let new = lot.iter().flat_map(blocks).filter(|b| !there.contains(b));
		let new: BTreeSet<u64> = new.collect();
		reads += sweep(&new);
		there.extend(new);
	}
	// How many bytes of each block are written.
	let mut written: BTreeMap<u64, u64> = BTreeMap::new();
	for write in &log.writes {
		let end = write.0 + write.1 as u64;
		for block in blocks(write) {
			let start = block * BLOCK;
			*written.entry(block).or_default() += end.min(start + BLOCK) - write.0.max(start);
		}
	}
	let in_part = written.iter().filter(|(block, bytes)| {
		**bytes < BLOCK && !there.contains(*block) && **block * BLOCK < file_end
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

/// Makes blocks: knows which outputs are spent.
struct Chain {
	rng: Rng,
	/// How many outputs there were at first. The first blocks' are the
	/// farthest apart, as most of them have been spent since.
	first: u64,
	/// How many there have been for each of those.
	ever: u64,
	/// How many have been added in all, and a bit for each that's spent.
	outputs: u64,
	gone: Vec<u64>,
	unspent: u64,
	/// What new outputs are.
	new: Vec<Output>,
	/// What the last block spends: which outputs, and their positions.
	last: Vec<u64>,
	spent: Vec<u64>,
}

/// Where the `i`th of the `first` outputs is, when there have been `ever` for each:
/// between `ever` * 2 positions on from the one before, at first, and the next one, at
/// the end.
fn position(i: u64, (first, ever): (u64, u64)) -> u64 {
	let less = u128::from(ever - 1) * u128::from(i) * u128::from(i) / u128::from(first);
	i + 2 * (ever - 1) * i - less as u64
}

impl Chain {
	fn new((first, ever): (u64, u64), most_new: usize, blocks: usize) -> Self {
		let mut rng = Rng(2);
		let output = |_| std::array::from_fn(|_| rng.below(256) as u8);
		let new = (0..most_new).map(output).collect();
		let outputs = first as usize + blocks * most_new;
		Self {
			rng,
			first,
			ever,
			outputs: first,
			gone: vec![0; outputs.div_ceil(64)],
			unspent: first,
			new,
			last: Vec::with_capacity(BLOCK / INPUT),
			spent: Vec::with_capacity(BLOCK / INPUT),
		}
	}

	fn flip(&mut self, i: u64) {
		self.gone[i as usize / 64] ^= 1 << (i % 64);
	}

	/// Applies a block; returns how long that took.
	fn apply(&mut self, state: &mut State<Logged>, (kind, spends, adds): Block) -> Duration {
		self.last.clear();
		while self.last.len() < spends {
			let i = match kind {
				Spent::Any => self.rng.below(self.outputs as usize) as u64,
				Spent::Recent => {
					let part = self.rng.below(1 << 32) as f64 / (1u64 << 32) as f64;
					let age = (self.outputs as f64).powf(part) as u64;
					self.outputs - age.clamp(1, self.outputs)
				}
			};
			if self.gone[i as usize / 64] >> (i % 64) & 1 == 0 {
				self.flip(i);
				self.last.push(i);
			}
		}
		let of = (self.first, self.ever);
		let after_first = position(self.first - 1, of) + 1;
		self.spent.clear();
		self.spent
			.extend(self.last.iter().map(|i| match i.checked_sub(self.first) {
				None => position(*i, of),
				Some(later) => after_first + later,
			}));
		// As in a block: in order already.
		self.spent.sort_unstable();
		let block = Verified::without_a_hash(StateChange {
			spent: &self.spent,
			outputs: &self.new[..adds],
			hash: [0; 32],
			tip: [0; 32],
			ops: tabminer::name::Ops::default(),
			secrets: &[],
		});
		let time = measured(|| state.apply(block).unwrap());
		self.outputs += adds as u64;
		self.unspent = self.unspent + adds as u64 - spends as u64;
		time
	}

	/// The last block, of this size, was undone.
	fn undone(&mut self, (_, spends, adds): Block) {
		for i in 0..spends {
			self.flip(self.last[i]);
		}
		self.outputs -= adds as u64;
		self.unspent = self.unspent + spends as u64 - adds as u64;
	}
}

/// The file, removed at the end even if the test fails.
struct TestFile(PathBuf);

impl Drop for TestFile {
	fn drop(&mut self) {
		let _ = fs::remove_file(&self.0);
	}
}

/// Has the OS drop its copy of the file from memory, so it's read from disk.
/// Only GNU's `dd` can ask for that, and only Linux does it: elsewhere `dd` may
/// say it did all the same. False if it wasn't done.
fn drop_from_cache(path: &Path) -> bool {
	if linux_status().is_none() {
		return false;
	}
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

/// What Linux says about this process, in a file. `None` elsewhere.
fn linux_status() -> Option<String> {
	fs::read_to_string("/proc/self/status").ok()
}

/// The most memory this process has used, in bytes, or what it uses now where
/// the OS only says that (macOS); and which of the two it is.
fn memory() -> Option<(usize, &'static str)> {
	let most = "most memory used";
	if let Some(status) = linux_status() {
		let line = status.lines().find_map(|l| l.strip_prefix("VmHWM:"))?;
		let kb: usize = line.split_whitespace().next()?.parse().ok()?;
		return Some((kb * 1024, most));
	}
	let number = |program: &str, args: &[&str]| -> Option<usize> {
		let output = Command::new(program).args(args).output().ok()?;
		String::from_utf8(output.stdout).ok()?.trim().parse().ok()
	};
	let id = std::process::id().to_string();
	// Windows, then macOS, in KB.
	let ask = format!("(Get-Process -Id {id}).PeakWorkingSet64");
	if let Some(bytes) = number("powershell", &["-NoProfile", "-Command", &ask]) {
		return Some((bytes, most));
	}
	let kb = number("ps", &["-o", "rss=", "-p", &id])?;
	Some((kb * 1024, "memory used at the end"))
}

fn report(what: &str, value: impl std::fmt::Display) {
	println!("BENCH {what}: {value}");
}

fn megabytes(bytes: u64) -> String {
	format!("{:.0} MB", bytes as f64 / 1e6)
}

/// Applies `count` blocks and reports the times, and what they went on, on
/// average.
fn blocks(what: &str, count: usize, mut apply: impl FnMut() -> Duration) {
	SPENDING.take();
	let mut times: Vec<Duration> = (0..count).map(|_| apply()).collect();
	times.sort();
	let (median, longest) = (times[count / 2], times[count - 1]);
	report(what, format!("median {median:.3?}, longest {longest:.3?}"));
	let spending = SPENDING.take();
	let each = |time: Duration| format!("{:.3?}", time / count as u32);
	let running = match spending.running {
		Duration::ZERO => String::new(),
		time => format!("; running {}", each(time)),
	};
	report(
		&format!("  of {}", each(times.iter().sum())),
		format!(
			"reads {}, writes {}, syncs {}{running}",
			each(spending.read),
			each(spending.write),
			each(spending.sync),
		),
	);
}

/// How much a file grew, of what's in use of it and in all, from `before` to `now`.
fn grown(before: (u64, u64), now: (u64, u64)) -> String {
	let [used, all] =
		[(before.0, now.0), (before.1, now.1)].map(|(a, b)| megabytes(b.saturating_sub(a)));
	format!("{all}, and what's in use by {used}")
}

/// Looks up outputs of the state at `path`, one after another, until `over`:
/// each in the state as it is then. Returns how long each took, the shortest
/// first.
fn look_up(mut reader: Reader<File>, over: &AtomicBool) -> Vec<Duration> {
	let mut rng = Rng(3);
	let mut times = Vec::with_capacity(1 << 24);
	while !over.load(Relaxed) && times.len() < times.capacity() {
		let start = Instant::now();
		let view = reader.view().unwrap();
		let state = view.reading();
		let position = rng.below(state.next_position() as usize) as u64;
		std::hint::black_box(state.get(position).unwrap());
		drop(view);
		times.push(start.elapsed());
	}
	times.sort_unstable();
	times
}

/// Reads the whole state again and again, until `over` and at least once, as a wallet made
/// again from its words does (`wallet_thread`): some outputs at a time, each lot in the
/// state as it is then. Returns how long each time through took, and the longest lot.
fn read_through(mut reader: Reader<File>, over: &AtomicBool) -> (Vec<Duration>, Duration) {
	const AT_ONCE: usize = 1 << 14;
	let (mut times, mut longest) = (Vec::new(), Duration::ZERO);
	while times.is_empty() || !over.load(Relaxed) {
		let (start, mut from) = (Instant::now(), Some(0));
		while let Some(first) = from.take() {
			longest = longest.max(measured(|| {
				let view = reader.view().unwrap();
				let mut left = AT_ONCE;
				let each = view.reading().each(first, &mut |(position, output)| {
					from = (left == 0).then_some(*position);
					left = left.saturating_sub(1);
					std::hint::black_box(output);
					from.is_none()
				});
				each.unwrap();
			}));
		}
		times.push(start.elapsed());
	}
	(times, longest)
}

/// A number from the environment.
fn setting(name: &str, default: usize) -> usize {
	std::env::var(name).map_or(default, |n| {
		n.parse().unwrap_or_else(|_| panic!("{name} is a number"))
	})
}

#[test]
#[ignore = "slow, and needs a lot of disk"]
fn store_at_scale() {
	let outputs = setting("TABMINER_BENCH_OUTPUTS", 2_000_000) as u64;
	let ever = setting("TABMINER_BENCH_EVER", EVER) as u64;
	let readers = setting("TABMINER_BENCH_READERS", READERS);
	let pasts = setting("TABMINER_BENCH_PASTS", PASTS);
	assert!(pasts <= PASTS);
	// What a block of payments has, each with one input and two outputs, and
	// the most any block can spend: it has to have an output.
	let payments = BLOCK / (INPUT + 2 * OUTPUT);
	let recent = (Spent::Recent, payments, 2 * payments);
	let payments = (Spent::Any, payments, 2 * payments);
	let spends = (Spent::Any, (BLOCK - OUTPUT) / INPUT, 1);
	// Enough for the blocks below.
	assert!(outputs >= 2_000_000);
	// And room in the state for so many.
	assert!(ever > 0 && ever * outputs < 1 << HEIGHT);

	// On the disk the project is on: the temp directory may be in memory.
	let path = Path::new(env!("CARGO_TARGET_TMPDIR"))
		.join(format!("store_bench-{}.dat", std::process::id()));
	let path = TestFile(path);
	let path = path.0.as_path();
	report("outputs", outputs);
	report("outputs there have been for each", ever);
	report("threads reading ahead", readers);
	report("pasts", pasts);

	let mut chain = Chain::new((outputs, ever), payments.2, 50);
	state::create(path).unwrap();
	let mut state = open(path, readers);
	let start = Instant::now();
	state
		.fill(
			outputs,
			|i| position(i, (outputs, ever)),
			|i| chain.new[i as usize % chain.new.len()],
		)
		.unwrap();
	report("build", format!("{:.1?}", start.elapsed()));
	report("file when built", megabytes(state.space().1));
	// Each at a block, with some spent since the first: so the blocks
	// measured add to pasts that have much in them already.
	for _ in 0..pasts {
		chain.apply(&mut state, payments);
		state.begin_past().unwrap();
	}

	for (what, count, size) in [
		("recent payments", 10, recent),
		("payments of any age", 10, payments),
		("one output", 3, spends),
	] {
		blocks(&format!("full block, {what}"), count, || {
			chain.apply(&mut state, size)
		});
		// One more, to undo it.
		let before = (state.hash(), state.next_position());
		chain.apply(&mut state, size);
		assert_ne!(state.hash(), before.0);
		blocks(&format!("undoing it, {what}"), 1, || {
			measured(|| state.undo().unwrap())
		});
		assert!((state.hash(), state.next_position()) == before);
		chain.undone(size);
	}
	// The same while another thread reads the state. (How long it waits is
	// what a node's peers would.)
	let over = AtomicBool::new(false);
	let before = state.space();
	let times = thread::scope(|scope| {
		let reader = state.reader(File::open(path).unwrap());
		let reads = scope.spawn(|| look_up(reader, &over));
		blocks(
			"full block, payments of any age, while it's read",
			5,
			|| chain.apply(&mut state, payments),
		);
		over.store(true, Relaxed);
		reads.join().unwrap()
	});
	let [half, most] = [times.len() / 2, times.len() / 1000 * 999].map(|at| times[at]);
	let longest = times[times.len() - 1];
	report(
		&format!("{} outputs looked up meanwhile", times.len()),
		format!("median {half:.1?}, 999 of 1000 within {most:.1?}, longest {longest:.1?}"),
	);
	report("the file grew meanwhile by", grown(before, state.space()));
	// And while a wallet reads all of it, as often as there's time for in five blocks, or
	// once.
	let over = AtomicBool::new(false);
	let before = state.space();
	let (times, longest) = thread::scope(|scope| {
		let reader = state.reader(File::open(path).unwrap());
		let reads = scope.spawn(|| read_through(reader, &over));
		let what = "full block, payments of any age, while a wallet reads the state";
		blocks(what, 5, || chain.apply(&mut state, payments));
		over.store(true, Relaxed);
		reads.join().unwrap()
	});
	report(
		"a wallet reads the state meanwhile",
		format!(
			"{:.1?} at the longest, of {}; {longest:.1?} the longest {}",
			times.iter().max().unwrap(),
			times.len(),
			"16,384 outputs"
		),
	);
	report("the file grew meanwhile by", grown(before, state.space()));
	let hash = state.hash();
	drop(state);

	let reopen = |what: &str| {
		let start = Instant::now();
		let state = open(path, readers);
		report(what, format!("{:.1?}", start.elapsed()));
		assert_eq!(state.hash(), hash);
		state
	};
	let mut state = reopen("open");
	if drop_from_cache(path) {
		drop(state);
		// (Opening it brought some of it back.)
		drop_from_cache(path);
		state = reopen("open, not cached");
		// As after a restart. The first has to read the disk for what it
		// writes over in part too; those after use the space the one before
		// left.
		blocks(
			"first full block, payments of any age, not cached",
			1,
			|| chain.apply(&mut state, payments),
		);
		blocks("the ones after it", 5, || chain.apply(&mut state, payments));
	}
	let (used, length) = state.space();
	let space = format!("{}, {} in use", megabytes(length), megabytes(used));
	report("file after the blocks", space);

	let start = Instant::now();
	assert_eq!(state.check(false).unwrap(), chain.unspent);
	report("walk of the whole tree", format!("{:.1?}", start.elapsed()));
	if let Some((bytes, what)) = memory() {
		let own = chain.gone.len() * 8 + chain.new.len() * OUTPUT + chain.spent.capacity() * 16;
		report(
			what,
			format!(
				"{}, and {} of the benchmark's own",
				megabytes(bytes.saturating_sub(own) as u64),
				megabytes(own as u64)
			),
		);
	}

	if readers == 0 {
		return;
	}
	for (what, size) in [
		("recent payments", recent),
		("payments of any age", payments),
		("one output", spends),
	] {
		LOGGED.store(true, Relaxed);
		let end = state.space().1;
		chain.apply(&mut state, size);
		LOGGED.store(false, Relaxed);
		let log = std::mem::take(&mut *LOG.lock().unwrap());
		let [read, in_part, write] = hard_disk(&log, end);
		let total = read + in_part + write;
		report(
			&format!("full block, {what}, on a hard disk (worked out)"),
			format!(
				"{total:.0} s: reads {read:.0} s, blocks written in part {in_part:.0} s, \
				 writes {write:.0} s"
			),
		);
	}
}
