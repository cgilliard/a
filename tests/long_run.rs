//! Nodes that run for hours and days, on the dev network (`src/dev.rs`), with blocks that
//! come fast and are as full as they may be: to see that nothing of it grows, or gets
//! slower, for as long as they run. Ignored, as it's as long as it's told to be; GitHub
//! has five hours of it a week (`long.yml`). To run it:
//!
//! ```text
//! cargo test --release --features dev --test long_run -- --ignored --nocapture
//! ```
//!
//! Three nodes at the most, each its own process:
//!
//! - **The miner** makes a full block every so often for as long as it runs, without proofs
//!   (`--debug-full-blocks`), each with a full slot of stamps. A block spends 25,402 outputs
//!   from all over the state and makes as many, so the state stays as large as it is.
//! - **The follower** takes each. Every so often it's killed, with no warning, and started
//!   again a few blocks later.
//! - **A new node** comes every so often, which has nothing. It takes the headers and the
//!   state from the follower, and the blocks after it, follows for a few more, and goes.
//!
//! It fails if a node stops, doesn't come to the same chain as the miner, or falls behind;
//! if the follower or a new node takes more memory than it had from the start, or more than
//! we say one needs, or the miner far more than it had; if the follower's files still grow
//! once it has as many blocks as it keeps (1,008: of fewer it says nothing of that); or if
//! it takes ever longer to apply a block. That last is of the run by itself, as machines
//! differ: a block, in the middle of the last hundred, may take three times as long as of
//! the second hundred.
//!
//! | | | |
//! |---|---|---|
//! | `TABMINER_LONG_MINUTES` | how long it runs | 10 |
//! | `TABMINER_LONG_EVERY` | how many seconds after a block the next comes | 10 |
//! | `TABMINER_LONG_OUTPUTS` | the outputs in the state | 2,540,200 |
//! | `TABMINER_LONG_SYNC_EVERY` | blocks between sync points: a main network's are 144 apart | 6 |
//! | `TABMINER_LONG_KILL` | blocks after which the follower is killed again | 20 |
//! | `TABMINER_LONG_JOIN` | blocks after which a new node comes again | 20 |
//! | `TABMINER_LONG_PORT` | the first of three ports, at 127.0.0.1 | 62010 |
//!
//! Each node takes about 75 bytes of disk an output, and 3.5 MB a block, of the last 1,008.
//! What it sees is in lines `LONG <what>: <value>`, one for every 50 blocks among them.

mod nodes;

use nodes::{Node, TestDir, setting};
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{Read, Seek, SeekFrom};
use std::path::Path;
use std::thread;
use std::time::{Duration, Instant};
use tabminer::platform::memory_of;

/// What we say a node needs that doesn't mine: 512 MB, in MB of 2^20 bytes, as all here.
const NEEDS: u64 = 512_000_000 >> 20;
/// The most a node may take beyond what it had soon after its start, in MB: its threads'
/// stacks, as they go deeper.
const GROWN: u64 = 8;
/// The same of the miner: what makes its blocks takes memory as it goes.
const MINER_GROWN: u64 = 64;
/// How long after its start that is.
const STARTED: Duration = Duration::from_secs(10);
/// How many blocks' bodies a node keeps.
const KEPT: u32 = 1_008;
/// How many blocks later the follower is started again; and a new node goes, once it has
/// the tip.
const DOWN: u32 = 3;
const FOLLOWS: u32 = 5;
/// How far a node may be behind once it has had the tip, in blocks.
const BEHIND: u32 = 5;
/// How long each may take for anything it's waited for: a start, a sync, the last block.
const PATIENCE: Duration = Duration::from_secs(30 * 60);

fn report(what: &str, value: impl std::fmt::Display) {
	println!("LONG {what}: {value}");
}

/// A node that's looked at now and then.
struct Watched {
	node: Node,
	begun: Instant,
	/// How much of its log was read.
	read: u64,
	/// The blocks it has said it took, or mined: each one's id, and how long it took to
	/// apply, in seconds.
	blocks: BTreeMap<u32, (String, f64)>,
	/// Its memory once it had started, and the most since, in MB.
	had: Option<u64>,
	most: u64,
	/// It had the miner's tip since it was started.
	came: bool,
}

impl Watched {
	fn start(name: &'static str, dir: &Path, args: &[String]) -> Self {
		// (It may have run before.)
		let log = fs::metadata(dir.join("main.log"));
		Self {
			read: log.map_or(0, |log| log.len()),
			node: Node::start(name, dir.to_path_buf(), args),
			begun: Instant::now(),
			blocks: BTreeMap::new(),
			had: None,
			most: 0,
			came: false,
		}
	}

	/// Looks at its memory, and at what its log has that's new. Fails if it stopped.
	fn look(&mut self) {
		if let Ok(Some(status)) = self.node.child.try_wait() {
			self.node.fail(&format!("it stopped ({status})"));
		}
		if let Some((now, _)) = memory_of(self.node.child.id())
			&& self.begun.elapsed() > STARTED
		{
			let now = now >> 20;
			self.had.get_or_insert(now);
			self.most = self.most.max(now);
		}
		let mut new = String::new();
		if let Ok(mut log) = File::open(self.node.dir.join("main.log")) {
			log.seek(SeekFrom::Start(self.read)).unwrap();
			log.read_to_string(&mut new).unwrap();
		}
		// (Its last line may not be whole yet.)
		let whole = new.rfind('\n').map_or(0, |end| end + 1);
		self.read += whole as u64;
		for line in new[..whole].lines() {
			if let Some((height, id, applied)) = block_of(line) {
				self.blocks.insert(height, (id.to_string(), applied));
			}
		}
	}

	fn height(&self) -> u32 {
		self.blocks
			.last_key_value()
			.map_or(0, |(&height, _)| height)
	}

	/// Fails if it has another block than `miner` at any height, or is too far behind.
	fn check(&mut self, miner: &Self) {
		for (height, (id, _)) in &self.blocks {
			if miner
				.blocks
				.get(height)
				.is_some_and(|(theirs, _)| theirs != id)
			{
				self.node.fail(&format!("it has another block {height}"));
			}
		}
		let behind = miner.height().saturating_sub(self.height());
		self.came |= behind == 0;
		if self.came && behind > BEHIND {
			self.node.fail(&format!("it's {behind} blocks behind"));
		}
		if !self.came && self.begun.elapsed() > PATIENCE {
			self.node.fail("it never came to the tip");
		}
		self.check_memory(GROWN, NEEDS);
	}

	/// Fails if it has more than `grown` MB beyond what it had once it had started, or more
	/// than `most` in all.
	fn check_memory(&mut self, grown: u64, most: u64) {
		let Some(had) = self.had else { return };
		if self.most > most.min(had + grown) {
			let now = self.most;
			self.node
				.fail(&format!("it had {had} MB, and has {now} now"));
		}
	}
}

/// The block that the line `line` of a log says was taken, or mined: its height, its id,
/// and how long it took to apply.
fn block_of(line: &str) -> Option<(u32, &str, f64)> {
	let said = ["] Took block ", "] Mined block "];
	let rest = said.iter().find_map(|said| line.split_once(said))?.1;
	let mut words = rest.split([' ', ':']);
	let (height, id) = (words.next()?.parse().ok()?, words.next()?);
	let applied = line.split_once("applied in ")?.1;
	let applied = applied.split(' ').next()?.parse().ok()?;
	Some((height, id, applied))
}

/// The bytes of the files under `dir`, but for the logs, which are its operator's to delete.
fn size_of(dir: &Path) -> u64 {
	let Ok(entries) = fs::read_dir(dir) else {
		return 0;
	};
	let entries = entries.flatten().map(|entry| entry.path());
	let size = |path: std::path::PathBuf| match path.is_dir() {
		true => size_of(&path),
		false if path.extension().is_some_and(|ext| ext == "log") => 0,
		false => fs::metadata(&path).map_or(0, |file| file.len()),
	};
	entries.map(size).sum()
}

/// The one in the middle of how long `blocks` took to apply, and the longest.
fn middle(blocks: impl Iterator<Item = f64>) -> Option<(f64, f64)> {
	let mut all: Vec<f64> = blocks.collect();
	all.sort_by(f64::total_cmp);
	Some((*all.get(all.len() / 2)?, *all.last()?))
}

/// How long a block took to apply, in the middle of the hundred from `from` on.
fn of_hundred(took: &BTreeMap<u32, f64>, from: u32) -> f64 {
	let hundred = took.range(from..from + 100).map(|(_, took)| *took);
	middle(hundred).map_or(0.0, |(half, _)| half)
}

/// How long a block took in the second hundred, and in the last before `height`, in
/// seconds: if there were enough to tell those apart.
fn times(height: u32, took: &BTreeMap<u32, f64>) -> Option<(f64, f64)> {
	let both = || (of_hundred(took, 101), of_hundred(took, height - 99));
	(height >= 300).then(both)
}

/// The most megabytes of files there were just after the node had as many blocks as it
/// keeps, and what was tidied up after them; and at `height`: if that's well after.
fn files(height: u32, sizes: &BTreeMap<u32, u64>) -> Option<(u64, u64)> {
	let full = KEPT + 100;
	let before = sizes.range(full..full + 100).map(|(_, size)| *size).max()?;
	(height >= full + 150).then(|| (before, sizes[&height]))
}

/// What there is to say of both.
fn seen(
	height: u32,
	took: &BTreeMap<u32, f64>,
	sizes: &BTreeMap<u32, u64>,
) -> Vec<(&'static str, String)> {
	let mut all = Vec::new();
	if let Some((second, last)) = times(height, took) {
		all.push((
			"applied in s, in the second hundred",
			format!("{second:.3}"),
		));
		all.push(("applied in s, in the last hundred", format!("{last:.3}")));
	}
	let (what, said) = match files(height, sizes) {
		Some((before, _)) => (
			"its files in MB, once it had as many blocks as it keeps",
			before.to_string(),
		),
		None => (
			"whether its files still grow",
			"too few blocks to say".into(),
		),
	};
	all.push((what, said));
	all
}

/// What's wrong with a node that took each block up to `height` as long as `took` says to
/// apply, and had as many megabytes of files as `sizes` says, if anything is.
fn wrong(
	height: u32,
	took: &BTreeMap<u32, f64>,
	sizes: &BTreeMap<u32, u64>,
) -> Option<&'static str> {
	if times(height, took).is_some_and(|(second, last)| last > 3.0 * second) {
		return Some("it takes longer and longer to apply a block");
	}
	if files(height, sizes).is_some_and(|(before, now)| now > before + before / 20) {
		return Some("its files still grow");
	}
	None
}

#[test]
fn what_grows_is_seen() {
	let took = |last: f64| (1..=1_500).map(move |n| (n, if n > 1_400 { last } else { 0.5 }));
	// As large as its blocks are, till it keeps no more of them; and then a little more, or
	// less.
	let sizes = |more: u64| {
		let size = move |n: u32| 200 + 3 * u64::from(n.min(KEPT)) + more * u64::from(n / 1_400);
		(1..=30).map(move |n| (n * 50, size(n * 50)))
	};
	let judged = |height: u32, last: f64, more: u64| {
		let upto = |n: &u32| *n <= height;
		let took = took(last).filter(|(n, _)| upto(n)).collect();
		let sizes = sizes(more).filter(|(n, _)| upto(n)).collect();
		(
			wrong(height, &took, &sizes),
			seen(height, &took, &sizes).len(),
		)
	};
	assert_eq!(judged(1_500, 1.4, 100), (None, 3));
	let slower = "it takes longer and longer to apply a block";
	assert_eq!(judged(1_500, 1.6, 0), (Some(slower), 3));
	assert_eq!(judged(1_500, 0.5, 200), (Some("its files still grow"), 3));
	// Too few blocks to say anything by.
	assert_eq!(judged(1_200, 0.5, 200), (None, 3));
	assert_eq!(judged(250, 9.0, 200), (None, 1));
}

#[test]
fn a_blocks_line_is_read() {
	let took = "[2027-01-02 10:02:27:464] Took block 5 4a52 (1994239 bytes), applied in 0.401 s";
	assert_eq!(block_of(took), Some((5, "4a52", 0.401)));
	let mined = "[2027-01-02 10:02:27:464] Mined block 17 9c: 25403 outputs, 2413239 bytes, \
	             proven in 0.0 s, worked in 0 ms, applied in 1.25 s";
	assert_eq!(block_of(mined), Some((17, "9c", 1.25)));
	assert_eq!(
		block_of("[2027-01-02 10:02:27:464] Took the state at 5"),
		None
	);
	assert_eq!(middle([3.0, 1.0, 2.0].into_iter()), Some((2.0, 3.0)));
	assert_eq!(middle([].into_iter()), None);
}

#[test]
#[ignore = "as long as it's told to be"]
fn nothing_grows_as_nodes_run_on() {
	let minutes = setting("TABMINER_LONG_MINUTES", 10);
	let every = setting("TABMINER_LONG_EVERY", 10);
	let outputs = setting("TABMINER_LONG_OUTPUTS", 100 * 25_402);
	let sync_every = setting("TABMINER_LONG_SYNC_EVERY", 6);
	let kill = setting("TABMINER_LONG_KILL", 20) as u32;
	let join = setting("TABMINER_LONG_JOIN", 20) as u32;
	let port = setting("TABMINER_LONG_PORT", 62_010);
	let dir = TestDir::new("long");
	for (what, value) in [
		("minutes", minutes),
		("outputs", outputs),
		("seconds from one block to the next", every),
		("blocks between sync points", sync_every),
	] {
		report(what, value);
	}
	// (Its log is read on and on, so it's one file.)
	let args = |at: u64, more: String| -> Vec<String> {
		let args = format!(
			"--network dev --no-proofs --debug-sync-every {sync_every} \
			 --listener 127.0.0.1:{} --main-log-max-size 4G --main-log-max-age 99d {more}",
			port + at
		);
		args.split_whitespace().map(String::from).collect()
	};
	let miners = args(
		0,
		format!("--debug-fill-outputs {outputs} --debug-full-blocks --debug-block-every {every}"),
	);
	let peer = |of: u64| format!("--no-mine --no-wallet --peer 127.0.0.1:{}", port + of);
	let followers = args(1, format!("--debug-fill-outputs {outputs} {}", peer(0)));
	let news = args(2, format!("--debug-genesis-outputs {outputs} {}", peer(1)));
	let [miner_dir, follower_dir, new_dir] =
		["miner", "follower", "new"].map(|name| dir.path().join(name));

	let begun = Instant::now();
	let ends = begun + Duration::from_secs(60 * minutes);
	let mut miner = Watched::start("miner", &miner_dir, &miners);
	let mut follower = Some(Watched::start("follower", &follower_dir, &followers));
	let mut new: Option<(Watched, Option<u32>)> = None;
	// What the follower had before it was killed: each block's time; its most memory.
	let mut took = BTreeMap::new();
	let mut most = 0;
	// The bytes of its files, at each height they were looked at.
	let mut sizes = BTreeMap::new();
	let (mut killed_at, mut joined_at) = (0, 2 * sync_every as u32);
	let (mut kills, mut joins, mut told) = (0, 0, 0);
	loop {
		thread::sleep(Duration::from_secs(1));
		miner.look();
		miner.check_memory(MINER_GROWN, u64::MAX);
		let height = miner.height();
		let over = Instant::now() > ends;
		if height == 0 && begun.elapsed() > PATIENCE {
			miner.node.fail("it never mined a block");
		}
		if let Some(mut now) = follower.take() {
			now.look();
			now.check(&miner);
			took.extend(
				now.blocks
					.iter()
					.map(|(&height, (_, took))| (height, *took)),
			);
			most = most.max(now.most);
			// (Not while a new node needs it, nor at the end.)
			if now.came && new.is_none() && !over && height >= killed_at + kill {
				now.node.child.kill().unwrap();
				now.node.child.wait().unwrap();
				(killed_at, kills) = (height, kills + 1);
			} else {
				follower = Some(now);
			}
		} else if height >= killed_at + DOWN {
			follower = Some(Watched::start("follower", &follower_dir, &followers));
		}
		let is_there = follower.as_ref().is_some_and(|now| now.came);
		if let Some((mut now, had)) = new.take() {
			now.look();
			now.check(&miner);
			let had = had.or(now.came.then_some(height));
			if had.is_some_and(|had| height >= had + FOLLOWS) {
				let lines = now.node.log();
				let synced = lines.iter().any(|line| line.contains("Took the state at "));
				if !synced {
					now.node.fail("it has the tip, and took no state");
				}
				if joins % 10 == 1 {
					report("a new node's most memory in MB", now.most);
				}
				drop(now);
				fs::remove_dir_all(&new_dir).unwrap();
			} else {
				new = Some((now, had));
			}
		} else if is_there && !over && height >= joined_at + join {
			new = Some((Watched::start("new", &new_dir, &news), None));
			(joined_at, joins) = (height, joins + 1);
		}
		if height >= told + 50 && follower.is_some() {
			told = height;
			let size = size_of(&follower_dir) >> 20;
			sizes.insert(height, size);
			let last = took
				.range(height.saturating_sub(50)..)
				.map(|(_, took)| *took);
			let (half, longest) = middle(last).unwrap_or_default();
			report(
				&format!("at block {height}"),
				format!(
					"applied in {half:.3} s, {longest:.3} s at the longest; the follower has \
					 {} MB of memory and {size} MB of files; the miner {} MB and {} MB; \
					 killed {kills} times, {joins} new nodes, {} min",
					most,
					miner.most,
					size_of(&miner_dir) >> 20,
					begun.elapsed().as_secs() / 60
				),
			);
		}
		// The last block there is as the time is up is to be had by all.
		if over && new.is_none() && is_there {
			break;
		}
		if over && Instant::now() > ends + PATIENCE {
			miner.node.fail("the others don't come to its tip");
		}
	}

	let height = miner.height();
	let follower = follower.expect("it's there");
	sizes.insert(height, size_of(&follower_dir) >> 20);
	report("blocks", height);
	report("times the follower was killed", kills);
	report("new nodes", joins);
	report("the follower's most memory in MB", most);
	report(
		"the miner's memory in MB, as it started",
		miner.had.unwrap_or(0),
	);
	report("the miner's most memory in MB", miner.most);
	report("the follower's files in MB", sizes[&height]);
	if kills == 0 || joins == 0 {
		miner.node.fail("too few blocks to see anything by");
	}
	for (what, value) in seen(height, &took, &sizes) {
		report(what, value);
	}
	if let Some(wrong) = wrong(height, &took, &sizes) {
		follower.node.fail(wrong);
	}
}
