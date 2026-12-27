//! The node at the size of a chain that has run for years, on the dev
//! network (`src/dev.rs`): a new node takes a state of many outputs from
//! the one node that has it, at a sync point, by the chain's real proof, and
//! then the blocks after it. Slow, and needs a lot of disk and memory, so
//! ignored; CI has jobs for it. To run it:
//!
//! ```text
//! cargo test --release --features dev --test scale -- --ignored --nocapture
//! ```
//!
//! `TABMINER_SCALE_OUTPUTS` says how many outputs the state has: 2 million if
//! not set, and 180 million nightly (`scale.yml`), about as many as Bitcoin
//! has. Each takes about 75 bytes of disk for each node, in the temporary
//! directory, removed after. The node that has it mines, which takes some
//! 5 GB of memory. `TABMINER_SCALE_MEMORY_MOST` is the most the new node may
//! use, in MB: 1,000 if not set. `TABMINER_SCALE_PORT` is the first of the two
//! ports the nodes listen on, at 127.0.0.1: 62090 if not set.
//! `TABMINER_SCALE_MINUTES` is how long it may take in all: 300 if not set.
//!
//! Every result is a line `SCALE <what>: <value>`. Times differ from machine
//! to machine, so none fails the test; what does is a node that doesn't
//! take the state at the point, or the chain after it, or the new node going
//! over its memory.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};
use tabminer::platform::memory_of;

/// Sync points this many blocks apart.
const EVERY: u32 = 2;
/// Blocks mined: the new node takes the state at `POINT`, a spacing below,
/// and then the blocks after it.
const BLOCKS: u32 = 3 * EVERY;
const POINT: u32 = BLOCKS - EVERY;

/// A number from the environment.
fn setting(name: &str, default: u64) -> u64 {
	std::env::var(name).map_or(default, |n| {
		n.parse().unwrap_or_else(|_| panic!("{name} is a number"))
	})
}

fn report(what: &str, value: impl std::fmt::Display) {
	println!("SCALE {what}: {value}");
}

/// A node, run as its own process, of a data directory of its own.
struct Node {
	name: &'static str,
	child: Child,
	dir: PathBuf,
	/// The most memory it had, in bytes, as it was looked at now and then,
	/// or as the OS kept it.
	most: Arc<AtomicU64>,
}

impl Node {
	fn start(name: &'static str, dir: PathBuf, args: &[String]) -> Self {
		fs::create_dir_all(&dir).unwrap();
		let child = Command::new(env!("CARGO_BIN_EXE_tabminer"))
			.args(args)
			.arg("--data-dir")
			.arg(&dir)
			.args(["--seed", "none", "--disable-request-log"])
			.stdin(Stdio::null())
			.stdout(Stdio::null())
			.stderr(Stdio::null())
			.spawn()
			.unwrap();
		Self {
			name,
			child,
			dir,
			most: Arc::default(),
		}
	}

	/// Its main log's lines so far.
	fn log(&self) -> Vec<String> {
		let log = fs::read_to_string(self.dir.join("main.log")).unwrap_or_default();
		log.lines().map(String::from).collect()
	}

	/// The first of its lines with `what`, from it on.
	fn line(&self, what: &str) -> Option<String> {
		let log = self.log();
		let line = log.iter().find_map(|line| Some(&line[line.find(what)?..]));
		line.map(String::from)
	}

	/// The first line with `what`, waited for till `deadline`: when it came.
	fn wait(&mut self, what: &str, deadline: Instant) -> (String, Instant) {
		loop {
			if let Some(line) = self.line(what) {
				return (line, Instant::now());
			}
			if let Ok(Some(status)) = self.child.try_wait() {
				self.fail(&format!("it stopped ({status}), waiting for {what:?}"));
			}
			if Instant::now() > deadline {
				self.fail(&format!("too long waiting for {what:?}"));
			}
			thread::sleep(Duration::from_millis(200));
		}
	}

	fn fail(&self, why: &str) -> ! {
		let log = self.log();
		let tail = &log[log.len().saturating_sub(40)..];
		panic!("{}: {why}; its log ends:\n{}", self.name, tail.join("\n"));
	}

	fn pid(&self) -> u32 {
		self.child.id()
	}

	/// The most memory it had, in MB.
	fn most_mb(&self) -> u64 {
		self.most.load(Ordering::Relaxed) >> 20
	}
}

impl Drop for Node {
	fn drop(&mut self) {
		let _ = self.child.kill();
		let _ = self.child.wait();
	}
}

/// Looks at the memory of `nodes` every second till `stop`.
fn watch(nodes: &[&Node], stop: Arc<AtomicBool>) -> thread::JoinHandle<()> {
	let watched: Vec<_> = nodes
		.iter()
		.map(|n| (n.pid(), Arc::clone(&n.most)))
		.collect();
	thread::spawn(move || {
		while !stop.load(Ordering::Relaxed) {
			for (pid, most) in &watched {
				if let Some((now, peak)) = memory_of(*pid) {
					most.fetch_max(now.max(peak.unwrap_or(0)), Ordering::Relaxed);
				}
			}
			thread::sleep(Duration::from_secs(1));
		}
	})
}

/// The bytes of the files under `dir`.
fn size_of_dir(dir: &Path) -> u64 {
	let Ok(entries) = fs::read_dir(dir) else {
		return 0;
	};
	let size = |entry: fs::DirEntry| {
		let meta = entry.metadata().ok()?;
		Some(match meta.is_dir() {
			true => size_of_dir(&entry.path()),
			false => meta.len(),
		})
	};
	entries.filter_map(|e| size(e.ok()?)).sum()
}

/// Seconds, as a value.
fn secs(span: Duration) -> String {
	format!("{:.1}", span.as_secs_f64())
}

/// What a log line says after `before` and up to the next space or colon:
/// a height's block id, a count.
fn after<'a>(line: &'a str, before: &str) -> &'a str {
	let rest = &line[line.find(before).unwrap() + before.len()..];
	rest.split([' ', ':']).next().unwrap()
}

/// The directory the nodes' data goes in, removed after.
struct TestDir(PathBuf);

impl Drop for TestDir {
	fn drop(&mut self) {
		let _ = fs::remove_dir_all(&self.0);
	}
}

#[test]
#[ignore = "slow, and needs a lot of disk and memory"]
fn a_fresh_node_takes_a_large_state() {
	let outputs = setting("TABMINER_SCALE_OUTPUTS", 2_000_000);
	let most = setting("TABMINER_SCALE_MEMORY_MOST", 1_000);
	let port = setting("TABMINER_SCALE_PORT", 62_090);
	let minutes = setting("TABMINER_SCALE_MINUTES", 300);
	let began = Instant::now();
	let deadline = began + Duration::from_secs(60 * minutes);
	let pid = std::process::id();
	let dir = TestDir(std::env::temp_dir().join(format!("tabminer-{pid}-scale")));
	report("outputs", outputs);
	report("sync points every", EVERY);
	report("blocks", BLOCKS);
	let listen = |at: u64| format!("127.0.0.1:{}", port + at);
	// Of the dev network, as both nodes are told: with the outputs written
	// (`--debug-fill-outputs`) or only their root.
	let dev = |option: &str| -> Vec<String> {
		let (network, every) = ("--network dev", "--debug-sync-every");
		let mut args: Vec<String> = network.split(' ').map(String::from).collect();
		args.extend([
			option.into(),
			outputs.to_string(),
			every.into(),
			EVERY.to_string(),
		]);
		args
	};

	// The node with the state: it writes it, then mines on it.
	let mut args = dev("--debug-fill-outputs");
	args.extend(["--listener".into(), listen(0)]);
	// (Mining pays its wallet, made as it starts.)
	args.extend(["--blocks".into(), BLOCKS.to_string()]);
	let mut server = Node::start("server", dir.0.join("server"), &args);
	let stop = Arc::new(AtomicBool::new(false));
	let watching = watch(&[&server], Arc::clone(&stop));
	let (wrote, _) = server.wait("Dev network: wrote its ", deadline);
	report("server's state written in s", after(&wrote, "(in "));
	let (ready, ready_at) = server.wait("Mining: ready in ", deadline);
	report("server's provers made in s", after(&ready, "ready in "));
	let (point, _) = server.wait(&format!("Mined block {POINT} "), deadline);
	let point = after(&point, &format!("Mined block {POINT} ")).to_string();
	let (tip, mined_at) = server.wait(&format!("Mined block {BLOCKS} "), deadline);
	let tip = after(&tip, &format!("Mined block {BLOCKS} ")).to_string();
	report("server's blocks mined in s", secs(mined_at - ready_at));
	let proven: Vec<String> = (server.log().iter())
		.filter(|line| line.contains("Mined block "))
		.map(|line| after(line, "proven in ").to_string())
		.collect();
	report("server's blocks proven in s", proven.join(", "));
	report("server's disk in MB", size_of_dir(&server.dir) >> 20);
	stop.store(true, Ordering::Relaxed);
	watching.join().unwrap();

	// The new node: it has only the first state's root, and takes the state
	// from the other at the point.
	let mut args = dev("--debug-genesis-outputs");
	args.extend(["--listener".into(), listen(1), "--peer".into(), listen(0)]);
	// Neither mining nor a wallet: what it measures is the sync alone.
	args.extend(["--no-mine".into(), "--no-wallet".into()]);
	let started = Instant::now();
	let mut new = Node::start("new", dir.0.join("new"), &args);
	let stop = Arc::new(AtomicBool::new(false));
	let watching = watch(&[&server, &new], Arc::clone(&stop));
	let (root, _) = new.wait("Dev network: ", deadline);
	if !root.contains(&format!("{outputs} first outputs")) {
		new.fail(&format!(
			"another network than of {outputs} outputs: {root}"
		));
	}
	let (_, ready_at) = new.wait("Server is ready!", deadline);
	let (root, _) = new.wait(" first outputs, the next position ", deadline);
	report("new node's root worked out in s", after(&root, "(in "));
	let (taking, _) = new.wait("Taking the state at ", deadline);
	let at = format!("{POINT} {point}");
	if !taking.starts_with(&format!("Taking the state at {at}")) {
		new.fail(&format!("taking another state than at {at}: {taking}"));
	}
	let (took, took_at) = new.wait("Took the state at ", deadline);
	if !took.starts_with(&format!("Took the state at {at}: ")) {
		new.fail(&format!("took another state than at {at}: {took}"));
	}
	report("new node's state taken in s", secs(took_at - ready_at));
	report(
		"new node's state: pieces fetched",
		after(&took, "outputs placed, "),
	);
	let (_, synced_at) = new.wait(&format!("Took block {BLOCKS} {tip} "), deadline);
	report("new node synced in s", secs(synced_at - ready_at));
	report("new node, from its start, in s", secs(synced_at - started));
	stop.store(true, Ordering::Relaxed);
	watching.join().unwrap();
	report("new node's disk in MB", size_of_dir(&new.dir) >> 20);
	report("server's most memory in MB", server.most_mb());
	report("new node's most memory in MB", new.most_mb());
	report("in all, in s", secs(began.elapsed()));

	// Only the blocks after the point were taken: the rest is the state's.
	for height in 1..=POINT {
		if new.line(&format!("Took block {height} ")).is_some() {
			new.fail(&format!("it took block {height}, below the point"));
		}
	}
	assert!(new.line(&format!("Took block {} ", POINT + 1)).is_some());
	if new.most_mb() > most {
		new.fail(&format!("it had {} MB, more than {most}", new.most_mb()));
	}
}
