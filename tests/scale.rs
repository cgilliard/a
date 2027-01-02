//! The node at the size of a chain that has run for years, on the dev
//! network (`src/dev.rs`). Slow, and needs a lot of disk and memory, so
//! ignored; CI has a job for each. To run one:
//!
//! ```text
//! cargo test --release --features dev --test scale -- --ignored --nocapture <its name>
//! ```
//!
//! **`a_fresh_node_takes_a_large_state`**: a new node takes a state of many
//! outputs from the one node that has it, at a sync point, by the chain's real
//! proof, and then the blocks after it. `TABMINER_SCALE_OUTPUTS` says how many
//! outputs the state has: 2 million if not set, and 180 million nightly
//! (`scale.yml`), about as many as Bitcoin has. Each takes about 75 bytes of
//! disk for each node, in the temporary directory, removed after. The node that
//! has it mines, which takes some 5 GB of memory. `TABMINER_SCALE_SPACING` says
//! how many positions apart they are: 5 if not set. After 1,000 years of full
//! blocks it's 7,500, with 180 million unspent.
//!
//! **`a_new_node_syncs_a_year_of_headers`**: a new node syncs the headers of a
//! long chain from the one node that has it, then takes the state at a sync
//! point, and the blocks after it. The other makes the chain as it starts, of
//! blocks without proofs (`--debug-fill-blocks`). `TABMINER_SCALE_HEADERS` says
//! how many: a year's, 52,560, if not set, and 100,000 at the most. Each node
//! takes about 500 MB of disk.
//!
//! **`full_blocks_are_applied_on_a_large_state`**: a node with a state of many
//! outputs (`TABMINER_SCALE_OUTPUTS` and `_SPACING`, as above) takes blocks as full as they
//! may be, from another that made them as it started, without proofs
//! (`--debug-full-blocks`). Each spends 25,402 outputs from all over the state
//! and makes as many. It's all a node does with a block: it's fetched, checked,
//! passed on, and put in `blocks.dat` and the state (which alone is what the
//! storage benchmark times, `tests/store_bench.rs`). `TABMINER_SCALE_BLOCKS`
//! says how many: 10 if not set. Each node takes about 75 bytes of disk an
//! output, and 2 MB a block.
//!
//! `TABMINER_SCALE_MEMORY_MOST` is the most the new node may use, in MB: 488
//! if not set, the 512 million bytes we say one needs. `TABMINER_SCALE_PORT` is
//! the first of the six ports the nodes listen on, two for each test, at
//! 127.0.0.1: 62090 if not set.
//! `TABMINER_SCALE_MINUTES` is how long a test may take in all: 300 if not set.
//!
//! Every result is a line `SCALE <what>: <value>`. Times differ from machine
//! to machine, so none fails a test; what does is a node that doesn't take the
//! headers, the state at the point, or the chain after it, or the new node
//! going over its memory. Or taking more of it than one does that nobody
//! connects to: a node has all its memory from the start.

mod nodes;

use nodes::{Node, TestDir, setting};
use std::fs;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};
use tabminer::platform::{memory_by_kind, memory_of};
use tabminer::state::MAX_BODY;

/// What we say a node needs that doesn't mine (docs/protocol.md, "Memory"): 512 MB, in
/// MB of 2^20 bytes, as all of them here.
const NEEDS: u64 = 512_000_000 >> 20;
/// The most a node may take after its start, in MB: its threads' stacks, as they go deeper.
const GROWN: u64 = 8;
/// Sync points this many blocks apart.
const EVERY: u32 = 2;
/// Blocks mined: the new node takes the state at `POINT`, a spacing below,
/// and then the blocks after it.
const BLOCKS: u32 = 3 * EVERY;
const POINT: u32 = BLOCKS - EVERY;

fn report(what: &str, value: impl std::fmt::Display) {
	println!("SCALE {what}: {value}");
}

/// The most memory a node had, in bytes, as it was looked at now and then,
/// or as the OS kept it.
#[derive(Clone, Default)]
struct Most(Arc<AtomicU64>);

impl Most {
	fn mb(&self) -> u64 {
		self.0.load(Ordering::Relaxed) >> 20
	}
}

/// Looks at the memory of `nodes` every second till `stop`.
fn watch(nodes: &[(&Node, &Most)], stop: Arc<AtomicBool>) -> thread::JoinHandle<()> {
	let watched: Vec<_> = nodes
		.iter()
		.map(|(node, most)| (node.child.id(), Most::clone(most)))
		.collect();
	thread::spawn(move || {
		while !stop.load(Ordering::Relaxed) {
			for (pid, most) in &watched {
				if let Some((now, peak)) = memory_of(*pid) {
					most.0
						.fetch_max(now.max(peak.unwrap_or(0)), Ordering::Relaxed);
				}
			}
			thread::sleep(Duration::from_secs(1));
		}
	})
}

/// Where the memory of `node` is, where the OS says: it differs from one machine to another.
fn report_kinds(node: &Node) {
	for kind in memory_by_kind(node.child.id()) {
		report("of its memory", kind);
	}
}

/// What a node has, in bytes, that nobody connects to, once it takes no more, for five
/// seconds: it does nothing, so all it has is what it takes as it starts. (It goes on taking
/// it for a while after it says it's ready, and not evenly.)
fn alone(dir: &Path, listener: String, deadline: Instant) -> u64 {
	let args = "--seed none --no-mine --no-wallet --listener";
	let mut args: Vec<String> = args.split(' ').map(String::from).collect();
	args.push(listener);
	let mut node = Node::start("alone", dir.join("alone"), &args);
	node.wait("Server is ready!", deadline);
	let (mut had, mut same) = (0, 0);
	loop {
		let Some((now, _)) = memory_of(node.child.id()) else {
			node.fail("its memory can't be told");
		};
		if now >= had + (1 << 20) {
			(had, same) = (now, 0);
		} else if same == 5 {
			report_kinds(&node);
			return now;
		}
		same += 1;
		thread::sleep(Duration::from_secs(1));
	}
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

#[test]
#[ignore = "slow, and needs a lot of disk and memory"]
fn a_fresh_node_takes_a_large_state() {
	let outputs = setting("TABMINER_SCALE_OUTPUTS", 2_000_000);
	let spacing = setting("TABMINER_SCALE_SPACING", 5);
	let most = setting("TABMINER_SCALE_MEMORY_MOST", NEEDS);
	let port = setting("TABMINER_SCALE_PORT", 62_090);
	let minutes = setting("TABMINER_SCALE_MINUTES", 300);
	let began = Instant::now();
	let deadline = began + Duration::from_secs(60 * minutes);
	let dir = TestDir::new("scale");
	report("outputs", outputs);
	report("positions from one to the next", spacing);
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
			"--debug-spacing".into(),
			spacing.to_string(),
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
	let mut server = Node::start("server", dir.path().join("server"), &args);
	let stop = Arc::new(AtomicBool::new(false));
	let (server_most, new_most) = (Most::default(), Most::default());
	let watching = watch(&[(&server, &server_most)], Arc::clone(&stop));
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

	let idle = alone(dir.path(), listen(1), deadline) >> 20;
	report("memory of a node alone in MB", idle);

	// The new node: it has only the first state's root, and takes the state
	// from the other at the point.
	let mut args = dev("--debug-genesis-outputs");
	args.extend(["--listener".into(), listen(1), "--peer".into(), listen(0)]);
	// Neither mining nor a wallet: what it measures is the sync alone.
	args.extend(["--no-mine".into(), "--no-wallet".into()]);
	let started = Instant::now();
	let mut new = Node::start("new", dir.path().join("new"), &args);
	let stop = Arc::new(AtomicBool::new(false));
	let both = [(&server, &server_most), (&new, &new_most)];
	let watching = watch(&both, Arc::clone(&stop));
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
	report("server's most memory in MB", server_most.mb());
	report("new node's most memory in MB", new_most.mb());
	report("in all, in s", secs(began.elapsed()));

	// Only the blocks after the point were taken: the rest is the state's.
	for height in 1..=POINT {
		if new.line(&format!("Took block {height} ")).is_some() {
			new.fail(&format!("it took block {height}, below the point"));
		}
	}
	assert!(new.line(&format!("Took block {} ", POINT + 1)).is_some());
	// It had all its memory from the start, whatever it has done since: headers, a state and
	// blocks, checked and proven. (But for the map of the state's file, about 1 MB a GB. That's
	// made anew each time the file has grown by one, and macOS seems to keep some of what was
	// freed: nodes had 29 to 32 MB more there with 11 GB, and none with little.)
	let grown = new_most.mb().saturating_sub(idle);
	report("new node's memory since its start in MB", grown);
	report_kinds(&new);
	let map = 3 * (size_of_dir(&new.dir) >> 30);
	if grown > GROWN + map {
		new.fail(&format!("it took {grown} MB more than it starts with"));
	}
	if new_most.mb() > most {
		new.fail(&format!("it had {} MB, more than {most}", new_most.mb()));
	}
}

#[test]
#[ignore = "slow, and needs a lot of disk"]
fn a_new_node_syncs_a_year_of_headers() {
	let headers = setting("TABMINER_SCALE_HEADERS", 365 * 144);
	let most = setting("TABMINER_SCALE_MEMORY_MOST", NEEDS);
	let port = setting("TABMINER_SCALE_PORT", 62_090) + 2;
	let minutes = setting("TABMINER_SCALE_MINUTES", 300);
	let began = Instant::now();
	let deadline = began + Duration::from_secs(60 * minutes);
	let dir = TestDir::new("headers");
	report("headers", headers);
	let args = |at: u64, more: &[String]| -> Vec<String> {
		let args = format!(
			"--network dev --no-proofs --no-mine --no-wallet --listener 127.0.0.1:{}",
			port + at
		);
		let args = args.split(' ').map(String::from);
		args.chain(more.iter().cloned()).collect()
	};

	// The node with the chain: it makes it as it starts.
	let fill = ["--debug-fill-blocks".into(), headers.to_string()];
	let mut server = Node::start("server", dir.path().join("server"), &args(0, &fill));
	let made = format!("Dev network: made a chain of {headers} blocks, to ");
	let (line, _) = server.wait(&made, deadline);
	let tip = after(&line, &made).to_string();
	report("server's chain made in s", after(&line, "(in "));
	server.wait("Server is ready!", deadline);
	report("server's disk in MB", size_of_dir(&server.dir) >> 20);

	// The new node: it has the first header alone.
	let peer = ["--peer".into(), format!("127.0.0.1:{port}")];
	let mut new = Node::start("new", dir.path().join("new"), &args(1, &peer));
	let stop = Arc::new(AtomicBool::new(false));
	let (server_most, new_most) = (Most::default(), Most::default());
	let both = [(&server, &server_most), (&new, &new_most)];
	let watching = watch(&both, Arc::clone(&stop));
	let (_, ready_at) = new.wait("Server is ready!", deadline);
	let (synced, headers_at) = new.wait("Synced the headers of the chain to ", deadline);
	let all = format!("{headers} {tip}: {headers} above ours, in ");
	if !synced.contains(&all) {
		new.fail(&format!("synced others than to {headers} {tip}: {synced}"));
	}
	let took = after(&synced, &all);
	report("new node's headers synced in s", took);
	let took: f64 = took.parse().unwrap();
	report(
		"new node's headers a second",
		(headers as f64 / took.max(0.01)) as u64,
	);
	let (taken, taken_at) = new.wait("Took the state at ", deadline);
	let point: u64 = after(&taken, "Took the state at ").parse().unwrap();
	report("new node's state taken at", point);
	report("new node's state taken in s", secs(taken_at - headers_at));
	let (_, synced_at) = new.wait(&format!("Took block {headers} {tip} "), deadline);
	report("new node's blocks taken in s", secs(synced_at - taken_at));
	let log = new.log();
	let blocks = log.iter().filter(|line| line.contains("Took block "));
	let (mut heights, mut applied) = (Vec::new(), 0.0);
	for line in blocks {
		heights.push(after(line, "Took block ").parse::<u64>().unwrap());
		applied += after(line, "applied in ").parse::<f64>().unwrap();
	}
	report("of which applying them took, in s", format!("{applied:.1}"));
	report("new node synced in s", secs(synced_at - ready_at));
	stop.store(true, Ordering::Relaxed);
	watching.join().unwrap();
	report("new node's disk in MB", size_of_dir(&new.dir) >> 20);
	report("server's most memory in MB", server_most.mb());
	report("new node's most memory in MB", new_most.mb());
	report_kinds(&new);
	report("in all, in s", secs(began.elapsed()));

	// Of the blocks, only those after the point: the rest is headers, and the
	// state's.
	if !heights.iter().copied().eq(point + 1..=headers) {
		new.fail(&format!("it took the blocks {heights:?} after {point}"));
	}
	if new_most.mb() > most {
		new.fail(&format!("it had {} MB, more than {most}", new_most.mb()));
	}
}

#[test]
#[ignore = "slow, and needs a lot of disk"]
fn full_blocks_are_applied_on_a_large_state() {
	let outputs = setting("TABMINER_SCALE_OUTPUTS", 2_000_000);
	let spacing = setting("TABMINER_SCALE_SPACING", 5);
	let blocks = setting("TABMINER_SCALE_BLOCKS", 10);
	let most = setting("TABMINER_SCALE_MEMORY_MOST", NEEDS);
	let port = setting("TABMINER_SCALE_PORT", 62_090) + 4;
	let minutes = setting("TABMINER_SCALE_MINUTES", 300);
	let began = Instant::now();
	let deadline = began + Duration::from_secs(60 * minutes);
	let dir = TestDir::new("full");
	report("outputs", outputs);
	report("positions from one to the next", spacing);
	report("full blocks", blocks);
	let args = |at: u64, more: &str| -> Vec<String> {
		let args = format!(
			"--network dev --no-proofs --no-mine --no-wallet --listener 127.0.0.1:{} \
			 --debug-fill-outputs {outputs} --debug-spacing {spacing} {more}",
			port + at
		);
		args.split_whitespace().map(String::from).collect()
	};

	// The node with the blocks: it makes them as it starts.
	let full = format!("--debug-fill-blocks {blocks} --debug-full-blocks");
	let mut server = Node::start("server", dir.path().join("server"), &args(0, &full));
	let wrote = format!("wrote its {outputs} first outputs to the state (in ");
	let (line, _) = server.wait(&wrote, deadline);
	report("server's state written in s", after(&line, &wrote));
	let made = format!("Dev network: made a chain of {blocks} blocks, to ");
	let (line, _) = server.wait(&made, deadline);
	let tip = after(&line, &made).to_string();
	report("server's blocks made in s", after(&line, "(in "));
	server.wait("Server is ready!", deadline);

	// The other has the same state, and none of the blocks.
	let peer = format!("--peer 127.0.0.1:{port}");
	let mut node = Node::start("node", dir.path().join("node"), &args(1, &peer));
	let stop = Arc::new(AtomicBool::new(false));
	let (server_most, node_most) = (Most::default(), Most::default());
	let both = [(&server, &server_most), (&node, &node_most)];
	let watching = watch(&both, Arc::clone(&stop));
	let (_, ready_at) = node.wait("Server is ready!", deadline);
	let (_, taken_at) = node.wait(&format!("Took block {blocks} {tip} "), deadline);
	stop.store(true, Ordering::Relaxed);
	watching.join().unwrap();

	// Each of them, in order, and as full as one may be: not half a hundredth less.
	let log = node.log();
	let taken = log.iter().filter(|line| line.contains("Took block "));
	let mut times = Vec::new();
	for (line, height) in taken.zip(1..) {
		let bytes: usize = after(line, "(").parse().unwrap();
		let is_next = after(line, "Took block ") == height.to_string();
		if !is_next || bytes < MAX_BODY - MAX_BODY / 200 {
			node.fail(&format!("not full block {height}: {line}"));
		}
		if height == 1 {
			report("a block's bytes", bytes);
		}
		times.push(after(line, "applied in ").parse::<f64>().unwrap());
	}
	if times.len() as u64 != blocks {
		node.fail(&format!("it took {} blocks of {blocks}", times.len()));
	}
	report("the first block applied in s", format!("{:.3}", times[0]));
	times.sort_by(f64::total_cmp);
	let (median, longest) = (times[times.len() / 2], times[times.len() - 1]);
	report("a block applied in s, the median", format!("{median:.3}"));
	report("a block applied in s, the longest", format!("{longest:.3}"));
	let all: f64 = times.iter().sum();
	report("all of them applied in s", format!("{all:.1}"));
	report("all fetched and applied in s", secs(taken_at - ready_at));
	report("node's disk in MB", size_of_dir(&node.dir) >> 20);
	report("server's most memory in MB", server_most.mb());
	report("node's most memory in MB", node_most.mb());
	report("in all, in s", secs(began.elapsed()));
	if node_most.mb() > most {
		node.fail(&format!("it had {} MB, more than {most}", node_most.mb()));
	}
}
