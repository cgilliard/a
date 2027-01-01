//! A log recorded and replayed, with real nodes on the dev network.
//!
//! Two nodes mine and pay each other, and one between them records: neither
//! has another peer, so all that one makes gets to the other through it. It
//! mines and pays nothing itself, so its log has all there is. Then the log is
//! sent to a new node, which has to come to the same chain.
//!
//! And logs that are made, of payments and blocks, each sent to a new node.
//!
//! The node is built here first, in a target directory of its own. The nodes
//! listen on 127.0.0.1, on ports from `TABMINER_REPLAY_PORT`, or 62070: that and
//! the four after it, and the one two after those.

use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{Receiver, channel};
use std::thread;
use std::time::{Duration, Instant};

/// Something is wrong if anything here takes longer.
const HUNG: Duration = Duration::from_secs(300);

/// Until `done` gives something, for `what`.
fn wait<T>(what: &str, mut done: impl FnMut() -> Option<T>) -> T {
	let began = Instant::now();
	loop {
		if let Some(done) = done() {
			return done;
		}
		assert!(began.elapsed() < HUNG, "waiting for {what}");
		thread::sleep(Duration::from_millis(200));
	}
}

/// The node's program, built.
fn program() -> PathBuf {
	let here = Path::new(env!("CARGO_MANIFEST_DIR"));
	let target = here.join("target/node");
	let built = Command::new(env!("CARGO"))
		.args(["build", "--release", "--locked", "--features", "dev"])
		.args(["--bin", "tabminer", "--manifest-path"])
		.arg(here.join("../../Cargo.toml"))
		.arg("--target-dir")
		.arg(&target)
		.status();
	assert!(built.unwrap().success());
	target
		.join("release")
		.join(format!("tabminer{}", std::env::consts::EXE_SUFFIX))
}

/// A node, and what it's typed and says.
struct Node {
	child: Child,
	stdin: ChildStdin,
	said: Receiver<String>,
	dir: PathBuf,
}

impl Node {
	fn start(program: &Path, dir: PathBuf, port: u16, args: &[&str]) -> Self {
		std::fs::create_dir_all(&dir).unwrap();
		let mut child = Command::new(program)
			.args(["--network", "dev", "--no-proofs", "--seed", "none"])
			.args(["--listener", &format!("127.0.0.1:{port}"), "--data-dir"])
			.arg(&dir)
			.args(args)
			.stdin(Stdio::piped())
			.stdout(Stdio::piped())
			.stderr(Stdio::null())
			.spawn()
			.unwrap();
		let (says, said) = channel();
		let stdout = BufReader::new(child.stdout.take().unwrap());
		thread::spawn(move || {
			for line in stdout.lines().map_while(Result::ok) {
				let _ = says.send(line);
			}
		});
		let stdin = child.stdin.take().unwrap();
		let node = Self {
			child,
			stdin,
			said,
			dir,
		};
		wait("a node to start", || {
			let log = std::fs::read_to_string(node.dir.join("main.log")).ok()?;
			log.contains("Server is ready!").then_some(())
		});
		node
	}

	/// The first line it says, from now on, that begins with `begins`, once
	/// it's typed `typed`.
	fn asked(&mut self, typed: &str, begins: &str) -> String {
		writeln!(self.stdin, "{typed}").unwrap();
		loop {
			let line = self.said.recv_timeout(HUNG).expect("an answer");
			if line.starts_with(begins) {
				return line;
			}
		}
	}

	/// Its tip: `Block 7 5e0c...`.
	fn tip(&mut self) -> String {
		self.asked("status", "Block ")
	}

	fn height(&mut self) -> u32 {
		let tip = self.tip();
		tip.split(' ').nth(1).unwrap().parse().unwrap()
	}

	fn quit(mut self) -> PathBuf {
		writeln!(self.stdin, "quit").unwrap();
		assert!(self.child.wait().unwrap().success());
		self.dir.clone()
	}
}

impl Drop for Node {
	fn drop(&mut self) {
		let _ = self.child.kill();
		let _ = self.child.wait();
	}
}

struct TestDir(PathBuf);

impl Drop for TestDir {
	fn drop(&mut self) {
		let _ = std::fs::remove_dir_all(&self.0);
	}
}

/// The first of the ports.
fn port() -> u16 {
	std::env::var("TABMINER_REPLAY_PORT").map_or(62070, |port| port.parse().unwrap())
}

/// What a node a log is sent to is told: to do nothing of its own.
const QUIET: [&str; 4] = ["--no-mine", "--no-wallet", "--max-outbound-peers", "0"];

/// What `replay` says of sending `log` to the node at `port`, by `options`.
fn replay(log: &Path, port: u16, options: &[&str]) -> String {
	let replayed = Command::new(env!("CARGO_BIN_EXE_replay"))
		.args(options)
		.arg(format!("127.0.0.1:{port}"))
		.arg(log)
		.output()
		.unwrap();
	let said = String::from_utf8(replayed.stdout).unwrap();
	println!("{said}");
	let failed = String::from_utf8(replayed.stderr).unwrap();
	assert!(replayed.status.success(), "{failed}");
	said
}

#[test]
fn a_node_takes_payments_and_blocks_that_were_made() {
	let program = program();
	let dir = TestDir(std::env::temp_dir().join(format!("tabminer-made-{}", std::process::id())));
	let mut node = Node::start(&program, dir.0.join("node"), port() + 4, &QUIET);
	let log = dir.0.join("mempool.log");
	let made = Command::new(env!("CARGO_BIN_EXE_make"))
		.args([
			"mempool",
			"--rate",
			"5",
			"--for",
			"12s",
			"--blocks-every",
			"5s",
		])
		.args(["--mined", "4", "--hosts", "30"])
		.arg(&log)
		.status();
	assert!(made.unwrap().success());
	// (It fails if a payment isn't passed on, or the node has others at the end
	// than it's to have.)
	let numbers = dir.0.join("numbers");
	let numbers = numbers.to_str().unwrap();
	let said = replay(&log, port() + 4, &["--ended", "0", "--save", numbers]);
	assert!(said.contains("60 told of; the node passed on 60,"));
	let known = Path::new("/proc/net/udp").exists();
	assert_eq!(said.contains("\nThe node's memory: "), known);
	// The last block has four of them.
	assert!(said.contains("56 transactions. Of the log's 56, 0 missing; and 0 others."));
	assert!(node.tip().starts_with("Block 4 "));
	node.quit();
	// It's no slower than itself.
	let compared = Command::new(env!("CARGO_BIN_EXE_compare"))
		.args([numbers, "--", numbers])
		.status();
	assert!(compared.unwrap().success());
}

/// Blocks as full as they may be, which spend from all over a state that's
/// filled before, and have files and stamps that the node takes and passes on.
#[test]
fn a_node_takes_full_blocks_that_were_made() {
	let program = program();
	let dir = TestDir(std::env::temp_dir().join(format!("tabminer-full-{}", std::process::id())));
	let outputs = "64000";
	let args = [&QUIET[..], &["--debug-fill-outputs", outputs]].concat();
	let port = port() + 6;
	let mut node = Node::start(&program, dir.0.join("node"), port, &args);
	let log = dir.0.join("blocks.log");
	let made = Command::new(env!("CARGO_BIN_EXE_make"))
		.args([
			"blocks",
			"--outputs",
			outputs,
			"--rate",
			"2",
			"--for",
			"10s",
		])
		.args(["--blocks-every", "5s", "--mined", "1", "--hosts", "12"])
		.args(["--files", "2", "--stamps", "3000"])
		.arg(&log)
		.status();
	assert!(made.unwrap().success());
	// What it says the node is to be started with is what it was.
	let first = std::fs::read_to_string(&log).unwrap();
	let first = first.lines().next().unwrap();
	assert!(first.ends_with(&args[2..].join(" ")), "{first}");
	let said = replay(&log, port, &["--ended", "0"]);
	assert!(said.contains("20 told of; the node passed on 20,"));
	// All that a node asks for to have a file is in the log.
	assert!(said.contains("Files: 4 told of; the node passed on 4,"));
	assert!(said.contains("leaves, by the part: 32 told of; the node passed on 32,"));
	assert!(said.contains("It asked for what isn't in the log: none."));
	// (The first came too soon to have any of them.)
	assert!(said.contains("19 transactions. Of the log's 19, 0 missing; and 0 others."));
	assert!(node.tip().starts_with("Block 4 "));
	node.quit();
}

#[test]
fn a_recorded_log_brings_a_new_node_to_the_same_chain() {
	let program = program();
	let dir = TestDir(std::env::temp_dir().join(format!("tabminer-replay-{}", std::process::id())));
	let port = port();
	let start =
		|name: &str, n: u16, args: &[&str]| Node::start(&program, dir.0.join(name), port + n, args);

	let mut records = start(
		"records",
		0,
		&[&QUIET[..], &["--verbose-request-log"]].concat(),
	);
	let through = format!("127.0.0.1:{port}");
	let makes = [
		"--peer",
		&through,
		"--max-outbound-peers",
		"1",
		"--max-addresses",
		"1",
	];
	let makes = [&makes[..], &["--debug-block-every", "2s"]].concat();
	let mut one = start("one", 1, &makes);
	let mut other = start("other", 2, &makes);
	let addresses = [&mut other, &mut one].map(|node| node.asked("address", "tab1"));
	// How many transactions it has asked for: all are payments.
	let log = dir.0.join("records/request.log");
	let payments = || {
		let log = std::fs::read_to_string(&log).unwrap();
		log.matches(" <- GET_TX ").count()
	};
	wait("payments, and blocks", || {
		for (node, to) in [&mut one, &mut other].into_iter().zip(&addresses) {
			// (Refused, until it has mined a block that stays.)
			writeln!(node.stdin, "send 0.1 {to}\ny").unwrap();
		}
		thread::sleep(Duration::from_secs(1));
		(payments() >= 6 && records.height() >= 12).then_some(())
	});
	// One of them goes on alone, so the last tip is the only one there is.
	other.quit();
	let height = one.height().max(records.height());
	wait("the last blocks", || {
		(records.height() >= height + 3).then_some(())
	});
	one.quit();
	let tip = wait("the last of it", || {
		let tip = records.tip();
		thread::sleep(Duration::from_secs(1));
		(tip == records.tip()).then_some(tip)
	});
	records.quit();

	let mut new = start("new", 3, &QUIET);
	// (One host alone told of each payment, so one is lost if a packet of it is:
	// how many are is chance, and not looked at here.)
	let options = ["--speed", "4", "--ended", "0", "--lost", "1000"];
	let said = replay(&log, port + 3, &options);
	assert_eq!(new.tip(), tip);
	new.quit();
	// What one made, the other asked for: and so of the new node.
	for kind in ["GET_BLOCK", "GET_TX"] {
		let row = said
			.lines()
			.find(|line| line.starts_with(kind))
			.expect(kind);
		let asked: u32 = row.split_whitespace().nth(1).unwrap().parse().unwrap();
		assert!(asked > 0, "{row}");
	}
}
