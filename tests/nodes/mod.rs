//! Nodes run as their own processes, for tests of more than one.

// (Each test uses what it needs of it.)
#![allow(dead_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

/// A number from the environment.
pub fn setting(name: &str, default: u64) -> u64 {
	std::env::var(name).map_or(default, |n| {
		n.parse().unwrap_or_else(|_| panic!("{name} is a number"))
	})
}

/// The file in a node's data directory of what it prints as it fails.
const PRINTED: &str = "printed.txt";

/// A node, run as its own process, of a data directory of its own.
pub struct Node {
	pub name: &'static str,
	pub child: Child,
	pub dir: PathBuf,
}

impl Node {
	pub fn start(name: &'static str, dir: PathBuf, args: &[String]) -> Self {
		Self::with(name, dir, args, Stdio::null)
	}

	/// One whose prompt is used: its stdin and stdout are the child's.
	pub fn typed(name: &'static str, dir: PathBuf, args: &[String]) -> Self {
		Self::with(name, dir, args, Stdio::piped)
	}

	fn with(name: &'static str, dir: PathBuf, args: &[String], ends: fn() -> Stdio) -> Self {
		fs::create_dir_all(&dir).unwrap();
		let printed = fs::File::create(dir.join(PRINTED)).unwrap();
		let child = Command::new(env!("CARGO_BIN_EXE_tabminer"))
			.args(args)
			.arg("--data-dir")
			.arg(&dir)
			.args(["--seed", "none", "--disable-request-log"])
			.stdin(ends())
			.stdout(ends())
			.stderr(printed)
			.spawn()
			.unwrap();
		Self { name, child, dir }
	}

	/// Its main log's lines so far.
	pub fn log(&self) -> Vec<String> {
		let log = fs::read_to_string(self.dir.join("main.log")).unwrap_or_default();
		log.lines().map(String::from).collect()
	}

	/// The first of its lines with `what`, from it on.
	pub fn line(&self, what: &str) -> Option<String> {
		let log = self.log();
		let line = log.iter().find_map(|line| Some(&line[line.find(what)?..]));
		line.map(String::from)
	}

	/// The first line with `what`, waited for till `deadline`: when it came.
	pub fn wait(&mut self, what: &str, deadline: Instant) -> (String, Instant) {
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

	pub fn fail(&self, why: &str) -> ! {
		let printed = fs::read_to_string(self.dir.join(PRINTED)).unwrap_or_default();
		let (name, tail) = (self.name, self.tail());
		panic!("{name}: {why}; it printed:\n{printed}\nand its log ends:\n{tail}");
	}

	/// How its log ends.
	pub fn tail(&self) -> String {
		let log = self.log();
		log[log.len().saturating_sub(40)..].join("\n")
	}
}

impl Drop for Node {
	fn drop(&mut self) {
		let _ = self.child.kill();
		let _ = self.child.wait();
	}
}

/// The directory the nodes' data goes in, removed after.
pub struct TestDir(PathBuf);

impl TestDir {
	pub fn new(name: &str) -> Self {
		let pid = std::process::id();
		Self(std::env::temp_dir().join(format!("tabminer-{pid}-{name}")))
	}

	pub fn path(&self) -> &Path {
		&self.0
	}
}

impl Drop for TestDir {
	fn drop(&mut self) {
		let _ = fs::remove_dir_all(&self.0);
	}
}
