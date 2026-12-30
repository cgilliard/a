//! The program itself: what it prints and its exit status, when it doesn't
//! start a node and when it does.

use std::io::Write;
use std::path::Path;
use std::process::{Command, Output, Stdio};

fn run(args: &[&str]) -> Output {
	let program = env!("CARGO_BIN_EXE_tabminer");
	Command::new(program).args(args).output().unwrap()
}

#[test]
fn help_and_version_are_printed() {
	for (option, expected) in [
		("--help", "--data-dir"),
		("--version", env!("CARGO_PKG_VERSION")),
	] {
		let output = run(&[option]);
		assert!(output.status.success(), "{option}: {output:?}");
		let printed = String::from_utf8(output.stdout).unwrap();
		assert!(printed.contains(expected), "{option}: {printed}");
		assert!(output.stderr.is_empty(), "{option}");
	}
}

#[test]
fn a_wrong_option_is_an_error() {
	let output = run(&["--no-such-option"]);
	assert_eq!(output.status.code(), Some(1), "{output:?}");
	let printed = String::from_utf8(output.stderr).unwrap();
	assert!(printed.starts_with("error: "), "{printed}");
	assert!(printed.contains("--no-such-option"), "{printed}");
	assert!(printed.contains("tabminer --help"), "{printed}");
}

/// A data directory that's a file: nothing is written anywhere.
#[test]
fn a_node_that_cannot_start_is_an_error() {
	let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
	let output = run(&["--data-dir", file.to_str().unwrap()]);
	assert_eq!(output.status.code(), Some(1), "{output:?}");
	let printed = String::from_utf8(output.stderr).unwrap();
	assert!(printed.starts_with("error: "), "{printed}");
}

/// The program run on `dir` as a node that mines nothing and reaches nobody,
/// with a wallet of one address (each takes a while to make), and `typed` typed
/// at it, which is to end with `quit`.
fn node(dir: &Path, typed: &str) -> Output {
	let mut node = Command::new(env!("CARGO_BIN_EXE_tabminer"))
		.arg("--data-dir")
		.arg(dir)
		.args(["--listener", "127.0.0.1:0", "--seed", "none", "--no-mine"])
		.args(["--peer", "127.0.0.1:9", "--max-addresses", "1"])
		.stdin(Stdio::piped())
		.stdout(Stdio::piped())
		.stderr(Stdio::piped())
		.spawn()
		.unwrap();
	// (One that can't start reads nothing.)
	let _ = node.stdin.take().unwrap().write_all(typed.as_bytes());
	node.wait_with_output().unwrap()
}

/// A node as an operator runs it: it makes a wallet, answers what's typed,
/// and stops at `quit`; started again, it's as it was. In unit tests a node
/// has no prompt, and syncs nothing to the disk.
#[test]
fn a_node_answers_at_its_prompt_and_is_as_it_was_when_started_again() {
	let dir = std::env::temp_dir().join(format!("tabminer-command-{}", std::process::id()));
	let _ = std::fs::remove_dir_all(&dir);
	let said = |typed: &str| {
		let output = node(&dir, typed);
		let errors = String::from_utf8(output.stderr).unwrap();
		assert_eq!(output.status.code(), Some(0), "{errors}");
		String::from_utf8(output.stdout).unwrap()
	};
	// (Not printed if they aren't there: the words are among them.)
	let line = |said: &str, begins: &str| {
		let line = said.lines().find(|line| line.starts_with(begins));
		line.unwrap_or_else(|| panic!("no line '{begins}..'"))
			.to_string()
	};
	let first = said("status\naddress\npeers\nseed\nquit\n");
	line(&first, "Block 0 ");
	line(&first, "0 connected ");
	let (address, words) = (line(&first, "tab1"), line(&first, "Recovery phrase: "));
	assert_eq!(words.split_whitespace().count(), 2 + 12);
	let again = said("address\nseed\nquit\n");
	assert_eq!(line(&again, "tab1"), address);
	// (Not printed if they differ.)
	assert!(line(&again, "Recovery phrase: ") == words);
	std::fs::remove_dir_all(&dir).unwrap();
}
