//! The program itself: what it prints, and its exit status, when it doesn't
//! start a node.

use std::path::Path;
use std::process::{Command, Output};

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
