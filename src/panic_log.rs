//! What a panic does to the node.
//!
//! A panic is a bug, and stops the whole node, whichever thread it's on:
//! `panic = "abort"` in `Cargo.toml` sees to that, for the node, not the
//! tests. (Otherwise only the thread would stop, and the node would go on
//! without its timer, say, looking alive.) The node can be killed at any
//! moment without harm, so a restart is safer than carrying on in a state
//! nobody planned for.
//!
//! All this adds is a line in the main log first, saying why.

use crate::logger::{LogName, open_log_file, panic_line};
use std::io::Write;
use std::panic::{self, PanicHookInfo};
use std::path::{Path, PathBuf};
use std::thread;
use std::time::SystemTime;

/// From now on, a panic on any thread is logged to the main log, at `path`,
/// before it goes to stderr as usual.
pub fn install(path: PathBuf) {
	let usual = panic::take_hook();
	panic::set_hook(Box::new(move |info| {
		log(&path, info);
		usual(info);
	}));
}

/// How long a thread's stack is: a little less than the 2 MiB it would be. Linux may back
/// 2 MiB with one page of that size ("huge pages"), if as much is free for it in one piece:
/// then a thread has all of its stack in memory, and not just what it uses of it. That was
/// 59 MB for a node's threads, on Linux on arm64.
pub const STACK: usize = (2 << 20) - (64 << 10);

/// Starts a thread with a name, so a panic says which it was. Panics if the
/// OS can't start one, as `thread::spawn` does: only at startup.
pub fn named_thread(name: &str, run: impl FnOnce() + Send + 'static) -> thread::JoinHandle<()> {
	let thread = thread::Builder::new()
		.name(name.to_string())
		.stack_size(STACK);
	let thread = thread.spawn(run);
	thread.expect("the OS can't start a thread")
}

/// Opens the log itself rather than using the node's logger: the panic may
/// have happened inside it, with its lock held.
fn log(path: &Path, info: &PanicHookInfo<'_>) {
	let thread = thread::current();
	let line = panic_line(
		SystemTime::now(),
		thread.name().unwrap_or("unnamed"),
		&info.to_string(),
	);
	if let Ok(mut file) = open_log_file(LogName::Main, path) {
		let _ = file.write_all(line.as_bytes());
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::test_support::temp_dir;
	use std::fs;

	#[test]
	fn a_panic_is_logged_with_its_thread() {
		// The hook is the whole process's: it's put back as it was, and a
		// panic in another test meanwhile only adds a line here.
		let dir = temp_dir("panic-log");
		let path = dir.join("main.log");
		let usual = panic::take_hook();
		install(path.clone());
		let ended = named_thread("panicker", || panic!("on purpose,\nin two lines")).join();
		let named = thread::Builder::new()
			.spawn(|| panic!("of no name"))
			.unwrap()
			.join();
		drop(panic::take_hook());
		panic::set_hook(usual);
		assert!(ended.is_err() && named.is_err());
		let log = fs::read_to_string(&path).unwrap();
		let lines: Vec<&str> = log.lines().collect();
		let ours = |thread: &str, message: &str| {
			let line = format!("PANIC in thread '{thread}': ");
			lines
				.iter()
				.any(|l| l.contains(&line) && l.contains(message) && l.starts_with('['))
		};
		assert!(ours("panicker", "on purpose, in two lines"), "{log}");
		assert!(ours("unnamed", "of no name"), "{log}");
		// A log that can't be opened: nothing written, and no harm.
		let usual = panic::take_hook();
		install(dir.join("no such dir").join("main.log"));
		let ended = named_thread("panicker", || panic!("unlogged")).join();
		drop(panic::take_hook());
		panic::set_hook(usual);
		assert!(ended.is_err());
		assert!(!dir.join("no such dir").exists());
		fs::remove_dir_all(&dir).unwrap();
	}
}
