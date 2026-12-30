//! `compare`: whether a node is clearly slower than an older one, by what
//! `replay --save` kept of runs of the same log at each.

use loadtest::numbers::{Numbers, compare};
use std::process::ExitCode;

const USAGE: &str = "\
Compares what replay --save kept of runs at two nodes, by the best of each one's runs,
and fails if today's node is clearly slower than the older one: something took half
as long again, and a tenth of a second longer. Or if it had a fifth more memory.

Usage: compare <older node's file>... -- <today's file>...
";

/// The best of the runs in the files `names`.
fn best(names: &[String]) -> Result<Numbers, String> {
	let read = |name: &String| {
		let text = std::fs::read_to_string(name).map_err(|error| format!("{name}: {error}"))?;
		Numbers::read(&text).ok_or_else(|| format!("{name}: not what replay --save writes"))
	};
	let runs = names.iter().map(read).collect::<Result<Vec<_>, _>>()?;
	Ok(Numbers::best(&runs))
}

/// Whether today's is no slower.
fn run(args: &[String]) -> Result<bool, String> {
	let mut sides = args.split(|arg| arg == "--");
	let (Some(older), Some(today), None) = (sides.next(), sides.next(), sides.next()) else {
		return Err("which are the older node's, and which today's?".to_string());
	};
	if older.is_empty() || today.is_empty() {
		return Err("there's nothing to compare with".to_string());
	}
	let (table, faults) = compare(&best(older)?, &best(today)?);
	print!("{table}");
	for fault in &faults {
		println!("SLOWER: {fault}.");
	}
	Ok(faults.is_empty())
}

fn main() -> ExitCode {
	let args: Vec<String> = std::env::args().skip(1).collect();
	if args.iter().any(|arg| arg == "--help" || arg == "-h") {
		print!("{USAGE}");
		return ExitCode::SUCCESS;
	}
	match run(&args) {
		Ok(true) => ExitCode::SUCCESS,
		Ok(false) => ExitCode::from(2),
		Err(error) => {
			eprintln!("error: {error}\nTry 'compare --help'.");
			ExitCode::FAILURE
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn files_are_compared_or_whats_wrong_is_said() {
		let dir = std::env::temp_dir().join(format!("tabminer-compare-{}", std::process::id()));
		std::fs::create_dir_all(&dir).unwrap();
		let write = |name: &str, text: &str| {
			let path = dir.join(name);
			std::fs::write(&path, text).unwrap();
			path.to_str().unwrap().to_string()
		};
		let quick = write("quick", "1000000 a, half\n");
		let slow = write("slow", "2000000 a, half\n");
		let bad = write("bad", "a\n");
		let sides = |older: &[&String], today: &[&String]| {
			let middle = "--".to_string();
			let all = older.iter().copied().chain([&middle]);
			let all: Vec<String> = all.chain(today.iter().copied()).cloned().collect();
			run(&all)
		};
		assert_eq!(sides(&[&slow], &[&quick]), Ok(true));
		assert_eq!(sides(&[&quick], &[&slow]), Ok(false));
		assert_eq!(sides(&[&slow, &quick], &[&slow]), Ok(false));
		assert_eq!(sides(&[&quick], &[&slow, &quick]), Ok(true));
		for (older, today, why) in [
			(&[][..], &[&slow][..], "nothing to compare"),
			(&[&slow][..], &[][..], "nothing to compare"),
			(&[&bad][..], &[&slow][..], "bad: not what"),
			(&[&slow][..], &[&"none".to_string()][..], "none: "),
		] {
			let said = sides(older, today).unwrap_err();
			assert!(said.contains(why), "{said}");
		}
		assert!(run(&[quick]).unwrap_err().contains("which are"));
		std::fs::remove_dir_all(&dir).unwrap();
	}
}
