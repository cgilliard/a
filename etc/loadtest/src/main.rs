//! `replay`: sends the traffic of one or more request logs to a node.

use loadtest::hostile::Plan;
use loadtest::log::Log;
use loadtest::numbers::Numbers;
use loadtest::options::time;
use loadtest::play::play;
use loadtest::report::{Limits, faults, report};
use loadtest::traffic::Traffic;
use std::net::SocketAddrV4;
use std::process::ExitCode;

const USAGE: &str = "\
Sends the traffic of request logs to a node, as the hosts that sent it, and says
how the node did. The logs are those of a node given --verbose-request-log.

Usage: replay [options] <node's address:port> <log>...

The node is to begin with the chain that the logs' node began with, and to connect
to nobody: --no-mine --no-wallet --seed none --max-outbound-peers 0

      --speed <n>            send it <n> times as fast as it was logged (default 1)
      --hostile <kinds>      have hostile hosts there too, which cost the node as much as
                             they can: all, or some of these, as in costly,slow
                               strangers  never connect; introductions, asks, garbage
                               flood      connect, and send every kind of message
                               costly     transactions that take long to refuse, again
                                          and again: those that make --costly put there
                               unsigned   one of those, with a false signature
                               withheld   tell of each payment first, and never give it
                               blocks     tell of each block first; half of them give
                                          false parts of it, and the others none
                               leaves     the same with its leaves and files
                               greedy     always ask for as much as a host may
                               slow       the same, to be sent a byte a second
      --flood <n>            how many packets a second strangers send, and as many flood
                             (default 5000)
      --save <file>          write how long things took there, for compare: if
                             nothing was wrong, but that it may have been slow
      --waits <file>         write how long each ask waited there, a line each: when
                             it was sent (ms), its kind, the host's number, and how
                             long until the first part came and the last (us)
  It fails if the node answers wrongly, or doesn't come to the logs' last tip, or:
      --longest-wait <time>  an answer took longer than this to begin, e.g. 50ms
      --small-wait <time>    the same, of all but blocks, headers, state, leaves and
                             files, which are given to a few at a time
      --block-told <time>    a block took longer than this to be passed on
      --tx-told <time>       a transaction did
      --file-told <time>     a file or some leaves did, from when a host had them
      --lost <n>             more transactions than this weren't passed on that
                             were in the log, or more files and leaves (0 if not given)
      --unanswered <n>       more asks than this weren't answered whole
      --ended <n>            the node ended more connections than this
      --grown <MB>           it had more memory than it began with, by more than this
                             (if it's on this machine, and that's Linux)
";

struct Options {
	node: SocketAddrV4,
	logs: Vec<String>,
	speed: f64,
	hostile: Option<Plan>,
	save: Option<String>,
	waits: Option<String>,
	limits: Limits,
}

fn options(args: impl IntoIterator<Item = String>) -> Result<Options, String> {
	let mut args = args.into_iter();
	let (mut speed, mut limits, mut rest) = (1.0, Limits::default(), Vec::new());
	let (mut save, mut waits) = (None, None);
	let (mut kinds, mut flood) = (None, None);
	while let Some(arg) = args.next() {
		if !arg.starts_with("--") {
			rest.push(arg);
			continue;
		}
		let value = args.next().unwrap_or_default();
		let wrong = || format!("{arg} {value}: not one of its values");
		let count = || value.parse::<usize>().map_err(|_| wrong());
		match arg.as_str() {
			"--speed" => {
				let given = value.parse().ok();
				let given = given.filter(|n: &f64| (0.001..=1000.0).contains(n));
				speed = given.ok_or_else(wrong)?;
			}
			"--hostile" => kinds = Some(Plan::kinds(&value).ok_or_else(wrong)?),
			"--flood" => {
				let given = value.parse().ok().filter(|n| (1..=1_000_000).contains(n));
				flood = Some(given.ok_or_else(wrong)?);
			}
			"--save" if !value.is_empty() => save = Some(value),
			"--waits" if !value.is_empty() => waits = Some(value),
			"--longest-wait" => limits.longest_wait = Some(time(&value).ok_or_else(wrong)?),
			"--small-wait" => limits.small_wait = Some(time(&value).ok_or_else(wrong)?),
			"--block-told" => limits.block_told = Some(time(&value).ok_or_else(wrong)?),
			"--tx-told" => {
				limits.transaction_told = Some(time(&value).ok_or_else(wrong)?);
			}
			"--file-told" => limits.file_told = Some(time(&value).ok_or_else(wrong)?),
			"--lost" => limits.lost = count()?,
			"--unanswered" => limits.unanswered = Some(count()?),
			"--ended" => limits.ended = Some(count()?),
			"--grown" => limits.grown = Some(count()?),
			_ => return Err(format!("{arg}: no such option")),
		}
	}
	let mut rest = rest.into_iter();
	let node = rest.next().ok_or("which node?")?;
	let node = node
		.parse()
		.map_err(|_| format!("{node}: not an address:port"))?;
	let logs: Vec<String> = rest.collect();
	if logs.is_empty() {
		return Err("which log?".to_string());
	}
	if flood.is_some() && kinds.is_none() {
		return Err("--flood is for --hostile".to_string());
	}
	let flood = flood.unwrap_or(Plan::FLOOD);
	Ok(Options {
		node,
		logs,
		speed,
		hostile: kinds.map(|kinds| Plan { kinds, flood }),
		save,
		waits,
		limits,
	})
}

/// Whether it went as it should.
fn run(options: &Options) -> Result<bool, String> {
	let mut traffic = Traffic::default();
	for name in &options.logs {
		let of = |error: String| format!("{name}: {error}");
		let text = std::fs::read_to_string(name).map_err(|error| of(error.to_string()))?;
		let log = Log::read(&text).map_err(of)?;
		if log.lines.is_empty() {
			return Err(of("no packets".to_string()));
		}
		if let Some(node) = &log.node {
			println!("{name}: for {node}");
		}
		if log.missing > 0 {
			println!("{name}: {} packets are missing from it", log.missing);
		}
		traffic.add(&log);
	}
	let plan = options.hostile.as_ref();
	let played = play(&traffic, options.node, options.speed, plan)?;
	print!("{}", report(&traffic, &played));
	if let Some(path) = &options.waits {
		let written = std::fs::write(path, played.measured.waits());
		written.map_err(|error| format!("{path}: {error}"))?;
	}
	let wrong = faults(&traffic, &played, &options.limits.untimed());
	if let Some(path) = options.save.as_ref().filter(|_| wrong.is_empty()) {
		let written = std::fs::write(path, Numbers::of(&played).write());
		written.map_err(|error| format!("{path}: {error}"))?;
	}
	let faults = faults(&traffic, &played, &options.limits);
	for fault in &faults {
		println!("FAILED: {fault}.");
	}
	Ok(faults.is_empty())
}

fn main() -> ExitCode {
	let args: Vec<String> = std::env::args().skip(1).collect();
	if args.iter().any(|arg| arg == "--help" || arg == "-h") {
		print!("{USAGE}");
		return ExitCode::SUCCESS;
	}
	match options(args).and_then(|options| run(&options)) {
		Ok(true) => ExitCode::SUCCESS,
		Ok(false) => ExitCode::from(2),
		Err(error) => {
			eprintln!("error: {error}\nTry 'replay --help'.");
			ExitCode::FAILURE
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use loadtest::hostile::Kind;
	use std::time::Duration;

	fn read(line: &str) -> Result<Options, String> {
		options(line.split_whitespace().map(String::from))
	}

	#[test]
	fn options_are_read() {
		let line = "--speed 2.5 --save c 127.0.0.1:5 a.log --longest-wait 50ms --small-wait 20ms --block-told 1.5s --tx-told 1m \
		            b.log --lost 2 --unanswered 0 --ended 3 --grown 8 --file-told 20s --waits d";
		let options = read(line).unwrap();
		assert_eq!(options.node.port(), 5);
		assert_eq!(options.logs, ["a.log", "b.log"]);
		assert_eq!(options.speed, 2.5);
		assert_eq!(options.save.as_deref(), Some("c"));
		assert_eq!(options.waits.as_deref(), Some("d"));
		let limits = Limits {
			longest_wait: Some(Duration::from_millis(50)),
			small_wait: Some(Duration::from_millis(20)),
			block_told: Some(Duration::from_millis(1500)),
			transaction_told: Some(Duration::from_secs(60)),
			file_told: Some(Duration::from_secs(20)),
			lost: 2,
			unanswered: Some(0),
			ended: Some(3),
			grown: Some(8),
		};
		assert_eq!(options.limits, limits);
		assert_eq!(options.hostile, None);
		let plan = |line| read(line).unwrap().hostile.unwrap();
		let some = plan("127.0.0.1:5 a.log --hostile slow,costly --flood 7");
		assert_eq!(
			(some.kinds, some.flood),
			(vec![Kind::Slow, Kind::Costly], 7)
		);
		let all = plan("127.0.0.1:5 a.log --hostile all");
		assert_eq!((all.kinds.len(), all.flood), (9, Plan::FLOOD));
	}

	#[test]
	fn wrong_options_are_said() {
		for (line, why) in [
			("", "which node"),
			("127.0.0.1:5", "which log"),
			("localhost a.log", "address:port"),
			("--fast 127.0.0.1:5 a.log", "no such option"),
			("--speed 0 127.0.0.1:5 a.log", "--speed 0"),
			("--longest-wait 50 127.0.0.1:5 a.log", "--longest-wait 50"),
			("--longest-wait -1s 127.0.0.1:5 a.log", "--longest-wait -1s"),
			("127.0.0.1:5 a.log --ended", "--ended"),
			(
				"127.0.0.1:5 a.log --hostile slow,fast",
				"--hostile slow,fast",
			),
			("127.0.0.1:5 a.log --flood 5", "--flood is for"),
			("127.0.0.1:5 a.log --hostile all --flood 0", "--flood 0"),
		] {
			let said = read(line).err().unwrap();
			assert!(said.contains(why), "{line}: {said}");
		}
	}
}
