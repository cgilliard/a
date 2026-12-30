//! `make`: writes a log for `replay`, of load that no network of ours has yet.

use loadtest::options::time;
use loadtest::payments::Signer;
use loadtest::scenario::Mempool;
use std::fs::File;
use std::io::BufWriter;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Duration;

const USAGE: &str = "\
Makes a log for replay to send to a node, of a load no network of ours has yet. The
same options make the same log.

Usage: make mempool [options] <log>

mempool: a steady load of payments, with blocks meanwhile that each have a few of
them. A host that connects at the end is told of all the node still has.

      --rate <n>             payments a second (default 30)
      --for <time>           how long they come for (default 3m)
      --blocks-every <time>  a block this often (default 15s)
      --mined <n>            payments in each block, besides its reward (default 8)
      --hosts <n>            how many are connected (default 240)
      --seed <n>             another one makes another log (default 1)
      --signatures <file>    keep signatures there, and use those that are: each
                             takes a quarter of a second to make
      --threads <n>          how many are made at once (default all processors)

The node is to be started with:
";

/// What a node a made log is sent to is started with.
const NODE: &str = "tabminer --network dev --no-proofs --no-mine --no-wallet --seed none \
	--max-outbound-peers 0";

#[derive(Debug, PartialEq)]
struct Options {
	mempool: Mempool,
	signatures: Option<PathBuf>,
	threads: usize,
	log: PathBuf,
}

fn options(args: impl IntoIterator<Item = String>) -> Result<Options, String> {
	let mut args = args.into_iter();
	match args.next().as_deref() {
		Some("mempool") => {}
		Some(other) => return Err(format!("{other}: no such scenario")),
		None => return Err("which scenario?".to_string()),
	}
	let mut mempool = Mempool::default();
	let (mut signatures, mut threads, mut log) = (None, None, None);
	while let Some(arg) = args.next() {
		if !arg.starts_with("--") && log.is_none() {
			log = Some(PathBuf::from(arg));
			continue;
		}
		let value = args.next().unwrap_or_default();
		let wrong = || format!("{arg} {value}: not one of its values");
		let number = |least: usize, most: usize| {
			let number = value.parse().ok();
			let number = number.filter(|n| (least..=most).contains(n));
			number.ok_or_else(wrong)
		};
		let millis = |most: Duration| {
			let time = time(&value).filter(|time| (Duration::from_millis(1)..=most).contains(time));
			time.map(|time| time.as_millis() as u64).ok_or_else(wrong)
		};
		match arg.as_str() {
			"--rate" => {
				let rate = value.parse().ok();
				let rate = rate.filter(|rate: &f64| (0.01..=1000.0).contains(rate));
				mempool.rate = rate.ok_or_else(wrong)?;
			}
			"--for" => mempool.length = millis(Duration::from_secs(12 * 3600))?,
			"--blocks-every" => mempool.blocks_every = millis(Duration::from_secs(24 * 3600))?,
			"--mined" => mempool.mined = number(0, 5000)?,
			// (A node has room for 256, and one more comes at the end.)
			"--hosts" => mempool.hosts = number(1, 255)?,
			"--seed" => mempool.seed = value.parse().map_err(|_| wrong())?,
			"--signatures" => signatures = Some(PathBuf::from(&value)),
			"--threads" => threads = Some(number(1, 1024)?),
			_ => return Err(format!("{arg}: no such option")),
		}
	}
	let all = || std::thread::available_parallelism().map_or(1, |n| n.get());
	Ok(Options {
		mempool,
		signatures,
		threads: threads.unwrap_or_else(all),
		log: log.ok_or("which log is it to make?")?,
	})
}

fn run(options: &Options) -> Result<(), String> {
	let Options {
		mempool,
		signatures,
		threads,
		log: path,
	} = options;
	let of = |path: &PathBuf, error: std::io::Error| format!("{}: {error}", path.display());
	let mut signer = Signer::new(mempool.seed, *threads);
	if let Some(path) = signatures {
		signer.keep(path).map_err(|error| of(path, error))?;
	}
	println!("Making {}", mempool.about());
	let log = mempool.log(&mut signer)?;
	let file = File::create(path).map_err(|error| of(path, error))?;
	let written = log.write(&[NODE, &mempool.about()], &mut BufWriter::new(file));
	written.map_err(|error| of(path, error))?;
	println!(
		"{}: {} packets; {} signatures made",
		path.display(),
		log.lines.len(),
		signer.made
	);
	Ok(())
}

fn main() -> ExitCode {
	let args: Vec<String> = std::env::args().skip(1).collect();
	if args.iter().any(|arg| arg == "--help" || arg == "-h") {
		println!("{USAGE}  {NODE}");
		return ExitCode::SUCCESS;
	}
	match options(args).and_then(|options| run(&options)) {
		Ok(()) => ExitCode::SUCCESS,
		Err(error) => {
			eprintln!("error: {error}\nTry 'make --help'.");
			ExitCode::FAILURE
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	fn read(line: &str) -> Result<Options, String> {
		options(line.split_whitespace().map(String::from))
	}

	#[test]
	fn options_are_read() {
		let line = "mempool --rate 45.5 --for 2m --blocks-every 500ms --mined 0 a.log --hosts 9 \
		            --seed 77 --signatures b --threads 3";
		let options = read(line).unwrap();
		let mempool = Mempool {
			hosts: 9,
			rate: 45.5,
			length: 120_000,
			blocks_every: 500,
			mined: 0,
			seed: 77,
		};
		let expected = Options {
			mempool,
			signatures: Some("b".into()),
			threads: 3,
			log: "a.log".into(),
		};
		assert_eq!(options, expected);
		assert_eq!(read("mempool a").unwrap().mempool, Mempool::default());
	}

	#[test]
	fn wrong_options_are_said() {
		for (line, why) in [
			("", "which scenario"),
			("a.log", "a.log: no such scenario"),
			("mempool", "which log"),
			("mempool a.log b.log", "b.log: no such option"),
			("mempool --fast 1 a.log", "--fast: no such option"),
			("mempool --rate 0 a.log", "--rate 0"),
			("mempool --hosts 256 a.log", "--hosts 256"),
			("mempool --for 13h a.log", "--for 13h"),
			("mempool --blocks-every 0s a.log", "--blocks-every 0s"),
			("mempool a.log --seed", "--seed"),
		] {
			let said = read(line).unwrap_err();
			assert!(said.contains(why), "{line}: {said}");
		}
	}
}
