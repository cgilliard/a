//! `make`: writes a log for `replay`, of load that no network of ours has yet.

use loadtest::files;
use loadtest::options::time;
use loadtest::payments::Signer;
use loadtest::scenario::{Load, OUTPUTS};
use std::fs::File;
use std::io::BufWriter;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Duration;

const USAGE: &str = "\
Makes a log for replay to send to a node, of a load no network of ours has yet. The
same options make the same log.

Usage: make mempool [options] <log>
       make blocks [options] <log>

mempool: a steady load of payments, with blocks meanwhile that each have a few of
them. A host that connects at the end is told of all the node still has.
blocks:  the same, but each block is as full as one may be. It spends outputs from
all over the state, which has many.

      --rate <n>             payments a second (default 30)
      --for <time>           how long they come for (default 3m)
      --blocks-every <time>  a block this often (default 15s, or 30s for blocks)
      --mined <n>            payments in each block, besides its reward (default 8)
      --files <n>            new files of 1 MiB that each block names, up to 15, for the
                             nodes that fetch them by default (default 0)
      --stamps <n>           stamps in each block, up to 28326: as many as nodes take
                             by default (default 0)
      --reorg <n>            n blocks come at once, soon after the first payment, and some
                             time later a chain half as long again that goes on from
                             before them: so they're undone. The others come after that.
                             It takes at least 13 s and 10.5 s more for each (default 0)
      --outputs <n>          the state's size: how many outputs the chain begins with
                             (default 0, or 2000000 for blocks). 180000000 is about
                             what Bitcoin has, and takes 13 GB of disk here too
      --costly <n>           n transactions for hostile hosts to give (see replay's
                             --hostile), each as long as any may be (default 0)
      --hosts <n>            how many are connected (default 240)
      --seed <n>             another one makes another log (default 1)
      --signatures <file>    keep signatures there, and use those that are: each
                             takes a quarter of a second to make
      --threads <n>          how many are made at once (default all processors)

The node is to be started with:
";

/// What a node a made log is sent to is started with; and if the chain begins
/// with outputs, [`FILL`] and how many.
const NODE: &str = "tabminer --network dev --no-proofs --no-mine --no-wallet --seed none \
	--max-outbound-peers 0";
const FILL: &str = "--debug-fill-outputs";

#[derive(Debug, PartialEq)]
struct Options {
	load: Load,
	signatures: Option<PathBuf>,
	threads: usize,
	log: PathBuf,
}

fn options(args: impl IntoIterator<Item = String>) -> Result<Options, String> {
	let mut args = args.into_iter();
	let mut load = match args.next().as_deref() {
		Some("mempool") => Load::mempool(),
		Some("blocks") => Load::blocks(),
		Some(other) => return Err(format!("{other}: no such scenario")),
		None => return Err("which scenario?".to_string()),
	};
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
				load.rate = rate.ok_or_else(wrong)?;
			}
			"--for" => load.length = millis(Duration::from_secs(12 * 3600))?,
			"--blocks-every" => load.blocks_every = millis(Duration::from_secs(24 * 3600))?,
			"--mined" => load.mined = number(0, 5000)?,
			"--files" => load.files = number(0, files::MOST)?,
			"--stamps" => load.stamps = number(0, files::STAMPS)?,
			// (It can't go back further than 1,008.)
			"--reorg" => load.reorg = number(0, 1_000)?,
			"--outputs" => load.outputs = number(0, OUTPUTS as usize)? as u64,
			"--costly" => load.costly = number(0, 10_000)?,
			// (A node has room for 256, and one more comes at the end.)
			"--hosts" => load.hosts = number(1, 255)?,
			"--seed" => load.seed = value.parse().map_err(|_| wrong())?,
			"--signatures" => signatures = Some(PathBuf::from(&value)),
			"--threads" => threads = Some(number(1, 1024)?),
			_ => return Err(format!("{arg}: no such option")),
		}
	}
	let all = || std::thread::available_parallelism().map_or(1, |n| n.get());
	Ok(Options {
		load,
		signatures,
		threads: threads.unwrap_or_else(all),
		log: log.ok_or("which log is it to make?")?,
	})
}

fn run(options: &Options) -> Result<(), String> {
	let Options {
		load,
		signatures,
		threads,
		log: path,
	} = options;
	let of = |path: &PathBuf, error: std::io::Error| format!("{}: {error}", path.display());
	let mut signer = Signer::new(load.seed, *threads);
	if let Some(path) = signatures {
		signer.keep(path).map_err(|error| of(path, error))?;
	}
	println!("Making {}", load.about());
	let log = load.log(&mut signer)?;
	let file = File::create(path).map_err(|error| of(path, error))?;
	let node = match load.outputs {
		0 => NODE.to_string(),
		outputs => format!("{NODE} {FILL} {outputs}"),
	};
	let written = log.write(&[&node, &load.about()], &mut BufWriter::new(file));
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
		println!("{USAGE}  {NODE}\nand, unless the chain begins with none, {FILL} <n>.");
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
		            --seed 77 --signatures b --threads 3 --outputs 1000 --files 2 --stamps 28326 \
		            --reorg 30 --costly 7";
		let options = read(line).unwrap();
		let load = Load {
			hosts: 9,
			rate: 45.5,
			length: 120_000,
			blocks_every: 500,
			mined: 0,
			full: false,
			files: 2,
			stamps: 28_326,
			reorg: 30,
			outputs: 1000,
			costly: 7,
			seed: 77,
		};
		let expected = Options {
			load,
			signatures: Some("b".into()),
			threads: 3,
			log: "a.log".into(),
		};
		assert_eq!(options, expected);
		assert_eq!(read("mempool a").unwrap().load, Load::mempool());
		assert_eq!(read("blocks a").unwrap().load, Load::blocks());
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
			("mempool --files 16 a.log", "--files 16"),
			("mempool --stamps 28327 a.log", "--stamps 28327"),
			("mempool --reorg 1001 a.log", "--reorg 1001"),
			("mempool --blocks-every 0s a.log", "--blocks-every 0s"),
			("mempool a.log --seed", "--seed"),
			("blocks a.log --outputs 1000000001", "--outputs 1000000001"),
		] {
			let said = read(line).unwrap_err();
			assert!(said.contains(why), "{line}: {said}");
		}
	}
}
