use std::process::ExitCode;
use tabminer::config::NodeConfig;
use tabminer::server::Server;

fn main() -> ExitCode {
	let args: Vec<String> = std::env::args().skip(1).collect();
	let config = match NodeConfig::try_parse(&args) {
		Ok(c) => c,
		Err(e) => {
			eprintln!("error: {e}");
			eprintln!("run 'tabminer --help' for usage");
			return ExitCode::FAILURE;
		}
	};
	if config.help {
		println!("{}", NodeConfig::USAGE);
		#[cfg(feature = "dev")]
		println!("\n{}", tabminer::dev::USAGE);
		return ExitCode::SUCCESS;
	}
	if config.version {
		println!("{}", NodeConfig::VERSION);
		return ExitCode::SUCCESS;
	}
	let mut server = match Server::bind(&config) {
		Ok(server) => server,
		Err(e) => {
			eprintln!("error: {e}");
			return ExitCode::FAILURE;
		}
	};
	server.run();
	ExitCode::SUCCESS
}
