use tabminer::config::NodeConfig;
use tabminer::server::Server;

fn main() -> i32 {
	let args: Vec<String> = std::env::args().skip(1).collect();
	let config = match NodeConfig::try_parse(&args) {
		Ok(c) => c,
		Err(e) => {
            eprintln!("{:?}", e);
			return -1;
		}
	};
	let s = Server::new(config);
	s.start();
	0
}
