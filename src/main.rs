use tabminer::server::Server;
use tabminer::config::NodeConfig;

fn main() {
    let config = NodeConfig::default();
    let s = Server::new(config);
    s.start();
}
