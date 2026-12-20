use crate::config::NodeConfig;

pub struct Server {
	config: NodeConfig,
}

impl Server {
	pub fn new(config: NodeConfig) -> Self {
		Self { config }
	}

    pub fn start(&self) {
        if self.config.debug { println!("debug on"); }
    }
}
