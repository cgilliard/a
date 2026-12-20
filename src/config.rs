use std::net::{SocketAddrV4, Ipv4Addr, SocketAddr};

pub struct NodeConfig {
	pub listener: SocketAddr,
    pub debug: bool,
}

impl Default for NodeConfig {
	fn default() -> Self {
        Self {
            listener: SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::UNSPECIFIED, 3737)),
            debug: false,
        }
	}
}
