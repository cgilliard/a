use crate::error::Error;
use std::net::{Ipv4Addr, SocketAddr, SocketAddrV4};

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

impl NodeConfig {
	pub fn try_parse(args: &[String]) -> Result<Self, Error> {
		Ok(Self::default())
	}
}
