//! What tells networks apart.

/// A network: all the nodes with one chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Network {
	/// In the first block, and in everything that's signed, so nothing signed
	/// for one network is good on another.
	pub nonce: [u8; 32],
}

/// The main network. Its nonce will be the hash of a Bitcoin block that is new
/// when the network starts, which shows that none of its blocks was made
/// before. Until then, zeros.
pub const MAIN: Network = Network { nonce: [0; 32] };

/// For development, on one's own machines.
pub const DEV: Network = Network {
	nonce: *b"tabminer: network for developers",
};
