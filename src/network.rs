//! What tells networks apart.

/// A network: all the nodes with one chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Network {
	/// In the first block, and in everything that's signed, so nothing signed
	/// for one network is good on another.
	pub nonce: [u8; 32],
}

/// The main network: the one the node is of, which [`crate::genesis`] says.
/// Its nonce is the first header's ([`crate::genesis::NONCE`]).
pub const MAIN: Network = Network {
	nonce: crate::genesis::NONCE,
};

/// For development, on one's own machines.
pub const DEV: Network = Network {
	nonce: *b"tabminer: network for developers",
};
