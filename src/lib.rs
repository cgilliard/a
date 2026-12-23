// What only the slow tests use, which aren't in the coverage build.
#![cfg_attr(coverage, allow(dead_code, unused_imports))]

pub mod address_book;
pub mod alg;
pub mod argument;
pub mod ask;
pub mod blake3;
pub mod block;
pub mod block_body;
pub mod block_bytes;
pub mod block_proof;
pub mod bus;
pub mod chained;
pub mod change;
pub mod circuit;
pub mod climb;
pub mod code;
pub mod coins;
pub mod commit;
pub mod compression;
pub mod config;
pub mod cookie;
pub mod domain;
pub mod error;
pub mod field;
pub mod hashes;
pub mod header;
pub mod ip;
pub mod items;
pub mod logger;
pub mod logic;
pub mod machine;
pub mod merkle;
pub mod multilinear;
pub mod network;
pub mod node;
pub mod packet;
pub mod page_file;
pub mod panic_log;
pub mod par;
pub mod part;
pub mod peers;
pub mod platform;
pub mod product;
pub mod proven;
pub mod rand;
pub mod reach;
pub mod read_ahead;
pub mod recursion;
pub mod request;
pub mod request_log;
pub mod seeds;
pub mod server;
pub mod shake;
pub mod signed;
pub mod space_map;
pub mod sphincs;
#[cfg(test)]
mod sphincs_check;
pub mod state;
pub mod state_tree;
pub mod stats;
pub mod sumcheck;
pub mod switch;
pub mod target;
pub mod timer;
pub mod touch;
pub mod transaction;
pub mod transcript;
pub mod units;
pub mod weights;
pub mod work;
pub mod worked;
pub mod wots;

#[cfg(test)]
#[allow(unsafe_code)] // Its counting allocator: `GlobalAlloc` is an unsafe trait.
mod test_support;
