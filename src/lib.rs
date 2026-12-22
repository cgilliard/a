// What only the slow tests use, which aren't in the coverage build.
#![cfg_attr(coverage, allow(dead_code, unused_imports))]

pub mod address_book;
pub mod blake3;
pub mod block_body;
pub mod coins;
pub mod config;
pub mod cookie;
pub mod domain;
pub mod error;
pub mod ip;
pub mod logger;
pub mod network;
pub mod packet;
pub mod page_file;
pub mod panic_log;
pub mod peers;
pub mod platform;
pub mod rand;
pub mod read_ahead;
pub mod request;
pub mod request_log;
pub mod seeds;
pub mod server;
pub mod shake;
pub mod space_map;
pub mod sphincs;
pub mod state;
pub mod state_tree;
pub mod stats;
pub mod timer;
pub mod touch;
pub mod transaction;
pub mod units;

#[cfg(test)]
#[allow(unsafe_code)] // Its counting allocator: `GlobalAlloc` is an unsafe trait.
mod test_support;
