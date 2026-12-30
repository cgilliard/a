//! Helpers shared by the unit tests. Only compiled for `cargo test`.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::fs;
use std::path::PathBuf;
use std::thread;
use std::time::{Duration, Instant};

/// How long a test waits for another thread, or for a packet, before that's
/// taken to have hung. It's the only limit there is, and no claim of how fast
/// anything is: a machine that's busy may take what time it likes, and nothing
/// that works comes near this. What a test has to say of time, it says by
/// moments it makes up and passes in, or in a simulator; and what a thread
/// wrote is read once the thread's joined, where that can be.
pub const HUNG: Duration = Duration::from_secs(60);

/// Waits until `done`, which another thread is to bring about.
pub fn wait_until(what: &str, mut done: impl FnMut() -> bool) {
	let start = Instant::now();
	while !done() {
		assert!(start.elapsed() < HUNG, "hung: waited for {what}");
		thread::sleep(Duration::from_millis(1));
	}
}

/// A fresh, empty directory unique to this test run.
pub fn temp_dir(name: &str) -> PathBuf {
	let dir = std::env::temp_dir().join(format!("tabminer-{}-{name}", std::process::id()));
	let _ = fs::remove_dir_all(&dir);
	fs::create_dir_all(&dir).unwrap();
	dir
}

/// Repeatable pseudo-random numbers for the fuzz tests (splitmix64).
pub struct FuzzRng(u64);

impl FuzzRng {
	pub fn new(seed: u64) -> Self {
		Self(seed)
	}

	pub fn next(&mut self) -> u64 {
		self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
		let mut z = self.0;
		z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
		z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
		z ^ (z >> 31)
	}

	/// Less than `n`.
	pub fn below(&mut self, n: usize) -> usize {
		(self.next() % n as u64) as usize
	}

	/// True once in `n`.
	pub fn one_in(&mut self, n: usize) -> bool {
		self.below(n) == 0
	}

	/// Any bytes, as many as `out` has.
	pub fn fill(&mut self, out: &mut [u8]) {
		for part in out.chunks_mut(8) {
			part.copy_from_slice(&self.next().to_le_bytes()[..part.len()]);
		}
	}
}

/// Runs `round` with one seed after another, for as long as a slow fuzz test
/// takes: `TABMINER_FUZZ_SECS`, or 30. The seeds start from
/// `TABMINER_FUZZ_SEED`, which CI changes every time. If a round panics, the
/// seed printed is the one to start from to see it again.
pub fn fuzz(name: &str, mut round: impl FnMut(u64)) {
	struct Round<'a>(&'a str, u64);
	impl Drop for Round<'_> {
		fn drop(&mut self) {
			if std::thread::panicking() {
				println!("{} failed: TABMINER_FUZZ_SEED={}", self.0, self.1);
			}
		}
	}
	let var = |name| std::env::var(name).ok()?.parse::<u64>().ok();
	let secs = var("TABMINER_FUZZ_SECS").unwrap_or(30);
	// Runs of CI are far apart, so they don't repeat each other's rounds.
	let first = var("TABMINER_FUZZ_SEED").unwrap_or(0);
	let start = std::time::Instant::now();
	let mut rounds = 0;
	while start.elapsed().as_secs() < secs {
		let _round = Round(name, first.wrapping_add(rounds));
		round(first.wrapping_add(rounds));
		rounds += 1;
	}
	println!("{name}: {rounds} rounds from seed {first}");
}

// Counts heap allocations per thread, so tests can check that hot paths
// don't allocate. Per thread because tests run in parallel.
thread_local! {
	static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

/// How many heap allocations (including reallocations) `f` made on this
/// thread.
pub fn allocations_during(f: impl FnOnce()) -> usize {
	let before = ALLOCATIONS.with(|n| n.get());
	f();
	ALLOCATIONS.with(|n| n.get()) - before
}

/// How many heap allocations (including reallocations) this thread has
/// made so far.
pub fn allocations_here() -> usize {
	ALLOCATIONS.with(|n| n.get())
}

fn count_allocation() {
	let _ = ALLOCATIONS.try_with(|n| n.set(n.get() + 1));
}

struct CountingAlloc;

// SAFETY: forwards every call unchanged to the system allocator.
unsafe impl GlobalAlloc for CountingAlloc {
	unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
		count_allocation();
		// SAFETY: the caller keeps `GlobalAlloc`'s contract, passed on unchanged.
		unsafe { System.alloc(layout) }
	}
	// (Without this, all of it would be written with zeros here.)
	unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
		count_allocation();
		// SAFETY: the caller keeps `GlobalAlloc`'s contract, passed on unchanged.
		unsafe { System.alloc_zeroed(layout) }
	}
	unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
		// SAFETY: the caller keeps `GlobalAlloc`'s contract, passed on unchanged.
		unsafe { System.dealloc(ptr, layout) }
	}
	unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
		count_allocation();
		// SAFETY: the caller keeps `GlobalAlloc`'s contract, passed on unchanged.
		unsafe { System.realloc(ptr, layout, new_size) }
	}
}

// One per test binary, so it lives here rather than in a module's tests.
#[global_allocator]
static GLOBAL: CountingAlloc = CountingAlloc;
