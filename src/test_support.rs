//! Helpers shared by the unit tests. Only compiled for `cargo test`.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::fs;
use std::path::PathBuf;

/// A fresh, empty directory unique to this test run.
pub fn temp_dir(name: &str) -> PathBuf {
	let dir = std::env::temp_dir().join(format!("tabminer-{}-{name}", std::process::id()));
	let _ = fs::remove_dir_all(&dir);
	fs::create_dir_all(&dir).unwrap();
	dir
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
