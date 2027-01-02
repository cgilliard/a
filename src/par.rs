//! Work divided among threads: for long loops that are each over many things
//! that don't wait on one another.
//!
//! # The threads
//!
//! They're called the prover's, which has the most for them to do. The chain
//! thread also has the leaves a block changes made on them (see
//! `state_tree::ahead`), and the pieces of a state being taken checked. They're
//! started once, as a node opens its state ([`start_all`]), and never run
//! otherwise: between pieces of work each waits, parked, for the next. Until
//! they're started all work is done on the thread it's on. Starting them
//! allocates; handing them work doesn't, and takes no lock: a worker is given
//! its part through an atomic slot of its own and woken, and the caller, which
//! does a part itself, is woken when the last is done.
//!
//! The functions here are as the reference's, whose threads were begun
//! for each piece of work and done with it, and whose results were each
//! a new vector: here what's made goes into memory the caller has, or a
//! fixed array on the stack ([`Made`]).
//!
//! # Borrowing
//!
//! A part borrows what it works on, as code on one thread would. That's
//! sound because a piece of work isn't over until every part of it is,
//! whatever happens: the caller waits for each worker to be done with its
//! part, even when its own part panics, and only then goes on, or
//! panics. It's what the standard library's scoped threads hold to, and
//! the one `unsafe` block here is where a worker takes up its part. (The
//! node's builds abort on a panic, so there a part that panics stops the
//! process, and nothing goes on past it at all; tests unwind, and are
//! where waiting through a panic matters.)
//!
//! # What's made
//!
//! What's made doesn't go by how the work is divided. Each part makes what
//! it would have made alone, and where the parts' results are added it's
//! in the field, where adding is the same in any order.
//!
//! One piece of work is had by the threads at a time. Work that's asked
//! for while they're busy, by another thread or by a part of the work
//! itself, is done where it's asked for, its parts one after another. So
//! nobody waits for them: while a node proves a block, another it applies
//! may take as long as it would without them.

use crate::panic_log::STACK;
use std::ops::Range;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::ptr;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicUsize, Ordering};
use std::thread::{self, Thread};

/// How few products, or things that cost about as much, a part is made
/// for: fewer are done where they are.
pub const LEAST: usize = 1 << 13;

/// The most threads work is divided among, the caller's with them: what
/// the arrays of parts have room for.
pub const MOST: usize = 64;

/// The prover's threads, once started.
struct Pool {
	workers: Vec<Thread>,
	/// Whether the workers have a piece of work.
	busy: AtomicBool,
}

static POOL: OnceLock<Pool> = OnceLock::new();

/// Where each worker is handed its part: a [`Task`], or nothing.
static SLOTS: [AtomicPtr<()>; MOST] = [const { AtomicPtr::new(ptr::null_mut()) }; MOST];

/// What the workers allocated while they had work, in tests: so that what
/// a test counts of its own thread's ([`crate::test_support`]) is all of
/// it.
#[cfg(test)]
pub static WORKER_ALLOCATIONS: AtomicUsize = AtomicUsize::new(0);

/// Starts the prover's threads, `workers` of them beside whoever asks for
/// work, if they're not started yet: and returns how many there are. Once
/// started they're there for as long as the process. Allocates: done
/// once, as a node starts.
pub fn start(workers: usize) -> usize {
	assert!(workers < MOST, "more threads than work is divided among");
	let pool = POOL.get_or_init(|| {
		let spawn = |at: usize| {
			let name = format!("prover {at}");
			let begun = thread::Builder::new().name(name).stack_size(STACK);
			let begun = begun.spawn(move || work(at));
			begun
				.expect("a prover's thread could not be started")
				.thread()
				.clone()
		};
		Pool {
			workers: (0..workers).map(spawn).collect(),
			busy: AtomicBool::new(false),
		}
	});
	pool.workers.len()
}

/// Starts the prover's threads, if they're not started yet, one for each
/// of the machine's cores but the caller's (at least one, at most what
/// work is divided among): as a state is opened, and as mining begins.
/// Returns how many there are. Allocates the first time only. (In tests, as
/// many as the tests start.)
pub fn start_all() -> usize {
	if let Some(pool) = POOL.get() {
		return pool.workers.len();
	}
	#[cfg(test)]
	return start(tests::WORKERS);
	#[cfg(not(test))]
	{
		let cores = thread::available_parallelism().map_or(1, |n| n.get());
		start(cores.saturating_sub(1).clamp(1, MOST - 1))
	}
}

/// How many threads work is divided among, the caller's with them: one
/// until the prover's are started.
pub fn threads() -> usize {
	POOL.get().map_or(1, |pool| pool.workers.len() + 1)
}

/// A part of the work, to be done once.
trait Run: Send {
	fn run(&mut self);
}

/// A part, as it's made: a closure, there until it's run.
struct Once<C>(Option<C>);

impl<C: FnOnce() + Send> Run for Once<C> {
	fn run(&mut self) {
		if let Some(part) = self.0.take() {
			part();
		}
	}
}

/// What the caller and the workers that have parts of its work share.
struct Shared {
	/// How many workers aren't done with their parts.
	pending: AtomicUsize,
	/// Whether a worker's part panicked.
	failed: AtomicBool,
	caller: Thread,
}

/// A worker's part, as it's handed to it.
struct Task<'a> {
	part: &'a mut dyn Run,
	shared: &'a Shared,
}

/// A worker: it waits for a part, does it, and says so.
#[allow(unsafe_code)]
fn work(at: usize) {
	loop {
		let task = SLOTS[at].swap(ptr::null_mut(), Ordering::Acquire);
		if task.is_null() {
			// Woken by a part, or for nothing: either way it looks again.
			thread::park();
			continue;
		}
		// SAFETY: the slot holds a `Task` that `run` made on its stack and
		// handed to this worker alone, and `run` doesn't return, or unwind,
		// before this worker has taken `pending` down for it: so the task,
		// and all its part borrows, are there until then, and nothing else
		// has the part meanwhile. The part is `Send`, as what it borrows
		// is: so it can be run here.
		let task = unsafe { &mut *task.cast::<Task>() };
		#[cfg(test)]
		let before = crate::test_support::allocations_here();
		let failed = catch_unwind(AssertUnwindSafe(|| task.part.run())).is_err();
		#[cfg(test)]
		{
			let made = crate::test_support::allocations_here() - before;
			WORKER_ALLOCATIONS.fetch_add(made, Ordering::Relaxed);
		}
		let shared = task.shared;
		if failed {
			shared.failed.store(true, Ordering::Relaxed);
		}
		// The caller's handle is had before the part is said to be done:
		// after that, nothing of the task may be read.
		let caller = shared.caller.clone();
		shared.pending.fetch_sub(1, Ordering::Release);
		caller.unpark();
	}
}

/// Does each of `parts`: the first here, and the others each on a worker
/// of its own, if the workers are started and free; else all here, one
/// after another. There are no more parts than threads.
fn run<C: FnOnce() + Send>(parts: &mut [Once<C>]) {
	let Some((first, rest)) = parts.split_first_mut() else {
		return;
	};
	let free = |pool: &&Pool| {
		let fits = !rest.is_empty() && rest.len() <= pool.workers.len();
		let busy = &pool.busy;
		fits && busy
			.compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
			.is_ok()
	};
	let Some(pool) = POOL.get().filter(free) else {
		first.run();
		rest.iter_mut().for_each(Run::run);
		return;
	};
	let shared = Shared {
		pending: AtomicUsize::new(rest.len()),
		failed: AtomicBool::new(false),
		caller: thread::current(),
	};
	let mut tasks: [Option<Task>; MOST] = std::array::from_fn(|_| None);
	for (at, (part, task)) in rest.iter_mut().zip(&mut tasks).enumerate() {
		let task = task.insert(Task {
			part,
			shared: &shared,
		});
		SLOTS[at].store(ptr::from_mut(task).cast(), Ordering::Release);
		pool.workers[at].unpark();
	}
	// The caller's own part: and whatever happens in it, the workers' are
	// waited for.
	let mine = catch_unwind(AssertUnwindSafe(|| first.run()));
	while shared.pending.load(Ordering::Acquire) != 0 {
		thread::park();
	}
	pool.busy.store(false, Ordering::Release);
	if let Err(panic) = mine {
		resume_unwind(panic);
	}
	assert!(
		!shared.failed.load(Ordering::Relaxed),
		"a part of the work failed"
	);
}

/// How `len` things are divided into parts, for threads: how many each
/// part has, and how many parts. No part has fewer than `least`, unless
/// there are fewer in all; and each but the last is of whole `grain`s.
fn parts(len: usize, grain: usize, least: usize) -> (usize, usize) {
	let grain = grain.max(1);
	let most = (len / least.max(grain)).clamp(1, threads());
	// As even as whole grains let them be.
	let each = len.div_ceil(grain).div_ceil(most).max(1) * grain;
	(each, len.div_ceil(each))
}

/// What each part of a piece of work made, in the order of the parts: on
/// the stack.
pub struct Made<R> {
	made: [R; MOST],
	count: usize,
}

impl<R> Made<R> {
	pub fn as_slice(&self) -> &[R] {
		&self.made[..self.count]
	}
}

/// Does `work` on each part of `0..len`, the parts on threads of their
/// own: what each makes, in the order of the parts. A part is of `least`
/// things or more, so that few things are one part, done here.
pub fn ranges<R: Default + Send>(
	len: usize,
	least: usize,
	work: impl Fn(Range<usize>) -> R + Sync,
) -> Made<R> {
	let (each, count) = parts(len, 1, least);
	let mut made = Made {
		made: std::array::from_fn(|_| R::default()),
		count,
	};
	let work = &work;
	let mut parts: [Once<_>; MOST] = std::array::from_fn(|_| Once(None));
	for (at, (part, out)) in parts.iter_mut().zip(&mut made.made).take(count).enumerate() {
		let range = at * each..((at + 1) * each).min(len);
		part.0 = Some(move || *out = work(range));
	}
	run(&mut parts[..count]);
	made
}

/// Does `work` on each part of `items`, the parts on threads of their
/// own: `work` is given where its part begins, and the part. A part is of
/// whole `grain`s, and of `least` items or more.
pub fn chunks<T: Send>(
	items: &mut [T],
	grain: usize,
	least: usize,
	work: impl Fn(usize, &mut [T]) + Sync,
) {
	let (each, count) = parts(items.len(), grain, least);
	let work = &work;
	let mut parts: [Once<_>; MOST] = std::array::from_fn(|_| Once(None));
	for (at, (part, own)) in parts
		.iter_mut()
		.zip(items.chunks_mut(each.max(1)))
		.enumerate()
	{
		part.0 = Some(move || work(at * each, own));
	}
	run(&mut parts[..count]);
}

/// Does `work` on each part of `first` with the same part of `second`,
/// which is as long: as [`chunks`] does, for two that go together.
pub fn pairs<T: Send, U: Send>(
	first: &mut [T],
	second: &mut [U],
	least: usize,
	work: impl Fn(usize, &mut [T], &mut [U]) + Sync,
) {
	assert!(first.len() == second.len(), "two of unlike lengths");
	let (each, count) = parts(first.len(), 1, least);
	let work = &work;
	let mut parts: [Once<_>; MOST] = std::array::from_fn(|_| Once(None));
	let both = first
		.chunks_mut(each.max(1))
		.zip(second.chunks_mut(each.max(1)));
	for (at, (part, (own, with))) in parts.iter_mut().zip(both).enumerate() {
		part.0 = Some(move || work(at * each, own, with));
	}
	run(&mut parts[..count]);
}

/// Does `work` on each part of `N` lanes together, which are all as long:
/// every lane is divided at the same places, and `work` is given where a
/// part begins and that part of each lane.
pub fn lanes<T: Send, const N: usize>(
	lanes: [&mut [T]; N],
	least: usize,
	work: impl Fn(usize, [&mut [T]; N]) + Sync,
) {
	let len = lanes.first().map_or(0, |lane| lane.len());
	assert!(
		lanes.iter().all(|lane| lane.len() == len),
		"lanes of unlike lengths"
	);
	let (each, count) = parts(len, 1, least);
	let work = &work;
	let mut cut = lanes.map(|lane| lane.chunks_mut(each.max(1)));
	let mut parts: [Once<_>; MOST] = std::array::from_fn(|_| Once(None));
	for (at, part) in parts.iter_mut().take(count).enumerate() {
		let own = cut
			.each_mut()
			.map(|lane| lane.next().expect("as many parts as each lane has"));
		part.0 = Some(move || work(at * each, own));
	}
	run(&mut parts[..count]);
}

/// Puts into each place of `out` what `make` makes of the place, on
/// threads: a part is of `least` places or more.
pub fn fill<T: Send>(out: &mut [T], least: usize, make: impl Fn(usize) -> T + Sync) {
	chunks(out, 1, least, |from, part| {
		for (at, thing) in part.iter_mut().enumerate() {
			*thing = make(from + at);
		}
	});
}

#[cfg(test)]
pub mod tests {
	use super::*;
	use crate::test_support::allocations_during;
	use std::sync::atomic::AtomicU64;

	/// How many workers the tests start, beside the thread of the test.
	pub const WORKERS: usize = 3;

	/// Starts the prover's threads for a test, if they aren't yet.
	pub fn started() {
		assert_eq!(start(WORKERS), WORKERS);
	}

	/// Whether `tried` comes out true, trying for some seconds: the workers
	/// may be another test's meanwhile, and work is done here while they
	/// are.
	fn soon(mut tried: impl FnMut() -> bool) -> bool {
		let begun = std::time::Instant::now();
		while begun.elapsed() < std::time::Duration::from_secs(10) {
			if tried() {
				return true;
			}
			std::thread::sleep(std::time::Duration::from_micros(200));
		}
		false
	}

	/// How many threads the parts of a piece of work ran on.
	fn threads_used() -> usize {
		let made = ranges(1 << 12, 1, |_| this_thread());
		let mut ids = made.as_slice().to_vec();
		ids.sort_unstable();
		ids.dedup();
		ids.len()
	}

	/// A different number for each thread a part ran on.
	fn this_thread() -> u64 {
		static NEXT: AtomicU64 = AtomicU64::new(1);
		thread_local!(static ID: u64 = NEXT.fetch_add(1, Ordering::Relaxed));
		ID.with(|id| *id)
	}

	#[test]
	fn the_parts() {
		started();
		assert_eq!(threads(), WORKERS + 1);
		// As many parts as threads, at the most, none smaller than asked.
		assert_eq!(parts(100, 1, 10), (25, 4));
		assert_eq!(parts(100, 1, 30), (34, 3));
		assert_eq!(parts(100, 1, 1000), (100, 1));
		assert_eq!(parts(1, 1, 1000), (1, 1));
		assert_eq!(parts(0, 1, 10), (1, 0));
		// Whole grains in each but the last.
		assert_eq!(parts(100, 8, 10), (32, 4));
		assert_eq!(parts(10, 0, 0), (3, 4));
	}

	#[test]
	fn ranges_are_all_the_things_in_order() {
		started();
		for (len, least) in [(0, 1), (1, 1), (7, 2), (100, 10), (1000, 1), (5, 100)] {
			let made = ranges(len, least, |range| (range.start, range.end));
			let made = made.as_slice();
			assert!(made.len() <= threads());
			let mut next = 0;
			for &(start, end) in made {
				assert_eq!(start, next);
				assert!(end > start);
				next = end;
			}
			assert_eq!(next, len);
		}
		// And on threads of their own.
		assert!(soon(|| threads_used() == WORKERS + 1));
	}

	#[test]
	fn chunks_and_pairs_are_each_thing_once() {
		started();
		let mut items = vec![0usize; 1000];
		chunks(&mut items, 8, 10, |from, part| {
			assert_eq!(from % 8, 0);
			for (at, item) in part.iter_mut().enumerate() {
				*item += from + at;
			}
		});
		assert!(items.iter().enumerate().all(|(at, &item)| item == at));
		let mut other = vec![0u32; 1000];
		pairs(&mut items, &mut other, 10, |from, first, second| {
			assert_eq!(first.len(), second.len());
			for (at, (a, b)) in first.iter_mut().zip(second).enumerate() {
				assert_eq!(*a, from + at);
				*a += 1;
				*b = (from + at) as u32;
			}
		});
		assert!(items.iter().enumerate().all(|(at, &item)| item == at + 1));
		assert!(
			other
				.iter()
				.enumerate()
				.all(|(at, &item)| item as usize == at)
		);
		chunks(&mut [0u8; 0], 1, 1, |_, _| panic!("no part of nothing"));
		pairs(&mut [0u8; 0], &mut [0u8; 0], 1, |_, _, _| {
			panic!("no part of nothing")
		});
		let mut made = vec![0u64; 777];
		fill(&mut made, 5, |at| at as u64 * 3);
		assert!(made.iter().enumerate().all(|(at, &x)| x == at as u64 * 3));
	}

	#[test]
	fn work_while_busy_is_done_here() {
		started();
		// Work that a part asks for is done on that part's thread, the
		// threads having the work it's a part of: seen once the outer work
		// is had by the threads.
		let handed = soon(|| {
			let made = ranges(4, 1, |_| {
				let inner = ranges(100, 1, |_| this_thread());
				let alone = inner.as_slice().iter().all(|&id| id == this_thread());
				(this_thread(), alone)
			});
			let made = made.as_slice();
			let mut ids: Vec<u64> = made.iter().map(|&(id, _)| id).collect();
			ids.sort_unstable();
			ids.dedup();
			let handed = ids.len() > 1;
			assert!(!handed || made.iter().all(|&(_, alone)| alone));
			handed
		});
		assert!(handed);
	}

	#[test]
	#[should_panic(expected = "a part of the work failed")]
	fn a_part_that_panics_on_a_worker() {
		started();
		// Tried until a worker has it: the caller's own part never panics.
		let caller = this_thread();
		soon(|| {
			ranges(1 << 10, 1, |range| {
				assert!(
					range.start == 0 || this_thread() == caller,
					"a worker's part"
				);
			});
			false
		});
		panic!("never on a worker");
	}

	/// Says so when it's dropped.
	struct Unwinds<'a>(&'a AtomicBool);

	impl Drop for Unwinds<'_> {
		fn drop(&mut self) {
			self.0.store(true, Ordering::Release);
		}
	}

	#[test]
	fn the_callers_part_panicking_waits_for_the_others() {
		started();
		let others = parts(1 << 10, 1, 1).1 - 1;
		// Tried until the workers have the others: while they're busy, all
		// is done here, and nothing after the panic is.
		let waited = soon(|| {
			let (done, unwinds) = (AtomicUsize::new(0), AtomicBool::new(false));
			let caught = catch_unwind(AssertUnwindSafe(|| {
				ranges(1 << 10, 1, |range| {
					if range.start == 0 {
						// None is done before the panic is on its way out.
						let _sets = Unwinds(&unwinds);
						panic!("the caller's part");
					}
					while !unwinds.load(Ordering::Acquire) {
						std::thread::yield_now();
					}
					(0..100).for_each(|_| std::thread::yield_now());
					done.fetch_add(1, Ordering::Relaxed);
				})
			}));
			assert!(caught.is_err());
			// Every other part was done before it went on, or none was.
			let done = done.load(Ordering::Relaxed);
			assert!(done == 0 || done == others, "{done} of {others}");
			done == others
		});
		assert!(waited);
		// And the threads are free again.
		assert!(soon(|| threads_used() == WORKERS + 1));
	}

	#[test]
	fn handing_out_work_allocates_nothing() {
		started();
		let mut items = vec![0u64; 1 << 12];
		// Other tests' parts may allocate on the workers meanwhile: what
		// counts is that these don't, which a pass with none at all shows.
		let clean = soon(|| {
			let before = WORKER_ALLOCATIONS.load(Ordering::Relaxed);
			let n = allocations_during(|| {
				for _ in 0..20 {
					chunks(&mut items, 1, 1, |from, part| part[0] += from as u64);
					let made = ranges(1 << 12, 1, |range| range.len());
					assert_eq!(made.as_slice().iter().sum::<usize>(), 1 << 12);
				}
			});
			assert_eq!(n, 0);
			WORKER_ALLOCATIONS.load(Ordering::Relaxed) == before
		});
		assert!(clean);
	}

	#[test]
	#[should_panic(expected = "more threads than work is divided among")]
	fn too_many_threads() {
		start(MOST);
	}

	#[test]
	fn lanes_are_divided_at_the_same_places() {
		started();
		let mut block = vec![0usize; 3 * 1000];
		let (a, rest) = block.split_at_mut(1000);
		let (b, c) = rest.split_at_mut(1000);
		lanes([a, b, c], 10, |from, [a, b, c]| {
			assert!(a.len() == b.len() && b.len() == c.len());
			for at in 0..a.len() {
				(a[at], b[at], c[at]) = (from + at, 2 * (from + at), 3 * (from + at));
			}
		});
		for (lane, values) in block.chunks(1000).enumerate() {
			assert!(
				values
					.iter()
					.enumerate()
					.all(|(at, &x)| x == (lane + 1) * at)
			);
		}
		lanes::<u8, 0>([], 1, |_, _| panic!("no part of nothing"));
		lanes([&mut [0u8; 0][..]], 1, |_, _| panic!("no part of nothing"));
	}

	#[test]
	#[should_panic(expected = "lanes of unlike lengths")]
	fn lanes_of_unlike_lengths() {
		lanes([&mut [0u8; 2][..], &mut [0u8; 3][..]], 1, |_, _| {});
	}

	#[test]
	#[should_panic(expected = "two of unlike lengths")]
	fn pairs_of_unlike_lengths() {
		pairs(&mut [0u8; 2], &mut [0u8; 3], 1, |_, _, _| {});
	}
}
