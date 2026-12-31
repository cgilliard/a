//! The chain thread: it alone writes the chain's files ([`Store`]). It applies blocks and
//! undoes them; puts the state at a sync point beside the live one, as its parts come,
//! and swaps it in; and frees what went. A full block takes it seconds. Meanwhile the
//! network thread ([`crate::networking`]) goes on with everything else.
//!
//! It has no say in what, nor when. The store is the network thread's, which hands it
//! over with one thing to do ([`Order`]) and has it back with what came of that
//! ([`Done`]). So there's never more than one thread that could write it, nor a lock;
//! and what's done to the chain is told one thing at a time, in order.

use crate::block_check::{self, Refused, Rules, Tip as After};
use crate::error::Error;
use crate::header::MEDIAN;
use crate::lot::{Lot, Trees};
use crate::panic_log::named_thread;
use crate::state::MAX_CHANGES;
use crate::store::Store;
use crate::sync_file;
use crate::touch;
use std::fs::File;
use std::sync::Arc;
use std::sync::mpsc::Receiver;
use std::thread;
use std::time::{Duration, Instant};

/// Something to do to the chain, with the store to do it to.
pub struct Order {
	pub store: Box<Store<File>>,
	pub task: Task,
}

/// One thing to do.
pub enum Task {
	/// The block after the tip, whose chain's proof has been checked, is to be the
	/// tip, if all else of it holds at the time `secs`.
	Take { block: Arc<Vec<u8>>, secs: u64 },
	/// The tip's block is undone.
	Undo,
	/// The lot is put in the state being taken, or a part of it ([`Lot::put_in`]).
	Put(Box<Lot>),
	/// The state taken is swapped in, if it's whole, along the chain it's of. Nothing's to
	/// be written to `sync.dat` till that's done ([`sync_file::Reader::settle`]).
	Swap(sync_file::Reader),
	/// The state being taken, if there's one, is given up: it isn't wanted any more. If
	/// there's none, some of what went, as one was given up or swapped in, is freed.
	Tidy,
}

/// The store again, and what came of an order. After an error of its files there's
/// no going on with it.
pub struct Done {
	pub store: Box<Store<File>>,
	pub came: Result<Came, Error>,
	/// How long it took.
	pub took: Duration,
}

/// What came of an order.
#[derive(Debug, PartialEq, Eq)]
pub enum Came {
	/// The block is the tip.
	Taken,
	/// It isn't one, and the chain is as it was.
	Refused(Refused),
	Undone,
	/// The lot again, with what came of it.
	Put(Box<Lot>),
	/// Whether the state taken was whole: if so, it's the state.
	Swapped(bool),
	Tidied,
}

/// What carries orders out.
pub struct Applier {
	rules: Rules,
	/// Room for what a block spends.
	spent: Vec<u64>,
	trees: Trees,
}

impl Applier {
	/// For a chain of `rules`. Allocates: made once.
	pub fn new(rules: Rules) -> Self {
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		touch::vec(&mut spent, 0);
		Self {
			rules,
			spent,
			trees: Trees::new(),
		}
	}

	/// Carries `order` out. Allocates nothing, but to build an error.
	pub fn carry_out(&mut self, order: Order) -> Done {
		let began = Instant::now();
		let Order { mut store, task } = order;
		let came = match task {
			Task::Take { block, secs } => self.take(&mut store, &block, secs),
			Task::Undo => store.undo().map(|()| Came::Undone),
			Task::Put(mut lot) => {
				let put = lot.put_in(&self.trees, store.state_mut());
				put.map(|()| Came::Put(lot))
			}
			Task::Swap(along) => store.swap(&along).map(Came::Swapped),
			Task::Tidy => {
				let state = store.state_mut();
				let tidied = match state.taking() {
					Some(_) => state.give_up(),
					None => state.tidy().map(|_| ()),
				};
				tidied.map(|()| Came::Tidied)
			}
		};
		let took = began.elapsed();
		Done { store, came, took }
	}

	fn take(&mut self, store: &mut Store<File>, block: &[u8], secs: u64) -> Result<Came, Error> {
		let mut times = [0; MEDIAN];
		let known = store.times(&mut times)?;
		let tip = After {
			header: *store.tip(),
			times: &times[..known],
			next: store.state().next_position(),
		};
		let proven = |_: &[u8], _: &_, _: &_| true;
		let spent = &mut self.spent;
		let checked = match block_check::check(&self.rules, &tip, secs, block, spent, proven) {
			Ok(checked) => checked,
			Err(refused) => return Ok(Came::Refused(refused)),
		};
		match store.extend(&checked.header, block, checked.change) {
			Err(e) if block_check::is_false_change(&e) => Ok(Came::Refused(Refused::Change)),
			extended => extended.map(|()| Came::Taken),
		}
	}
}

/// Starts the chain thread, which carries out what `orders` has, and gives each back
/// by `back`: false if nobody takes it any more. It runs until there are no more to
/// come.
pub fn spawn(
	rules: Rules,
	orders: Receiver<Order>,
	mut back: impl FnMut(Done) -> bool + Send + 'static,
) -> thread::JoinHandle<()> {
	let mut applier = Applier::new(rules);
	named_thread("chain", move || {
		while let Ok(order) = orders.recv() {
			if !back(applier.carry_out(order)) {
				return;
			}
		}
	})
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::error::Code;
	use crate::mining::tests::begins;
	use crate::test_support::temp_dir;
	use std::fs;
	use std::sync::mpsc::{channel, sync_channel};

	/// What it does with blocks that are ones is in the keeper's tests, which have it
	/// at the end of each order there: here, that each is carried out and given back,
	/// in order, for as long as there are any to come.
	#[test]
	fn orders_are_carried_out_till_there_are_no_more() {
		let dir = temp_dir("chain-orders");
		let (begins, rules) = (begins(), begins().rules());
		let mut store = Box::new(crate::store::open(&dir, &begins.first(), &rules).unwrap());
		let (orders, from) = sync_channel(1);
		let (back, done) = channel();
		let thread = spawn(rules, from, move |done| back.send(done).is_ok());
		for n in 1..=3 {
			let block = Arc::new(vec![n; 100]);
			let task = Task::Take {
				block: Arc::clone(&block),
				secs: 0,
			};
			assert!(orders.send(Order { store, task }).is_ok());
			let came;
			Done { store, came, .. } = done.recv().unwrap();
			assert_eq!(came.unwrap(), Came::Refused(Refused::Unread));
			assert_eq!(*store.tip(), begins.first());
			// The block isn't held on to: its room is used again.
			assert_eq!(Arc::strong_count(&block), 1);
		}
		// What can't be done isn't the block's doing: the node can't go on.
		let task = Task::Undo;
		assert!(orders.send(Order { store, task }).is_ok());
		let Done { store, came, .. } = done.recv().unwrap();
		assert_eq!(*came.unwrap_err().code(), Code::NothingToUndo);
		drop(orders);
		thread.join().unwrap();
		assert!(done.recv().is_err());
		drop(store);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn it_ends_when_nobody_takes_what_it_did() {
		let dir = temp_dir("chain-nobody");
		let (begins, rules) = (begins(), begins().rules());
		let store = Box::new(crate::store::open(&dir, &begins.first(), &rules).unwrap());
		let (orders, from) = sync_channel(1);
		let thread = spawn(rules, from, |_| false);
		let task = Task::Undo;
		assert!(orders.send(Order { store, task }).is_ok());
		// (It isn't told that there are no more to come.)
		thread.join().unwrap();
		drop(orders);
		fs::remove_dir_all(&dir).unwrap();
	}
}
