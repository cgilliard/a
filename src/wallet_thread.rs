//! The wallet thread: it keeps the node's wallet ([`crate::wallet`]), and answers what's
//! asked of it at the prompt ([`crate::console`]). So an answer waits neither for a block
//! to be applied nor for a peer, and nothing else in the node waits for the wallet,
//! whatever it's busy with. See "Threads" in `docs/protocol.md`.
//!
//! - **It follows the chain by itself** ([`crate::follow`]), by a reader of its own of the
//!   chain's files, as the mempool thread does: it looks each second. (Nobody waits for
//!   it to, so nobody wakes it.) Before it answers it goes to where the chain is, so what
//!   it says is of the last block.
//! - **It reads the whole state** when the wallet was made again from its words, or the
//!   node took a state from others. That can take minutes, so it's done some at a time
//!   ([`AT_ONCE`]), and what's asked meanwhile is answered, by what's been found so far.
//!   Each part is read in a view of its own, and between them it follows the chain: so no
//!   view is held for long, which would keep the state's file from using again what
//!   blocks free (`page_file`). An output read already that a block spends is taken off;
//!   and one that a block makes comes after all there were, so it's found either way.
//! - **Its file** it writes itself, and waits for the disk: an answer that changed the
//!   wallet is given once that's written, or says that it couldn't be.
//! - **What it has others do:** the mempool takes its payments, and says what came of each;
//!   and the network thread is told which of them send stamps, as that finds their proofs.
//!   Neither ever waits for this one.
//!
//! With `--no-wallet` it's there all the same, for what the prompt asks of the state and
//! the pool.
//!
//! A read of the chain that fails stops the chain, as one of the network thread's
//! does, and this too.

use crate::block_body::changes;
use crate::block_bytes;
use crate::blocks;
use crate::console::{self, Desk, Reply, Request};
use crate::domain::Hash;
use crate::error::Error;
use crate::filing::Small;
use crate::follow::{At, Way, tip_in, tip_of};
use crate::logger::Logger;
use crate::mempool;
use crate::mining;
use crate::name::Record;
use crate::page_file::Disk;
use crate::panic_log::named_thread;
use crate::pool::{self, Refusal, Texts};
use crate::state::{self, MAX_CHANGES, StateView};
use crate::touch;
use crate::wallet::{StampsSent, Wallet};
use std::fmt;
use std::fs::File;
use std::sync::mpsc::{Receiver, RecvTimeoutError, Sender, SyncSender, channel, sync_channel};
use std::thread;
use std::time::Duration;

/// How long it waits to be asked something before it looks at the chain and the pool again.
const LOOKS_EVERY: Duration = Duration::from_secs(1);
/// How many of the state's records are read at once: a few milliseconds, if they're in
/// memory. (A few in the tests.)
const AT_ONCE: usize = if cfg!(test) { 3 } else { 1 << 14 };
/// How often the wallet's file is written when only the block it followed last
/// is new, in seconds: a node that stops follows those since again.
pub(crate) const SAVE_EVERY: u64 = 60;

/// What it does to the rest of the node.
pub trait Out {
	/// The transaction `bytes`, made here, to the mempool: what came of it; none if
	/// that has stopped.
	fn offer(&mut self, bytes: &[u8]) -> Option<Result<Hash, Refusal>>;
	/// The network thread is told which of the wallet's payments send stamps, all of them
	/// each time.
	fn stamps_sent(&mut self, sent: StampsSent);
	fn log(&mut self, line: fmt::Arguments);
}

/// What the wallet thread does, without the thread.
pub struct Teller<D: Disk> {
	/// The wallet, if the node has one.
	book: Option<Book<D>>,
	state: state::Reader<D>,
	texts: Texts,
	rules: pool::Rules,
	/// How many of the wallet's addresses are given out (`--max-addresses`).
	give_out: u32,
}

/// The wallet, and how far it has followed the chain.
struct Book<D: Disk> {
	wallet: Wallet,
	blocks: blocks::Reader<D>,
	/// How many of the last blocks can be undone.
	undoable: usize,
	/// It has looked at the chain, and given the pool what was in it as the node stopped.
	begun: bool,
	way: Way,
	/// The last block it's gone through, and the next position after it, once that's known.
	at: At,
	next: Option<u64>,
	/// Where it's to go on reading the state, if it's to.
	from: Option<Unread>,
	/// What of the wallet's was spent by a block at this height or below may not be known
	/// to it, as it isn't in the state: see [`Book::undo`].
	unsure: u32,
	/// Its transactions that were in blocks undone, to be given to the mempool again.
	again: Vec<Vec<u8>>,
	/// When its file was written last, and the pool looked at, in seconds.
	saved: u64,
	looked: u64,
	/// What the network thread was told, and how many times the wallet had changed then;
	/// and whether it's to be told in any case: as the node starts, and when the block
	/// that went with it may be undone.
	told: (StampsSent, u64),
	tell: bool,
	/// Room for a block, and what it spends.
	block: Vec<u8>,
	spent: Vec<u64>,
}

/// The first record of the state that hasn't been read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Unread {
	Output(u64),
	Name(u128),
}

impl<D: Disk> Teller<D> {
	/// That of `wallet`, if there's one, of which `give_out` addresses are given out: with
	/// `state` and `blocks` to read the chain by, of which the last `undoable` blocks can
	/// be undone; and the pool's transactions and rules. Allocates: made once.
	pub(crate) fn new(
		(wallet, give_out): (Option<Wallet>, u32),
		(state, blocks): (state::Reader<D>, blocks::Reader<D>),
		undoable: usize,
		(texts, rules): (Texts, pool::Rules),
	) -> Self {
		let book = wallet.map(|wallet| {
			let mut spent = Vec::with_capacity(MAX_CHANGES);
			touch::vec(&mut spent, 0);
			Book {
				wallet,
				blocks,
				undoable,
				begun: false,
				way: Way::new(),
				at: (0, [0; 32]),
				next: None,
				from: None,
				unsure: 0,
				again: Vec::new(),
				saved: 0,
				looked: 0,
				told: (StampsSent::default(), 0),
				tell: true,
				block: touch::zeros(block_bytes::MOST),
				spent,
			}
		});
		Self {
			book,
			state,
			texts,
			rules,
			give_out,
		}
	}

	#[cfg(test)]
	pub(crate) fn wallet(&self) -> Option<&Wallet> {
		self.book.as_ref().map(|book| &book.wallet)
	}

	#[cfg(test)]
	pub(crate) fn wallet_mut(&mut self) -> Option<&mut Wallet> {
		self.book.as_mut().map(|book| &mut book.wallet)
	}

	/// When the wallet's file was last written.
	#[cfg(test)]
	pub(crate) fn saved(&self) -> Option<u64> {
		self.book.as_ref().map(|book| book.saved)
	}

	/// The state as it is now.
	#[cfg(test)]
	pub(crate) fn state_view(&mut self) -> StateView<'_, D> {
		self.state.view().unwrap()
	}

	/// Does what's due at `secs`, in seconds since 1970: goes to where the chain is, and
	/// reads some of the state if it's to; and then what follows for the pool, the file
	/// and the network thread. Whether there's more to read. Allocates only for what's the
	/// wallet's.
	pub fn poll(&mut self, secs: u64, out: &mut impl Out) -> Result<bool, Error> {
		let Some(book) = &mut self.book else {
			return Ok(false);
		};
		book.follow(&mut self.state, secs, out)?;
		book.read_on(&mut self.state, out)?;
		for bytes in std::mem::take(&mut book.again) {
			// (One that the chain has too, or that doesn't hold there, is refused. It's
			// dropped as the pool is looked at, unless it's in a block.)
			out.offer(&bytes);
		}
		if secs != book.looked && self.texts.follows() == book.at.1 {
			book.looked = secs;
			book.look(&mut self.state, &self.texts)?;
		}
		book.save(secs, out);
		book.tell(out);
		Ok(book.from.is_some())
	}

	/// The answer to `request`, asked at `secs`, as of the last block applied. If it
	/// changed the wallet, that's in its file by now, or the answer says why not.
	pub fn answer(
		&mut self,
		request: Request,
		secs: u64,
		out: &mut impl Out,
	) -> Result<Reply, Error> {
		self.poll(secs, out)?;
		let changes = self.changes();
		let view = self.state.view()?;
		let desk = Desk {
			wallet: (self.book.as_mut()).map(|book| {
				let read = book.part_read();
				(&mut book.wallet, read)
			}),
			state: view.reading(),
			pool: (&self.texts, self.rules),
			offer: &mut |bytes| out.offer(bytes),
			give_out: self.give_out,
			secs,
		};
		let answer = console::answer_of_wallet(desk, request);
		drop(view);
		if self.changes() == changes {
			return Ok(answer);
		}
		self.poll(secs, out)?;
		let trouble = self
			.book
			.as_ref()
			.and_then(|book| book.wallet.page().trouble());
		Ok(match trouble {
			None => answer,
			Some(error) => answer.and(&format!(
				"\nThe wallet's file couldn't be written: {error}. It's tried again each minute: till then, what's changed goes if the node stops"
			)),
		})
	}

	fn changes(&self) -> u64 {
		(self.book.as_ref()).map_or(0, |book| book.wallet.page().changes())
	}
}

impl<D: Disk> Book<D> {
	/// Goes to where the chain is, by `state`, at `secs`.
	fn follow(
		&mut self,
		state: &mut state::Reader<D>,
		secs: u64,
		out: &mut impl Out,
	) -> Result<(), Error> {
		let view = state.view()?;
		if !std::mem::replace(&mut self.begun, true) {
			let (tip, next) = tip_in(&view);
			self.begin(tip, next);
			let blocks = tip.0.saturating_sub(self.at.0);
			if self.go_to(view, secs)? && blocks > 0 {
				out.log(format_args!(
					"The wallet followed {blocks} blocks it hadn't, to {}",
					tip.0
				));
			}
			// The pool isn't kept: what of the wallet's was in it is given to it again.
			for bytes in self.wallet.pending_bytes() {
				// (One that isn't taken is let go, as the pool's dropped are.)
				out.offer(bytes);
			}
			return Ok(());
		}
		self.go_to(view, secs)?;
		Ok(())
	}

	/// As the node starts, with the chain at `tip` and `next` the next position there:
	/// what it's to follow the chain from.
	fn begin(&mut self, tip: At, next: u64) {
		let followed = self.wallet.followed();
		match followed.and_then(|(height, id)| Some((u32::try_from(height).ok()?, id))) {
			// (What was spent in those before it knows, unless it read the state since.)
			Some(at) => (self.at, self.unsure) = (at, at.0),
			None if self.wallet.fresh() => {
				self.wallet.scan((u64::from(tip.0), &tip.1), []);
				(self.at, self.next) = (tip, Some(next));
			}
			None => self.read_anew(tip, next),
		}
	}

	/// Goes through the blocks from the last it's gone through to the one that the state
	/// is after in `view`: whether there's a way. If not, it's to read the state.
	fn go_to(&mut self, view: StateView<'_, D>, secs: u64) -> Result<bool, Error> {
		let (tip, next) = tip_in(&view);
		if self.at == tip {
			return Ok(true);
		}
		let undone = self.way.find(self.at, tip, &mut self.blocks)? && self.undo(next, &view)?;
		// (The blocks ahead may be many, and no view's to be held for long.)
		drop(view);
		let there = undone && self.take(secs)?;
		if !there {
			self.read_anew(tip, next);
		}
		Ok(there)
	}

	/// Goes back to where the way parts from the blocks it's gone through, if it does.
	/// `view` is of the state at the way's end, where the next position is `next`. False if
	/// a block on it isn't there.
	///
	/// The wallet has what those blocks spent of its, if it was following them. But what
	/// was spent before it read the state isn't there to be read. So of a block that it
	/// may not have followed ([`Book::unsure`]), what it spent is looked for in the state
	/// at the way's end. What isn't there either has been spent on the way: then it's
	/// that block that it's unsure of. (Not in the state as it is by now: what's spent
	/// there may be by a block that's not on the way, and is undone before it's gone to.)
	fn undo(&mut self, next: u64, view: &StateView<'_, D>) -> Result<bool, Error> {
		if self.way.behind.is_empty() && self.next.is_some() {
			return Ok(true);
		}
		// The position there: counted down from the way's end.
		let mut first = next;
		for at in 0..self.way.ahead.len() {
			let made = self.made_by(self.way.ahead[at])?;
			let Some(before) = made.and_then(|made| first.checked_sub(made)) else {
				return Ok(false);
			};
			first = before;
		}
		let (height, id) = self.way.parted;
		(self.at, self.next) = ((height, id), Some(first));
		if self.way.behind.is_empty() {
			return Ok(true);
		}
		let again = self.wallet.undone((u64::from(height), &id), first);
		self.again.extend(again);
		self.tell = true;
		if height >= self.unsure {
			return Ok(true);
		}
		let now = view.reading();
		for at in 0..self.way.behind.len() {
			let at = self.way.behind[at];
			let mut blocks = self.blocks.view()?;
			let bytes = blocks.block(at.0, &at.1, &mut self.block)?;
			let block = bytes.and_then(|bytes| block_bytes::read(bytes, &mut self.spent));
			let Some(block) = block else {
				return Ok(false);
			};
			for position in self.spent.iter().filter(|position| **position < first) {
				if let Some(output) = now.get(*position)? {
					self.wallet.found(*position, &output);
				}
			}
			for place in block.ops.iter().filter_map(|op| changes(&op)) {
				let held = now.name(place)?;
				if let Some(record) = held.and_then(|held| Record::from_bytes(&held)) {
					self.wallet.found_name(&record);
				}
			}
		}
		let height = u32::try_from(now.blocks()).unwrap_or(u32::MAX);
		self.unsure = self.unsure.max(height);
		Ok(true)
	}

	/// Goes through the blocks ahead on the way, at `secs`. False if one isn't there.
	fn take(&mut self, secs: u64) -> Result<bool, Error> {
		while let Some(at) = self.way.ahead.last().copied() {
			let mut blocks = self.blocks.view()?;
			let bytes = blocks.block(at.0, &at.1, &mut self.block)?;
			let block = bytes.and_then(|bytes| block_bytes::read(bytes, &mut self.spent));
			let Some(block) = block else {
				return Ok(false);
			};
			let (height, first) = (u64::from(at.0), self.next.expect("known by now"));
			let made = (first, block.outputs);
			(self.wallet).taken((height, &at.1), &self.spent, made, self.undoable, secs);
			self.wallet.named(height, block.ops.iter());
			(self.at, self.next) = (at, Some(first + block.outputs.len() as u64));
			self.way.ahead.pop();
		}
		Ok(true)
	}

	/// How many outputs the block `at` makes, if it's there.
	fn made_by(&mut self, (height, id): At) -> Result<Option<u64>, Error> {
		let mut blocks = self.blocks.view()?;
		let bytes = blocks.block(height, &id, &mut self.block)?;
		let block = bytes.and_then(|bytes| block_bytes::read(bytes, &mut self.spent));
		Ok(block.map(|block| block.outputs.len() as u64))
	}

	/// The wallet's to read the state from its first record, beginning with the one after
	/// the block `tip`, whose next position is `next`.
	fn read_anew(&mut self, tip: At, next: u64) {
		self.wallet.read_anew();
		(self.at, self.next) = (tip, Some(next));
		(self.from, self.tell) = (Some(Unread::Output(0)), true);
	}

	/// Reads the next of the state, if it's to and that's as after the block it's gone
	/// through last. (If the tip has moved on, it's followed there first.)
	fn read_on(&mut self, state: &mut state::Reader<D>, out: &mut impl Out) -> Result<(), Error> {
		let Some(from) = self.from else {
			return Ok(());
		};
		let view = state.view()?;
		let now = view.reading();
		if now.tip() != self.at.1 {
			return Ok(());
		}
		let (wallet, mut left, mut next) = (&mut self.wallet, AT_ONCE, None);
		match from {
			Unread::Output(from) => {
				now.each(from, &mut |(position, output)| {
					if left == 0 {
						next = Some(Unread::Output(*position));
						return false;
					}
					left -= 1;
					wallet.found(*position, output);
					true
				})?;
				next.get_or_insert(Unread::Name(0));
			}
			Unread::Name(from) => now.each_name(from, &mut |record| {
				if left == 0 {
					next = Some(Unread::Name(record.name.place()));
					return false;
				}
				left -= 1;
				wallet.found_name(record);
				true
			})?,
		}
		(self.from, self.unsure) = (next, self.unsure.max(self.at.0));
		if next.is_none() {
			let (height, id) = self.at;
			wallet.all_read((u64::from(height), &id));
			out.log(format_args!(
				"The wallet read the state at {height}: {} outputs are its",
				wallet.outputs().len()
			));
		}
		Ok(())
	}

	/// How much of the state it has read, in hundredths, if it's reading it. (Nearly all of
	/// it is outputs.)
	fn part_read(&self) -> Option<u64> {
		self.from.map(|from| match (from, self.next) {
			(Unread::Output(from), Some(next)) if next > 0 => {
				(u128::from(from) * 99 / u128::from(next)) as u64
			}
			(Unread::Output(_), _) => 0,
			(Unread::Name(_), _) => 99,
		})
	}

	/// Notes which of the wallet's own the pool no longer has, of `texts`, which are held to
	/// the state after the block it's gone through last. (Till they are, what a block
	/// that's undone had may be in neither.)
	fn look(&mut self, state: &mut state::Reader<D>, texts: &Texts) -> Result<(), Error> {
		let missing = self.wallet.missing(|id| texts.has(id));
		// (The mempool may have begun on a block since that has them.)
		if !missing.is_empty() && tip_of(state)?.0 == self.at {
			self.wallet.dropped(&missing);
		}
		Ok(())
	}

	/// Writes the wallet's file, if there's what it doesn't have; or a while after, if
	/// that's only that it has followed another block.
	fn save(&mut self, secs: u64, out: &mut impl Out) {
		let due = secs >= self.saved + SAVE_EVERY && self.wallet.moved();
		self.wallet.page_mut().change_if(due);
		if !self.wallet.write(secs) {
			return;
		}
		self.saved = secs;
		if let Some(error) = self.wallet.page().trouble() {
			out.log(format_args!(
				"The wallet's file couldn't be written: {error}"
			));
		}
	}

	/// Tells the network thread of the payments that send stamps, if that's changed.
	fn tell(&mut self, out: &mut impl Out) {
		let changes = self.wallet.page().changes();
		let tell = std::mem::take(&mut self.tell);
		if !tell && changes == self.told.1 {
			return;
		}
		let since = u64::from(self.at.0).saturating_sub(self.undoable as u64);
		let sent = StampsSent {
			at: self.at,
			all: self.wallet.stamps_sent(since),
		};
		let was = std::mem::replace(&mut self.told, (sent, changes)).0;
		let sent = &self.told.0;
		if sent.all != was.all || (tell && !sent.all.is_empty()) {
			out.stamps_sent(sent.clone());
		}
	}
}

/// What's asked at the prompt: the answer goes back by the sender.
type Ask = (Request, Sender<Reply>);

/// The prompt's end of the queue to the wallet thread, which ends with the last
/// of these.
#[derive(Clone)]
pub struct Queue(SyncSender<Ask>);

/// The other end, for the wallet thread.
pub struct Inbox(Receiver<Ask>);

/// The queue to the wallet thread, and its other end.
pub fn queue() -> (Queue, Inbox) {
	// (The prompt asks one thing at a time.)
	let (send, asks) = sync_channel(1);
	(Queue(send), Inbox(asks))
}

impl Queue {
	/// The answer to `request`, waited for: none if the wallet thread has stopped. For the
	/// prompt, which allocates as it likes.
	pub fn ask(&self, request: Request) -> Option<Reply> {
		let (reply, answer) = channel();
		self.0.send((request, reply)).ok()?;
		answer.recv().ok()
	}
}

/// Everything the wallet thread needs, until it starts.
pub struct Parts<T> {
	pub inbox: Inbox,
	pub teller: Teller<File>,
	pub mempool: mempool::Handle,
	/// Tells the network thread which of the wallet's payments send stamps.
	pub stamps_sent: T,
	pub logger: Logger,
}

/// Starts the wallet thread. It runs until every end of the queue is gone; or until the
/// chain can't be read, which is told to `failed`.
pub fn spawn(
	parts: Parts<impl FnMut(StampsSent) + Send + 'static>,
	failed: impl FnOnce(Error) + Send + 'static,
) -> thread::JoinHandle<()> {
	named_thread("wallet", move || {
		if let Err(error) = run(parts) {
			failed(error);
		}
	})
}

/// The wallet thread's loop: `Ok` once every end of the queue is gone.
fn run(parts: Parts<impl FnMut(StampsSent)>) -> Result<(), Error> {
	let Parts {
		inbox: Inbox(asks),
		mut teller,
		mempool,
		stamps_sent,
		logger,
	} = parts;
	let mut out = Tells {
		mempool,
		stamps_sent,
		logger,
	};
	let mut more = true;
	loop {
		let wait = if more { Duration::ZERO } else { LOOKS_EVERY };
		match asks.recv_timeout(wait) {
			Ok((request, reply)) => {
				// (Whoever asked may have gone.)
				let _ = reply.send(teller.answer(request, mining::now(), &mut out)?);
			}
			Err(RecvTimeoutError::Timeout) => {}
			Err(RecvTimeoutError::Disconnected) => return Ok(()),
		}
		more = teller.poll(mining::now(), &mut out)?;
	}
}

/// Where the wallet thread's payments go, and what it tells.
struct Tells<T> {
	mempool: mempool::Handle,
	stamps_sent: T,
	logger: Logger,
}

impl<T: FnMut(StampsSent)> Out for Tells<T> {
	fn offer(&mut self, bytes: &[u8]) -> Option<Result<Hash, Refusal>> {
		self.mempool.offer(bytes)
	}

	fn stamps_sent(&mut self, sent: StampsSent) {
		(self.stamps_sent)(sent);
	}

	fn log(&mut self, line: fmt::Arguments) {
		self.logger.log(line);
	}
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::block_body::{Changes, SPEND};
	use crate::filing;
	use crate::header::Header;
	use crate::name::{self, Name, Op, Ops};
	use crate::network::MAIN;
	use crate::pool::{Pool, Rules};
	use crate::sphincs::tests::Quick;
	use crate::state::{MAX_REORG, StateChange, Verified};
	use crate::state_tree::Output;
	use crate::store::{self, Store};
	use crate::test_support::{FuzzRng, allocations_during, fuzz, temp_dir};
	use crate::transaction::{Address, Transaction, output};
	use crate::wallet::{self, Amount, Keys, Stage, StampSent};
	use std::collections::BTreeMap;
	use std::path::PathBuf;
	use std::sync::atomic::{AtomicBool, Ordering};

	const COIN: u64 = 10_000_000;
	const OURS: [Address; 2] = [[1; 32], [2; 32]];
	const OTHERS: Address = [9; 32];
	const SALT: Hash = [7; 32];
	/// The height of the block that the name is revealed in: none before it is undone.
	const NAMED: usize = 1 + name::REVEAL_FROM as usize;

	/// What a teller did to the rest of the node.
	#[derive(Default)]
	struct Did {
		offered: Vec<Vec<u8>>,
		told: Vec<StampsSent>,
		lines: Vec<String>,
	}

	impl Out for Did {
		fn offer(&mut self, bytes: &[u8]) -> Option<Result<Hash, Refusal>> {
			self.offered.push(bytes.to_vec());
			None
		}

		fn stamps_sent(&mut self, sent: StampsSent) {
			self.told.push(sent);
		}

		fn log(&mut self, line: fmt::Arguments) {
			self.lines.push(line.to_string());
		}
	}

	/// What there is after a block, that a wallet may have a part of.
	#[derive(Clone, Default)]
	struct There {
		coins: BTreeMap<u64, Output>,
		next: u64,
		/// Whose the name is.
		owner: Option<Address>,
	}

	/// A chain in files, whose blocks have no proof and are of nothing that needs one.
	pub(crate) struct Chain {
		pub(crate) store: Store<File>,
		/// What there is after each block, from the chain's start.
		there: Vec<There>,
	}

	/// The same, and a wallet of the addresses `OURS` that follows it.
	struct World {
		dir: PathBuf,
		chain: Chain,
		teller: Teller<File>,
		did: Did,
	}

	impl Drop for World {
		fn drop(&mut self) {
			let _ = std::fs::remove_dir_all(&self.dir);
		}
	}

	fn record(owner: Address) -> Record {
		Record {
			name: Name::new("ours").unwrap(),
			owner,
			value: [2; 32],
			data: [3; 32],
		}
	}

	impl Chain {
		/// Of the blocks up to the one that reveals the name, which is another's; the first
		/// makes `outputs`.
		pub(crate) fn new(dir: &std::path::Path, outputs: &[Output]) -> Self {
			let begins = crate::mining::tests::begins();
			let mut chain = Self {
				store: store::open(dir, &begins.first(), &begins.rules()).unwrap(),
				there: vec![There::default()],
			};
			let commitment = record(OTHERS).commit(&SALT);
			chain.block(&[], outputs, &[Op::Commit { commitment }]);
			while chain.there.len() < NAMED {
				chain.block(&[], &[], &[]);
			}
			let reveal = Op::Reveal {
				record: record(OTHERS),
				salt: SALT,
				height: 1,
			};
			chain.block(&[], &[], &[reveal]);
			chain
		}

		fn now(&self) -> &There {
			self.there.last().unwrap()
		}

		/// The next block: it spends what's at `spent`, by position, makes `outputs`, and
		/// does `ops`.
		pub(crate) fn block(&mut self, spent: &[u64], outputs: &[Output], ops: &[Op]) {
			let op_bytes = state::tests::op_bytes(ops);
			let changes = Changes {
				spent,
				outputs,
				ops: Ops::read(&op_bytes, ops.len() as u64).unwrap().0,
				secrets: &[],
			};
			let tip = *self.store.tip();
			let header = Header {
				before: tip.id(),
				height: tip.height + 1,
				time: tip.time + 60,
				body: block_bytes::body_of(&changes),
				..Header::default()
			};
			let positions = (spent.iter()).flat_map(|at| at.to_le_bytes()[..SPEND].to_vec());
			let bytes = [
				&header.to_bytes()[..],
				&(spent.len() as u32).to_le_bytes()[..3],
				&positions.collect::<Vec<u8>>(),
				&(outputs.len() as u16).to_le_bytes(),
				outputs.as_flattened(),
				&(ops.len() as u16).to_le_bytes(),
				&op_bytes,
				&[0; 2],
			];
			let change = StateChange {
				spent,
				outputs,
				hash: header.state,
				tip: header.id(),
				ops: changes.ops,
				secrets: &[],
			};
			let change = Verified::without_a_hash(change);
			self.store.extend(&header, &bytes.concat(), change).unwrap();
			let mut now = self.now().clone();
			for at in spent {
				now.coins.remove(at).expect("there to spend");
			}
			now.coins.extend((now.next..).zip(outputs.iter().copied()));
			now.next += outputs.len() as u64;
			for op in ops {
				if let Op::Reveal { record, .. } | Op::Update { record } = op {
					now.owner = Some(record.owner);
				}
			}
			self.there.push(now);
		}

		pub(crate) fn undo(&mut self, blocks: usize) {
			for _ in 0..blocks {
				self.store.undo().unwrap();
				self.there.pop();
			}
		}

		/// A block of what `rng` has it do.
		fn some_block(&mut self, rng: &mut FuzzRng) {
			let coins: Vec<u64> = self.now().coins.keys().copied().collect();
			let mut spent = coins;
			spent.retain(|_| rng.one_in(6));
			let outputs: Vec<Output> = (0..rng.below(4)).map(|_| some_output(rng)).collect();
			let owner = [OURS[0], OURS[1], OTHERS, OTHERS][rng.below(4)];
			let update = [Op::Update {
				record: record(owner),
			}];
			let ops = &update[..usize::from(rng.one_in(3))];
			self.block(&spent, &outputs, ops);
		}

		/// It goes to another branch, or a block further, as `rng` has it.
		fn some_move(&mut self, rng: &mut FuzzRng) {
			let undo = match rng.one_in(3) {
				true => rng.below(5).min(self.there.len() - 1 - NAMED),
				false => 0,
			};
			self.undo(undo);
			for _ in 0..rng.below(undo + 3) {
				self.some_block(rng);
			}
		}
	}

	/// One worth its own, to one of the wallet's or to another.
	fn some_output(rng: &mut FuzzRng) -> Output {
		let to = [OURS[0], OURS[1], OTHERS][rng.below(3)];
		output(&to, COIN + (rng.next() >> 20), &[0; 16])
	}

	/// A wallet of `OURS`, not written, that's to read the state.
	fn restored(dir: &std::path::Path) -> Wallet {
		Wallet::new(
			&dir.join(wallet::FILE),
			&MAIN,
			vec![0; 17],
			OURS.to_vec(),
			[6; 32],
		)
	}

	/// A teller of `wallet` on `chain`. (There's a pool that holds nothing.)
	fn teller_of(chain: &Chain, wallet: Option<Wallet>) -> Teller<File> {
		let texts = Pool::<crate::sphincs::Blake3>::new(MAIN, Rules::DEFAULT, 1 << 16).texts();
		let readers = chain.store.followed_by().unwrap();
		Teller::new((wallet, 2), readers, MAX_REORG, (texts, Rules::DEFAULT))
	}

	impl World {
		fn new(name: &str, outputs: &[Output]) -> Self {
			let dir = temp_dir(name);
			let chain = Chain::new(&dir, outputs);
			Self {
				teller: teller_of(&chain, Some(restored(&dir))),
				dir,
				chain,
				did: Did::default(),
			}
		}

		fn poll(&mut self) -> bool {
			self.teller.poll(0, &mut self.did).unwrap()
		}

		fn settled(&mut self) {
			while self.poll() {}
			self.holds();
		}

		fn wallet(&self) -> &Wallet {
			self.teller.wallet().unwrap()
		}

		/// The wallet has just what's its own in the state, if it has read that; and
		/// till then, nothing that isn't.
		fn holds(&self) {
			let now = self.chain.now();
			let is_ours =
				|(_, output): &(&u64, &Output)| OURS.contains(crate::transaction::address(output));
			let its = self.wallet().outputs();
			let has: Vec<_> = its.iter().map(|o| (&o.position, &o.output)).collect();
			let ours: Vec<_> = now.coins.iter().filter(is_ours).collect();
			let tip = self.chain.store.tip();
			let Some(followed) = self.wallet().followed() else {
				assert!(self.teller.book.as_ref().unwrap().from.is_some());
				assert!(has.iter().all(|one| ours.contains(one)));
				return;
			};
			assert_eq!(followed, (u64::from(tip.height), tip.id()));
			assert_eq!(has, ours);
			let is_ours = now.owner.is_some_and(|owner| OURS.contains(&owner));
			assert!(!is_ours || self.wallet().names() == [record(OTHERS).name]);
		}

		/// The node stops, and starts again: with the wallet as its file has it; or made
		/// from its words again, if `anew`.
		fn restart(&mut self, anew: bool) {
			let path = self.dir.join(wallet::FILE);
			let kept = Wallet::read(&path, &MAIN).unwrap().filter(|_| !anew);
			let wallet = kept.unwrap_or_else(|| restored(&self.dir));
			self.teller = teller_of(&self.chain, Some(wallet));
		}
	}

	/// Outputs worth 1, 2, 3… coins, each to the wallet, or to another if it isn't `ours`.
	fn worth(ours: &[bool]) -> Vec<Output> {
		let to = |ours| if ours { OURS[0] } else { OTHERS };
		(1..)
			.zip(ours)
			.map(|(worth, ours)| output(&to(*ours), worth * COIN, &[0; 16]))
			.collect()
	}

	#[test]
	fn a_wallet_made_again_reads_the_state_some_at_a_time_and_follows_meanwhile() {
		// Of ten, all its own but two. Three are read at once.
		let mut each = [true; 10];
		(each[1], each[8]) = (false, false);
		let mut world = World::new("teller-reads", &worth(&each));
		let part = |world: &World| world.teller.book.as_ref().unwrap().part_read();
		let has = |world: &World| -> Vec<u64> {
			let its = world.wallet().outputs();
			its.iter().map(|owned| owned.position).collect()
		};
		assert!(world.poll());
		assert_eq!((has(&world), part(&world)), (vec![0, 2], Some(29)));
		assert_eq!(world.wallet().followed(), None);
		// A block spends one that's been read, and one that hasn't; and pays it another.
		world.chain.block(&[2, 4], &worth(&[true]), &[]);
		assert!(world.poll());
		let its = vec![0, 3, 5, 6, 10];
		assert_eq!((has(&world), part(&world)), (its, Some(63)));
		// It's undone: what it spent is there again, though the wallet never had the one.
		world.chain.undo(1);
		assert!(world.poll());
		let its = vec![0, 2, 3, 4, 5, 6, 7, 9];
		assert_eq!((has(&world), part(&world)), (its, Some(99)));
		// The outputs are all read, and then the name, which has been handed to it since.
		let update = Op::Update {
			record: record(OURS[1]),
		};
		world.chain.block(&[], &[], &[update]);
		assert_eq!(world.did.lines, [""; 0]);
		assert!(!world.poll());
		assert_eq!((has(&world).len(), part(&world)), (8, None));
		let line = format!(
			"The wallet read the state at {}: 8 outputs are its",
			NAMED + 1
		);
		assert_eq!(world.did.lines, [line]);
		assert_eq!(world.wallet().names(), [record(OTHERS).name]);
		world.holds();
	}

	#[test]
	fn what_s_asked_as_the_state_is_read_is_answered_by_what_s_found_so_far() {
		let mut world = World::new("teller-asked", &worth(&[true; 10]));
		let mut said = |line: &str| {
			let request = Request::Line(line.into());
			match world.teller.answer(request, 0, &mut world.did).unwrap() {
				Reply::Text(said) => said,
				_ => panic!("not text"),
			}
		};
		// (Each reads some as well.)
		let reading = |percent| {
			format!(
				"\nThe wallet is reading the state for what it holds: this is of the first {percent}%"
			)
		};
		let balance = said("balance");
		assert!(
			balance.starts_with("spendable    0.006  (in 3 outputs)"),
			"{balance}"
		);
		assert!(balance.ends_with(&reading(29)), "{balance}");
		// What's paid by all it has isn't yet: nor is anything else that spends.
		let to = crate::address::encode(&OTHERS);
		assert_eq!(
			said(&format!("send 0.0001 {to}")),
			"The wallet is reading the state for what it holds, and has read 59% of it: try again once it's done ('status' says)"
		);
		assert!(said("outputs").ends_with(&reading(89)));
		assert!(said("names").ends_with(&reading(99)));
		// Then it's as ever.
		assert_eq!(said("balance"), "spendable    0.055  (in 10 outputs)");
		let request = Request::Line(format!("send 0.0001 {to}"));
		let answer = world.teller.answer(request, 0, &mut world.did).unwrap();
		assert!(matches!(answer, Reply::Sign { .. }));
	}

	#[test]
	fn a_wallet_that_stops_as_it_reads_begins_again() {
		let mut world = World::new("teller-again", &worth(&[true; 10]));
		assert!(world.poll() && world.poll());
		// (It's in its file that it's to.)
		let path = world.dir.join(wallet::FILE);
		let kept = Wallet::read(&path, &MAIN).unwrap().unwrap();
		assert_eq!(kept.followed(), None);
		world.restart(false);
		world.settled();
		assert_eq!(world.wallet().outputs().len(), 10);
		// Read, that's written, and it only follows.
		world.chain.block(&[3], &[], &[]);
		world.did.lines.clear();
		world.restart(false);
		assert!(!world.poll());
		let line = format!("The wallet followed 1 blocks it hadn't, to {}", NAMED + 1);
		assert_eq!(world.did.lines, [line]);
		world.holds();
	}

	fn spent_before(stops: bool) {
		let mut world = World::new(&format!("teller-unsure-{stops}"), &worth(&[true; 4]));
		let to_us = [Op::Update {
			record: record(OURS[0]),
		}];
		let to_other = [Op::Update {
			record: record(OTHERS),
		}];
		world.chain.block(&[], &[], &to_us);
		world.chain.block(&[0], &[], &to_other);
		world.chain.block(&[1], &[], &[]);
		world.settled();
		assert_eq!(world.wallet().outputs().len(), 2);
		assert!(world.wallet().names().is_empty());
		// Of what the two spent, one is spent on the other branch too, which is longer.
		world.chain.undo(2);
		world.chain.block(&[], &[], &[]);
		world.chain.block(&[], &[], &[]);
		world.chain.block(&[1], &[], &[]);
		world.settled();
		assert_eq!(world.wallet().outputs().len(), 3);
		assert_eq!(world.wallet().names(), [record(OTHERS).name]);
		// Until that's undone as well: and it's so if the node stops in between.
		if stops {
			world.restart(false);
		}
		world.chain.undo(1);
		world.settled();
		assert_eq!(world.wallet().outputs().len(), 4);
	}

	#[test]
	fn what_was_spent_before_a_wallet_read_the_state_is_its_own_again_once_undone() {
		[false, true].into_iter().for_each(spent_before);
	}

	#[test]
	fn a_coin_spent_past_where_the_wallet_goes_is_its_own_once_that_s_undone() {
		let mut world = World::new("teller-past", &worth(&[true; 4]));
		// It's spent before the wallet reads the state; and then that's undone.
		world.chain.block(&[1], &[], &[]);
		world.settled();
		assert_eq!(world.wallet().outputs().len(), 3);
		world.chain.undo(1);
		world.chain.block(&[], &[], &[]);
		let Teller { book, state, .. } = &mut world.teller;
		let view = state.view().unwrap();
		// As the wallet goes there, another block spends it; which is undone too.
		world.chain.block(&[1], &[], &[]);
		assert!(book.as_mut().unwrap().go_to(view, 0).unwrap());
		world.chain.undo(1);
		world.settled();
		assert_eq!(world.wallet().outputs().len(), 4);
	}

	#[test]
	fn the_state_is_read_only_where_the_wallet_is() {
		let mut world = World::new("teller-beside", &worth(&[true; 4]));
		assert!(world.poll());
		// Another block has come since it followed the last: it's followed first.
		world.chain.block(&[3], &[], &[]);
		let Teller { book, state, .. } = &mut world.teller;
		let book = book.as_mut().unwrap();
		book.read_on(state, &mut world.did).unwrap();
		assert_eq!(book.from, Some(Unread::Output(3)));
		world.settled();
		assert_eq!(world.wallet().outputs().len(), 3);
	}

	#[test]
	fn a_new_wallet_needn_t_read_the_state() {
		let mut world = World::new("teller-fresh", &worth(&[false; 4]));
		let path = world.dir.join(wallet::FILE);
		let mut rng = crate::rand::Rng::new().unwrap();
		let mut password = |_| Ok(String::new());
		let made = wallet::open::<Quick>(&path, &MAIN, 1, &mut password, &mut rng);
		world.teller = teller_of(&world.chain, Some(made.unwrap().0));
		assert!(!world.poll());
		assert_eq!(world.did.lines, [""; 0]);
		world.holds();
	}

	#[test]
	fn a_chain_that_no_block_leads_to_has_the_wallet_read_the_state() {
		let mut world = World::new("teller-no-way", &worth(&[true; 4]));
		world.settled();
		let mut wallet = restored(&world.dir);
		wallet.scan((3, &[8; 32]), [(100, some_output(&mut FuzzRng::new(1)))]);
		world.teller = teller_of(&world.chain, Some(wallet));
		assert!(world.poll());
		assert_eq!(world.wallet().followed(), None);
		world.settled();
		assert_eq!(world.wallet().outputs().len(), 4);
	}

	#[test]
	fn following_blocks_that_arent_the_wallet_s_allocates_nothing() {
		let mut world = World::new("teller-heap", &worth(&[false; 8]));
		world.settled();
		world.poll();
		for at in 0..4 {
			world.chain.undo(usize::from(at == 3) * 2);
			world.chain.block(&[at], &worth(&[false]), &[]);
			let (teller, did) = (&mut world.teller, &mut world.did);
			let allocated = allocations_during(|| assert!(!teller.poll(0, did).unwrap()));
			assert_eq!(allocated, 0, "{at}");
			world.holds();
		}
	}

	/// A world whose wallet has keys, and the first output, of a coin; and its pool.
	fn with_keys(name: &str) -> (World, Keys<Quick>, Pool<Quick>) {
		let dir = temp_dir(name);
		let keys = Keys::<Quick>::new(&[3; 16], &MAIN, 2);
		let ours = keys.addresses();
		let chain = Chain::new(&dir, &[output(&ours[0], COIN, &[0; 16])]);
		let wallet = Wallet::new(&dir.join(wallet::FILE), &MAIN, vec![0; 17], ours, [6; 32]);
		let pool = Pool::<Quick>::new(MAIN, Rules::DEFAULT, 1 << 16);
		let readers = chain.store.followed_by().unwrap();
		let texts = (pool.texts(), Rules::DEFAULT);
		let mut world = World {
			teller: Teller::new((Some(wallet), 2), readers, MAX_REORG, texts),
			dir,
			chain,
			did: Did::default(),
		};
		while world.poll() {}
		(world, keys, pool)
	}

	#[test]
	fn a_payment_isnt_dropped_by_what_the_pool_held_at_another_block() {
		let (mut world, keys, mut pool) = with_keys("teller-pool");
		let wallet = world.teller.wallet_mut().unwrap();
		let half = Amount::Units(COIN / 2);
		let plan = wallet.plan(&OTHERS, &[0; 16], half, 25, &Rules::DEFAULT);
		let plan = plan.unwrap();
		let row = wallet.sent(&plan, keys.sign(&plan, &MAIN), 0);
		// The pool doesn't have it: but it's not of the block that the wallet is of.
		world.teller.poll(1, &mut world.did).unwrap();
		assert_eq!(world.wallet().row(row).unwrap().stage, Stage::Pending);
		let id = world.chain.store.tip().id();
		let now = pool.now_at(&id);
		pool.follows(&id, now);
		world.teller.poll(1, &mut world.did).unwrap();
		assert_eq!(world.wallet().row(row).unwrap().stage, Stage::Dropped);
	}

	#[test]
	fn the_network_thread_is_told_of_the_stamps_sent_and_of_which_chain() {
		let (mut world, keys, _pool) = with_keys("teller-stamps");
		// (There were none: so there's nothing to tell.)
		assert_eq!(world.did.told, []);
		let wallet = world.teller.wallet_mut().unwrap();
		let plan = wallet.plan_stamp(&[5; 32], 25, &Rules::DEFAULT).unwrap();
		let bytes = keys.sign(&plan, &MAIN);
		let row = wallet.sent(&plan, bytes.clone(), 7);
		let made = Transaction::read(&bytes).unwrap().outputs().to_vec();
		let told = |world: &mut World, stage| {
			world.poll();
			let tip = world.chain.store.tip();
			let sent = StampSent {
				row,
				hash: [5; 32],
				stage,
				secs: 7,
			};
			let all = StampsSent {
				at: (tip.height, tip.id()),
				all: vec![sent],
			};
			assert_eq!(std::mem::take(&mut world.did.told), [all]);
			// It's told once.
			world.poll();
			assert_eq!(world.did.told, []);
		};
		told(&mut world, Stage::Pending);
		world.chain.block(&[0], &made, &[]);
		told(&mut world, Stage::Confirmed(NAMED as u64 + 1));
		// In a block as high on another chain, nothing differs but which chain that is.
		world.chain.undo(1);
		world
			.chain
			.block(&[0], &[&made[..], &worth(&[false])].concat(), &[]);
		told(&mut world, Stage::Confirmed(NAMED as u64 + 1));
		world.chain.undo(1);
		told(&mut world, Stage::Pending);
		// The node starts again: the network thread knows of none then.
		world.restart(false);
		told(&mut world, Stage::Pending);
	}

	#[test]
	fn a_file_that_cant_be_written_is_told_and_tried_again() {
		let mut world = World::new("teller-stuck", &worth(&[true]));
		// (Something's in its way.)
		let beside = filing::beside(&world.dir.join(wallet::FILE));
		std::fs::create_dir(&beside).unwrap();
		while world.poll() {}
		let told = |world: &World| {
			let lines = world.did.lines.iter();
			lines
				.filter(|line| line.starts_with("The wallet's file couldn't be written"))
				.count()
		};
		// As it began to read, and once it had. It isn't tried each time.
		assert_eq!(told(&world), 2);
		world.poll();
		assert_eq!(told(&world), 2);
		let path = world.dir.join(wallet::FILE);
		assert!(Wallet::read(&path, &MAIN).unwrap().is_none());
		std::fs::remove_dir(&beside).unwrap();
		world.teller.poll(3600, &mut world.did).unwrap();
		assert_eq!(told(&world), 2);
		let kept = Wallet::read(&path, &MAIN).unwrap().unwrap();
		assert_eq!(kept.outputs().len(), 1);
	}

	/// A chain that goes on and back, and a wallet that follows it now and then, is made
	/// again, or starts again as its file has it: it always has just what's its own.
	fn round(seed: u64) {
		let mut rng = FuzzRng::new(seed);
		let outputs: Vec<Output> = (0..4 + rng.below(12))
			.map(|_| some_output(&mut rng))
			.collect();
		let mut world = World::new(&format!("teller-round-{seed}"), &outputs);
		for _ in 0..30 {
			match rng.below(8) {
				0..4 => world.chain.some_move(&mut rng),
				4 | 5 => {
					world.poll();
					world.holds();
				}
				6 => world.settled(),
				_ => world.restart(rng.one_in(3)),
			}
		}
		world.settled();
		// And as they're both at it at once.
		if rng.one_in(2) {
			world.restart(true);
		}
		let done = AtomicBool::new(false);
		let World {
			chain, teller, did, ..
		} = &mut world;
		thread::scope(|scope| {
			scope.spawn(|| {
				while !done.load(Ordering::Acquire) {
					teller.poll(0, did).unwrap();
				}
			});
			for _ in 0..20 {
				chain.some_move(&mut rng);
			}
			done.store(true, Ordering::Release);
		});
		world.settled();
	}

	#[test]
	fn a_wallet_has_what_s_its_own_wherever_the_chain_goes() {
		(0..24).for_each(round);
	}

	#[test]
	#[ignore = "fuzz: slow, has its own CI job"]
	#[cfg(not(coverage))]
	fn fuzz_wallet_thread() {
		fuzz("wallet-thread", round);
	}
}
