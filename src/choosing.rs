//! What the miner's next block has: read and chosen by the miner's own thread
//! ([`crate::mining`]), whatever the others are busy with.
//!
//! The network thread says only which block it's to go after, and what our own
//! leaves are ([`Post`]). All else is read here ([`Choosing::job`]), as the state
//! is after that block:
//!
//! - **The chain** by readers of its own ([`crate::state::Reader`],
//!   [`crate::blocks::Reader`]): the proof in the tip's block, and what of the state
//!   the block changes. If the state is after another block by now, there's no job:
//!   the network thread says the next one soon.
//! - **The transactions** from what the mempool holds ([`crate::pool::Texts`]), the
//!   best paying a byte first. That may be some thousands to look at: 50 ms or so for
//!   a full pool.
//!
//! The mempool goes on meanwhile. What it takes in is seen or not, and what it lets
//! go of is passed over: each transaction is held to the state here again.

use crate::block_body;
use crate::block_bytes;
use crate::block_proof::{Leaves, OUR_ROOMS};
use crate::blocks;
use crate::domain::Hash;
use crate::error::Error;
use crate::mine::Reads;
use crate::mining::{Goes, Job, Post};
use crate::page_file::Disk;
use crate::pool::{Texts, Worth};
use crate::state::{self, MAX_BODY, MAX_CHANGES};
use crate::state_tree::OUTPUT;
use crate::touch;
use crate::transaction::Transaction;

/// What the miner reads and chooses by. Everything is made at the start: nothing
/// allocates after, but to build an error, and as our own leaves grow.
pub struct Choosing<D: Disk> {
	state: state::Reader<D>,
	blocks: blocks::Reader<D>,
	texts: Texts,
	/// The most leaves a block's proof may take (`--mine-leaves`).
	pub(crate) leaves: usize,
	/// The IDs of those that wait, the best paying first, as a block is chosen.
	best: Vec<(Hash, Worth)>,
	/// Room for a block, and for what it spends.
	block: Vec<u8>,
	spent: Vec<u64>,
}

impl<D: Disk> Choosing<D> {
	/// Of the chain that `state` and `blocks` read, and the transactions `texts`,
	/// for blocks whose proofs take at most `leaves` leaves. Allocates: made once.
	pub fn new(
		(state, blocks): (state::Reader<D>, blocks::Reader<D>),
		texts: Texts,
		leaves: usize,
	) -> Self {
		let mut best = Vec::new();
		best.reserve_exact(texts.most());
		touch::vec(&mut best, ([0; 32], Worth::default()));
		let mut spent = Vec::with_capacity(MAX_CHANGES);
		touch::vec(&mut spent, 0);
		Self {
			state,
			blocks,
			texts,
			leaves,
			best,
			block: vec![0; block_bytes::MOST],
			spent,
		}
	}

	/// Into `into`, a job for the block after `post`'s: with the transactions that
	/// pay best a byte, as many as a block may have and our miner proves. False if
	/// the state is after another block, or once `over` says there's something else
	/// to do: then `into` isn't one. Allocates nothing, but to build an error, or if
	/// there are more leaves of ours than ever before.
	pub fn job(
		&mut self,
		post: &Post,
		into: &mut Job,
		over: impl Fn() -> bool,
	) -> Result<bool, Error> {
		let Self {
			state,
			blocks,
			texts,
			leaves,
			best,
			block: room,
			spent,
		} = self;
		let (id, height) = (post.header.id(), post.header.height);
		let view = state.view()?;
		let state = view.reading();
		// (Before the first block, the state has zeros.)
		if state.tip() != if height == 0 { [0; 32] } else { id } {
			return Ok(false);
		}
		let mut kept = blocks.view()?;
		let block = match height {
			0 => None,
			_ => kept.block(height, &id, room)?,
		};
		// (A tip's block that isn't one gives no proof, which the miner refuses.)
		let block = block.and_then(|block| block_bytes::read(block, spent));
		into.begin(post, &state, block.map_or(&[], |block| block.proof))?;
		drop(kept);
		texts.best(best);
		let mut filling = Filling::new(*leaves);
		for (id, _) in best.iter() {
			if over() {
				return Ok(false);
			}
			// (It may have gone since they were listed.)
			if let Some(len) = texts.read(id, room) {
				filling.offer(&room[..len], into, &state)?;
			}
		}
		into.with_leaves(post.leaves.as_deref());
		Ok(true)
	}
}

/// How full the block being chosen for is.
///
/// It begins with what the root's leaf has room for: that's a leaf with no other.
/// The rest are in leaves ahead, each with another that does what it lists. And
/// policies are in leaves ahead of their own. One in the middle of the rest would
/// close a leaf that has room to spare, and so would what comes after it: so they go
/// last, and with them, where their leaves have room left, what those before haven't
/// room for.
struct Filling {
	/// The root's leaf, and those of what goes ahead, and last.
	leaves: [Leaves; 3],
	/// How many they may be together.
	most: usize,
	/// The bytes of what the block spends, makes and does.
	body: usize,
}

impl Filling {
	/// None yet, but the reward, which is always there; of at most `most` leaves.
	fn new(most: usize) -> Self {
		let after = Leaves::after_others(&OUR_ROOMS);
		Self {
			leaves: [Leaves::new(&OUR_ROOMS), after, after],
			most,
			body: OUTPUT,
		}
	}

	/// Adds the transaction `bytes`, held by the pool, to `job`, whose block goes
	/// after `state`; unless there's no room for it, in the block's bytes
	/// ([`MAX_BODY`]), its leaves or the job, or it isn't for that block, as one
	/// whose height was undone.
	fn offer(&mut self, bytes: &[u8], job: &mut Job, state: &impl Reads) -> Result<(), Error> {
		let transaction = Transaction::read(bytes).expect("held");
		let (spends, outputs) = (transaction.positions().len(), transaction.outputs().len());
		let body = self.body + block_body::body_bytes(&transaction);
		if body > MAX_BODY || !job.has_room(bytes.len(), spends, outputs) {
			return Ok(());
		}
		let mut places = [Goes::First, Goes::Ahead, Goes::Last].into_iter();
		if let Some((leaves, goes)) = places.find_map(|goes| self.with(&transaction, goes))
			&& job.add_in(goes, bytes, state)?
		{
			(self.leaves, self.body) = (leaves, body);
		}
		Ok(())
	}

	/// The leaves with `transaction` where it `goes`: none if it can't go there.
	fn with(&self, transaction: &Transaction, goes: Goes) -> Option<([Leaves; 3], Goes)> {
		let mut leaves = self.leaves;
		// (Last, with none there yet, one that isn't bound takes as many leaves more
		// as ahead: so it's never the first there.)
		let may = match goes {
			Goes::First => leaves[0].roots_holds(transaction),
			Goes::Ahead => !transaction.has_policies(),
			Goes::Last => true,
		};
		leaves[goes as usize].add(transaction);
		let count: usize = leaves.iter().map(Leaves::count).sum();
		(may && count <= self.most).then_some((leaves, goes))
	}
}
