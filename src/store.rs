//! The node's chain on disk: `headers.dat` (see `headers`), `blocks.dat`
//! (see `blocks`) and `state.dat` (see `state`), in `<data dir>/state/`,
//! kept in step.
//!
//! # The order
//!
//! A block after the tip ([`Store::extend`]): its header and then the block
//! go to `blocks.dat`, each synced; then the state takes it, with its
//! header's id as the tip, in one commit. That's when the block is the
//! chain's. Then the header that has just passed the horizon
//! (`state::MAX_REORG` below the tip) is appended to `headers.dat`, and
//! only then does its height go from `blocks.dat`.
//!
//! So whenever the power goes, `blocks.dat` has every header the state is
//! after, back to the horizon, and `headers.dat` all below. Opening puts
//! right what the last block left undone: the final header it didn't
//! append, or appended cut short, and the height it didn't let go of. A
//! block that's in `blocks.dat` and not in the state is a branch's, as any
//! other is.
//!
//! # What's in memory
//!
//! The best chain's last headers, from the horizon to the tip: 1,009 of
//! them, 238 KB, however long the chain. Below, a header is a read of
//! `headers.dat`.

use crate::blocks::{self, Blocks, Put};
use crate::domain::Hash;
use crate::error::{Code, Error, StoreFileProblem};
use crate::header::{Header, MEDIAN};
use crate::headers::{self, Headers};
use crate::page_file::Disk;
use crate::state::{self, MAX_REORG, State, Verified};
use std::fs::File;
use std::path::{Path, PathBuf};

pub const HEADERS_FILE: &str = "headers.dat";
pub const BLOCKS_FILE: &str = "blocks.dat";
pub const STATE_FILE: &str = "state.dat";

/// Opens the chain in `dir`, making its files if there are none: a chain
/// with only `first`, the network's first header. A chain that begins
/// elsewhere is another network's: [`StoreFileProblem::OtherNetwork`].
pub fn open(dir: &Path, first: &Header) -> Result<Store<File>, Error> {
	let paths = [HEADERS_FILE, BLOCKS_FILE, STATE_FILE].map(|name| dir.join(name));
	let [headers_path, blocks_path, state_path] = &paths;
	// The state is made last: until it's there, the others are a chain
	// being made, and nothing is in them.
	let fresh = !crate::platform::exists(state_path);
	if fresh {
		for (path, create) in [
			(
				headers_path,
				headers::create as fn(&Path) -> Result<(), Error>,
			),
			(blocks_path, blocks::create),
		] {
			if !crate::platform::exists(path) {
				create(path)?;
			}
		}
	}
	let headers = headers::open(headers_path)?;
	let mut blocks = blocks::open(blocks_path)?;
	if fresh {
		let mut any = false;
		blocks.at(0, |_| any = true)?;
		if !headers.is_empty() || blocks.low() != 0 || any {
			return Err(problem(state_path, StoreFileProblem::NotFound));
		}
		state::create(state_path)?;
	}
	let state = state::open(state_path)?;
	Store::new((headers, blocks, state), first, MAX_REORG, dir)
}

fn problem(path: &Path, problem: StoreFileProblem) -> Error {
	Error::new(Code::StoreFile {
		path: path.into(),
		problem,
	})
}

/// The chain: its three files, and its last headers.
pub struct Store<D: Disk> {
	headers: Headers<D>,
	blocks: Blocks<D>,
	state: State<D>,
	/// How deep a reorg can be: `MAX_REORG`, but in tests.
	reorg: u32,
	/// The best chain's headers from `reorg` below the tip to the tip, each
	/// at its height modulo `reorg + 1`.
	recent: Vec<Header>,
	tip: Header,
	/// Where the files are, for errors.
	dir: PathBuf,
}

impl<D: Disk> Store<D> {
	/// The chain in these files, put right after however they were left.
	/// `reorg` must be the state's window.
	fn new(
		(headers, blocks, state): (Headers<D>, Blocks<D>, State<D>),
		first: &Header,
		reorg: usize,
		dir: &Path,
	) -> Result<Self, Error> {
		let mut store = Self {
			headers,
			blocks,
			state,
			reorg: reorg as u32,
			recent: vec![*first; reorg + 1],
			tip: *first,
			dir: dir.into(),
		};
		if store.state.blocks() == 0 {
			store.begin(first)?;
		} else {
			store.find_tip()?;
		}
		store.walk_back()?;
		store.put_right()?;
		// (A first final header of another's isn't in `blocks.dat`, so it's
		// written again as one cut short.)
		if store.header(0)? != Some(*first) {
			return Err(store.problem(HEADERS_FILE, StoreFileProblem::OtherNetwork));
		}
		Ok(store)
	}

	fn problem(&self, file: &str, found: StoreFileProblem) -> Error {
		problem(&self.dir.join(file), found)
	}

	/// With no block yet, the tip is `first`: in `blocks.dat` once, unless
	/// it's final already, which only a test's short reorgs make it. Another
	/// first header there is another network's.
	fn begin(&mut self, first: &Header) -> Result<(), Error> {
		let id = first.id();
		if self.headers.is_empty() && self.blocks.get(0, &id)?.is_none() {
			let mut others = false;
			self.blocks.at(0, |_| others = true)?;
			if others || self.blocks.low() != 0 {
				return Err(self.problem(BLOCKS_FILE, StoreFileProblem::OtherNetwork));
			}
			self.blocks.put(first)?;
		}
		self.tip = *first;
		Ok(())
	}

	/// The tip the state is at, from `blocks.dat`, where it was put before
	/// the state took it.
	fn find_tip(&mut self) -> Result<(), Error> {
		let height = u32::try_from(self.state.blocks())
			.map_err(|_| self.problem(STATE_FILE, StoreFileProblem::NotInStep))?;
		match self.blocks.get(height, &self.state.tip())? {
			Some(kept) => self.tip = kept.header,
			None => return Err(self.problem(BLOCKS_FILE, StoreFileProblem::NotInStep)),
		}
		Ok(())
	}

	/// Fills `recent` from the tip down, each header the one the one above
	/// names.
	fn walk_back(&mut self) -> Result<(), Error> {
		let tip = self.tip;
		self.set_recent(tip);
		let lowest = tip.height.saturating_sub(self.reorg);
		let mut above = tip;
		for height in (lowest..tip.height).rev() {
			let header = self.stored(height, &above.before)?;
			self.set_recent(header);
			above = header;
		}
		Ok(())
	}

	/// The header at `height` whose id is `id`: in `blocks.dat` at or above
	/// its lowest height, and in `headers.dat` below.
	fn stored(&mut self, height: u32, id: &Hash) -> Result<Header, Error> {
		let (found, file) = if height >= self.blocks.low() {
			let kept = self.blocks.get(height, id)?;
			(kept.map(|k| k.header), BLOCKS_FILE)
		} else {
			(self.headers.get(height)?, HEADERS_FILE)
		};
		match found {
			Some(header) if header.id() == *id => Ok(header),
			_ => Err(self.problem(file, StoreFileProblem::NotInStep)),
		}
	}

	fn set_recent(&mut self, header: Header) {
		let at = header.height as usize % self.recent.len();
		self.recent[at] = header;
	}

	/// What the last block may have left undone: the final header, cut
	/// short or not appended, and the heights below it in `blocks.dat`.
	fn put_right(&mut self) -> Result<(), Error> {
		let len = self.headers.len();
		// The last header is still in `blocks.dat`: if it isn't the same,
		// it was cut short as it was appended.
		if len > 0 {
			let height = (len - 1) as u32;
			let whole = match self.headers.get(height) {
				Ok(Some(header)) => self.blocks.get(height, &header.id())?.is_some(),
				Ok(None) => unreachable!("a header below the length"),
				// Its height isn't its place.
				Err(e)
					if matches!(
						e.code(),
						Code::StoreFile {
							problem: StoreFileProblem::BadPage(_),
							..
						}
					) =>
				{
					false
				}
				Err(e) => return Err(e),
			};
			if !whole {
				self.headers.cut(len - 1);
			}
		}
		self.finish()
	}

	/// Appends the final headers that aren't yet, and lets go of their
	/// heights in `blocks.dat`.
	fn finish(&mut self) -> Result<(), Error> {
		let finals = u64::from((self.tip.height + 1).saturating_sub(self.reorg));
		while self.headers.len() < finals {
			let height = self.headers.len() as u32;
			if height < self.tip.height.saturating_sub(self.reorg) {
				return Err(self.problem(HEADERS_FILE, StoreFileProblem::NotInStep));
			}
			let header = self.recent[height as usize % self.recent.len()];
			self.headers.append(&header)?;
		}
		// The last final height stays: a reorg may go back to it, and its
		// block has the chain's proof to go on from.
		self.blocks
			.prune(self.headers.len().saturating_sub(1) as u32)
	}

	/// The chain's tip: the last block's header, or the first header.
	pub fn tip(&self) -> &Header {
		&self.tip
	}

	/// The state after the tip.
	pub fn state(&self) -> &State<D> {
		&self.state
	}

	/// The best chain's header at `height`, if it's that high.
	pub fn header(&self, height: u32) -> Result<Option<Header>, Error> {
		if height > self.tip.height {
			return Ok(None);
		}
		if height >= self.tip.height.saturating_sub(self.reorg) {
			return Ok(Some(self.recent[height as usize % self.recent.len()]));
		}
		self.headers.get(height)
	}

	/// The times of the tip and of up to ten headers before it, the latest
	/// last, into `times`: how many. (All in memory: `MAX_REORG` is more.)
	pub fn times(&self, times: &mut [u64; MEDIAN]) -> Result<usize, Error> {
		let n = (self.tip.height as usize + 1).min(MEDIAN);
		for (time, height) in times[..n].iter_mut().rev().zip((0..=self.tip.height).rev()) {
			let header = self.header(height)?;
			*time = header.expect("a header below the tip").time;
		}
		Ok(n)
	}

	/// The block of the best chain's header at `height`, read into the
	/// front of `buf` (room for `block_bytes::MOST`), if it's kept.
	pub fn block<'b>(&mut self, height: u32, buf: &'b mut [u8]) -> Result<Option<&'b [u8]>, Error> {
		match self.header(height)? {
			// None below `blocks.dat`'s lowest height.
			Some(header) => self.blocks.block(height, &header.id(), buf),
			None => Ok(None),
		}
	}

	/// Makes `header`, with its block `bytes`, the tip: the block after it,
	/// checked (`change`, whose tip is the header's id). There for good when
	/// this returns, in the order above.
	pub fn extend(&mut self, header: &Header, bytes: &[u8], change: Verified) -> Result<(), Error> {
		assert!(
			header.before == self.tip.id() && header.height == self.tip.height + 1,
			"the block after the tip"
		);
		let id = header.id();
		assert_eq!(change.tip(), id, "the header's change");
		if self.blocks.put(header)? == Put::Full {
			return Err(Error::new(Code::HeightFull));
		}
		self.blocks.put_block(header.height, &id, bytes)?;
		self.state.apply(change)?;
		self.tip = *header;
		self.set_recent(*header);
		self.finish()
	}

	/// Undoes the tip's block: the one before is the tip. Not below the
	/// last final header ([`Code::NothingToUndo`]): that's as deep as a
	/// reorg can be. (The state's window, which is `reorg`, stops it there:
	/// a header is final once `reorg` blocks are after it.)
	pub fn undo(&mut self) -> Result<(), Error> {
		self.state.undo()?;
		let before = self.recent[(self.tip.height - 1) as usize % self.recent.len()];
		// The lowest of `recent` comes in at the bottom.
		if let Some(lowest) = before.height.checked_sub(self.reorg) {
			let id = self.recent[(lowest + 1) as usize % self.recent.len()].before;
			let header = self.stored(lowest, &id)?;
			self.set_recent(header);
		}
		self.tip = before;
		Ok(())
	}

	#[cfg(test)]
	fn into_disks(self) -> (D, D, D) {
		(
			self.headers.into_disk(),
			self.blocks.into_disk(),
			self.state.into_disk(),
		)
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::page_file::tests::{Fault, SimDisk, open_disk};
	use crate::state::StateChange;
	use crate::state_tree::Output;
	use crate::state_tree::tests::{Model, hash_of, output};
	use crate::test_support::{FuzzRng, temp_dir};
	use std::fs;

	/// The tests' reorgs: short, so the horizon is reached soon.
	const REORG: usize = 3;

	fn first() -> Header {
		Header {
			time: 100,
			aux: [1; 32],
			..Header::default()
		}
	}

	type Disks = (SimDisk, SimDisk, SimDisk);

	fn fresh() -> Disks {
		(
			crate::headers::tests::empty_disk(),
			SimDisk::new(),
			SimDisk::new(),
		)
	}

	fn on((headers, blocks, state): Disks) -> Result<Store<SimDisk>, Error> {
		let headers = headers::open_on(headers, Path::new("headers"))?;
		let blocks = Blocks::load(open_disk(blocks)?)?;
		let state = State::load(open_disk(state)?, REORG)?;
		Store::new((headers, blocks, state), &first(), REORG, Path::new("dir"))
	}

	/// What a chain should be: its headers, the blocks' bytes, the outputs.
	#[derive(Clone)]
	struct Chain {
		headers: Vec<Header>,
		blocks: Vec<Vec<u8>>,
		models: Vec<Model>,
	}

	impl Chain {
		fn new() -> Self {
			Self {
				headers: vec![first()],
				blocks: vec![vec![]],
				models: vec![Model::new()],
			}
		}

		/// The block after the tip, on the branch `branch`: its header, its
		/// bytes, and what it adds.
		fn next(&self, branch: u8) -> (Header, Vec<u8>, Output, Model) {
			let tip = self.headers.last().unwrap();
			let height = tip.height + 1;
			let output = output(u64::from(height) * 10 + u64::from(branch));
			let mut model = self.models.last().unwrap().clone();
			model.insert(model.len() as u64, output);
			let header = Header {
				before: tip.id(),
				height,
				time: tip.time + 7,
				state: hash_of(&model),
				nonce: [branch; 32],
				..Header::default()
			};
			let bytes = format!("block {height} of {branch}").into_bytes();
			(header, bytes, output, model)
		}

		/// Adds the block after the tip to `store`, and to what it should
		/// be if that's done.
		fn extend(&mut self, store: &mut Store<SimDisk>, branch: u8) -> Result<(), Error> {
			let (header, bytes, output, model) = self.next(branch);
			let outputs = [output];
			let change = StateChange {
				spent: &[],
				outputs: &outputs,
				hash: header.state,
				tip: header.id(),
			};
			store.extend(&header, &bytes, Verified::without_checking(change))?;
			self.headers.push(header);
			self.blocks.push(bytes);
			self.models.push(model);
			Ok(())
		}

		/// What it is after the block after the tip.
		fn after(&self, branch: u8) -> Self {
			let (header, bytes, _, model) = self.next(branch);
			let mut after = self.clone();
			after.headers.push(header);
			after.blocks.push(bytes);
			after.models.push(model);
			after
		}

		fn undo(&mut self) {
			self.headers.pop();
			self.blocks.pop();
			self.models.pop();
		}
	}

	/// The store has `chain`, as it should be kept.
	fn assert_is(store: &mut Store<SimDisk>, chain: &Chain) {
		let tip = *chain.headers.last().unwrap();
		assert_eq!(*store.tip(), tip);
		assert_eq!(
			store.state().tip(),
			if tip.height == 0 { [0; 32] } else { tip.id() }
		);
		assert_eq!(store.state().hash(), hash_of(chain.models.last().unwrap()));
		let finals = (tip.height as usize + 1).saturating_sub(REORG);
		assert!(store.headers.len() as usize >= finals);
		assert_eq!(
			u64::from(store.blocks.low()),
			store.headers.len().saturating_sub(1)
		);
		let mut buf = vec![0; 100];
		for (height, header) in chain.headers.iter().enumerate() {
			let height = height as u32;
			assert_eq!(store.header(height).unwrap(), Some(*header), "{height}");
			let block = store.block(height, &mut buf).unwrap();
			let kept = height >= store.blocks.low() && height > 0;
			let expected = kept.then(|| &chain.blocks[height as usize][..]);
			assert_eq!(block, expected, "{height}");
		}
		assert_eq!(store.header(tip.height + 1).unwrap(), None);
		let mut times = [0; MEDIAN];
		let n = store.times(&mut times).unwrap();
		let expected: Vec<u64> = chain
			.headers
			.iter()
			.rev()
			.take(MEDIAN)
			.rev()
			.map(|h| h.time)
			.collect();
		assert_eq!(times[..n], expected[..]);
	}

	#[test]
	fn a_chain_kept_past_its_horizon() {
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		assert_is(&mut store, &chain);
		for _ in 0..12 {
			chain.extend(&mut store, 0).unwrap();
			assert_is(&mut store, &chain);
		}
		// The final headers, all but the last REORG.
		assert_eq!((store.headers.len(), store.blocks.low()), (10, 9));
		let mut store = on(store.into_disks()).unwrap();
		assert_is(&mut store, &chain);
		chain.extend(&mut store, 0).unwrap();
		assert_is(&mut on(store.into_disks()).unwrap(), &chain);
	}

	#[test]
	fn undone_to_the_last_final_header_and_another_branch() {
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		for _ in 0..10 {
			chain.extend(&mut store, 0).unwrap();
		}
		// Headers to 7 are final: back to there, and no further.
		assert_eq!(store.headers.len(), 8);
		for _ in 0..3 {
			store.undo().unwrap();
			chain.undo();
			assert_is(&mut store, &chain);
		}
		assert_eq!(store.tip().height, 7);
		assert_eq!(store.undo().unwrap_err().code(), &Code::NothingToUndo);
		let mut store = on(store.into_disks()).unwrap();
		assert_is(&mut store, &chain);
		assert_eq!(store.undo().unwrap_err().code(), &Code::NothingToUndo);
		// Another branch from there: the first's blocks stay, as a branch's.
		for _ in 0..5 {
			chain.extend(&mut store, 1).unwrap();
			assert_is(&mut store, &chain);
		}
		assert_is(&mut on(store.into_disks()).unwrap(), &chain);
	}

	#[test]
	fn undone_to_the_first_header() {
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		chain.extend(&mut store, 0).unwrap();
		chain.extend(&mut store, 0).unwrap();
		for _ in 0..2 {
			store.undo().unwrap();
			chain.undo();
			assert_is(&mut store, &chain);
		}
		assert_eq!(store.undo().unwrap_err().code(), &Code::NothingToUndo);
		assert_is(&mut on(store.into_disks()).unwrap(), &chain);
	}

	/// The power is cut at every write and sync of each file as a block is
	/// added, at the horizon: after, the chain is as before it or as after,
	/// and goes on from there.
	#[test]
	fn a_power_cut_leaves_the_chain_whole() {
		let mut rng = FuzzRng::new(3);
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		for _ in 0..6 {
			chain.extend(&mut store, 0).unwrap();
		}
		let disks = store.into_disks();
		let mut outcomes = [0, 0];
		for file in 0..3 {
			for at in 0.. {
				let mut cut = disks.clone();
				let disk = match file {
					0 => &mut cut.0,
					1 => &mut cut.1,
					_ => &mut cut.2,
				};
				*disk = disk.clone().with(Fault::PowerCut(at));
				let mut store = on(cut).unwrap();
				let after = chain.after(0);
				if chain.clone().extend(&mut store, 0).is_ok() {
					assert_is(&mut store, &after);
					break;
				}
				let (a, b, c) = store.into_disks();
				for (odds, torn) in [(0, false), (2, true), (4, false)] {
					let disks = (
						a.after_power_cut(&mut rng, odds, torn),
						b.after_power_cut(&mut rng, odds, torn),
						c.after_power_cut(&mut rng, odds, torn),
					);
					let mut store = on(disks).unwrap();
					let done = store.tip().height == 7;
					outcomes[usize::from(done)] += 1;
					let mut expected = if done { after.clone() } else { chain.clone() };
					assert_is(&mut store, &expected);
					expected.extend(&mut store, 0).unwrap();
					assert_is(&mut store, &expected);
					assert_is(&mut on(store.into_disks()).unwrap(), &expected);
				}
			}
		}
		assert!(outcomes[0] > 10 && outcomes[1] > 10, "{outcomes:?}");
	}

	/// A write or a sync that fails, or a read, at each moment of opening
	/// and of adding a block, of each file: an error, and the chain as
	/// before or after when it's opened again, and going on from there.
	#[test]
	fn a_failure_at_any_moment_is_the_block_or_none() {
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		for _ in 0..6 {
			chain.extend(&mut store, 0).unwrap();
		}
		let disks = store.into_disks();
		let after = chain.after(0);
		let faults: [fn(usize) -> Fault; 2] = [Fault::Fails, Fault::ReadFails];
		let mut outcomes = [0, 0];
		for fault in faults {
			for file in 0..3 {
				for at in 0.. {
					let mut faulty = disks.clone();
					let disk = match file {
						0 => &mut faulty.0,
						1 => &mut faulty.1,
						_ => &mut faulty.2,
					};
					*disk = disk.clone().with(fault(at));
					let Ok(mut store) = on(faulty) else {
						outcomes[0] += 1;
						continue;
					};
					let done = chain.clone().extend(&mut store, 0).is_ok();
					let (a, b, c) = store.into_disks();
					let mut store = on((a.healed(), b.healed(), c.healed())).unwrap();
					if done {
						assert_is(&mut store, &after);
						break;
					}
					let done = store.tip().height == 7;
					outcomes[usize::from(done)] += 1;
					let mut expected = if done { after.clone() } else { chain.clone() };
					assert_is(&mut store, &expected);
					expected.extend(&mut store, 0).unwrap();
					assert_is(&mut store, &expected);
				}
			}
		}
		assert!(outcomes[0] > 10, "{outcomes:?}");
	}

	#[test]
	fn a_chain_that_isnt_in_step() {
		let problem_of = |result: Result<Store<SimDisk>, Error>| match result {
			Err(e) => match e.code() {
				Code::StoreFile { problem, .. } => *problem,
				code => panic!("{code:?}"),
			},
			Ok(_) => panic!("opened"),
		};
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		for _ in 0..6 {
			chain.extend(&mut store, 0).unwrap();
		}
		let disks = store.into_disks();
		// The tip isn't in blocks.dat; nor what's below it in headers.dat.
		let (headers, _, state) = disks.clone();
		assert_eq!(
			problem_of(on((headers, SimDisk::new(), state))),
			StoreFileProblem::NotInStep
		);
		let (_, blocks, state) = disks.clone();
		let empty = crate::headers::tests::empty_disk();
		assert_eq!(
			problem_of(on((empty, blocks, state))),
			StoreFileProblem::NotInStep
		);
		// Another network's first header.
		let other = |disks: Disks| {
			let (headers, blocks, state) = disks;
			let headers = headers::open_on(headers, Path::new("headers")).unwrap();
			let blocks = crate::blocks::tests::load(blocks);
			let state = state::tests::load(state, REORG);
			let first = Header {
				aux: [2; 32],
				..first()
			};
			Store::new((headers, blocks, state), &first, REORG, Path::new("dir"))
		};
		assert_eq!(problem_of(other(disks)), StoreFileProblem::OtherNetwork);
		// Before any block, with nothing at the first height but a pruned
		// past; or with a first header of another's there.
		let mut blocks = crate::blocks::tests::load(SimDisk::new());
		blocks.prune(2).unwrap();
		let (headers, _, state) = fresh();
		let pruned = (headers, blocks.into_disk(), state);
		assert_eq!(problem_of(on(pruned)), StoreFileProblem::OtherNetwork);
		// Before any block, too; and empty files are any network's to begin.
		let begun = on(fresh()).unwrap().into_disks();
		assert_eq!(problem_of(other(begun)), StoreFileProblem::OtherNetwork);
		assert_eq!(other(fresh()).unwrap().tip().aux, [2; 32]);
	}

	#[test]
	fn final_headers_of_another_chain() {
		// The final headers below the lowest in memory are another chain's,
		// from the same first header: found as soon as one is read.
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		let mut other = Chain::new();
		let mut elsewhere = on(fresh()).unwrap();
		for _ in 0..10 {
			chain.extend(&mut store, 0).unwrap();
			other.extend(&mut elsewhere, 1).unwrap();
		}
		let (_, blocks, state) = store.into_disks();
		let (headers, _, _) = elsewhere.into_disks();
		let mut store = on((headers, blocks, state)).unwrap();
		let e = store.undo().unwrap_err();
		assert!(matches!(
			e.code(),
			Code::StoreFile {
				problem: StoreFileProblem::NotInStep,
				..
			}
		));
	}

	#[test]
	fn in_files() {
		let dir = temp_dir("store-files");
		let first = first();
		let mut store = open(&dir, &first).unwrap();
		assert_eq!(*store.tip(), first);
		let next = Header {
			before: first.id(),
			height: 1,
			time: 200,
			state: hash_of(&Model::from([(0, output(5))])),
			..Header::default()
		};
		let outputs = [output(5)];
		let change = StateChange {
			spent: &[],
			outputs: &outputs,
			hash: next.state,
			tip: next.id(),
		};
		store
			.extend(&next, b"one", Verified::without_checking(change))
			.unwrap();
		drop(store);
		let mut store = open(&dir, &first).unwrap();
		assert_eq!(*store.tip(), next);
		let mut buf = [0; 10];
		assert_eq!(store.block(1, &mut buf).unwrap(), Some(&b"one"[..]));
		drop(store);
		let other = Header {
			aux: [3; 32],
			..first
		};
		let e = open(&dir, &other).err().unwrap();
		assert!(e.to_string().contains("another network's"), "{e}");
		// The state gone, and the rest not empty: it isn't made again.
		fs::remove_file(dir.join(STATE_FILE)).unwrap();
		let e = open(&dir, &first).err().unwrap();
		assert!(e.to_string().contains("state.dat': not found"), "{e}");
		// Only a header at the first height, or only final headers.
		for name in [STATE_FILE, BLOCKS_FILE, HEADERS_FILE] {
			let _ = fs::remove_file(dir.join(name));
		}
		drop(open(&dir, &first).unwrap());
		fs::remove_file(dir.join(STATE_FILE)).unwrap();
		let e = open(&dir, &first).err().unwrap();
		assert!(e.to_string().contains("state.dat': not found"), "{e}");
		fs::remove_file(dir.join(BLOCKS_FILE)).unwrap();
		blocks::create(&dir.join(BLOCKS_FILE)).unwrap();
		let mut headers = headers::open(&dir.join(HEADERS_FILE)).unwrap();
		headers.append(&first).unwrap();
		drop(headers);
		let e = open(&dir, &first).err().unwrap();
		assert!(e.to_string().contains("state.dat': not found"), "{e}");
		// Or only a past pruned.
		fs::remove_file(dir.join(HEADERS_FILE)).unwrap();
		headers::create(&dir.join(HEADERS_FILE)).unwrap();
		let mut blocks = blocks::open(&dir.join(BLOCKS_FILE)).unwrap();
		blocks.prune(3).unwrap();
		drop(blocks);
		let e = open(&dir, &first).err().unwrap();
		assert!(e.to_string().contains("state.dat': not found"), "{e}");
		// A chain being made when the power went: made again.
		for name in [STATE_FILE, BLOCKS_FILE] {
			let _ = fs::remove_file(dir.join(name));
		}
		fs::remove_file(dir.join(HEADERS_FILE)).unwrap();
		headers::create(&dir.join(HEADERS_FILE)).unwrap();
		assert_eq!(*open(&dir, &first).unwrap().tip(), first);
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	#[should_panic(expected = "the block after the tip")]
	fn only_the_block_after_the_tip() {
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		chain.extend(&mut store, 0).unwrap();
		chain.undo();
		chain.headers.push(Header {
			height: 1,
			..first()
		});
		let _ = chain.extend(&mut store, 0);
	}
}
