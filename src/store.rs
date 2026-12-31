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
//! # At a sync point
//!
//! A store can be made at a point a state was taken at ([`Store::swap`]):
//! the state is swapped in first, in one commit, and then the rest is made
//! from `sync.dat` ([`Along`]): the final headers appended, and the last
//! ones put in `blocks.dat` with no blocks. If the power goes before that's
//! done, the state's tip isn't in `blocks.dat` when the store opens, and the
//! rest is made again.
//!
//! # What's in memory
//!
//! The best chain's last headers, from the horizon to the tip: 1,009 of
//! them, 238 KB, however long the chain, with the chain's work to each; and
//! a copy of them, with their ids, for other threads ([`Reader`]), and one for the
//! thread that hands the store to another ([`Known`]). Below, a header is a read of
//! `headers.dat`. The work to the horizon is added up from the first header as the
//! store opens: a read of `headers.dat`, 12.4 MB for a year of the chain.

use crate::block_check::Rules;
use crate::blocks::{self, Blocks};
use crate::domain::Hash;
use crate::error::{Code, Error, StoreFileProblem};
use crate::header::{self, Header, MEDIAN};
use crate::headers::{self, Headers};
use crate::page_file::Disk;
use crate::past::Past;
use crate::state::{self, MAX_REORG, State, Verified};
use crate::state_unit::{Tree, Unit};
use crate::target::{Schedule, Work};
use std::fs::File;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

mod known;
mod read;

pub use known::Known;
use read::Last;
pub use read::{AHEAD, Ahead, Reader};

pub const HEADERS_FILE: &str = "headers.dat";
pub const BLOCKS_FILE: &str = "blocks.dat";
pub const STATE_FILE: &str = "state.dat";

/// Opens the chain in `dir`, making its files if there are none: a chain
/// with only `first`, the network's first header, whose headers' targets
/// follow `rules`. A chain that begins elsewhere is another network's:
/// [`StoreFileProblem::OtherNetwork`].
pub fn open(dir: &Path, first: &Header, rules: &Rules) -> Result<Store<File>, Error> {
	open_with(dir, (first, rules), MAX_REORG)
}

/// The same, as a node whose reorgs are at most `reorg` deep: for tests of
/// what a short window does sooner.
#[cfg(test)]
pub(crate) fn open_reorging(
	dir: &Path,
	first: &Header,
	rules: &Rules,
	reorg: usize,
) -> Result<Store<File>, Error> {
	open_with(dir, (first, rules), reorg)
}

fn open_with(
	dir: &Path,
	(first, rules): (&Header, &Rules),
	reorg: usize,
) -> Result<Store<File>, Error> {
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
	let state_exists = !fresh;
	if fresh {
		let mut any = false;
		blocks.at(0, |_| any = true)?;
		if !headers.is_empty() || blocks.low() != 0 || any {
			return Err(problem(state_path, StoreFileProblem::NotFound));
		}
		state::create(state_path)?;
	}
	let state = state::open_with(state_path, reorg)?;
	// A state swapped in at a sync point, with the rest not yet made: from
	// `sync.dat`.
	let height = u32::try_from(state.blocks()).unwrap_or(u32::MAX);
	let made = !state_exists || state.blocks() == 0 || blocks.get(height, &state.tip())?.is_some();
	let sync = match made {
		true => None,
		false => crate::sync_file::open(dir)?.reader()?,
	};
	let along = sync.as_ref().map(|sync| sync as &dyn Along);
	Store::new((headers, blocks, state), (first, rules), reorg, dir, along)
}

/// Whether `past` serves the unit `unit` of the state at the sync point
/// `point`: it's of that point, and of the outputs, the unit is their top or
/// begins below its next position. (One that doesn't would be empty: a list
/// of no parts.)
fn serves(past: &Past, point: &Hash, unit: Unit) -> bool {
	let there = match unit.tree() {
		Tree::Outputs => unit.is_top() || unit.base() < u128::from(past.next),
		Tree::Names | Tree::Slots => true,
	};
	past.tip == *point && there
}

/// The headers of the chain a state was taken at, by height: those of
/// `sync.dat`, from where it parts from the store's.
pub trait Along {
	/// The lowest height it has.
	fn lowest(&self) -> u32;
	/// Its header at `height`, if it has one.
	fn along(&self, height: u32) -> Result<Option<Header>, Error>;
	/// Returns once what it has is on the disk for good.
	fn settle(&self) -> Result<(), Error>;
}

impl Along for crate::sync_file::Reader {
	fn lowest(&self) -> u32 {
		self.from()
	}

	fn along(&self, height: u32) -> Result<Option<Header>, Error> {
		self.header(height)
	}

	fn settle(&self) -> Result<(), Error> {
		crate::sync_file::Reader::settle(self)
	}
}

/// The work of the chain to the header at `height`, added up from the first: a
/// read of all of them below it, which are final, by `read` (a run of them, from
/// the height it's given). What the header after each adds is what `adds` says.
fn work_below(
	height: u32,
	read: impl Fn(u32, &mut [u8]) -> Result<(), Error>,
	adds: impl Fn(&Header) -> Work,
) -> Result<Work, Error> {
	const RUN: usize = 64;
	let mut buf = [0; RUN * header::BYTES];
	let (mut work, mut at) = (Work::default(), 0);
	while at < height {
		let n = ((height - at) as usize).min(RUN);
		let run = &mut buf[..n * header::BYTES];
		read(at, run)?;
		for line in run.as_chunks::<{ header::BYTES }>().0 {
			work = work.with(&adds(&Header::from_bytes(line)));
		}
		at += n as u32;
	}
	Ok(work)
}

/// The times of `tip` and of up to ten headers before it, which `header` gives by
/// their heights, the latest last, into `times`: how many.
fn times_to(
	tip: &Header,
	times: &mut [u64; MEDIAN],
	header: impl Fn(u32) -> Result<Option<Header>, Error>,
) -> Result<usize, Error> {
	let n = (tip.height as usize + 1).min(MEDIAN);
	for (time, height) in times[..n].iter_mut().rev().zip((0..=tip.height).rev()) {
		*time = header(height)?.expect("a header below the tip").time;
	}
	Ok(n)
}

/// A header whose height isn't its place in `headers.dat`.
fn is_bad_page(e: &Error) -> bool {
	matches!(
		e.code(),
		Code::StoreFile {
			problem: StoreFileProblem::BadPage(_),
			..
		}
	)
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
	/// The same, for who reads the chain on other threads.
	last: Arc<Mutex<Last>>,
	/// The chain's work to each of `recent`, it in, at the same place.
	works: Vec<Work>,
	tip: Header,
	/// What the headers' targets follow: when the chain began, and how.
	began: u64,
	schedule: Schedule,
	/// Where the files are, for errors.
	dir: PathBuf,
}

impl<D: Disk> Store<D> {
	/// The chain in these files, put right after however they were left.
	/// `reorg` must be the state's window. `along` has the headers of a
	/// state that's been swapped in, if the rest isn't made yet.
	fn new(
		(headers, blocks, state): (Headers<D>, Blocks<D>, State<D>),
		(first, rules): (&Header, &Rules),
		reorg: usize,
		dir: &Path,
		along: Option<&dyn Along>,
	) -> Result<Self, Error> {
		let mut store = Self {
			headers,
			blocks,
			state,
			reorg: reorg as u32,
			recent: vec![*first; reorg + 1],
			last: Last::new(reorg as u32, first),
			works: vec![Work::default(); reorg + 1],
			tip: *first,
			began: rules.began,
			schedule: rules.schedule,
			dir: dir.into(),
		};
		if store.state.blocks() == 0 {
			store.begin(first)?;
		} else {
			if let Some(along) = along
				&& !store.has_tip()?
			{
				store.make_at_point(along)?;
			}
			store.find_tip()?;
		}
		store.walk_back()?;
		store.put_right()?;
		// (A first final header of another's isn't in `blocks.dat`, so it's
		// written again as one cut short.)
		if store.header(0)? != Some(*first) {
			return Err(store.problem(HEADERS_FILE, StoreFileProblem::OtherNetwork));
		}
		store.count_work()?;
		store.tell_all();
		Ok(store)
	}

	/// The work the header after `before` adds: its target's.
	pub fn adds(&self, before: &Header) -> Work {
		(self.schedule)
			.after(self.began, before.height, before.time)
			.work()
	}

	/// The chain's work to each of `recent`.
	fn count_work(&mut self) -> Result<(), Error> {
		let lowest = self.tip.height.saturating_sub(self.reorg);
		let mut work = self.added_to(lowest)?;
		self.set_work(lowest, work);
		for height in lowest + 1..=self.tip.height {
			work = work.with(&self.adds(&self.recent[self.place(height - 1)]));
			self.set_work(height, work);
		}
		Ok(())
	}

	/// The chain's work to `height`, no higher than the lowest of `recent`, added
	/// up from the first header.
	fn added_to(&self, height: u32) -> Result<Work, Error> {
		let read = |first, run: &mut [u8]| self.headers.read_run(first, run);
		work_below(height, read, |header| self.adds(header))
	}

	fn set_work(&mut self, height: u32, work: Work) {
		let at = self.place(height);
		self.works[at] = work;
	}

	/// Where the header at `height` is in `recent`.
	fn place(&self, height: u32) -> usize {
		height as usize % self.recent.len()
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

	/// Whether the tip the state is at is in `blocks.dat`. (Only not when
	/// the state's been swapped in at a sync point, and the rest isn't made
	/// yet.)
	fn has_tip(&mut self) -> Result<bool, Error> {
		let height = u32::try_from(self.state.blocks())
			.map_err(|_| self.problem(STATE_FILE, StoreFileProblem::NotInStep))?;
		Ok(self.blocks.get(height, &self.state.tip())?.is_some())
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
		let at = self.place(header.height);
		self.recent[at] = header;
	}

	/// Tells who reads the chain on other threads of all of `recent`.
	fn tell_all(&self) {
		let mut last = self.last.lock().unwrap();
		last.all(self.tip.height, &self.recent);
	}

	/// Tells them of the tip, and of `recent`'s header at `height`, the only one
	/// that changed.
	fn tell(&self, height: u32) {
		let header = &self.recent[self.place(height)];
		self.last.lock().unwrap().moved(self.tip.height, header);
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
				Err(e) if is_bad_page(&e) => false,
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

	/// How deep a reorg can be: `MAX_REORG`, but in tests.
	pub fn reorg(&self) -> u32 {
		self.reorg
	}

	/// The horizon: the lowest height a chain may part from ours at, its
	/// header there ours, `reorg` below our tip. A chain that parts below
	/// it is refused. Never below the last final header: with blocks undone
	/// (as a reorg goes), `reorg` below the tip may be under it, where no
	/// block can be undone to, nor a state swapped in.
	pub fn horizon(&self) -> u32 {
		self.tip
			.height
			.saturating_sub(self.reorg)
			.max(self.blocks.low())
	}

	/// For tests and dev networks: sync points `every` blocks apart.
	#[cfg(any(test, feature = "dev"))]
	pub(crate) fn with_sync_points(self, every: u64) -> Self {
		Self {
			state: self.state.with_sync_points(every),
			..self
		}
	}

	/// The state, for taking one at a sync point (see `State::take`): not
	/// for applying or undoing blocks, which go by the store.
	pub fn state_mut(&mut self) -> &mut State<D> {
		&mut self.state
	}

	/// Swaps in the state taken at a sync point, if it's whole: its hash is
	/// the state in the point's header, which `along` has (`sync.dat`). Then
	/// the store is of that chain, at the point: its headers, the final ones
	/// in `headers.dat` and the rest in `blocks.dat`, with no blocks. Whether
	/// it was whole.
	pub fn swap(&mut self, along: &dyn Along) -> Result<bool, Error> {
		let (point, _) = self.state.taking().expect("a state being taken");
		let height = u32::try_from(point.height).expect("a height");
		let header = along.along(height)?;
		let Some(header) = header.filter(|header| header.id() == point.tip) else {
			return Err(self.problem(STATE_FILE, StoreFileProblem::NotInStep));
		};
		along.settle()?;
		if !self.state.swap(&header.state)? {
			return Ok(false);
		}
		// From here, as after a power cut.
		self.last.lock().unwrap().swapping();
		self.make_at_point(along)?;
		self.find_tip()?;
		self.walk_back()?;
		self.put_right()?;
		self.count_work()?;
		self.tell_all();
		Ok(true)
	}

	/// Makes the rest of the store for a state swapped in at a point, from
	/// `along`, or makes sure it's made: each step can be done again.
	/// `headers.dat` has the final headers (to `reorg` below the point),
	/// and `blocks.dat` the rest. Those below where `along` begins are ours
	/// already: the chains part above them.
	fn make_at_point(&mut self, along: &dyn Along) -> Result<(), Error> {
		let height = u32::try_from(self.state.blocks())
			.map_err(|_| self.problem(STATE_FILE, StoreFileProblem::NotInStep))?;
		let from = along.lowest();
		let not_in_step = |store: &Self| store.problem(STATE_FILE, StoreFileProblem::NotInStep);
		let top = along.along(height)?;
		if from == 0 || top.is_none_or(|top| top.id() != self.state.tip()) {
			return Err(not_in_step(self));
		}
		let finals = u64::from((height + 1).saturating_sub(self.reorg));
		self.mend_headers(along, from)?;
		// The final headers, a run at a time: in `recent`, which is filled
		// again after.
		while self.headers.len() < finals {
			let low = self.headers.len() as u32;
			let n = if low < from {
				// Ours: by the ids from the one where `along` begins down.
				let to = from.min(finals as u32);
				let Some(first) = along.along(from)? else {
					return Err(not_in_step(self));
				};
				let mut id = first.before;
				for at in (low..from).rev() {
					let header = self.stored(at, &id)?;
					id = header.before;
					if at < to {
						self.recent[(at - low) as usize] = header;
					}
				}
				(to - low) as usize
			} else {
				let n = ((finals - u64::from(low)) as usize).min(self.recent.len());
				for i in 0..n {
					let at = low + i as u32;
					match along.along(at)? {
						Some(header) => self.recent[i] = header,
						None => return Err(not_in_step(self)),
					}
				}
				n
			};
			self.headers.append_all(&self.recent[..n])?;
		}
		self.blocks.prune(finals.saturating_sub(1) as u32)?;
		// The rest, `along`'s, in `blocks.dat`, headers only: in one commit, as
		// there are a thousand, and some disks take 10 ms to sync.
		let lowest = height
			.saturating_sub(self.reorg)
			.max(from)
			.max(self.blocks.low());
		let dir = &self.dir;
		self.blocks.put_run(lowest..=height, |at| {
			let missing = || problem(&dir.join(STATE_FILE), StoreFileProblem::NotInStep);
			along.along(at)?.ok_or_else(missing)
		})?;
		Ok(())
	}

	/// Drops the headers at the end of `headers.dat` that a power cut may
	/// have left wrong as a run was appended (a run is at most `recent`'s
	/// length): from the first that isn't `along`'s, or, below where it
	/// begins, isn't ours in `blocks.dat`. (Those below `blocks.dat` were
	/// synced before it let them go.)
	fn mend_headers(&mut self, along: &dyn Along, from: u32) -> Result<(), Error> {
		let len = self.headers.len();
		let low = len.saturating_sub(self.recent.len() as u64);
		for at in low..len {
			let at = at as u32;
			let header = match self.headers.get(at) {
				Ok(header) => header,
				Err(e) if is_bad_page(&e) => None,
				Err(e) => return Err(e),
			};
			let right = match header {
				Some(header) if at >= from => along.along(at)? == Some(header),
				Some(header) if at >= self.blocks.low() => {
					self.blocks.get(at, &header.id())?.is_some()
				}
				Some(_) => true,
				None => false,
			};
			if !right {
				self.headers.cut(u64::from(at));
				return Ok(());
			}
		}
		Ok(())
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

	/// The chain's work to its tip.
	pub fn work(&self) -> Work {
		self.works[self.place(self.tip.height)]
	}

	/// The best chain's work to the header at `height`, it in, if it's that
	/// high. From `reorg` below the tip, added up from the first header.
	pub fn work_to(&self, height: u32) -> Result<Option<Work>, Error> {
		if height > self.tip.height {
			return Ok(None);
		}
		if height >= self.tip.height.saturating_sub(self.reorg) {
			return Ok(Some(self.works[self.place(height)]));
		}
		self.added_to(height).map(Some)
	}

	/// The times of the tip and of up to ten headers before it, the latest
	/// last, into `times`: how many. (All in memory: `MAX_REORG` is more.)
	pub fn times(&self, times: &mut [u64; MEDIAN]) -> Result<usize, Error> {
		times_to(&self.tip, times, |height| self.header(height))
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
		self.blocks.put(header)?;
		self.blocks.put_block(header.height, &id, bytes)?;
		self.state.apply(change)?;
		let work = self.work().with(&self.adds(&self.tip));
		self.tip = *header;
		self.set_recent(*header);
		self.set_work(header.height, work);
		self.finish()?;
		// (Once the header that's final now is in its file.)
		self.tell(header.height);
		Ok(())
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
			let work = self.works[self.place(lowest + 1)].without(&self.adds(&header));
			self.set_recent(header);
			self.set_work(lowest, work);
		}
		self.tip = before;
		self.tell(before.height.saturating_sub(self.reorg));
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
pub(crate) mod tests {
	use super::*;
	use crate::name::Ops;
	use crate::names::NamesTree;
	use crate::packet;
	use crate::page_file::tests::{Fault, SimDisk, open_disk};
	use crate::slots::{self, Slot, Slots};
	use crate::state::StateChange;
	use crate::state_tree::tests::{Model, output, state_after};
	use crate::state_tree::{Output, Outputs, Shape};
	use crate::target::Target;
	use crate::test_support::{FuzzRng, temp_dir};
	use std::fs;

	/// The tests' reorgs: short, so the horizon is reached soon.
	const REORG: usize = 3;

	/// Targets that follow the tests' headers' times, each a little after
	/// the one before, so each header's work is its own.
	pub(crate) fn rules() -> Rules {
		Rules {
			began: 100,
			schedule: Schedule {
				spacing: 10,
				half_life: 50,
				first: Target::of_zeros(40),
				most: Target::of_zeros(8),
			},
			..crate::header_sync::tests::easy()
		}
	}

	pub(crate) fn first() -> Header {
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
		Store::new(
			(headers, blocks, state),
			(&first(), &rules()),
			REORG,
			Path::new("dir"),
			None,
		)
	}

	/// What a chain should be: its headers, the blocks' bytes, the outputs.
	#[derive(Clone)]
	pub(crate) struct Chain {
		pub(crate) headers: Vec<Header>,
		pub(crate) blocks: Vec<Vec<u8>>,
		models: Vec<Model>,
		/// The trees of the state after each block, of outputs and of slots.
		trees: Vec<(Filling<Outputs>, Filling<Slots>)>,
		/// The heights with headers but no blocks: those of a chain whose
		/// state was taken, to its point. (And the first, always.)
		bare: std::ops::Range<u32>,
	}

	/// The outputs there are after a block, and the trees.
	type After = (Model, (Filling<Outputs>, Filling<Slots>));

	/// The first position of each block of a test chain whose outputs are
	/// `model`: each made one.
	fn firsts(model: &Model) -> Vec<u64> {
		model.keys().copied().collect()
	}

	/// The hash of such a chain's state.
	fn state_at(model: &Model) -> Hash {
		state_after(model, &firsts(model))
	}

	/// A tree whose places are filled one after another, from the first on, as
	/// a test chain's are. Its root, after each, is by the definition: from the
	/// full parts that aren't within a larger one, which are kept by height. (So
	/// a long chain's roots aren't each made of all that's there.)
	#[derive(Clone)]
	struct Filling<S> {
		full: Vec<Option<Hash>>,
		shape: std::marker::PhantomData<S>,
	}

	impl<S: Shape> Filling<S> {
		fn new() -> Self {
			Self {
				full: vec![None; S::HEIGHT as usize + 1],
				shape: Default::default(),
			}
		}

		/// `hash` is at the next place.
		fn add(&mut self, mut hash: Hash) {
			for full in &mut self.full {
				let Some(left) = full.take() else {
					*full = Some(hash);
					return;
				};
				hash = S::node(&left, &hash);
			}
		}

		fn root(&self) -> Hash {
			let (mut empty, mut last) = ([0; 32], None);
			for full in &self.full[..S::HEIGHT as usize] {
				last = match (full, last) {
					(None, None) => None,
					(None, Some(last)) => Some(S::node(&last, &empty)),
					(Some(left), last) => Some(S::node(left, &last.unwrap_or(empty))),
				};
				empty = S::node(&empty, &empty);
			}
			last.unwrap_or(empty)
		}
	}

	impl Chain {
		pub(crate) fn new() -> Self {
			// (No block has the slot 0 till they go round.)
			let mut slots = Filling::new();
			slots.add([0; 32]);
			Self {
				trees: vec![(Filling::new(), slots)],
				headers: vec![first()],
				blocks: vec![vec![]],
				models: vec![Model::new()],
				bare: 0..1,
			}
		}

		/// The block after the tip, on the branch `branch`: its header, its
		/// bytes, and what it adds.
		fn next(&self, branch: u8) -> (Header, Vec<u8>, Output, After) {
			let tip = self.headers.last().unwrap();
			let height = tip.height + 1;
			let output = output(u64::from(height) * 10 + u64::from(branch));
			let mut model = self.models.last().unwrap().clone();
			let first = model.len() as u64;
			model.insert(first, output);
			let (mut outputs, mut slots) = self.trees.last().unwrap().clone();
			outputs.add(Outputs::leaf(&output));
			slots.add(Slot::begun(first, height).leaf());
			let names = NamesTree::new().empty(crate::name::HEIGHT);
			let state = crate::reach::state_of(&outputs.root(), &names, &slots.root());
			let header = Header {
				before: tip.id(),
				height,
				time: tip.time + 7,
				state,
				nonce: [branch; 32],
				..Header::default()
			};
			let bytes = format!("block {height} of {branch}").into_bytes();
			(header, bytes, output, (model, (outputs, slots)))
		}

		/// Adds the block after the tip to `store`, and to what it should
		/// be if that's done.
		pub(crate) fn extend<D: Disk>(
			&mut self,
			store: &mut Store<D>,
			branch: u8,
		) -> Result<(), Error> {
			let (header, bytes, output, (model, trees)) = self.next(branch);
			let outputs = [output];
			let change = StateChange {
				spent: &[],
				outputs: &outputs,
				hash: header.state,
				tip: header.id(),
				ops: Ops::default(),
				secrets: &[],
			};
			store.extend(&header, &bytes, Verified::without_checking(change))?;
			self.headers.push(header);
			self.blocks.push(bytes);
			self.models.push(model);
			self.trees.push(trees);
			Ok(())
		}

		/// What it is after the block after the tip.
		pub(crate) fn after(&self, branch: u8) -> Self {
			let (header, bytes, _, (model, trees)) = self.next(branch);
			let mut after = self.clone();
			after.headers.push(header);
			after.blocks.push(bytes);
			after.models.push(model);
			after.trees.push(trees);
			after
		}

		pub(crate) fn undo(&mut self) {
			self.headers.pop();
			self.blocks.pop();
			self.models.pop();
			self.trees.pop();
		}
	}

	/// The store has `chain`, as it should be kept.
	fn assert_is(store: &mut Store<SimDisk>, chain: &Chain) {
		assert_known(&known(store), store, chain);
		let tip = *chain.headers.last().unwrap();
		assert_eq!(*store.tip(), tip);
		assert_eq!(
			store.state().tip(),
			if tip.height == 0 { [0; 32] } else { tip.id() }
		);
		assert_eq!(store.state().hash(), state_at(chain.models.last().unwrap()));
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
			let kept = height >= store.blocks.low() && !chain.bare.contains(&height);
			let expected = kept.then(|| &chain.blocks[height as usize][..]);
			assert_eq!(block, expected, "{height}");
		}
		assert_eq!(store.header(tip.height + 1).unwrap(), None);
		// The work to each header: its target's, from the one before, and
		// the work before it.
		let rules = rules();
		let mut work = Work::default();
		for (height, header) in chain.headers.iter().enumerate() {
			if height > 0 {
				let before = chain.headers[height - 1];
				let target = rules
					.schedule
					.after(rules.began, before.height, before.time);
				work = work.with(&target.work());
			}
			assert_eq!(
				store.work_to(header.height).unwrap(),
				Some(work),
				"{height}"
			);
		}
		assert_eq!(store.work(), work);
		assert_eq!(store.work_to(tip.height + 1).unwrap(), None);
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
		for height in 1..=12u32 {
			chain.extend(&mut store, 0).unwrap();
			assert_is(&mut store, &chain);
			// Where a chain may part from ours, at the lowest: REORG below.
			assert_eq!(store.horizon(), height.saturating_sub(REORG as u32));
		}
		// The final headers, all but the last REORG.
		assert_eq!((store.headers.len(), store.blocks.low()), (10, 9));
		let mut store = on(store.into_disks()).unwrap();
		assert_is(&mut store, &chain);
		chain.extend(&mut store, 0).unwrap();
		assert_is(&mut on(store.into_disks()).unwrap(), &chain);
	}

	#[test]
	fn each_header_s_work_is_its_own() {
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		for _ in 0..6 {
			chain.extend(&mut store, 0).unwrap();
		}
		let works: Vec<Work> = (0..=6)
			.map(|h| store.work_to(h).unwrap().unwrap())
			.collect();
		assert_eq!(works[0], Work::default());
		for at in 2..works.len() {
			assert!(works[at] > works[at - 1]);
			assert_ne!(works[at].without(&works[at - 1]), works[1], "{at}");
		}
	}

	/// What's known of `store`, now.
	fn known(store: &Store<SimDisk>) -> Known<SimDisk> {
		let finals = store.headers.disk().clone();
		store.known_by(store.headers.reader(finals))
	}

	/// `known` is what `store` would tell of `chain`, which it had when it was told.
	fn assert_known<D: Disk>(known: &Known<D>, store: &Store<D>, chain: &Chain) {
		let tip = *chain.headers.last().unwrap();
		assert_eq!(*known.tip(), tip);
		assert_eq!(known.reorg(), store.reorg());
		for header in &chain.headers {
			assert_eq!(known.header(header.height).unwrap(), Some(*header));
		}
		assert_eq!(known.header(tip.height + 1).unwrap(), None);
		let mut work = Work::default();
		for (header, after) in chain.headers.iter().zip(1..) {
			assert_eq!(known.work_to(header.height).unwrap(), Some(work));
			if after < chain.headers.len() {
				work = work.with(&store.adds(header));
				assert_eq!(known.adds(header), store.adds(header));
			}
		}
		assert_eq!(known.work_to(tip.height + 1).unwrap(), None);
		assert_eq!(known.work(), work);
		let state = known.state();
		assert_eq!(state.hash, state_at(chain.models.last().unwrap()));
		assert_eq!(state.next, chain.models.last().unwrap().len() as u64);
		assert_eq!(state.tip, if tip.height == 0 { [0; 32] } else { tip.id() });
	}

	#[test]
	fn what_s_known_stays_as_it_was_till_it_s_told() {
		let mut chain = Chain::new();
		let dir = temp_dir("store-known");
		let mut store = super::open_reorging(&dir, &first(), &rules(), REORG).unwrap();
		let mut known = store.known().unwrap();
		for undo in [0, 0, 0, 0, 0, 1, 2, 3, 0, 1] {
			// What's done to the store isn't known.
			let was = chain.clone();
			for _ in 0..undo {
				store.undo().unwrap();
				chain.undo();
			}
			for _ in 0..=undo {
				chain.extend(&mut store, undo).unwrap();
			}
			assert_known(&known, &store, &was);
			let undoable = known.state().undoable;
			assert_eq!(undoable, (was.headers.len() - 1).min(REORG));
			store.tell_known(&mut known);
			assert_known(&known, &store, &chain);
			assert_eq!(known.horizon(), store.horizon());
			let mut times = [[0; MEDIAN]; 2];
			let count = store.times(&mut times[0]).unwrap();
			assert_eq!(known.times(&mut times[1]).unwrap(), count);
			assert_eq!(times[0], times[1]);
		}
		drop((known, store));
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn a_block_is_read_before_it_s_applied() {
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		let ahead = store.ahead();
		let mut longer = chain.clone();
		for n in 0..9 {
			longer = longer.after(n);
		}
		let block = |height: usize| Arc::new(longer.blocks[height].clone());
		let push = |height: usize| ahead.push(&longer.headers[height], &block(height));
		// The chain to `height`, as it's read when the tip is at `tip`; or that it
		// can't be.
		let read = |store: &Store<SimDisk>, height: usize, there: bool| {
			let (id, mut reader) = (longer.headers[height].id(), reader(store));
			let mut buf = vec![0; 100];
			assert_eq!(reader.has_block(height as u32, &id).unwrap(), there);
			let len = reader.block(height as u32, &id, &mut buf).unwrap();
			let block = len.map(|len| &buf[..len]);
			assert_eq!(block, there.then_some(&longer.blocks[height][..]));
			let headers = longer.headers[..height].iter();
			let headers = headers.flat_map(Header::to_bytes).collect::<Vec<u8>>();
			assert_eq!(batch(store, &id, 0), there.then_some(headers), "{height}");
		};
		for height in 1..=4 {
			chain.extend(&mut store, height - 1).unwrap();
		}
		assert_eq!(chain.headers[..], longer.headers[..5]);
		read(&store, 5, false);
		// Only what's after the tip, and after that.
		assert!(!push(3) && !push(6));
		assert!(push(5) && push(6));
		// Once each: what's there already is.
		assert!(push(4) && push(5) && push(6));
		assert_eq!(store.last.lock().unwrap().ahead.len(), 2);
		read(&store, 5, true);
		read(&store, 6, true);
		read(&store, 7, false);
		// Applied, it's the tip, and the next goes on from it.
		chain.extend(&mut store, 4).unwrap();
		assert_eq!(store.last.lock().unwrap().ahead.len(), 1);
		read(&store, 5, true);
		read(&store, 6, true);
		assert!(push(5) && push(7));
		// Undone, neither goes on from the tip.
		store.undo().unwrap();
		chain.undo();
		for header in &longer.headers[5..=7] {
			assert!(batch(&store, &header.id(), 0).is_none());
		}
		assert!(push(5) && push(6));
		// Nor from another.
		chain.extend(&mut store, 9).unwrap();
		read(&store, 6, false);
		assert!(!push(5) && !push(6));
		store.undo().unwrap();
		// There's room for so many; and all can be let go of.
		assert!((5..5 + read::AHEAD).all(push));
		assert!(!push(5 + read::AHEAD));
		read(&store, 8, true);
		ahead.forget(&longer.headers[7].id());
		read(&store, 6, true);
		(7..=8).for_each(|height| read(&store, height, false));
		assert!(push(7));
		ahead.clear();
		(6..=8).for_each(|height| read(&store, height, false));
	}

	/// What another thread would read the chain by, of the disks as they are
	/// now: so it's to be made again once they change.
	fn reader(store: &Store<SimDisk>) -> Reader<SimDisk> {
		store.reader((
			store.headers.disk().clone(),
			store.blocks.disk().clone(),
			store.state.disk().clone(),
		))
	}

	/// The batch from `first` of the chain to `tip`, as another thread reads it.
	fn batch(store: &Store<SimDisk>, tip: &Hash, first: u32) -> Option<Vec<u8>> {
		let mut out = vec![0; packet::BATCH as usize * header::BYTES];
		let reader = reader(store);
		let len = reader.batch(tip, first, &mut out).unwrap();
		assert_eq!(reader.has_batch(tip, first), len.is_some());
		len.map(|len| out[..len].to_vec())
	}

	#[test]
	fn batches_of_the_chain_to_a_recent_tip() {
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		let ids = |chain: &Chain, h: usize| chain.headers[h].id();
		// Only the first header: it has no batch.
		assert_eq!(batch(&store, &ids(&chain, 0), 0), None);
		// A chain shorter than a reorg, undone: the header undone is still
		// where it was in memory, but isn't the chain's.
		chain.extend(&mut store, 0).unwrap();
		chain.extend(&mut store, 0).unwrap();
		let undone = ids(&chain, 2);
		store.undo().unwrap();
		chain.undo();
		assert_eq!(batch(&store, &undone, 0), None);
		for _ in 0..11 {
			chain.extend(&mut store, 0).unwrap();
		}
		let bytes = |chain: &Chain, to: usize| -> Vec<u8> {
			chain.headers[..to]
				.iter()
				.flat_map(Header::to_bytes)
				.collect()
		};
		// From the final headers' file, and from memory, to below the tip.
		for tip in [12, 11, 9] {
			let batch = batch(&store, &ids(&chain, tip), 0);
			assert_eq!(batch, Some(bytes(&chain, tip)), "{tip}");
		}
		// Not one of the last: a tip so far back isn't served.
		assert_eq!(batch(&store, &ids(&chain, 8), 0), None);
		// A tip that isn't ours, and batches that aren't one.
		assert_eq!(batch(&store, &[7; 32], 0), None);
		assert_eq!(batch(&store, &ids(&chain, 12), 1), None);
		let next = packet::BATCH;
		assert_eq!(batch(&store, &ids(&chain, 12), next), None);
		// Undone, the tip above isn't ours.
		store.undo().unwrap();
		assert_eq!(batch(&store, &ids(&chain, 12), 0), None);
		let batch = batch(&store, &ids(&chain, 11), 0);
		assert_eq!(batch, Some(bytes(&chain, 11)));
	}

	#[test]
	fn the_horizon_is_never_below_the_last_final_header() {
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		for _ in 0..12 {
			chain.extend(&mut store, 0).unwrap();
		}
		assert_eq!(store.horizon(), 12 - REORG as u32);
		// Undone, `reorg` below the tip is under the last final header.
		store.undo().unwrap();
		store.undo().unwrap();
		assert_eq!(store.blocks.low(), 12 - REORG as u32);
		assert_eq!(store.horizon(), store.blocks.low());
	}

	#[test]
	fn a_batch_above_the_final_headers_is_from_memory() {
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		// The tip a header past a batch: the next batch's headers are all
		// in memory, above the file's last.
		for _ in 0..=packet::BATCH {
			chain.extend(&mut store, 0).unwrap();
		}
		let tip = chain.headers.last().unwrap().id();
		assert!(store.headers.len() < u64::from(packet::BATCH));
		let bytes = |from: usize, to: usize| -> Vec<u8> {
			chain.headers[from..to]
				.iter()
				.flat_map(Header::to_bytes)
				.collect()
		};
		let to = chain.headers.len() - 1;
		let next = packet::BATCH as usize;
		assert_eq!(batch(&store, &tip, packet::BATCH), Some(bytes(next, to)));
		// And the one below, from the file and from memory.
		assert_eq!(batch(&store, &tip, 0), Some(bytes(0, next)));
	}

	#[test]
	fn blocks_of_any_branch_kept() {
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		for _ in 0..4 {
			chain.extend(&mut store, 0).unwrap();
		}
		// A branch's block, at the tip's height.
		let mut other = chain.clone();
		other.undo();
		store.undo().unwrap();
		other.extend(&mut store, 1).unwrap();
		let mut buf = vec![0; 100];
		let mut reader = reader(&store);
		for (c, height) in [(&chain, 4), (&other, 4), (&chain, 3)] {
			let id = c.headers[height].id();
			assert!(reader.has_block(height as u32, &id).unwrap());
			let len = reader.block(height as u32, &id, &mut buf).unwrap().unwrap();
			assert_eq!(buf[..len], c.blocks[height], "{height}");
		}
		assert!(!reader.has_block(4, &[9; 32]).unwrap());
		assert!(!reader.has_block(9, &chain.headers[4].id()).unwrap());
		assert_eq!(reader.block(4, &[9; 32], &mut buf).unwrap(), None);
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
			Store::new(
				(headers, blocks, state),
				(&first, &rules()),
				REORG,
				Path::new("dir"),
				None,
			)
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

	/// A unit of the outputs is served only if it's their top or begins
	/// below the point's next position: a piece not at the next. Every unit
	/// of the names and the slots is.
	#[test]
	fn units_served_begin_below_the_next_position() {
		let piece = |index| Unit::new(Tree::Outputs, 11, index).unwrap();
		let past = Past::at(4, [1; 32], 1024);
		assert!(serves(&past, &[1; 32], Unit::TOP));
		assert!(serves(&past, &[1; 32], piece(0)));
		assert!(!serves(&past, &[1; 32], piece(1)));
		assert!(!serves(&past, &[2; 32], piece(0)));
		let empty = Past::at(4, [1; 32], 0);
		assert!(serves(&empty, &[1; 32], Unit::TOP));
		assert!(!serves(&empty, &[1; 32], piece(0)));
		let last = Unit::new(Tree::Names, 7, (1 << 120) - 1).unwrap();
		for unit in [Unit::top(Tree::Names), last, Unit::top(Tree::Slots)] {
			assert!(serves(&empty, &[1; 32], unit));
			assert!(!serves(&empty, &[2; 32], unit));
		}
	}

	/// The headers of a chain from `from`, as `sync.dat` has them.
	struct Synced<'c> {
		chain: &'c Chain,
		from: u32,
	}

	impl Along for Synced<'_> {
		fn lowest(&self) -> u32 {
			self.from
		}

		fn along(&self, height: u32) -> Result<Option<Header>, Error> {
			let header = self.chain.headers.get(height as usize);
			Ok(header.copied().filter(|_| height >= self.from))
		}

		fn settle(&self) -> Result<(), Error> {
			Ok(())
		}
	}

	fn on_along(disks: Disks, along: &dyn Along) -> Result<Store<SimDisk>, Error> {
		let headers = headers::open_on(disks.0, Path::new("headers"))?;
		let blocks = Blocks::load(open_disk(disks.1)?)?;
		let state = State::load(open_disk(disks.2)?, REORG)?;
		let files = (headers, blocks, state);
		Store::new(
			files,
			(&first(), &rules()),
			REORG,
			Path::new("dir"),
			Some(along),
		)
	}

	/// Takes the state of `chain` at `height` (into piece 0, where all of a
	/// test chain's outputs are), not yet swapped in.
	fn take<D: Disk>(store: &mut Store<D>, chain: &Chain, height: u32) {
		let model = &chain.models[height as usize];
		let point = crate::state::Point {
			height: u64::from(height),
			tip: chain.headers[height as usize].id(),
			next: model.len() as u64,
		};
		let state = store.state_mut();
		state.take(point).unwrap();
		let records: Vec<_> = model.iter().map(|(p, o)| (*p, *o)).collect();
		let piece = crate::state_unit::Unit::new(Tree::Outputs, 11, 0).unwrap();
		state.put_piece(piece, &records).unwrap();
		let slots = slots::tests::records_of(&firsts(model));
		let piece = [(crate::state_unit::Unit::top(Tree::Slots), 0..slots.len())];
		state.put_pieces(&piece, (&[], &[], &slots)).unwrap();
		assert_eq!(state.taking().unwrap().1, state_at(model));
	}

	/// `chain` to `height`, with no blocks at or below it: as a store that
	/// took the state there has it.
	fn taken(chain: &Chain, height: u32) -> Chain {
		let mut taken = chain.clone();
		let len = height as usize + 1;
		taken.headers.truncate(len);
		taken.blocks.truncate(len);
		taken.models.truncate(len);
		taken.trees.truncate(len);
		taken.bare = 0..height + 1;
		taken
	}

	/// A chain of `blocks` on `branch`, after `chain`.
	fn longer(chain: &Chain, blocks: usize, branch: u8) -> Chain {
		let mut longer = chain.clone();
		for _ in 0..blocks {
			longer = longer.after(branch);
		}
		longer
	}

	/// A new node's store, at the first header, is made at a point of a
	/// chain: and goes on from there, also when it's opened again.
	#[test]
	fn a_new_store_is_made_at_a_point() {
		let target = longer(&Chain::new(), 14, 0);
		let along = Synced {
			chain: &target,
			from: 1,
		};
		let mut store = on(fresh()).unwrap();
		take(&mut store, &target, 11);
		// Not whole: no.
		let piece = crate::state_unit::Unit::new(Tree::Outputs, 11, 0).unwrap();
		store.state_mut().put_piece(piece, &[]).unwrap();
		assert!(!store.swap(&along).unwrap());
		take(&mut store, &target, 11);
		let commits = store.blocks.commits();
		assert!(store.swap(&along).unwrap());
		// What was there goes, and then the point's last headers come, all at once.
		assert_eq!(store.blocks.commits(), commits + 2);
		let mut chain = taken(&target, 11);
		assert_is(&mut store, &chain);
		assert_eq!(store.undo().unwrap_err().code(), &Code::NothingToUndo);
		let mut store = on(store.into_disks()).unwrap();
		assert_is(&mut store, &chain);
		for _ in 0..3 {
			chain.extend(&mut store, 0).unwrap();
			assert_is(&mut store, &chain);
		}
		assert_eq!(chain.headers, target.headers);
		assert_is(&mut on(store.into_disks()).unwrap(), &chain);
	}

	/// A store far behind is made at a point of a longer chain: the headers
	/// below where it parts are its own.
	#[test]
	fn a_store_behind_is_made_at_a_point() {
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		for _ in 0..5 {
			chain.extend(&mut store, 0).unwrap();
		}
		let target = longer(&chain, 15, 0);
		let along = Synced {
			chain: &target,
			from: 6,
		};
		take(&mut store, &target, 16);
		// The chain goes on meanwhile.
		chain.extend(&mut store, 0).unwrap();
		assert_is(&mut store, &chain);
		assert!(store.swap(&along).unwrap());
		let mut chain = taken(&target, 16);
		assert_is(&mut store, &chain);
		chain.extend(&mut store, 0).unwrap();
		assert_is(&mut on(store.into_disks()).unwrap(), &chain);
	}

	/// A batch whose headers are read as another chain is put in this one's
	/// place may be of either: so it isn't there, and nor is it an error if
	/// they can't be read.
	#[test]
	fn a_batch_read_as_the_chain_is_swapped_isn_t_there() {
		use std::io;
		/// A disk that has the chain swapped as it's read, and then may fail.
		struct Swapping {
			disk: SimDisk,
			last: Arc<Mutex<Last>>,
			swaps: bool,
			fails: bool,
		}
		impl Disk for Swapping {
			fn read_at(&self, buf: &mut [u8], offset: u64) -> io::Result<()> {
				if self.swaps {
					self.last.lock().unwrap().swapping();
				}
				match self.fails {
					true => Err(io::ErrorKind::UnexpectedEof.into()),
					false => self.disk.read_at(buf, offset),
				}
			}
			fn write_at(&mut self, _: &[u8], _: u64) -> io::Result<()> {
				unreachable!("only read")
			}
			fn sync(&mut self) -> io::Result<()> {
				unreachable!("only read")
			}
			fn size(&self) -> io::Result<u64> {
				self.disk.size()
			}
		}
		for [swaps, fails] in [[false, false], [true, false], [false, true], [true, true]] {
			let mut chain = Chain::new();
			let mut store = on(fresh()).unwrap();
			for _ in 0..10 {
				chain.extend(&mut store, 0).unwrap();
			}
			let disk = |disk: &SimDisk, headers: bool| Swapping {
				disk: disk.clone(),
				last: Arc::clone(&store.last),
				swaps: headers && swaps,
				fails: headers && fails,
			};
			let reader = store.reader((
				disk(store.headers.disk(), true),
				disk(store.blocks.disk(), false),
				disk(store.state.disk(), false),
			));
			let mut out = vec![0; packet::BATCH as usize * header::BYTES];
			let read = reader.batch(&chain.headers[10].id(), 0, &mut out);
			match [swaps, fails] {
				[false, false] => assert_eq!(read.unwrap(), Some(10 * header::BYTES)),
				[false, true] => assert!(read.is_err()),
				_ => assert_eq!(read.unwrap(), None),
			}
		}
	}

	/// What another thread reads while a store is made at a point: nothing of
	/// headers, as they may be of either chain, but no error.
	#[test]
	fn no_headers_are_read_as_a_store_is_made_at_a_point() {
		/// A chain, whose headers are read as it's gone through; and the tips
		/// asked for.
		struct Watched<'c> {
			synced: Synced<'c>,
			reader: Reader<fs::File>,
			tips: [Hash; 2],
			/// The first is before anything changes.
			looks: std::cell::Cell<usize>,
			settled: std::cell::Cell<bool>,
		}

		impl Watched<'_> {
			fn has(&self) -> [bool; 2] {
				self.tips.map(|tip| {
					let mut out = vec![0; packet::BATCH as usize * header::BYTES];
					let read = self.reader.batch(&tip, 0, &mut out).unwrap();
					assert_eq!(read.is_some(), self.reader.has_batch(&tip, 0));
					read.is_some()
				})
			}
		}

		impl Along for Watched<'_> {
			fn lowest(&self) -> u32 {
				self.synced.lowest()
			}

			fn along(&self, height: u32) -> Result<Option<Header>, Error> {
				let expected = [self.looks.get() == 0, false];
				assert_eq!(self.has(), expected);
				assert_eq!(self.settled.get(), self.looks.get() > 0);
				self.looks.set(self.looks.get() + 1);
				self.synced.along(height)
			}

			fn settle(&self) -> Result<(), Error> {
				// Before anything changes, and once what it has is known to be right.
				assert_eq!((self.looks.get(), self.has()), (1, [true, false]));
				assert!(!self.settled.replace(true));
				Ok(())
			}
		}

		let mut chain = Chain::new();
		let dir = temp_dir("store-swap-read");
		let mut store = super::open_reorging(&dir, &first(), &rules(), REORG).unwrap();
		for _ in 0..8 {
			chain.extend(&mut store, 0).unwrap();
		}
		// Another branch, from the fourth on.
		let mut other = Chain::new();
		for branch in [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] {
			other = other.after(branch);
		}
		take(&mut store, &other, 16);
		let along = Watched {
			synced: Synced {
				chain: &other,
				from: 5,
			},
			reader: store.file_reader().unwrap(),
			tips: [8, 16].map(|at| [&chain, &other][at / 16].headers[at].id()),
			looks: Default::default(),
			settled: Default::default(),
		};
		assert!(store.swap(&along).unwrap());
		assert!(along.looks.get() > 10);
		assert_eq!(along.has(), [false, true]);
		let headers: Vec<u8> = (other.headers[..16].iter())
			.flat_map(|h| h.to_bytes())
			.collect();
		let mut out = vec![0; headers.len()];
		let read = along.reader.batch(&along.tips[1], 0, &mut out).unwrap();
		assert_eq!((read, out), (Some(headers.len()), headers));
		drop((along, store));
		fs::remove_dir_all(&dir).unwrap();
	}

	/// A store behind on the same chain, by less than the horizon: where the
	/// headers it fetched begin is above the final headers at the point.
	#[test]
	fn a_store_a_little_behind_is_made_at_a_point() {
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		for _ in 0..10 {
			chain.extend(&mut store, 0).unwrap();
		}
		let target = longer(&chain, 2, 0);
		let along = Synced {
			chain: &target,
			from: 11,
		};
		take(&mut store, &target, 12);
		assert!(store.swap(&along).unwrap());
		// Final to `REORG` below the point.
		assert_eq!(store.headers.len(), 10);
		// Our blocks on it stay.
		let mut chain = Chain {
			bare: 11..13,
			..target.clone()
		};
		assert_is(&mut store, &chain);
		chain.extend(&mut store, 0).unwrap();
		assert_is(&mut on(store.into_disks()).unwrap(), &chain);
	}

	/// A chain that parts from ours below the blocks we can undo, but within
	/// the horizon (a store that took the state lately): its state is taken
	/// at a point of it, below our tip.
	#[test]
	fn a_store_goes_over_to_a_chain_by_its_point() {
		let target = longer(&Chain::new(), 8, 0);
		let mut store = on(fresh()).unwrap();
		take(&mut store, &target, 8);
		let along = Synced {
			chain: &target,
			from: 1,
		};
		assert!(store.swap(&along).unwrap());
		let mut ours = taken(&target, 8);
		ours.extend(&mut store, 0).unwrap();
		ours.extend(&mut store, 0).unwrap();
		// Another, from 7: we can undo only to 8.
		let other = longer(&taken(&target, 7), 5, 1);
		assert_eq!(store.state().undoable(), 2);
		// What the first swap left goes first.
		while store.state_mut().tidy().unwrap() {}
		assert!(store.state().can_take());
		let along = Synced {
			chain: &other,
			from: 8,
		};
		take(&mut store, &other, 10);
		assert!(store.swap(&along).unwrap());
		let mut chain = taken(&other, 10);
		assert_is(&mut store, &chain);
		chain.extend(&mut store, 1).unwrap();
		chain.extend(&mut store, 1).unwrap();
		assert_eq!(chain.headers, other.headers);
		assert_is(&mut on(store.into_disks()).unwrap(), &chain);
	}

	/// The power is cut at every write and sync of the swap, in each file:
	/// when it's opened again, it's as before the swap or after, and goes on
	/// from there.
	#[test]
	fn a_power_cut_while_swapping_leaves_a_whole_store() {
		let mut rng = FuzzRng::new(5);
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		for _ in 0..4 {
			chain.extend(&mut store, 0).unwrap();
		}
		let target = longer(&chain, 12, 0);
		let along = Synced {
			chain: &target,
			from: 5,
		};
		take(&mut store, &target, 14);
		let after = taken(&target, 14);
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
				if store.swap(&along).is_ok() {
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
					let mut store = on_along(disks, &along).unwrap();
					let done = store.state().taking().is_none();
					outcomes[usize::from(done)] += 1;
					if !done {
						assert_is(&mut store, &chain);
						assert!(store.swap(&along).unwrap());
					}
					let mut expected = after.clone();
					assert_is(&mut store, &expected);
					expected.extend(&mut store, 0).unwrap();
					assert_is(&mut on(store.into_disks()).unwrap(), &expected);
				}
			}
		}
		assert!(outcomes[0] > 3 && outcomes[1] > 3, "{outcomes:?}");
	}

	/// A run of final headers a power cut left wrong in `headers.dat`, as a
	/// disk can, sectors out of order: from a gap, or a header that isn't the
	/// chain's (ours or the other's, in the run or last), it's dropped and
	/// made again when the store opens.
	#[test]
	fn a_run_of_headers_left_wrong_is_mended() {
		let mut rng = FuzzRng::new(6);
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		for _ in 0..4 {
			chain.extend(&mut store, 0).unwrap();
		}
		let target = longer(&chain, 12, 0);
		let along = Synced {
			chain: &target,
			from: 5,
		};
		take(&mut store, &target, 14);
		// The state's swapped in; the headers aren't appended.
		let mut disks = store.into_disks();
		disks.0 = disks.0.with(Fault::PowerCut(0));
		let mut store = on(disks).unwrap();
		assert!(store.swap(&along).is_err());
		let (a, b, c) = store.into_disks();
		let cut = (
			a.after_power_cut(&mut rng, 0, false),
			b.after_power_cut(&mut rng, 0, false),
			c.after_power_cut(&mut rng, 0, false),
		);
		let opened = headers::open_on(cut.0.clone(), Path::new("headers")).unwrap();
		assert_eq!(opened.len(), 2);
		assert_eq!(on_along(cut.clone(), &along).unwrap().headers.len(), 12);
		let other = |header: &Header| Header {
			nonce: [9; 32],
			..*header
		};
		let h = &target.headers;
		let zeros = Header::default();
		let wrong: [&[Header]; 4] = [
			&[h[2], zeros, h[4], h[5]],
			&[h[2], h[3], other(&h[4]), h[5]],
			&[
				h[2],
				h[3],
				Header {
					before: h[2].id(),
					..other(&h[4])
				},
			],
			&[h[2], h[3], h[4], other(&h[5])],
		];
		for run in wrong {
			let mut disks = cut.clone();
			for (header, at) in run.iter().zip(2..) {
				let offset = 16 + at * header::BYTES as u64;
				disks.0.write_at(&header.to_bytes(), offset).unwrap();
			}
			disks.0.sync().unwrap();
			let mut store = on_along(disks, &along).unwrap();
			let mut expected = taken(&target, 14);
			assert_is(&mut store, &expected);
			expected.extend(&mut store, 0).unwrap();
			assert_is(&mut on(store.into_disks()).unwrap(), &expected);
		}
	}

	fn not_along<T>(result: Result<T, Error>) -> StoreFileProblem {
		match result.map(|_| ()).unwrap_err().code() {
			Code::StoreFile { problem, .. } => *problem,
			code => panic!("{code:?}"),
		}
	}

	/// A state taken at a point that isn't along `sync.dat` isn't swapped
	/// in; and a store whose state was swapped in doesn't open with a
	/// `sync.dat` that doesn't have the point.
	#[test]
	fn a_point_not_along_the_chain_is_refused() {
		let mut rng = FuzzRng::new(7);
		let mut chain = Chain::new();
		let mut store = on(fresh()).unwrap();
		for _ in 0..4 {
			chain.extend(&mut store, 0).unwrap();
		}
		let target = longer(&chain, 12, 0);
		take(&mut store, &target, 14);
		let others = longer(&chain, 12, 1);
		let along = Synced {
			chain: &others,
			from: 5,
		};
		assert_eq!(not_along(store.swap(&along)), StoreFileProblem::NotInStep);
		let along = Synced {
			chain: &target,
			from: 5,
		};
		let mut disks = store.into_disks();
		disks.0 = disks.0.with(Fault::PowerCut(0));
		let mut store = on(disks).unwrap();
		assert!(store.swap(&along).is_err());
		let (a, b, c) = store.into_disks();
		let cut = (
			a.after_power_cut(&mut rng, 0, false),
			b.after_power_cut(&mut rng, 0, false),
			c.after_power_cut(&mut rng, 0, false),
		);
		let short = taken(&target, 13);
		let along = Synced {
			chain: &short,
			from: 5,
		};
		let opened = on_along(cut.clone(), &along);
		assert_eq!(not_along(opened), StoreFileProblem::NotInStep);
		let along = Synced {
			chain: &target,
			from: 0,
		};
		let opened = on_along(cut, &along);
		assert_eq!(not_along(opened), StoreFileProblem::NotInStep);
	}

	#[test]
	fn in_files() {
		let dir = temp_dir("store-files");
		let first = first();
		let mut store = open(&dir, &first, &rules()).unwrap();
		assert_eq!(*store.tip(), first);
		let next = Header {
			before: first.id(),
			height: 1,
			time: 200,
			state: state_at(&Model::from([(0, output(5))])),
			..Header::default()
		};
		let outputs = [output(5)];
		let change = StateChange {
			spent: &[],
			outputs: &outputs,
			hash: next.state,
			tip: next.id(),
			ops: Ops::default(),
			secrets: &[],
		};
		store
			.extend(&next, b"one", Verified::without_checking(change))
			.unwrap();
		drop(store);
		let mut store = open(&dir, &first, &rules()).unwrap();
		assert_eq!(*store.tip(), next);
		let mut buf = [0; 10];
		assert_eq!(store.block(1, &mut buf).unwrap(), Some(&b"one"[..]));
		drop(store);
		let other = Header {
			aux: [3; 32],
			..first
		};
		let e = open(&dir, &other, &rules()).err().unwrap();
		assert!(e.to_string().contains("another network's"), "{e}");
		// The state gone, and the rest not empty: it isn't made again.
		fs::remove_file(dir.join(STATE_FILE)).unwrap();
		let e = open(&dir, &first, &rules()).err().unwrap();
		assert!(e.to_string().contains("state.dat': not found"), "{e}");
		// Only a header at the first height, or only final headers.
		for name in [STATE_FILE, BLOCKS_FILE, HEADERS_FILE] {
			let _ = fs::remove_file(dir.join(name));
		}
		drop(open(&dir, &first, &rules()).unwrap());
		fs::remove_file(dir.join(STATE_FILE)).unwrap();
		let e = open(&dir, &first, &rules()).err().unwrap();
		assert!(e.to_string().contains("state.dat': not found"), "{e}");
		fs::remove_file(dir.join(BLOCKS_FILE)).unwrap();
		blocks::create(&dir.join(BLOCKS_FILE)).unwrap();
		let mut headers = headers::open(&dir.join(HEADERS_FILE)).unwrap();
		headers.append(&first).unwrap();
		drop(headers);
		let e = open(&dir, &first, &rules()).err().unwrap();
		assert!(e.to_string().contains("state.dat': not found"), "{e}");
		// Or only a past pruned.
		fs::remove_file(dir.join(HEADERS_FILE)).unwrap();
		headers::create(&dir.join(HEADERS_FILE)).unwrap();
		let mut blocks = blocks::open(&dir.join(BLOCKS_FILE)).unwrap();
		blocks.prune(3).unwrap();
		drop(blocks);
		let e = open(&dir, &first, &rules()).err().unwrap();
		assert!(e.to_string().contains("state.dat': not found"), "{e}");
		// A chain being made when the power went: made again.
		for name in [STATE_FILE, BLOCKS_FILE] {
			let _ = fs::remove_file(dir.join(name));
		}
		fs::remove_file(dir.join(HEADERS_FILE)).unwrap();
		headers::create(&dir.join(HEADERS_FILE)).unwrap();
		assert_eq!(*open(&dir, &first, &rules()).unwrap().tip(), first);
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
