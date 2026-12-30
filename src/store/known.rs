//! The chain's headers as they were when the store was last at hand, for the
//! thread that hands it to the chain thread and goes on meanwhile (see
//! [`crate::keeper`]).
//!
//! The last headers are copied, 270 KB with the work to each, and the final ones
//! are read from their file, where they never change. So what's known here stays as
//! it was, whatever's being done to the store, until it's told again
//! ([`Store::tell_known`]).

use super::{Store, times_to, work_below};
use crate::domain::Hash;
use crate::error::Error;
use crate::header::{self, Header, MEDIAN};
use crate::headers;
use crate::page_file::Disk;
use crate::target::{Schedule, Work};
use std::fs::File;

/// The chain's headers, and what the state is, as they were.
pub struct Known<D: Disk> {
	finals: headers::Reader<D>,
	reorg: u32,
	/// As the store's: each at its height modulo `reorg + 1`.
	recent: Vec<Header>,
	works: Vec<Work>,
	tip: Header,
	horizon: u32,
	began: u64,
	schedule: Schedule,
	state: Stood,
}

/// What the state was.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stood {
	/// Its hash, and the id of the header it's after: zeros before the first.
	pub hash: Hash,
	pub tip: Hash,
	/// The position the next output takes.
	pub next: u64,
	/// How many blocks can be undone.
	pub undoable: usize,
}

impl Store<File> {
	/// The chain's headers as they are now. Allocates: made once, and told again
	/// after that.
	pub fn known(&self) -> Result<Known<File>, Error> {
		Ok(self.known_by(self.headers.file_reader()?))
	}
}

impl<D: Disk> Store<D> {
	pub(super) fn known_by<R: Disk>(&self, finals: headers::Reader<R>) -> Known<R> {
		Known {
			finals,
			reorg: self.reorg,
			recent: self.recent.clone(),
			works: self.works.clone(),
			tip: self.tip,
			horizon: self.horizon(),
			began: self.began,
			schedule: self.schedule,
			state: self.stood(),
		}
	}

	fn stood(&self) -> Stood {
		Stood {
			hash: self.state.hash(),
			tip: self.state.tip(),
			next: self.state.next_position(),
			undoable: self.state.undoable(),
		}
	}

	/// Tells `known`, which was made of this store, how the chain is now.
	/// Allocates nothing.
	pub fn tell_known(&self, known: &mut Known<impl Disk>) {
		known.recent.copy_from_slice(&self.recent);
		known.works.copy_from_slice(&self.works);
		known.tip = self.tip;
		known.horizon = self.horizon();
		known.state = self.stood();
	}
}

impl<D: Disk> Known<D> {
	/// See [`Store::tip`].
	pub fn tip(&self) -> &Header {
		&self.tip
	}

	/// See [`Store::reorg`].
	pub fn reorg(&self) -> u32 {
		self.reorg
	}

	/// See [`Store::horizon`].
	pub fn horizon(&self) -> u32 {
		self.horizon
	}

	/// The state after the tip.
	pub fn state(&self) -> &Stood {
		&self.state
	}

	/// Whether the header at `height`, at most the tip's, is one of the last.
	fn is_recent(&self, height: u32) -> bool {
		height >= self.tip.height.saturating_sub(self.reorg)
	}

	fn place(&self, height: u32) -> usize {
		height as usize % self.recent.len()
	}

	/// See [`Store::header`].
	pub fn header(&self, height: u32) -> Result<Option<Header>, Error> {
		if height > self.tip.height {
			return Ok(None);
		}
		if self.is_recent(height) {
			return Ok(Some(self.recent[self.place(height)]));
		}
		let mut bytes = [0; header::BYTES];
		self.finals.read_run(height, &mut bytes)?;
		Ok(Some(Header::from_bytes(&bytes)))
	}

	/// See [`Store::times`].
	pub fn times(&self, times: &mut [u64; MEDIAN]) -> Result<usize, Error> {
		times_to(&self.tip, times, |height| self.header(height))
	}

	/// See [`Store::work`].
	pub fn work(&self) -> Work {
		self.works[self.place(self.tip.height)]
	}

	/// See [`Store::work_to`].
	pub fn work_to(&self, height: u32) -> Result<Option<Work>, Error> {
		if height > self.tip.height {
			return Ok(None);
		}
		if self.is_recent(height) {
			return Ok(Some(self.works[self.place(height)]));
		}
		let read = |first, run: &mut [u8]| self.finals.read_run(first, run);
		work_below(height, read, |header| self.adds(header)).map(Some)
	}

	/// See [`Store::adds`].
	pub fn adds(&self, before: &Header) -> Work {
		(self.schedule)
			.after(self.began, before.height, before.time)
			.work()
	}
}
