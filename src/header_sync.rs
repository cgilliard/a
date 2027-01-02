//! Header sync: from a tip a peer says it has, down to the headers we have
//! (genesis, at the least). See `docs/protocol.md`, "Header sync".
//!
//! Only the logic: no sockets, no disk and no clock. It's told of `TIP`s,
//! of the tip's block and of batches of headers as they come, and asks
//! [`Fetch`] for them; what it keeps, and what it holds headers to, is the
//! [`Chain`]'s.
//!
//! 1. **A `TIP` of the header after ours** is checked in full: that what it states
//!    is how far the chain has come (with the `next` the `TIP` says), and its work
//!    too (2.4 ms). Then it's the chain's next header.
//! 2. **A `TIP` of a chain of more work than ours** is checked for what it
//!    can be without the headers below it: its work, and that what it
//!    states is how far the chain has come (with the `next` the `TIP`
//!    says), so the chain's proof is of the header before it. The tip of the
//!    most work claimed is synced, one at a time.
//! 3. **Its block is fetched,** and the chain's proof in it checked (4 ms):
//!    so every header below the tip had its work done.
//! 4. **The headers below it are fetched in batches**, from the top down.
//!    Each header is the one whose id the header above names, or it's false
//!    and its sender banned: nobody can send a header that isn't the
//!    chain's. As each is known, the one 11 above it is held to what its
//!    proof doesn't show: its target, from the header below it, and its
//!    time, after the middle of the 11 below. Its work is added up.
//! 5. **It's done** when a header is ours, the one at its height: then the
//!    chain is ours below it. Its work is ours to there and what was added
//!    up; whoever claimed more is banned. If it's more than ours, it's the
//!    chain ([`Chain::synced`]).
//!
//! A chain one of whose headers doesn't meet its rules, or that doesn't
//! begin with our first header, isn't one: all who told of it are banned.
//!
//! Everything is made at the start: nothing allocates after.

use crate::block_bytes;
use crate::block_check::Rules;
use crate::domain::Hash;
use crate::fetch::{Batch, Fetch, Micros, SECOND};
use crate::header::{self, Header, MEDIAN};
use crate::packet::{self, BATCH, Tip};
use crate::reach::Reach;
use crate::state::MAX_CHANGES;
use crate::target::Work;
use crate::touch;

/// What headers are held to, kept and taken from: the store's.
pub trait Chain {
	/// The height of our best header chain's tip.
	fn height(&mut self) -> u32;
	/// Our best header chain's header at `height`, if it's that high.
	fn ours(&mut self, height: u32) -> Option<Header>;
	/// Our best header chain's work to the header at `height`, it in.
	fn work_to(&mut self, height: u32) -> Work;
	/// The work a chain must have more of, to be ours in place of this one.
	fn enough(&mut self) -> Work {
		let top = self.height();
		self.work_to(top)
	}
	/// `header`, checked, is after our tip: the chain's work with it is
	/// `work`.
	fn extend(&mut self, header: &Header, work: Work);
	/// Headers of the chain to `tip` that link down to it (`headers`, from
	/// the height `first`, the lowest first): to keep until it's synced.
	fn keep(&mut self, tip: &Hash, first: u32, headers: &[u8]);
	/// The chain to `tip`, its work `work`, is ours from the height `from`
	/// up: its headers there are what was kept.
	fn synced(&mut self, tip: &Header, from: u32, work: Work);
	/// What was kept of the chain to `tip` goes: it isn't one, or has no
	/// more work than ours.
	fn dropped(&mut self, tip: &Hash);
	/// Whether `proof`, the chain's proof in a block, is of the chain from
	/// `begin` to `statement` ([`crate::chained::Checking::received`]).
	fn proof(&mut self, proof: &[u8], begin: &Hash, statement: &Hash) -> bool;
	/// The horizon: the lowest height a chain may part from ours at, its
	/// header there ours. One that parts below it is refused.
	fn horizon(&mut self) -> u32;
}

/// What a `TIP` was.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Told {
	/// Of a header we have, or a chain of no more work than ours.
	Known,
	/// Of the header after ours: it's ours now.
	Extended,
	/// Of a chain to sync, now or later.
	Synced,
	/// Of no chain: its sender is to be banned ([`HeaderSync::bans`]).
	False,
}

/// Chains to sync that are kept: more are refused, but for more work.
const CANDIDATES: usize = 4;
/// Tips of chains refused for parting from ours below the horizon, and
/// headers found false (whose blocks don't do what they say), kept: one of
/// them, or a chain that goes on from one, is refused at once.
const REFUSED: usize = 8;
/// Headers kept of the last linked: one, and the eleven below it.
const WINDOW: usize = MEDIAN + 1;
/// No claim.
const NONE: u64 = u64::MAX;
/// How long a tip's block is fetched for before its claimants are doubted: well
/// over what the most a block may be takes over a slow way.
pub const ANCHOR_WAIT: Micros = 60 * SECOND;
/// How long header sync waits while nothing comes of the headers it's fetching, before
/// it goes on to another chain that's waiting, or gives up one nobody has. (With
/// neither, our own way may be down: it's waited for.)
pub const HEADERS_WAIT: Micros = 60 * SECOND;
/// How long it waits for a batch to be whole, while another chain is waiting: well over
/// what as many as are fetched at once take over a slow way (about five minutes at 56
/// kbit/s). So parts sent one a minute don't hold it for good.
pub const BATCH_WAIT: Micros = 600 * SECOND;

/// A tip to sync to, and what each peer claimed its chain's work is.
struct Candidate {
	live: bool,
	header: Header,
	id: Hash,
	/// Each peer's claim, rounded, or `NONE`.
	claims: Vec<u64>,
	/// The most claimed.
	best: u64,
	/// The most ever claimed, by those too who have told of another tip since.
	most: u64,
}

impl Candidate {
	fn new(peers: usize) -> Self {
		Self {
			live: false,
			header: Header::default(),
			id: [0; 32],
			claims: vec![NONE; peers],
			best: 0,
			most: 0,
		}
	}
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stage {
	Idle,
	/// The tip's block, for its proof, is being fetched.
	Anchoring,
	/// Its headers are.
	Syncing,
}

/// A chain whose headers all came, and held.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Synced {
	pub tip: Header,
	/// How many of them are above ours.
	pub headers: u32,
	/// When they were first asked for.
	pub since: Option<Micros>,
}

/// Header sync; see the module's doc.
pub struct HeaderSync {
	rules: Rules,
	/// Batches fetched at once, of those all above our tip.
	ahead: u32,
	candidates: Vec<Candidate>,
	stage: Stage,
	/// The candidate being synced, and when its block began to be fetched.
	target: usize,
	anchored_at: Micros,
	/// Of its headers: when some last came, and when a batch was last whole, from
	/// when it's next polled if none; and how many parts had come by then.
	came_at: Option<Micros>,
	batch_at: Option<Micros>,
	came: u64,
	/// When its headers were first asked for.
	since: Option<Micros>,
	/// The last chain synced, to be taken.
	newly_synced: Option<Synced>,
	/// The peers whose claims are doubted: they claimed a tip whose block
	/// didn't come in time. A claim of a peer not doubted goes first.
	doubted: Vec<bool>,
	/// Its tip's id, while being synced or to be forgotten.
	syncing: Option<Hash>,
	forget: Option<Hash>,
	/// The lowest height linked: the next header is the one below it, and
	/// its id `expected`.
	frontier: u32,
	expected: Hash,
	/// The last headers linked, each at its height's place, down to the
	/// height `linked`.
	window: [Header; WINDOW],
	linked: u32,
	/// What the headers held to their rules add up to.
	work: Work,
	/// The time, in seconds, as last told.
	now: u64,
	/// Peers to ban, to be taken.
	bans: Vec<u16>,
	/// Tips of chains refused for parting below the horizon, the last at
	/// `refusals % REFUSED`; and the last refused, to be taken.
	refused: [Hash; REFUSED],
	refusals: usize,
	newly_refused: Option<Header>,
	/// Room to read a block in.
	spent: Vec<u64>,
}

impl HeaderSync {
	/// For `peers` peer slots, `rules`, fetching up to `ahead` batches at
	/// once.
	pub fn new(peers: usize, rules: Rules, ahead: u32) -> Self {
		assert!(
			ahead >= 1 && peers < usize::from(u16::MAX),
			"a batch at once"
		);
		Self {
			rules,
			ahead,
			candidates: (0..CANDIDATES).map(|_| Candidate::new(peers)).collect(),
			stage: Stage::Idle,
			target: 0,
			anchored_at: 0,
			came_at: None,
			batch_at: None,
			came: 0,
			since: None,
			newly_synced: None,
			doubted: vec![false; peers],
			syncing: None,
			forget: None,
			frontier: 0,
			expected: [0; 32],
			window: [Header::default(); WINDOW],
			linked: 0,
			work: Work::default(),
			now: 0,
			bans: Vec::with_capacity(peers),
			refused: [[0; 32]; REFUSED],
			refusals: 0,
			newly_refused: None,
			spent: touch::room(MAX_CHANGES, 0),
		}
	}

	/// The peers to ban, since last taken: they told of what isn't.
	pub fn bans(&mut self) -> impl Iterator<Item = usize> + '_ {
		self.bans.drain(..).map(usize::from)
	}

	/// The next of those, taken.
	pub fn next_ban(&mut self) -> Option<usize> {
		self.bans.pop().map(usize::from)
	}

	/// The tip of the chain last refused for parting from ours below the
	/// horizon, since last taken: it's for the log.
	pub fn refused(&mut self) -> Option<Header> {
		self.newly_refused.take()
	}

	/// The chain last synced, since last taken: it's for the log.
	pub fn synced(&mut self) -> Option<Synced> {
		self.newly_synced.take()
	}

	/// The tip `tip` of a chain that parts from ours below the horizon: it's
	/// refused from now on.
	pub fn refuse(&mut self, tip: &Header) {
		let id = tip.id();
		if !self.is_refused(&id) {
			self.refused[self.refusals % REFUSED] = id;
			self.refusals += 1;
			self.newly_refused = Some(*tip);
		}
	}

	/// The header `id` is false, as is any chain through it: refused
	/// from now on, as a chain that parts too deep is, but not told of
	/// ([`HeaderSync::refused`]).
	pub fn refuse_false(&mut self, id: &Hash) {
		if !self.is_refused(id) {
			self.refused[self.refusals % REFUSED] = *id;
			self.refusals += 1;
		}
	}

	fn is_refused(&self, id: &Hash) -> bool {
		self.refusals > 0 && self.refused.contains(id)
	}

	/// The tip being synced to, if any.
	pub fn syncing(&self) -> Option<Hash> {
		self.syncing
	}

	/// The height of the tip being synced to, if any: its header came with
	/// its `TIP`.
	pub fn syncing_height(&self) -> Option<u32> {
		let id = self.syncing?;
		let candidate = self.candidates.iter().find(|c| c.id == id)?;
		Some(candidate.header.height)
	}

	/// The peer `peer` is gone: it backs no chain.
	pub fn disconnect(&mut self, peer: usize) {
		for c in 0..CANDIDATES {
			self.unclaim(c, peer);
		}
	}

	/// The peer `peer` sent the `TIP` `tip` at `now` (seconds): what it was.
	pub fn tip(&mut self, peer: usize, tip: &Tip, now: u64, chain: &mut impl Chain) -> Told {
		self.now = now;
		let header = tip.header;
		let id = header.id();
		let height = header.height;
		if height == 0 || chain.ours(height).is_some_and(|ours| ours.id() == id) {
			return Told::Known;
		}
		if self.is_refused(&id) {
			return Told::Known;
		}
		if Self::after_ours(&header, chain) {
			return match states(&header, tip.next) && self.extended(&header, chain) {
				true => Told::Extended,
				false => self.false_(peer),
			};
		}
		let Some(claimed) = Work::of_rounded(tip.work) else {
			return self.false_(peer);
		};
		if claimed <= chain.enough() {
			return Told::Known;
		}
		let c = match self.candidates.iter().position(|c| c.live && c.id == id) {
			Some(c) => c,
			None => {
				// What it can be held to without the headers below it.
				if !states(&header, tip.next) || header.worked(&self.rules.work).is_none() {
					return self.false_(peer);
				}
				let Some(c) = self.room_for(peer, tip.work) else {
					return Told::Known;
				};
				let candidate = &mut self.candidates[c];
				candidate.live = true;
				candidate.header = header;
				candidate.id = id;
				candidate.claims.fill(NONE);
				(candidate.best, candidate.most) = (0, 0);
				c
			}
		};
		for other in 0..CANDIDATES {
			self.unclaim(other, peer);
		}
		let candidate = &mut self.candidates[c];
		candidate.claims[peer] = tip.work;
		candidate.best = candidate.best.max(tip.work);
		candidate.most = candidate.most.max(tip.work);
		Told::Synced
	}

	/// Whether `header` is the one after our tip.
	fn after_ours(header: &Header, chain: &mut impl Chain) -> bool {
		let top = chain.height();
		header.height == top + 1
			&& chain
				.ours(top)
				.is_some_and(|ours| ours.id() == header.before)
	}

	/// Whether `header`, the one after ours, holds in full: then it's ours.
	fn extended(&mut self, header: &Header, chain: &mut impl Chain) -> bool {
		let before = chain.ours(header.height - 1).expect("our tip");
		let mut times = [0; MEDIAN];
		let n = times_below(header.height, &mut times, |height| chain.ours(height));
		let target = (self.rules.schedule).after(self.rules.began, before.height, before.time);
		let follows = header.follows(&before, &times[..n], self.now, &target);
		if follows.is_err() || header.worked(&self.rules.work).is_none() {
			return false;
		}
		let work = chain.work_to(before.height).with(&target.work());
		chain.extend(header, work);
		true
	}

	fn false_(&mut self, peer: usize) -> Told {
		self.ban(peer);
		Told::False
	}

	/// A slot for a tip claimed to be of `work`: a free one, or that of the
	/// least claimed, not being synced, if this is more.
	fn room_for(&self, peer: usize, work: u64) -> Option<usize> {
		if let Some(c) = self.candidates.iter().position(|c| !c.live) {
			return Some(c);
		}
		let busy = self.stage != Stage::Idle;
		let rank = (if self.doubted[peer] { 0 } else { work }, work);
		(0..CANDIDATES)
			.filter(|&c| !(busy && c == self.target))
			.min_by_key(|&c| self.rank(c))
			.filter(|&c| self.rank(c) < rank)
	}

	/// What a candidate's claims come to, to choose by: the most claimed by
	/// a peer not doubted (0 if none), then the most claimed.
	fn rank(&self, c: usize) -> (u64, u64) {
		let candidate = &self.candidates[c];
		let trusted = (candidate.claims.iter().zip(&self.doubted))
			.filter(|&(&claim, &doubted)| claim != NONE && !doubted)
			.map(|(&claim, _)| claim)
			.max()
			.unwrap_or(0);
		(trusted, candidate.best)
	}

	fn unclaim(&mut self, c: usize, peer: usize) {
		let candidate = &mut self.candidates[c];
		if candidate.claims[peer] == NONE {
			return;
		}
		candidate.claims[peer] = NONE;
		candidate.best = candidate
			.claims
			.iter()
			.filter(|&&claim| claim != NONE)
			.max()
			.copied()
			.unwrap_or(0);
	}

	/// What becomes of the chain being synced at `now`, ours being of the work `ours`,
	/// rounded: whether it's let go; and if so, whether those who claim it still are
	/// doubted, as it's for what didn't come.
	fn gives_way(&mut self, now: Micros, ours: u64, fetch: &Fetch) -> Option<bool> {
		let candidate = &self.candidates[self.target];
		if self.stage == Stage::Idle {
			return None;
		}
		if candidate.most <= ours {
			// Ours has gone as far meanwhile: there's no use for it.
			return Some(false);
		}
		if self.stage == Stage::Anchoring {
			// Nobody claims it now; or its block didn't come.
			let late = now >= self.anchored_at + ANCHOR_WAIT;
			return (candidate.best == 0 || late).then_some(true);
		}
		// (Those that claimed it may well tell of a later tip by now, on the same
		// chain: so it isn't let go for that.)
		let came = fetch.headers_came();
		if self.came != came {
			(self.came, self.came_at) = (came, Some(now));
		}
		let came_at = *self.came_at.get_or_insert(now);
		let batch_at = *self.batch_at.get_or_insert(now);
		let waits = (0..CANDIDATES).any(|c| c != self.target && self.is_due(c, ours));
		let silent = now >= came_at + HEADERS_WAIT;
		let slow = now >= batch_at + BATCH_WAIT;
		let nobody = silent && fetch.nobody_has_headers(&candidate.id);
		(nobody || (waits && (silent || slow))).then_some(true)
	}

	/// Whether the candidate `c` is one to sync to, ours being of the work `ours`,
	/// rounded.
	fn is_due(&self, c: usize, ours: u64) -> bool {
		self.candidates[c].live && self.candidates[c].best > ours
	}

	/// Does what's due at `now` (and `secs`, the time in seconds): the next chain to
	/// sync, and the block or batches of it to fetch.
	pub fn poll(&mut self, (now, secs): (Micros, u64), fetch: &mut Fetch, chain: &mut impl Chain) {
		self.now = secs;
		if let Some(tip) = self.forget.take() {
			fetch.forget_headers(&tip);
			fetch.forget(&tip);
		}
		let ours = chain.enough().rounded();
		if let Some(doubted) = self.gives_way(now, ours, fetch) {
			// (So a claim of another goes first.)
			let candidate = &self.candidates[self.target];
			for (peers, &claim) in self.doubted.iter_mut().zip(&candidate.claims) {
				*peers |= doubted && claim != NONE;
			}
			chain.dropped(&candidate.id);
			self.end();
		}
		while self.stage == Stage::Idle {
			let ours = chain.enough().rounded();
			let best = (0..CANDIDATES)
				.filter(|&c| self.is_due(c, ours))
				.max_by_key(|&c| self.rank(c));
			let Some(c) = best else {
				return;
			};
			self.target = c;
			// One that goes on from our tip now (ours moved on, while it
			// waited) is the header after ours.
			let header = self.candidates[c].header;
			if Self::after_ours(&header, chain) {
				if !self.extended(&header, chain) {
					self.fail(chain);
				}
				self.candidates[c].live = false;
				continue;
			}
			self.stage = Stage::Anchoring;
			self.anchored_at = now;
			self.syncing = Some(self.candidates[c].id);
		}
		let candidate = &self.candidates[self.target];
		let (tip, height) = (candidate.id, candidate.header.height);
		match self.stage {
			Stage::Anchoring => {
				fetch.want_tip(&tip, height);
			}
			Stage::Syncing => {
				self.since.get_or_insert(now);
				// The batches below what's linked: all at once while above
				// our tip, as they're all new; one at a time after, as ours
				// is likely soon met.
				let ours = chain.height();
				let mut first = (self.frontier - 1) / BATCH * BATCH;
				for _ in 0..self.ahead {
					if !fetch.want_headers(&tip, first, packet::batch_of(height, first)) {
						break;
					}
					if first == 0 || first <= ours {
						break;
					}
					first -= BATCH;
				}
			}
			Stage::Idle => unreachable!("a stage was taken"),
		}
	}

	/// The block `id` came whole: if it's the tip being synced's, whether
	/// the chain's proof in it is of the chain to its header. Then its
	/// headers are fetched. `None` if it isn't that tip's.
	pub fn block(&mut self, id: &Hash, bytes: &[u8], chain: &mut impl Chain) -> Option<bool> {
		if self.stage != Stage::Anchoring || self.syncing != Some(*id) {
			return None;
		}
		let header = self.candidates[self.target].header;
		let Some(block) = block_bytes::read(bytes, &mut self.spent) else {
			return Some(false);
		};
		if block.header != header || !chain.proof(block.proof, &self.rules.begin, &header.statement)
		{
			return Some(false);
		}
		self.stage = Stage::Syncing;
		(self.came_at, self.batch_at, self.since) = (None, None, None);
		// Whoever claimed it told the truth so far.
		for (doubted, &claim) in self
			.doubted
			.iter_mut()
			.zip(&self.candidates[self.target].claims)
		{
			*doubted &= claim == NONE;
		}
		self.frontier = header.height;
		self.expected = header.before;
		self.window[header.height as usize % WINDOW] = header;
		self.linked = header.height;
		self.work = Work::default();
		Some(true)
	}

	/// The batch of headers from `first` of the chain to `tip` came whole:
	/// whether it's the chain's ([`crate::fetch::Net::batch`]).
	pub fn batch(
		&mut self,
		tip: &Hash,
		first: u32,
		headers: &[u8],
		chain: &mut impl Chain,
	) -> Batch {
		if self.stage != Stage::Syncing || self.syncing != Some(*tip) {
			// Of a chain no longer synced: not wanted.
			return Batch::Held;
		}
		let next = (self.frontier - 1) / BATCH * BATCH;
		if first < next {
			return Batch::Wait;
		}
		if first > next {
			return Batch::Held;
		}
		let height = self.candidates[self.target].header.height;
		let (lines, _) = headers.as_chunks::<{ header::BYTES }>();
		assert_eq!(
			lines.len() as u32,
			self.frontier - first,
			"the batch asked for"
		);
		let ours = chain.height();
		let horizon = chain.horizon();
		// As it was, for a false header: the batch is told again whole.
		let was = (self.expected, self.linked, self.work, self.window);
		for at in (0..lines.len()).rev() {
			let header = Header::from_bytes(&lines[at]);
			if header.id() != self.expected {
				(self.expected, self.linked, self.work, self.window) = was;
				return Batch::False(at);
			}
			// The chain's: whoever told of it is to stand by it. (A height
			// that isn't its place breaks its rules, as it's held to them.)
			let h = first + at as u32;
			self.expected = header.before;
			self.window[h as usize % WINDOW] = header;
			self.linked = h;
			let above = h
				.checked_add(MEDIAN as u32)
				.filter(|&above| above <= height);
			if let Some(above) = above
				&& !self.hold(above, chain)
			{
				self.fail(chain);
				return Batch::Held;
			}
			if h <= ours && chain.ours(h) == Some(header) {
				chain.keep(tip, h + 1, lines[at + 1..].as_flattened());
				self.finish(h, chain);
				return Batch::Held;
			}
			if h == 0 {
				// Of another first header.
				self.fail(chain);
				return Batch::Held;
			}
			// Not ours, here or above: it parts below the horizon, or goes on
			// from a chain that did.
			if h <= horizon || self.is_refused(&header.id()) {
				let tip = self.candidates[self.target].header;
				self.refuse(&tip);
				chain.dropped(&tip.id());
				self.end();
				return Batch::Held;
			}
		}
		chain.keep(tip, first, headers);
		self.frontier = first;
		self.batch_at = None;
		Batch::Held
	}

	/// Holds the header at `height` to its rules, the headers below it known
	/// (linked, or ours below `self.frontier`'s fork), and adds up its work.
	fn hold(&mut self, height: u32, chain: &mut impl Chain) -> bool {
		let (window, linked) = (&self.window, self.linked);
		let mut header_at = |h: u32| match h >= linked {
			true => Some(window[h as usize % WINDOW]),
			false => chain.ours(h),
		};
		let header = header_at(height).expect("a header linked");
		let before = header_at(height - 1).expect("the header below");
		let mut times = [0; MEDIAN];
		let n = times_below(height, &mut times, &mut header_at);
		let target = (self.rules.schedule).after(self.rules.began, before.height, before.time);
		if header
			.follows(&before, &times[..n], self.now, &target)
			.is_err()
		{
			return false;
		}
		self.work = self.work.with(&target.work());
		true
	}

	/// The headers are ours at `fork`: those above it not yet held to their
	/// rules are, and then the chain is ours if it's of more work.
	fn finish(&mut self, fork: u32, chain: &mut impl Chain) {
		let tip = self.candidates[self.target].header;
		let last = fork.saturating_add(MEDIAN as u32 - 1).min(tip.height);
		for height in fork + 1..=last {
			if !self.hold(height, chain) {
				self.fail(chain);
				return;
			}
		}
		let work = chain.work_to(fork).with(&self.work);
		// Whoever claimed more work than it is, lied.
		let candidate = &self.candidates[self.target];
		for peer in 0..candidate.claims.len() {
			let claim = self.candidates[self.target].claims[peer];
			if claim != NONE && Work::of_rounded(claim).is_none_or(|claimed| claimed > work) {
				self.ban(peer);
			}
		}
		if work > chain.enough() {
			chain.synced(&tip, fork + 1, work);
			self.newly_synced = Some(Synced {
				tip,
				headers: tip.height - fork,
				since: self.since,
			});
		} else {
			chain.dropped(&tip.id());
		}
		self.end();
	}

	/// The chain being synced isn't one: all who told of it are banned, and
	/// what was kept of it goes.
	fn fail(&mut self, chain: &mut impl Chain) {
		for peer in 0..self.candidates[self.target].claims.len() {
			if self.candidates[self.target].claims[peer] != NONE {
				self.ban(peer);
			}
		}
		chain.dropped(&self.candidates[self.target].id);
		self.end();
	}

	/// The peer `peer` is to be banned: once.
	fn ban(&mut self, peer: usize) {
		let peer = peer as u16;
		if !self.bans.contains(&peer) {
			self.bans.push(peer);
		}
	}

	fn end(&mut self) {
		self.candidates[self.target].live = false;
		self.stage = Stage::Idle;
		self.forget = self.syncing.take();
	}
}

/// Whether what `header` states is how far the chain has come with it, if the
/// position the next output takes after it is `next`.
pub fn states(header: &Header, next: u64) -> bool {
	let reach = Reach {
		height: header.height,
		next,
		state: header.state,
		tip: header.before,
	};
	reach.hash() == header.statement
}

/// The times of the header below `height` and of up to ten below it, into
/// `times`, as `header_at` has them: how many.
fn times_below(
	height: u32,
	times: &mut [u64; MEDIAN],
	mut header_at: impl FnMut(u32) -> Option<Header>,
) -> usize {
	let n = (height as usize).min(MEDIAN);
	for (at, time) in times[..n].iter_mut().enumerate() {
		let below = height - 1 - at as u32;
		*time = header_at(below).expect("a header below").time;
	}
	n
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;
	use crate::block_body::Changes;
	use crate::block_bytes::body_of;
	use crate::fetch::Sizes;
	use crate::target::{Schedule, Target};
	use crate::test_support::allocations_during;
	use crate::work::{self, Params};

	/// Work that is quick.
	const SMALL: Params = Params {
		steps: 4,
		reads: 2,
		log_items: 6,
		log_most: 8,
		epoch: 10,
		log_cache: 6,
	};

	pub(crate) const NOW: u64 = 1_000 + 600 * 100_000;

	/// Rules whose first target is `first`.
	pub(crate) fn rules(first: Target) -> Rules {
		Rules {
			begin: [8; 32],
			began: 1_000,
			schedule: Schedule::main(first, Target::MOST),
			work: SMALL,
		}
	}

	pub(crate) fn easy() -> Rules {
		rules(Target::MOST)
	}

	pub(crate) fn genesis() -> Header {
		Header {
			time: 1_000,
			body: body_of(&Changes::default()),
			..Header::default()
		}
	}

	/// What a header's `TIP` says the next position is: any number will do.
	pub(crate) fn next_of(height: u32) -> u64 {
		u64::from(height) * 3
	}

	/// `count` headers after the last of `chain`, of `seed`: each meeting its
	/// target, with its work done, and stating how far the chain has come.
	pub(crate) fn grow(chain: &mut Vec<Header>, count: u32, seed: u8, rules: &Rules) {
		for _ in 0..count {
			let before = *chain.last().unwrap();
			let target = (rules.schedule).after(rules.began, before.height, before.time);
			// At its place: so a header above one whose height is false is at
			// its own.
			let mut header = Header {
				before: before.id(),
				height: chain.len() as u32,
				time: before.time + 600,
				body: body_of(&Changes::default()),
				state: [seed; 32],
				..Header::default()
			};
			header.statement = Reach {
				height: header.height,
				next: next_of(header.height),
				state: header.state,
				tip: header.before,
			}
			.hash();
			for n in 0u64.. {
				header.nonce[..8].copy_from_slice(&n.to_le_bytes());
				header.nonce[8] = seed;
				header.mix =
					work::work(&rules.work, header.height, &header.work(), &header.nonce).mix;
				if target.met(&header.claimed()) {
					break;
				}
			}
			chain.push(header);
		}
	}

	/// A chain from genesis of `height` headers after it.
	pub(crate) fn chain_of(height: u32, seed: u8, rules: &Rules) -> Vec<Header> {
		let mut chain = vec![genesis()];
		grow(&mut chain, height, seed, rules);
		chain
	}

	/// Its work to `height`.
	pub(crate) fn work_of(chain: &[Header], height: u32, rules: &Rules) -> Work {
		(1..=height as usize).fold(Work::default(), |work, at| {
			let before = &chain[at - 1];
			let target = (rules.schedule).after(rules.began, before.height, before.time);
			work.with(&target.work())
		})
	}

	/// The bytes of the batch from `first` of the chain to its tip at
	/// `tip`.
	pub(crate) fn batch_bytes(chain: &[Header], tip: u32, first: u32) -> Vec<u8> {
		let count = packet::batch_of(tip, first);
		(first..first + count)
			.flat_map(|height| chain[height as usize].to_bytes())
			.collect()
	}

	pub(crate) const GOOD: &[u8] = b"a good proof";

	/// The block of `header`, with the proof `proof`.
	pub(crate) fn block_of(header: &Header, proof: &[u8]) -> Vec<u8> {
		let mut bytes = header.to_bytes().to_vec();
		bytes.extend([0; 9]);
		bytes.extend_from_slice(proof);
		bytes
	}

	/// What a `TIP` of the header at `height` of `chain` says, claiming
	/// `work`.
	pub(crate) fn tip_of(chain: &[Header], height: u32, work: Work) -> Tip<'static> {
		let header = chain[height as usize];
		Tip {
			header,
			len: block_of(&header, GOOD).len(),
			next: next_of(height),
			work: work.rounded(),
			hashes: &[[0; packet::SECTION_HASH]],
		}
	}

	/// A chain in memory: ours, and what's kept of one being synced.
	pub(crate) struct TestChain {
		pub(crate) rules: Rules,
		pub(crate) ours: Vec<Header>,
		pub(crate) kept: Vec<Header>,
		pub(crate) synced: Vec<(Hash, u32, Work)>,
		pub(crate) dropped: Vec<Hash>,
		pub(crate) extended: usize,
		/// Statements of chains whose proofs hold.
		pub(crate) proven: Vec<Hash>,
		pub(crate) horizon: u32,
	}

	impl TestChain {
		pub(crate) fn new(ours: &[Header], rules: Rules) -> Self {
			let mut kept = Vec::with_capacity(20_000);
			kept.extend_from_slice(&[]);
			let mut all = Vec::with_capacity(20_000);
			all.extend_from_slice(ours);
			Self {
				rules,
				ours: all,
				kept,
				synced: Vec::with_capacity(8),
				dropped: Vec::with_capacity(8),
				extended: 0,
				proven: Vec::with_capacity(8),
				horizon: 0,
			}
		}
	}

	impl Chain for TestChain {
		fn height(&mut self) -> u32 {
			self.ours.len() as u32 - 1
		}

		fn ours(&mut self, height: u32) -> Option<Header> {
			self.ours.get(height as usize).copied()
		}

		fn work_to(&mut self, height: u32) -> Work {
			work_of(&self.ours, height, &self.rules)
		}

		fn extend(&mut self, header: &Header, work: Work) {
			self.ours.push(*header);
			assert_eq!(work, work_of(&self.ours, header.height, &self.rules));
			self.extended += 1;
		}

		fn keep(&mut self, _tip: &Hash, first: u32, headers: &[u8]) {
			for (at, bytes) in headers
				.as_chunks::<{ header::BYTES }>()
				.0
				.iter()
				.enumerate()
			{
				let header = Header::from_bytes(bytes);
				assert_eq!(header.height, first + at as u32);
				self.kept.push(header);
			}
		}

		fn synced(&mut self, tip: &Header, from: u32, work: Work) {
			self.synced.push((tip.id(), from, work));
			self.ours.truncate(from as usize);
			self.kept.sort_unstable_by_key(|header| header.height);
			assert_eq!(self.kept.first().map_or(tip.height, |h| h.height), from);
			self.ours.extend_from_slice(&self.kept);
			self.ours.push(*tip);
			self.kept.clear();
		}

		fn dropped(&mut self, tip: &Hash) {
			self.dropped.push(*tip);
			self.kept.clear();
		}

		fn proof(&mut self, proof: &[u8], begin: &Hash, statement: &Hash) -> bool {
			proof == GOOD && *begin == self.rules.begin && self.proven.contains(statement)
		}

		fn horizon(&mut self) -> u32 {
			self.horizon
		}
	}

	pub(crate) const SIZES: Sizes = Sizes {
		rooms: 4,
		peers: 16,
		crew: 8,
		wants: 8,
	};

	/// Syncing to `theirs`'s tip from `ours`, with no network: the batches
	/// handed over as wanted.
	struct Run {
		sync: HeaderSync,
		fetch: Fetch,
		chain: TestChain,
		theirs: Vec<Header>,
	}

	impl Run {
		fn new(ours: &[Header], theirs: Vec<Header>, rules: Rules) -> Self {
			let mut chain = TestChain::new(ours, rules);
			let tip = *theirs.last().unwrap();
			chain.proven.push(tip.statement);
			Self {
				sync: HeaderSync::new(SIZES.peers, rules, 4),
				fetch: Fetch::new(SIZES, [1; 32]),
				chain,
				theirs,
			}
		}

		fn top(&self) -> u32 {
			self.theirs.len() as u32 - 1
		}

		fn tip_id(&self) -> Hash {
			self.theirs.last().unwrap().id()
		}

		/// `peer` tells of their tip, claiming `work`.
		fn told(&mut self, peer: usize, work: Work) -> Told {
			let tip = tip_of(&self.theirs, self.top(), work);
			self.sync.tip(peer, &tip, NOW, &mut self.chain)
		}

		fn true_work(&self) -> Work {
			work_of(&self.theirs, self.top(), &self.chain.rules)
		}

		/// Told by `peer`, truly, and its block taken.
		fn anchored(&mut self, peer: usize) {
			assert_eq!(self.told(peer, self.true_work()), Told::Synced);
			self.poll();
			let id = self.tip_id();
			assert!(self.fetch.wanted(&id));
			let block = block_of(self.theirs.last().unwrap(), GOOD);
			assert_eq!(self.sync.block(&id, &block, &mut self.chain), Some(true));
			// As fetching does with a block that held.
			self.fetch.forget(&id);
		}

		fn poll(&mut self) {
			self.poll_at(0);
		}

		fn poll_at(&mut self, now: Micros) {
			(self.sync).poll((now, NOW), &mut self.fetch, &mut self.chain);
		}

		/// The batch from `first`, as it truly is.
		fn batch(&mut self, first: u32) -> Batch {
			let bytes = batch_bytes(&self.theirs, self.top(), first);
			let tip = self.tip_id();
			self.sync.batch(&tip, first, &bytes, &mut self.chain)
		}

		/// Each batch as it's wanted, the top first, until none is.
		fn batches(&mut self) {
			loop {
				self.poll();
				let tip = self.tip_id();
				let Some(first) = (0..=self.top() / BATCH)
					.rev()
					.map(|k| k * BATCH)
					.find(|&first| self.fetch.wanted_headers(&tip, first))
				else {
					return;
				};
				assert_eq!(self.batch(first), Batch::Held);
				self.fetch.forget_headers(&tip);
			}
		}
	}

	#[test]
	fn from_genesis_through_batches_down() {
		let rules = easy();
		let theirs = chain_of(5_000, 1, &rules);
		let mut run = Run::new(&[genesis()], theirs.clone(), rules);
		run.anchored(3);
		run.poll();
		// All three batches are above our tip: all wanted at once.
		let tip = run.tip_id();
		for first in [0, BATCH, 2 * BATCH] {
			assert!(run.fetch.wanted_headers(&tip, first), "{first}");
		}
		// One below the next isn't told yet.
		assert_eq!(run.batch(BATCH), Batch::Wait);
		assert_eq!(run.batch(0), Batch::Wait);
		let mut sync_allocations = 0;
		for first in [2 * BATCH, BATCH, 0] {
			let bytes = batch_bytes(&run.theirs, 5_000, first);
			let (sync, chain) = (&mut run.sync, &mut run.chain);
			let mut told = Batch::Wait;
			sync_allocations +=
				allocations_during(|| told = sync.batch(&tip, first, &bytes, chain));
			assert_eq!(told, Batch::Held);
			// One already linked, come again, isn't wanted, and isn't kept.
			if first == BATCH {
				let kept = run.chain.kept.len();
				assert_eq!(run.batch(2 * BATCH), Batch::Held);
				assert_eq!(run.chain.kept.len(), kept);
			}
		}
		assert_eq!(sync_allocations, 0, "syncing allocated");
		let work = work_of(&theirs, 5_000, &rules);
		assert_eq!(run.chain.synced, [(tip, 1, work)]);
		assert_eq!(run.chain.ours, theirs);
		assert_eq!(run.sync.bans().count(), 0);
		assert_eq!(run.sync.syncing(), None);
		// What was asked for is forgotten.
		run.poll();
		assert!(!run.fetch.wanted_headers(&tip, 0));
	}

	#[test]
	fn a_short_chain_and_one_of_a_header() {
		let rules = easy();
		for height in [2, 11, 12, 13, BATCH, BATCH + 1] {
			let theirs = chain_of(height, 1, &rules);
			let mut run = Run::new(&[genesis()], theirs.clone(), rules);
			run.anchored(0);
			run.batches();
			assert_eq!(run.chain.ours, theirs, "{height}");
			assert_eq!(run.chain.synced.len(), 1, "{height}");
			assert_eq!(run.sync.synced().unwrap().headers, height, "{height}");
		}
		// One after genesis is the header after ours.
		let theirs = chain_of(1, 1, &rules);
		let mut run = Run::new(&[genesis()], theirs.clone(), rules);
		assert_eq!(run.told(0, run.true_work()), Told::Extended);
		assert_eq!(run.chain.ours, theirs);
	}

	#[test]
	fn to_where_the_chains_part() {
		let rules = easy();
		let ours = chain_of(3_000, 1, &rules);
		let mut theirs = ours[..=2_500].to_vec();
		grow(&mut theirs, 2_000, 2, &rules);
		let mut run = Run::new(&ours, theirs.clone(), rules);
		run.anchored(0);
		run.poll();
		// Batches above our tip at once; at or below it, one at a time.
		let tip = run.tip_id();
		assert!(run.fetch.wanted_headers(&tip, 4_096));
		assert!(run.fetch.wanted_headers(&tip, 2_048));
		assert!(!run.fetch.wanted_headers(&tip, 0));
		run.batches();
		assert_eq!(
			run.chain.synced,
			[(tip, 2_501, work_of(&theirs, 4_500, &rules))]
		);
		// For the log, once: those above where they part.
		let synced = run.sync.synced().unwrap();
		assert_eq!((synced.tip.id(), synced.headers), (tip, 2_000));
		assert_eq!(run.sync.synced(), None);
		assert_eq!(run.chain.ours, theirs);
		// Batches below where they part aren't fetched.
		assert!(!run.fetch.wanted_headers(&tip, 0));
	}

	/// A chain that parts from ours below the horizon is refused as its
	/// headers go below it: what's below isn't fetched, nobody's banned, and
	/// its tip, or the chain gone on from it, is refused at once after.
	#[test]
	fn a_chain_that_parts_below_the_horizon_is_refused() {
		let rules = easy();
		let ours = chain_of(3_000, 1, &rules);
		let mut theirs = ours[..=1_000].to_vec();
		grow(&mut theirs, 4_000, 2, &rules);
		let mut run = Run::new(&ours, theirs.clone(), rules);
		run.chain.horizon = 2_000;
		run.anchored(0);
		run.batches();
		let tip = run.tip_id();
		assert!(run.chain.synced.is_empty());
		assert_eq!(run.sync.synced(), None);
		assert_eq!(run.chain.dropped, [tip]);
		assert_eq!(run.sync.bans().count(), 0);
		assert_eq!(run.sync.refused().map(|tip| tip.id()), Some(tip));
		assert_eq!(run.sync.refused(), None);
		assert_eq!(run.sync.syncing(), None);
		// Only the batches down to the horizon came.
		assert!(run.chain.kept.is_empty());
		run.poll();
		assert!(!run.fetch.wanted_headers(&tip, 0));
		// Told again: known.
		assert_eq!(run.told(1, run.true_work()), Told::Known);
		// Gone on (to 9,100): synced down only to where it was refused.
		grow(&mut run.theirs, 4_100, 2, &rules);
		let tip = run.tip_id();
		run.chain.proven.push(run.theirs.last().unwrap().statement);
		run.anchored(2);
		let batches = |run: &mut Run| -> usize {
			let mut n = 0;
			loop {
				run.poll();
				let tip = run.tip_id();
				let Some(first) = (0..=run.top() / BATCH)
					.rev()
					.map(|k| k * BATCH)
					.find(|&first| run.fetch.wanted_headers(&tip, first))
				else {
					return n;
				};
				assert_eq!(run.batch(first), Batch::Held);
				run.fetch.forget_headers(&tip);
				n += 1;
			}
		};
		// The three above our tip, at once; refused in the lowest, at the
		// tip refused before (5,000), so none below them is fetched.
		assert_eq!(batches(&mut run), 3);
		assert_eq!(run.chain.dropped.last(), Some(&tip));
		assert_eq!(run.sync.refused().map(|tip| tip.height), Some(9_100));
		assert!(run.chain.synced.is_empty());
		// One that parts just below the horizon is refused; at it, it's not.
		for (at, refused) in [(1_999, true), (2_000, false)] {
			let mut fork = ours[..=at].to_vec();
			grow(&mut fork, 4_000, 3, &rules);
			let mut run = Run::new(&ours, fork.clone(), rules);
			run.chain.horizon = 2_000;
			run.anchored(0);
			run.batches();
			assert_eq!(run.sync.refused().is_some(), refused, "{at}");
			assert_eq!(run.chain.ours == fork, !refused, "{at}");
		}
	}

	#[test]
	fn batches_wait_for_room_to_fetch_them() {
		let rules = easy();
		let theirs = chain_of(5_000, 1, &rules);
		let mut run = Run::new(&[genesis()], theirs.clone(), rules);
		run.anchored(0);
		// Every want taken but one: the top batch is wanted, the rest wait.
		for at in 0..SIZES.wants as u8 - 1 {
			assert!(run.fetch.want(&[at; 32], 1));
		}
		run.poll();
		let tip = run.tip_id();
		assert!(run.fetch.wanted_headers(&tip, 2 * BATCH));
		assert!(!run.fetch.wanted_headers(&tip, BATCH));
		for at in 0..SIZES.wants as u8 - 1 {
			run.fetch.forget(&[at; 32]);
		}
		run.batches();
		assert_eq!(run.chain.ours, theirs);
	}

	#[test]
	fn a_false_header_is_its_sender_s() {
		let rules = easy();
		let theirs = chain_of(3_000, 1, &rules);
		let mut run = Run::new(&[genesis()], theirs.clone(), rules);
		run.anchored(0);
		let tip = run.tip_id();
		let mut bytes = batch_bytes(&theirs, 3_000, BATCH);
		// The header at 2,900 is changed: the first false, from the top.
		let at = 2_900 - BATCH as usize;
		bytes[at * header::BYTES + 100] ^= 1;
		bytes[10] ^= 1;
		assert_eq!(
			run.sync.batch(&tip, BATCH, &bytes, &mut run.chain),
			Batch::False(at)
		);
		// Asked again, it's held.
		run.batches();
		assert_eq!(run.chain.ours, theirs);
		assert_eq!(run.sync.bans().count(), 0);
	}

	#[test]
	fn a_claim_of_more_work_than_there_is() {
		let rules = easy();
		let theirs = chain_of(100, 1, &rules);
		let mut run = Run::new(&[genesis()], theirs.clone(), rules);
		let truth = run.true_work();
		let more = truth.with(&work_of(&theirs, 1, &rules));
		// Peer 4 claims more, peer 2 the truth: the chain is synced, and peer 4
		// banned.
		assert_eq!(run.told(4, more), Told::Synced);
		run.anchored(2);
		run.batches();
		assert_eq!(run.chain.ours, theirs);
		assert_eq!(run.sync.bans().collect::<Vec<_>>(), [4]);
		// Claimed more than ours, but none is: dropped, and banned.
		let mut run = Run::new(&theirs, theirs[..=50].to_vec(), rules);
		let mut short = theirs[..=50].to_vec();
		grow(&mut short, 1, 9, &rules);
		run.theirs = short;
		run.chain.proven.push(run.theirs.last().unwrap().statement);
		assert_eq!(run.told(1, truth.with(&truth)), Told::Synced);
		run.poll();
		let id = run.tip_id();
		let block = block_of(run.theirs.last().unwrap(), GOOD);
		assert_eq!(run.sync.block(&id, &block, &mut run.chain), Some(true));
		run.batches();
		assert_eq!(run.chain.dropped, [id]);
		assert!(run.chain.synced.is_empty());
		assert_eq!(run.chain.ours, theirs);
		assert_eq!(run.sync.bans().collect::<Vec<_>>(), [1]);
	}

	#[test]
	fn a_tip_whose_block_doesnt_come_gives_way() {
		// Tips of any height and work are cheap to make: a header's work is
		// held to the target only once it's known what it follows.
		let rules = easy();
		let mut run = Run::new(&[genesis()], chain_of(100, 1, &rules), rules);
		let truth = run.true_work();
		let fakes = [9, 8, 7].map(|seed| chain_of(10, seed, &rules));
		let mut claim = truth;
		let mut fake = |run: &mut Run, peer: usize, k: usize| {
			claim = claim.with(&truth);
			let tip = tip_of(&fakes[k], 10, claim);
			assert_eq!(run.sync.tip(peer, &tip, NOW, &mut run.chain), Told::Synced);
			fakes[k][10].id()
		};
		// Peer 5 claims one, then another: the first, claimed by nobody now,
		// gives way.
		let first = fake(&mut run, 5, 0);
		run.poll();
		assert_eq!(run.sync.syncing(), Some(first));
		let second = fake(&mut run, 5, 1);
		run.poll();
		assert_eq!(run.chain.dropped, [first]);
		assert_eq!(run.sync.syncing(), Some(second));
		// The true chain, of less work than claimed, waits; till the block
		// of the second hasn't come in time.
		assert_eq!(run.told(3, truth), Told::Synced);
		run.poll_at(ANCHOR_WAIT - 1);
		assert_eq!(run.sync.syncing(), Some(second));
		run.poll_at(ANCHOR_WAIT);
		assert_eq!(run.chain.dropped, [first, second]);
		assert_eq!(run.sync.syncing(), Some(run.tip_id()));
		// Peer 5 is doubted: a chain it claims goes after one claimed by a
		// peer that isn't, though it's claimed to be of more work.
		fake(&mut run, 5, 2);
		let other = chain_of(100, 2, &rules);
		let tip = tip_of(&other, 100, truth);
		assert_eq!(run.sync.tip(4, &tip, NOW, &mut run.chain), Told::Synced);
		run.sync.disconnect(3);
		run.poll_at(ANCHOR_WAIT);
		assert_eq!(run.sync.syncing(), Some(other[100].id()));
		// Nobody is banned for a block that didn't come.
		assert_eq!(run.sync.bans().count(), 0);
		// Peer 5 claims a tip whose block holds: it isn't doubted now.
		assert!(run.sync.doubted[5]);
		assert_eq!(run.sync.tip(5, &tip, NOW, &mut run.chain), Told::Synced);
		run.chain.proven.push(other[100].statement);
		let block = block_of(&other[100], GOOD);
		let held = run.sync.block(&other[100].id(), &block, &mut run.chain);
		assert_eq!(held, Some(true));
		assert!(!run.sync.doubted[5]);
	}

	/// What fetching sends, and to whom: nothing it asks for comes whole.
	#[derive(Default)]
	struct Asked(Vec<(usize, Vec<u8>)>);

	impl crate::fetch::Net for Asked {
		fn send(&mut self, peer: usize, packet: &[u8]) {
			self.0.push((peer, packet.to_vec()));
		}

		fn ban(&mut self, _: usize) {
			unreachable!("nobody lies");
		}

		fn whole(&mut self, _: &Hash, _: &[u8]) -> bool {
			unreachable!("no block comes");
		}

		fn gave_block(&mut self, _: usize) {
			unreachable!("no block comes");
		}

		fn batch(&mut self, _: &Hash, _: u32, _: &[u8]) -> Batch {
			unreachable!("no batch comes whole");
		}

		fn has_room(&self, _: crate::state_unit::Unit, _: &[u8]) -> bool {
			unreachable!()
		}

		fn unit(
			&mut self,
			_: &Hash,
			_: crate::state_unit::Unit,
			_: &[u8],
			_: Option<crate::fetch::Who>,
		) -> bool {
			unreachable!("no unit is asked for");
		}

		fn piece(&mut self, _: &Hash, _: packet::Asked, _: &[u8]) -> bool {
			unreachable!("no piece is asked for");
		}
	}

	/// A chain of 3,000 told of and proven by peer 5, with peer 3 connected too: its
	/// headers are being fetched.
	fn heading() -> Run {
		let rules = easy();
		let mut run = Run::new(&[genesis()], chain_of(3_000, 1, &rules), rules);
		for peer in [3, 5] {
			run.fetch.connect(peer, [peer as u8; 16], true, 1_000);
		}
		run.anchored(5);
		run.poll();
		assert_eq!(run.sync.syncing(), Some(run.tip_id()));
		run
	}

	/// `peer` tells of a chain of `height`, which it says is of twice the work of
	/// `run`'s: its tip's id.
	fn another(run: &mut Run, peer: usize, height: u32) -> Hash {
		let other = chain_of(height, 2, &easy());
		let work = run.true_work();
		let tip = tip_of(&other, height, work.with(&work));
		assert_eq!(run.sync.tip(peer, &tip, NOW, &mut run.chain), Told::Synced);
		other[height as usize].id()
	}

	#[test]
	fn a_chain_whose_headers_dont_come_gives_way_to_another() {
		let mut run = heading();
		let first = run.tip_id();
		// With no other it's waited for, as our own way may be down.
		run.poll_at(100 * HEADERS_WAIT);
		assert_eq!(run.sync.syncing(), Some(first));
		// (A tip of no more work than ours is no other.)
		let mut run = heading();
		run.poll_at(HEADERS_WAIT - 1);
		let second = another(&mut run, 3, 40);
		run.poll_at(HEADERS_WAIT - 1);
		assert_eq!(run.sync.syncing(), Some(first));
		assert!(run.chain.dropped.is_empty());
		run.poll_at(HEADERS_WAIT);
		assert_eq!(run.sync.syncing(), Some(second));
		assert_eq!(run.chain.dropped, [first]);
		// Who told of it is doubted, and nobody banned; and it's asked for no more.
		assert!(run.sync.doubted[5] && !run.sync.doubted[3]);
		assert_eq!(run.sync.bans().count(), 0);
		run.poll_at(HEADERS_WAIT);
		assert!(!run.fetch.wanted_headers(&first, BATCH));
		// The next has as long: from when its own headers are fetched.
		let other = chain_of(40, 2, &easy());
		run.chain.proven.push(other[40].statement);
		let block = block_of(&other[40], GOOD);
		let held = run.sync.block(&second, &block, &mut run.chain);
		assert_eq!(held, Some(true));
		assert_eq!(run.told(5, run.true_work()), Told::Synced);
		run.poll_at(HEADERS_WAIT + 1);
		run.poll_at(2 * HEADERS_WAIT);
		assert_eq!(run.sync.syncing(), Some(second));
		run.poll_at(2 * HEADERS_WAIT + 1);
		assert_eq!(run.sync.syncing(), Some(first));
	}

	/// Answers one part of the last batch asked for, at `now`: whether one was.
	fn part_comes(run: &mut Run, now: Micros) -> bool {
		let mut asked = Asked::default();
		run.fetch.poll(now, &mut asked);
		let Some((peer, bytes)) = asked.0.pop() else {
			return false;
		};
		let ask = packet::read_get_block(&bytes).unwrap();
		assert_eq!(ask.asked, packet::Asked::Headers);
		let id = packet::Header::parse(&bytes).unwrap().id;
		let headers = batch_bytes(&run.theirs, run.top(), ask.height);
		let mut out = [0; packet::MAX_PACKET_SIZE];
		let len = packet::headers_fragment(id, &headers, ask.runs()[0].first, &mut out);
		let header = packet::Header::parse(&out[..len]).unwrap();
		(run.fetch).fragment(peer, &header, &out[..len], now, &mut asked);
		true
	}

	#[test]
	fn a_chain_whose_headers_come_slowly_is_waited_for_but_not_for_good() {
		let mut run = heading();
		let first = run.tip_id();
		let second = another(&mut run, 3, 40);
		// A part comes at least twice in the time it waits for one.
		let (mut now, mut parts) = (0, 0);
		while run.sync.syncing() == Some(first) {
			assert!(now < 2 * BATCH_WAIT, "it's never let go");
			now += HEADERS_WAIT / 3;
			parts += usize::from(part_comes(&mut run, now));
			run.poll_at(now);
		}
		assert!(parts >= 10, "{parts}");
		assert!(
			(BATCH_WAIT..BATCH_WAIT + HEADERS_WAIT).contains(&now),
			"{now}"
		);
		assert_eq!(run.sync.syncing(), Some(second));
		// A batch that's whole in time gives the next as long.
		let mut run = heading();
		another(&mut run, 3, 40);
		run.poll_at(HEADERS_WAIT - 1);
		assert_eq!(run.batch(BATCH), Batch::Held);
		run.poll_at(HEADERS_WAIT - 1);
		assert_eq!(run.sync.batch_at, Some(HEADERS_WAIT - 1));
	}

	#[test]
	fn a_chain_nobody_has_any_more_is_let_go() {
		let mut run = heading();
		let first = run.tip_id();
		// Each says it isn't on it, for each batch it's asked for.
		let mut asked = Asked::default();
		let says_no = |run: &mut Run, asked: &mut Asked, who: &[usize]| {
			run.fetch.poll(0, asked);
			for (peer, bytes) in std::mem::take(&mut asked.0) {
				if who.contains(&peer) {
					let id = packet::Header::parse(&bytes).unwrap().id;
					run.fetch.no_block(peer, &id, 0);
				}
			}
		};
		assert!(!run.fetch.nobody_has_headers(&first));
		(0..4).for_each(|_| says_no(&mut run, &mut asked, &[3]));
		assert!(!run.fetch.nobody_has_headers(&first));
		run.poll_at(10 * HEADERS_WAIT);
		assert_eq!(run.sync.syncing(), Some(first));
		// (They're asked for by both, or one: so both say so.)
		let mut run = heading();
		(0..4).for_each(|_| says_no(&mut run, &mut asked, &[3, 5]));
		assert!(run.fetch.nobody_has_headers(&first));
		assert!(!run.fetch.nobody_has_headers(&[1; 32]));
		// It may be on its way between two chains: so not at once.
		run.poll_at(HEADERS_WAIT - 1);
		assert_eq!(run.sync.syncing(), Some(first));
		run.poll_at(HEADERS_WAIT);
		assert_eq!(
			(run.sync.syncing(), &run.chain.dropped[..]),
			(None, &[first][..])
		);
		// With nobody connected, nobody has said so.
		let mut run = heading();
		(0..4).for_each(|_| says_no(&mut run, &mut asked, &[3, 5]));
		for peer in [3, 5] {
			run.fetch.disconnect(peer);
		}
		assert!(!run.fetch.nobody_has_headers(&first));
		run.poll_at(10 * HEADERS_WAIT);
		assert_eq!(run.sync.syncing(), Some(first));
	}

	#[test]
	fn a_chain_ours_has_caught_up_with_is_let_go() {
		let rules = easy();
		for anchored in [false, true] {
			let mut run = Run::new(&[genesis()], chain_of(20, 1, &rules), rules);
			let first = run.tip_id();
			match anchored {
				true => run.anchored(5),
				false => assert_eq!(run.told(5, run.true_work()), Told::Synced),
			}
			// Ours comes to a header short of as much work: it's still of use. (Who
			// claimed it tells of a later tip by now, which has nothing to do with it.)
			grow(&mut run.chain.ours, 19, 3, &rules);
			let other = chain_of(21, 4, &rules);
			let tip = tip_of(&other, 21, work_of(&other, 21, &rules));
			if anchored {
				assert_eq!(run.sync.tip(5, &tip, NOW, &mut run.chain), Told::Synced);
				run.sync.disconnect(5);
			}
			run.poll();
			assert_eq!(run.sync.syncing(), Some(first), "{anchored}");
			// And then to as much: it's let go at once, and nobody doubted.
			grow(&mut run.chain.ours, 1, 3, &rules);
			run.poll();
			assert_eq!(run.sync.syncing(), None, "{anchored}");
			assert_eq!(run.chain.dropped, [first]);
			assert!(!run.sync.doubted[5]);
		}
		// It's as much as was ever claimed that counts, though who claimed it is gone,
		// and another says less.
		let long = chain_of(20, 1, &rules);
		let mut run = Run::new(&[genesis()], long.clone(), rules);
		let id = run.tip_id();
		assert_eq!(run.told(5, run.true_work()), Told::Synced);
		run.sync.disconnect(5);
		assert_eq!(run.told(3, work_of(&long, 10, &rules)), Told::Synced);
		grow(&mut run.chain.ours, 9, 3, &rules);
		run.poll();
		grow(&mut run.chain.ours, 1, 3, &rules);
		run.poll();
		assert_eq!(run.sync.syncing(), Some(id));
		// And of that chain, not of one before it in its place.
		let mut run = Run::new(&[genesis()], long, rules);
		another(&mut run, 3, 30);
		run.poll();
		run.sync.disconnect(3);
		run.poll();
		assert_eq!(run.sync.syncing(), None);
		assert_eq!(run.told(5, run.true_work()), Told::Synced);
		run.poll();
		assert_eq!(run.sync.syncing(), Some(run.tip_id()));
		grow(&mut run.chain.ours, 20, 3, &rules);
		run.poll();
		assert_eq!(run.sync.syncing(), None);
	}

	#[test]
	fn a_claim_of_a_peer_doubted_gives_up_its_room_first() {
		let rules = easy();
		let mut run = Run::new(&[genesis()], chain_of(100, 1, &rules), rules);
		let truth = run.true_work();
		run.sync.doubted[5] = true;
		// As many as are kept, of more work than the truth: the most by
		// the peer doubted.
		let mut claim = truth;
		for (k, peer) in [1, 2, 3, 5].into_iter().enumerate() {
			claim = claim.with(&truth);
			let tip = tip_of(&chain_of(10, 9 - k as u8, &rules), 10, claim);
			assert_eq!(run.sync.tip(peer, &tip, NOW, &mut run.chain), Told::Synced);
		}
		// The truth, by a peer not doubted, takes the room of its claim.
		assert_eq!(run.told(4, truth), Told::Synced);
		let ids: Vec<Hash> = run.sync.candidates.iter().map(|c| c.id).collect();
		assert_eq!(ids[3], run.tip_id());
	}

	/// Syncs to `theirs` from genesis, told by peers 0 and 5: whether it was
	/// taken, and whom it banned.
	fn synced_to(theirs: Vec<Header>, rules: Rules) -> (bool, Vec<usize>) {
		let mut run = Run::new(&[genesis()], theirs, rules);
		let truth = run.true_work();
		assert_eq!(run.told(5, truth), Told::Synced);
		run.anchored(0);
		run.batches();
		let tip = run.tip_id();
		assert_eq!(run.sync.syncing(), None);
		let taken = run.chain.synced.iter().any(|(at, ..)| *at == tip);
		assert_eq!(!taken, run.chain.dropped == [tip]);
		(taken, run.sync.bans().collect())
	}

	#[test]
	fn a_chain_that_breaks_its_rules_isnt_one() {
		let rules = easy();
		// Made once: each chain below is of its first headers.
		let all = chain_of(3_000, 1, &rules);
		assert_eq!(synced_to(all.clone(), rules), (true, vec![]));
		// A header whose time is no later than the middle of the eleven
		// before: low, near the top, and near the bottom.
		for at in [2_000, 2_995, 3_000, 5, 1] {
			let mut theirs = all[..at as usize].to_vec();
			let mut header = all[at as usize];
			// The middle of the eleven below, or of all below near genesis.
			let middle = (at as usize).saturating_sub(6).max(at as usize / 2);
			header.time = theirs[middle].time;
			header.mix = work::work(&rules.work, at, &header.work(), &header.nonce).mix;
			// The headers above it made again, so they link.
			theirs.push(header);
			if at < 3_000 {
				grow(&mut theirs, 3_000 - at, 1, &rules);
			}
			assert_eq!(synced_to(theirs, rules), (false, vec![0, 5]), "{at}");
		}
		// A header whose height isn't its place.
		let mut theirs = all[..2_000].to_vec();
		let mut header = theirs[1_999];
		header.before = theirs[1_998].id();
		header.height = 7;
		theirs[1_999] = header;
		grow(&mut theirs, 1_000, 1, &rules);
		assert_eq!(synced_to(theirs, rules), (false, vec![0, 5]));
		// Of another first header.
		let mut other = vec![Header {
			time: 999,
			..genesis()
		}];
		grow(&mut other, 30, 1, &rules);
		assert_eq!(synced_to(other, rules), (false, vec![0, 5]));
	}

	#[test]
	fn a_header_that_misses_its_target() {
		// Half of all results meet the target.
		let rules = rules(Target::of_zeros(1));
		assert_eq!(synced_to(chain_of(40, 1, &rules), rules), (true, vec![]));
		for at in [3, 20, 40] {
			let mut theirs = chain_of(at - 1, 1, &rules);
			let before = theirs[at as usize - 1];
			let target = (rules.schedule).after(rules.began, before.height, before.time);
			let mut header = chain_of(at, 1, &rules)[at as usize];
			for n in 0u64.. {
				header.nonce[16..24].copy_from_slice(&n.to_le_bytes());
				header.mix = work::work(&rules.work, at, &header.work(), &header.nonce).mix;
				if !target.met(&header.claimed()) {
					break;
				}
			}
			theirs.push(header);
			grow(&mut theirs, 40 - at, 1, &rules);
			assert_eq!(synced_to(theirs, rules), (false, vec![0, 5]), "{at}");
		}
	}

	#[test]
	fn a_tip_is_checked_before_its_chain_is_fetched() {
		let rules = easy();
		let theirs = chain_of(50, 1, &rules);
		let mut run = Run::new(&[genesis()], theirs.clone(), rules);
		let truth = run.true_work();
		let told = |run: &mut Run, tip: Tip| run.sync.tip(1, &tip, NOW, &mut run.chain);
		// What it states isn't of the header before, by the next it says.
		let tip = tip_of(&theirs, 50, truth);
		assert_eq!(told(&mut run, Tip { next: 4, ..tip }), Told::False);
		// Its work wasn't done.
		let mut unworked = tip;
		unworked.header.mix = [0; 32];
		assert_eq!(told(&mut run, unworked), Told::False);
		// A claim that's no work.
		assert_eq!(
			told(
				&mut run,
				Tip {
					work: u64::MAX,
					..tip
				}
			),
			Told::False
		);
		assert_eq!(run.sync.bans().collect::<Vec<_>>(), [1]);
		// Of no more work than ours, or of a header we have.
		let ours = work_of(&[genesis()], 0, &rules);
		assert_eq!(
			told(
				&mut run,
				Tip {
					work: ours.rounded(),
					..tip
				}
			),
			Told::Known
		);
		assert_eq!(told(&mut run, tip_of(&[genesis()], 0, truth)), Told::Known);
		assert_eq!(run.sync.syncing(), None);
		run.poll();
		assert_eq!(run.sync.syncing(), None);
		// Its block is to have a proof of the chain to it.
		assert_eq!(told(&mut run, tip), Told::Synced);
		run.poll();
		let id = tip.header.id();
		assert_eq!(run.sync.syncing(), Some(id));
		let block = |run: &mut Run, header: &Header, proof: &[u8]| {
			let bytes = block_of(header, proof);
			run.sync.block(&id, &bytes, &mut run.chain)
		};
		assert_eq!(block(&mut run, &tip.header, b"no proof"), Some(false));
		assert_eq!(block(&mut run, &theirs[49], GOOD), Some(false));
		let other = run
			.sync
			.block(&[3; 32], &block_of(&tip.header, GOOD), &mut run.chain);
		assert_eq!(other, None);
		assert_eq!(run.sync.block(&id, &[1; 10], &mut run.chain), Some(false));
		run.chain.proven.clear();
		assert_eq!(block(&mut run, &tip.header, GOOD), Some(false));
		run.chain.proven.push(tip.header.statement);
		// A batch before the block isn't taken.
		assert_eq!(run.batch(0), Batch::Held);
		assert!(run.chain.kept.is_empty());
		assert_eq!(block(&mut run, &tip.header, GOOD), Some(true));
		assert_eq!(block(&mut run, &tip.header, GOOD), None);
		// A batch of another tip isn't taken.
		let bytes = batch_bytes(&theirs, 50, 0);
		assert_eq!(
			run.sync.batch(&[3; 32], 0, &bytes, &mut run.chain),
			Batch::Held
		);
		assert!(run.chain.kept.is_empty());
		run.batches();
		assert_eq!(run.chain.ours, theirs);
	}

	#[test]
	fn the_header_after_ours_is_checked_in_full() {
		let rules = easy();
		let theirs = chain_of(30, 1, &rules);
		let mut chain = TestChain::new(&theirs[..=20], rules);
		let mut sync = HeaderSync::new(SIZES.peers, rules, 4);
		for height in 21..=30 {
			let tip = tip_of(&theirs, height, work_of(&theirs, height, &rules));
			let mut told = Told::False;
			let allocations = allocations_during(|| told = sync.tip(2, &tip, NOW, &mut chain));
			assert_eq!((told, allocations), (Told::Extended, 0));
		}
		assert_eq!((chain.ours, chain.extended), (theirs.clone(), 10));
		// Again: it's known.
		let mut chain = TestChain::new(&theirs, rules);
		let tip = tip_of(&theirs, 30, work_of(&theirs, 30, &rules));
		assert_eq!(sync.tip(2, &tip, NOW, &mut chain), Told::Known);
		// One too early, too far ahead, or unworked, is false.
		let mut next = theirs.clone();
		grow(&mut next, 1, 1, &rules);
		let good = tip_of(&next, 31, work_of(&next, 31, &rules));
		let reworked = |header: Header| Header {
			mix: work::work(&rules.work, 31, &header.work(), &header.nonce).mix,
			..header
		};
		for bad in [
			reworked(Header {
				time: next[25].time,
				..good.header
			}),
			reworked(Header {
				time: NOW + 3 * 3600,
				..good.header
			}),
			Header {
				mix: [1; 32],
				..good.header
			},
		] {
			let tip = Tip {
				header: bad,
				..good
			};
			assert_eq!(sync.tip(3, &tip, NOW, &mut chain), Told::False);
		}
		// Nor one that isn't what's told of it: of other outputs, say.
		let next = good.next + 1;
		let other = Tip { next, ..good };
		assert_eq!(sync.tip(4, &other, NOW, &mut chain), Told::False);
		assert_eq!(sync.bans().collect::<Vec<_>>(), [3, 4]);
		assert_eq!(sync.tip(3, &good, NOW, &mut chain), Told::Extended);
	}

	#[test]
	fn tips_to_sync_are_ranked_by_work_claimed() {
		let rules = easy();
		let mut sync = HeaderSync::new(SIZES.peers, rules, 4);
		let mut chain = TestChain::new(&[genesis()], rules);
		let mut fetch = Fetch::new(SIZES, [1; 32]);
		let chains: Vec<Vec<Header>> = (0..6)
			.map(|seed| chain_of(10 + seed, seed as u8, &rules))
			.collect();
		let tip = |c: usize| {
			tip_of(
				&chains[c],
				10 + c as u32,
				work_of(&chains[c], 10 + c as u32, &rules),
			)
		};
		// Four are kept; a fifth of less work isn't; one of more takes the
		// place of the least.
		for c in 1..=4 {
			assert_eq!(sync.tip(c, &tip(c), NOW, &mut chain), Told::Synced);
		}
		assert_eq!(sync.tip(9, &tip(0), NOW, &mut chain), Told::Known);
		assert_eq!(sync.tip(5, &tip(5), NOW, &mut chain), Told::Synced);
		sync.poll((0, NOW), &mut fetch, &mut chain);
		assert_eq!(sync.syncing(), Some(chains[5].last().unwrap().id()));
		// Its claimer gone, the one being synced stays; the rest are told of
		// by whoever's left.
		sync.disconnect(5);
		assert_eq!(sync.candidates[sync.target].best, 0);
		let backed: Vec<u64> = sync.candidates.iter().map(|c| c.best).collect();
		assert!(!backed.contains(&tip(1).work), "{backed:?}");
		// A peer backs one tip at a time.
		assert_eq!(sync.tip(2, &tip(4), NOW, &mut chain), Told::Synced);
		let claims = sync
			.candidates
			.iter()
			.filter(|c| c.claims[2] != NONE)
			.count();
		assert_eq!(claims, 1);
		// The one being synced isn't the place taken, though it's claimed the
		// least now: the least of the rest is.
		let sixth = chain_of(16, 6, &rules);
		let more = tip_of(&sixth, 16, work_of(&sixth, 16, &rules));
		assert_eq!(sync.tip(7, &more, NOW, &mut chain), Told::Synced);
		assert_eq!(sync.syncing(), Some(chains[5].last().unwrap().id()));
		let kept: Vec<Hash> = sync.candidates.iter().map(|c| c.id).collect();
		assert!(kept.contains(&chains[5].last().unwrap().id()));
		assert!(kept.contains(&sixth.last().unwrap().id()));
		// Tip 2 has no backer left, since peer 2 went over to tip 4.
		assert!(!kept.contains(&chains[2].last().unwrap().id()), "{kept:?}");
		assert!(kept.contains(&chains[3].last().unwrap().id()));
	}

	#[test]
	fn a_tip_told_of_while_syncing_goes_on_from_the_chain_synced() {
		let rules = easy();
		let theirs = chain_of(3_000, 1, &rules);
		let mut run = Run::new(&[genesis()], theirs.clone(), rules);
		run.anchored(0);
		// The next block's header is told of while the headers come: a chain
		// to sync later.
		let mut next = theirs.clone();
		grow(&mut next, 1, 1, &rules);
		let tip = tip_of(&next, 3_001, work_of(&next, 3_001, &rules));
		assert_eq!(run.sync.tip(1, &tip, NOW, &mut run.chain), Told::Synced);
		run.batches();
		// When synced, it's the header after ours: taken as it is.
		assert_eq!(run.chain.extended, 1);
		assert_eq!(run.chain.ours, next);
		assert_eq!(run.sync.syncing(), None);
		assert!(!run.fetch.wanted(&tip.header.id()));
		// One that isn't the next after all: whoever told of it is banned.
		let mut after = theirs.clone();
		grow(&mut after, 1, 1, &rules);
		let mut late = after[3_001];
		late.time = after[2_990].time;
		late.mix = work::work(&rules.work, 3_001, &late.work(), &late.nonce).mix;
		after[3_001] = late;
		let mut run = Run::new(&[genesis()], theirs.clone(), rules);
		run.anchored(0);
		let tip = tip_of(&after, 3_001, work_of(&after, 3_001, &rules));
		assert_eq!(run.sync.tip(6, &tip, NOW, &mut run.chain), Told::Synced);
		run.batches();
		assert_eq!(run.chain.ours, theirs);
		assert_eq!(run.chain.extended, 0);
		assert_eq!(run.sync.bans().collect::<Vec<_>>(), [6]);
	}

	#[test]
	#[should_panic(expected = "a batch at once")]
	fn a_batch_at_once_at_the_least() {
		HeaderSync::new(SIZES.peers, easy(), 0);
	}
}
