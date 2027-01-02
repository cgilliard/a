//! Follow rules (`aux follow`, `--follow`): the subtrees of blocks' aux
//! trees a node fetches as each block comes, keeps and serves, and tells
//! its peers it follows (`FOLLOWS`). See `docs/aux-leaves.md`, "Following".
//!
//! What's published spreads only if most nodes follow it, so every node follows the same
//! [`DEFAULTS`] unless it's told not to: one by one at the prompt (`unfollow`), which is
//! kept, or all of them for the run (`--no-default-follow`). An operator's rule takes
//! the place of the defaults it overlaps.
//!
//! An operator's rules are at most [`RULES`], besides those at the defaults' positions,
//! and none overlaps another: a `FOLLOWS` carries them all. Those set at the prompt are
//! kept (`follow_rules.dat`); those given at startup (`--follow`) hold for the run, over
//! any kept one they overlap.

use crate::aux_tree::Position;
use crate::error::{Code, Error};
use crate::filing::{Page, Small, io_error};
use crate::platform;
use crate::stamp::BRANCH;
use crate::units::parse_size;
use std::fs;
use std::ops::{Deref, DerefMut};
use std::path::Path;

/// The file's name, in the data dir.
pub const FILE: &str = "follow_rules.dat";
const VERSION: u8 = 1;
const ENTRY: usize = 1 + 4 + 1 + 8 + 4;

/// The operator's rules, at most, but for those at the positions of [`DEFAULTS`]; and all
/// the rules there can be.
pub const RULES: usize = 4;
pub const MOST: usize = RULES + DEFAULTS.len();
/// How many blocks after the last that names it a file's kept, by default: and how many
/// back from the tip a node that starts, or was off, looks for what its rules follow.
pub const FILES_KEEP: u32 = 100;
/// The bytes fetched for a block under a rule, if it doesn't say: the
/// reference's largest file, or about 28,000 leaves.
pub const MAX: u64 = 1 << 20;
/// What a rule's `max` may be.
pub const LEAST_MAX: u64 = 4 << 10;
pub const MOST_MAX: u64 = 1 << 30;

/// A subtree followed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rule {
	pub at: Position,
	/// The files its leaves name are fetched too.
	pub files: bool,
	/// The bytes fetched for a block under it, at most.
	pub max: u64,
	/// How many blocks after its own a block's are kept: 0 for good.
	pub keep: u32,
}

/// One for each of some rules, in order: as many as there can be, at the most.
#[derive(Clone, Copy, Debug)]
pub struct PerRule<T> {
	all: [T; MOST],
	len: usize,
}

impl<T: Copy> PerRule<T> {
	/// None. (`none` is only what's in the places that are free.)
	pub fn new(none: T) -> Self {
		Self {
			all: [none; MOST],
			len: 0,
		}
	}

	/// One more.
	pub fn push(&mut self, one: T) {
		self.all[self.len] = one;
		self.len += 1;
	}

	pub fn clear(&mut self) {
		self.len = 0;
	}
}

impl<T> Deref for PerRule<T> {
	type Target = [T];

	fn deref(&self) -> &[T] {
		&self.all[..self.len]
	}
}

impl<T> DerefMut for PerRule<T> {
	fn deref_mut(&mut self) -> &mut [T] {
		&mut self.all[..self.len]
	}
}

/// Blocks' stamps: followed so that a proof can get from the block's miner to whoever
/// sent the stamp (see `docs/stamps.md`).
const STAMPS: Rule = Rule {
	at: BRANCH,
	files: false,
	max: MAX,
	keep: crate::state::MAX_REORG as u32,
};

/// What every node follows, unless it's told otherwise: the 16 positions at [`BRANCH`]'s
/// depth, the last for stamps, and each other for files.
pub const DEFAULTS: [Rule; 16] = {
	let mut rules = [STAMPS; 16];
	let mut k = 0;
	while k < BRANCH.index {
		rules[k as usize] = Rule {
			at: Position {
				depth: BRANCH.depth,
				index: k,
			},
			files: true,
			max: MAX,
			keep: FILES_KEEP,
		};
		k += 1;
	}
	rules
};
const _: () = assert!(BRANCH.depth == 4 && BRANCH.index as usize == DEFAULTS.len() - 1);

/// Which of [`DEFAULTS`] is at `at`.
fn default_at(at: Position) -> Option<usize> {
	DEFAULTS.iter().position(|rule| rule.at == at)
}

/// What a peer says it follows (`FOLLOWS`): a subtree, and whether the
/// files too.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Follow {
	pub at: Position,
	pub files: bool,
}

/// A peer's follows: fixed slots, so nothing is allocated.
pub type Follows = [Option<Follow>; MOST];

/// Why a rule isn't had.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
	/// It overlaps the rule at this position.
	Overlaps(Position),
	/// There are [`RULES`] already.
	Full,
	/// No rule follows that position.
	Unknown,
}

impl Rule {
	/// A rule, of words: `DEPTH INDEX [files] [max=SIZE] [keep=BLOCKS]`.
	/// What's wrong, if it isn't one.
	pub fn parse<'a>(mut words: impl Iterator<Item = &'a str>) -> Result<Self, &'static str> {
		const POSITION: &str = "a position is a depth up to 32 and an index below 2^depth";
		let depth = words.next().and_then(|w| w.parse::<u8>().ok());
		let index = words.next().and_then(|w| w.parse::<u32>().ok());
		let at = depth
			.zip(index)
			.and_then(|(depth, index)| Position::new(depth, index))
			.ok_or(POSITION)?;
		let mut rule = Rule {
			at,
			files: false,
			max: MAX,
			keep: 0,
		};
		let mut keep = None;
		for word in words {
			let lower = word.to_ascii_lowercase();
			if lower == "files" {
				rule.files = true;
			} else if let Some(size) = lower.strip_prefix("max=") {
				// Sizes' units are as written: `MiB`, not `mib`.
				let size = parse_size(&word[4..]).filter(|_| !size.is_empty());
				rule.max = size
					.filter(|size| (LEAST_MAX..=MOST_MAX).contains(size))
					.ok_or("max is a size from 4K to 1G: 1MiB, 2M, 65536")?;
			} else if let Some(blocks) = lower.strip_prefix("keep=") {
				keep = Some(
					blocks
						.parse::<u32>()
						.map_err(|_| "keep is a count of blocks, 0 for good")?,
				);
			} else {
				return Err("what follows the position is files, max=SIZE or keep=BLOCKS");
			}
		}
		match (rule.files, keep) {
			(true, None) => Err("following files needs a keep: keep=BLOCKS, 0 for good"),
			(_, keep) => {
				rule.keep = keep.unwrap_or(0);
				Ok(rule)
			}
		}
	}

	/// The same, as given at startup: a default's position with nothing after it is that
	/// default.
	pub fn given<'a>(words: impl Iterator<Item = &'a str> + Clone) -> Result<Self, &'static str> {
		let bare = words.clone().count() == 2;
		let rule = Self::parse(words)?;
		let default = default_at(rule.at).filter(|_| bare);
		Ok(default.map_or(rule, |which| DEFAULTS[which]))
	}

	/// How many blocks back from the tip are looked at for it, as it's made, the node
	/// starts, or was off: those from before are for `aux get`. But a block's stamps are
	/// looked for as far back as they're kept.
	pub fn back(&self) -> u32 {
		let most = match self.at == BRANCH {
			true => STAMPS.keep,
			false => FILES_KEEP,
		};
		match self.keep {
			0 => most,
			keep => keep.min(most),
		}
	}

	/// The height a block at `height`'s leaves are kept to.
	pub fn until(&self, height: u32) -> u32 {
		match self.keep {
			0 => crate::aux_kept::FOREVER,
			keep => height
				.saturating_add(keep)
				.min(crate::aux_kept::FOREVER - 1),
		}
	}

	pub fn follow(&self) -> Follow {
		Follow {
			at: self.at,
			files: self.files,
		}
	}
}

/// Whether no two of `rules` overlap, and at most [`RULES`] of them aren't at the
/// positions of [`DEFAULTS`].
pub fn can_be_had(rules: &[Rule]) -> bool {
	let apart = |(k, rule): (usize, &Rule)| !rules[..k].iter().any(|r| r.at.overlaps(rule.at));
	count_own(rules) <= RULES && rules.iter().enumerate().all(apart)
}

/// How many of `rules` aren't at the position of a default.
fn count_own(rules: &[Rule]) -> usize {
	(rules.iter())
		.filter(|rule| default_at(rule.at).is_none())
		.count()
}

/// The node's rules.
pub struct Rules {
	page: Page,
	/// Set at the prompt, and kept.
	set: Vec<Rule>,
	/// Given at startup: for the run.
	given: Vec<Rule>,
	/// Those of [`DEFAULTS`] stopped at the prompt, a bit for each, the first the lowest:
	/// kept.
	stopped: u16,
	/// Whether the rest of them are followed, in this run.
	defaults: bool,
	/// What's followed, of all that: the operator's, and how many; then the defaults.
	all: Vec<Rule>,
	own: usize,
}

impl Rules {
	/// The rules kept in `dir`, with those `given` at startup over any
	/// they overlap, and the defaults if `defaults`. Allocates: made once.
	pub fn open(dir: &Path, given: &[Rule], defaults: bool) -> Result<Self, Error> {
		if !can_be_had(given) {
			return Err(Error::new(Code::InvalidFollow));
		}
		let mut rules = Self {
			page: Page::new(&dir.join(FILE)),
			set: Vec::with_capacity(MOST),
			given: given.to_vec(),
			stopped: 0,
			defaults,
			all: Vec::with_capacity(MOST),
			own: 0,
		};
		let path = dir.join(FILE);
		if platform::exists(&path) {
			let bytes = fs::read(&path).map_err(|e| io_error(&e))?;
			(rules.set, rules.stopped) =
				decode(&bytes).ok_or(Error::new(Code::FollowRulesCorrupt))?;
		}
		rules.sort_out();
		Ok(rules)
	}

	/// What's followed: those given, then those set that none given overlaps, to
	/// [`RULES`]; then the defaults that none of those does.
	fn sort_out(&mut self) {
		let all = &mut self.all;
		all.clear();
		all.extend(&self.given);
		for rule in &self.set {
			let fits = default_at(rule.at).is_some() || count_own(all) < RULES;
			if fits && !all.iter().any(|other| other.at.overlaps(rule.at)) {
				all.push(*rule);
			}
		}
		self.own = all.len();
		for (k, rule) in DEFAULTS.iter().enumerate() {
			let on = self.defaults && self.stopped & 1 << k == 0;
			if on && !all[..self.own].iter().any(|own| own.at.overlaps(rule.at)) {
				all.push(*rule);
			}
		}
	}

	/// The rules followed now, the operator's first.
	pub fn all(&self) -> std::slice::Iter<'_, Rule> {
		self.all.iter()
	}

	/// Those of them that are the operator's, and those that are so by default.
	pub fn own(&self) -> &[Rule] {
		&self.all[..self.own]
	}

	pub fn by_default(&self) -> &[Rule] {
		&self.all[self.own..]
	}

	/// The defaults that aren't followed as they were stopped at the prompt; and whether
	/// none is, in this run.
	pub fn stopped(&self) -> impl Iterator<Item = &'static Rule> {
		let stopped = DEFAULTS.iter().enumerate();
		let stopped = stopped.filter(|(k, _)| self.defaults && self.stopped & 1 << k != 0);
		(stopped.map(|(_, rule)| rule))
			.filter(|rule| !self.own().iter().any(|own| own.at.overlaps(rule.at)))
	}

	pub fn has_no_defaults(&self) -> bool {
		!self.defaults
	}

	/// The rule whose subtree overlaps `at`, if one does.
	pub fn over(&self, at: Position) -> Option<&Rule> {
		self.all().find(|rule| rule.at.overlaps(at))
	}

	/// What a `FOLLOWS` of ours carries.
	pub fn follows(&self) -> Follows {
		let mut follows = [None; MOST];
		for (slot, rule) in follows.iter_mut().zip(self.all()) {
			*slot = Some(rule.follow());
		}
		follows
	}

	/// The rules changed by `f`, and kept; or as they were, if it refuses.
	fn change(&mut self, f: impl FnOnce(&mut Self) -> Result<(), Refusal>) -> Result<(), Refusal> {
		let before = (self.set.clone(), self.given.clone(), self.stopped);
		let done = f(self);
		if done.is_err() {
			(self.set, self.given, self.stopped) = before;
		} else if (&self.set, self.stopped) != (&before.0, before.2) {
			self.page.change();
		}
		self.sort_out();
		done
	}

	/// Follows `rule`, kept: in place of one at its position, and of the defaults it
	/// overlaps. Allocates.
	pub fn follow(&mut self, rule: Rule) -> Result<(), Refusal> {
		// (One kept that isn't followed in this run too: they're kept together.)
		let mut own = self.given.iter().chain(&self.set);
		if let Some(other) = own.find(|own| own.at.overlaps(rule.at) && own.at != rule.at) {
			return Err(Refusal::Overlaps(other.at));
		}
		self.change(|rules| {
			rules.given.retain(|other| other.at != rule.at);
			rules.set.retain(|other| other.at != rule.at);
			rules.sort_out();
			let others = count_own(rules.own()).max(count_own(&rules.set));
			if default_at(rule.at).is_none() && others == RULES {
				return Err(Refusal::Full);
			}
			// (In the place of a default that was stopped, it's followed: the operator's
			// come first.)
			rules.set.push(rule);
			Ok(())
		})
	}

	/// Follows the subtree at `at` no more: kept, or for the run if it was
	/// given at startup.
	pub fn unfollow(&mut self, at: Position) -> Result<(), Refusal> {
		self.change(|rules| {
			let is_here = |rule: &Rule| rule.at == at;
			let (given, set) = (&rules.given, &rules.set);
			if !given.iter().chain(set).chain(&rules.all).any(is_here) {
				return Err(Refusal::Unknown);
			}
			rules.set.retain(|rule| !is_here(rule));
			rules.given.retain(|rule| !is_here(rule));
			if let Some(which) = default_at(at) {
				rules.stopped |= 1 << which;
			}
			Ok(())
		})
	}
}

impl Small for Rules {
	fn page(&self) -> &Page {
		&self.page
	}

	fn page_mut(&mut self) -> &mut Page {
		&mut self.page
	}

	fn write_out(&mut self, out: &mut Vec<u8>) {
		encode(&self.set, self.stopped, out);
	}
}

fn encode(rules: &[Rule], stopped: u16, out: &mut Vec<u8>) {
	let [low, high] = stopped.to_le_bytes();
	out.extend([VERSION, low, high, rules.len() as u8]);
	for rule in rules {
		out.push(rule.at.depth);
		out.extend(rule.at.index.to_le_bytes());
		out.push(u8::from(rule.files));
		out.extend(rule.max.to_le_bytes());
		out.extend(rule.keep.to_le_bytes());
	}
}

/// The rules kept, and which defaults are stopped.
fn decode(bytes: &[u8]) -> Option<(Vec<Rule>, u16)> {
	let [VERSION, low, high, count, ref rest @ ..] = *bytes else {
		return None;
	};
	let (entries, tail) = rest.as_chunks::<ENTRY>();
	if !tail.is_empty() || entries.len() != usize::from(count) || entries.len() > MOST {
		return None;
	}
	let mut rules: Vec<Rule> = Vec::with_capacity(MOST);
	for entry in entries {
		let at = Position::new(entry[0], u32::from_le_bytes(entry[1..5].try_into().ok()?))?;
		let rule = Rule {
			at,
			files: match entry[5] {
				0 => false,
				1 => true,
				_ => return None,
			},
			max: u64::from_le_bytes(entry[6..14].try_into().ok()?),
			keep: u32::from_le_bytes(entry[14..18].try_into().ok()?),
		};
		if !(LEAST_MAX..=MOST_MAX).contains(&rule.max) {
			return None;
		}
		rules.push(rule);
	}
	if !can_be_had(&rules) {
		return None;
	}
	Some((rules, u16::from_le_bytes([low, high])))
}

/// A `FOLLOWS`' body: a count, then for each a depth (1), an index (4,
/// little-endian) and whether files (1).
pub const FOLLOW_BYTES: usize = 6;
pub const FOLLOWS_MOST: usize = 1 + MOST * FOLLOW_BYTES;

/// `follows` as a `FOLLOWS`' body, into `out`: its length.
pub fn write_follows(follows: &Follows, out: &mut [u8]) -> usize {
	let mut len = 1;
	let mut count = 0;
	for follow in follows.iter().flatten() {
		out[len] = follow.at.depth;
		out[len + 1..len + 5].copy_from_slice(&follow.at.index.to_le_bytes());
		out[len + 5] = u8::from(follow.files);
		len += FOLLOW_BYTES;
		count += 1;
	}
	out[0] = count;
	len
}

/// The follows a `FOLLOWS`' body says: `None` if it isn't one (more than
/// [`MOST`], overlapping, or bytes over).
pub fn read_follows(body: &[u8]) -> Option<Follows> {
	let (&count, rest) = body.split_first()?;
	let (entries, tail) = rest.as_chunks::<FOLLOW_BYTES>();
	if !tail.is_empty() || entries.len() != usize::from(count) || entries.len() > MOST {
		return None;
	}
	let mut follows: Follows = [None; MOST];
	for (k, entry) in entries.iter().enumerate() {
		let at = Position::new(entry[0], u32::from_le_bytes(entry[1..5].try_into().ok()?))?;
		let files = match entry[5] {
			0 => false,
			1 => true,
			_ => return None,
		};
		if follows[..k]
			.iter()
			.flatten()
			.any(|other| other.at.overlaps(at))
		{
			return None;
		}
		follows[k] = Some(Follow { at, files });
	}
	Some(follows)
}

#[cfg(test)]
mod tests {
	use super::*;
	use std::path::PathBuf;

	fn encoded(rules: &[Rule], stopped: u16) -> Vec<u8> {
		let mut out = Vec::new();
		encode(rules, stopped, &mut out);
		out
	}

	fn dir(name: &str) -> PathBuf {
		let dir = std::env::temp_dir().join(format!("tabminer-{name}-{}", std::process::id()));
		let _ = fs::remove_dir_all(&dir);
		fs::create_dir_all(&dir).unwrap();
		dir
	}

	fn rule(text: &str) -> Result<Rule, &'static str> {
		Rule::parse(text.split_whitespace())
	}

	fn at(depth: u8, index: u32) -> Position {
		Position::new(depth, index).unwrap()
	}

	#[test]
	fn a_rule_is_read_with_its_defaults_and_files_need_a_keep() {
		let plain = rule("4 15").unwrap();
		assert_eq!(
			plain,
			Rule {
				at: at(4, 15),
				files: false,
				max: MAX,
				keep: 0
			}
		);
		let full = rule("4 0 files max=2MiB keep=1008").unwrap();
		assert_eq!((full.files, full.max, full.keep), (true, 2 << 20, 1008));
		assert_eq!(full.until(10), 1018);
		assert_eq!(plain.until(10), crate::aux_kept::FOREVER);
		assert!(rule("4 0 files").is_err());
		assert!(rule("4 0 files keep=0").is_ok());
		assert!(rule("4 16").is_err());
		assert!(rule("33 0").is_err());
		assert!(rule("4").is_err());
		assert!(rule("4 0 max=1K").is_err());
		assert!(rule("4 0 max=2G").is_err());
		assert!(rule("4 0 keep=-1").is_err());
		assert!(rule("4 0 often").is_err());
	}

	#[test]
	fn a_defaults_position_alone_is_the_default_at_startup() {
		let given = |text: &str| Rule::given(text.split(':')).unwrap();
		for (k, default) in DEFAULTS.iter().enumerate() {
			assert_eq!(given(&format!("4:{k}")), *default);
			assert_eq!((default.at, default.max), (at(4, k as u32), 1 << 20));
			let (files, keep) = if k < 15 { (true, 100) } else { (false, 1008) };
			assert_eq!((default.files, default.keep), (files, keep));
			assert_eq!(default.back(), keep);
		}
		// With anything after it, or anywhere else, it's as it says.
		for text in ["4:0:keep=7", "4:0:files:keep=7", "4:3:max=2M", "3:3", "5:0"] {
			assert_eq!(given(text), Rule::parse(text.split(':')).unwrap());
		}
		assert!(Rule::given("4:0:files".split(':')).is_err());
		assert!(Rule::given("4".split(':')).is_err());
		assert!(Rule::given("4:16".split(':')).is_err());
		// How far back they're looked for: no further than they're kept.
		for (text, back) in [("3:3", 100), ("3:3:keep=7", 7), ("3:3:keep=500", 100)] {
			assert_eq!(given(text).back(), back);
		}
		for (text, back) in [("4:15:keep=0", 1008), ("4:15:keep=7", 7)] {
			assert_eq!(given(text).back(), back);
		}
	}

	/// The positions of `rules`, and how many of them, the first, are the operator's.
	fn ats(rules: &Rules) -> (Vec<Position>, usize) {
		(rules.all().map(|rule| rule.at).collect(), rules.own().len())
	}

	/// `own`, then the defaults but for those at `less`.
	fn with_defaults(own: &[Position], less: &[u32]) -> (Vec<Position>, usize) {
		let others = (0..16).filter(|k| !less.contains(k)).map(|k| at(4, k));
		(own.iter().copied().chain(others).collect(), own.len())
	}

	#[test]
	fn the_defaults_are_followed_until_the_operator_says_not_to() {
		let dir = dir("aux-follow-defaults");
		let open = |given: &[Rule], defaults| Rules::open(&dir, given, defaults).unwrap();
		let mut rules = open(&[], true);
		assert_eq!(rules.all().copied().collect::<Vec<_>>(), DEFAULTS);
		assert_eq!(rules.by_default(), DEFAULTS);
		assert_eq!(rules.follows(), {
			let mut all = [None; MOST];
			for (follow, rule) in all.iter_mut().zip(&DEFAULTS) {
				*follow = Some(rule.follow());
			}
			all
		});
		// One of the operator's in the place of one, or of two; then it's gone, and with one
		// at its own place that's too.
		let own = rule("4 15 keep=20").unwrap();
		rules.follow(own).unwrap();
		assert_eq!(ats(&rules), with_defaults(&[at(4, 15)], &[15]));
		assert_eq!(rules.own(), [own]);
		rules.follow(rule("3 3").unwrap()).unwrap();
		let both = [at(4, 15), at(3, 3)];
		assert_eq!(ats(&rules), with_defaults(&both, &[6, 7, 15]));
		rules.unfollow(at(3, 3)).unwrap();
		rules.unfollow(at(4, 15)).unwrap();
		assert_eq!(ats(&rules), with_defaults(&[], &[15]));
		rules.save().unwrap();
		assert!(!rules.page().is_changed());
		for none in [at(4, 15), at(3, 3), at(5, 0), at(0, 0)] {
			assert_eq!(rules.unfollow(none), Err(Refusal::Unknown));
		}
		// Kept over a restart.
		rules.unfollow(at(4, 0)).unwrap();
		assert!(rules.page().is_changed());
		rules.unfollow(at(4, 9)).unwrap();
		rules.follow(rule("6 9").unwrap()).unwrap();
		rules.save().unwrap();
		let mut rules = open(&[], true);
		let less = [0, 2, 9, 15];
		assert_eq!(ats(&rules), with_defaults(&[at(6, 9)], &less));
		let stopped = |rules: &Rules| rules.stopped().map(|r| r.at.index).collect::<Vec<_>>();
		assert_eq!(stopped(&rules), [0, 9, 15]);
		// (One that wouldn't be followed anyway isn't among those.)
		rules.follow(rule("5 1").unwrap()).unwrap();
		assert_eq!(stopped(&rules), [9, 15]);
		rules.unfollow(at(5, 1)).unwrap();
		// Followed again.
		rules.follow(DEFAULTS[15]).unwrap();
		rules.follow(rule("4 9").unwrap()).unwrap();
		rules.unfollow(at(6, 9)).unwrap();
		rules.save().unwrap();
		let own = [at(4, 15), at(4, 9)];
		assert_eq!(ats(&open(&[], true)), with_defaults(&own, &[0, 9, 15]));
		// None of them for a run: what was asked for at the prompt is followed still, and
		// what's given.
		let none = open(&[], false);
		assert_eq!(ats(&none), (own.to_vec(), 2));
		assert!(none.has_no_defaults() && !rules.has_no_defaults());
		assert_eq!(stopped(&none), []);
		let given = [rule("4 2").unwrap(), rule("4 0").unwrap()];
		let some = open(&given, false);
		assert_eq!(ats(&some).0, [at(4, 2), at(4, 0), at(4, 15), at(4, 9)]);
		// Given, one over or under it takes its place for the run.
		for (other, less) in [
			("0 0", (0..16).collect()),
			("8 241", vec![0, 9, 15]),
			("3 2", vec![0, 4, 5, 9, 15]),
		] {
			let given = open(&[rule(other).unwrap()], true);
			let least = given.own()[0].at;
			let set = own.iter().filter(|own| !own.overlaps(least)).copied();
			let own: Vec<Position> = [least].into_iter().chain(set).collect();
			assert_eq!(ats(&given), with_defaults(&own, &less), "{other}");
		}
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn rules_are_kept_and_given_ones_hold_for_the_run() {
		let dir = dir("aux-follow");
		let open = |given: &[Rule]| Rules::open(&dir, given, false).unwrap();
		let mut rules = open(&[]);
		assert_eq!(rules.all().count(), 0);
		rules.follow(rule("5 0").unwrap()).unwrap();
		rules.follow(rule("4 15 keep=10").unwrap()).unwrap();
		// The same position: in its place.
		rules.follow(rule("4 15 keep=20").unwrap()).unwrap();
		assert_eq!(rules.all().count(), 2);
		for over in ["8 1", "4 0", "0 0"] {
			assert!(matches!(
				rules.follow(rule(over).unwrap()),
				Err(Refusal::Overlaps(_))
			));
		}
		// Four, besides the defaults'.
		for k in 1..4 {
			(rules.follow(rule(&format!("5 {k}")).unwrap())).unwrap();
		}
		assert_eq!(rules.follow(rule("5 4").unwrap()), Err(Refusal::Full));
		(rules.follow(rule("5 3 keep=9").unwrap())).unwrap();
		for k in 2..16 {
			(rules.follow(rule(&format!("4 {k} keep=20")).unwrap())).unwrap();
		}
		assert_eq!(rules.all().count(), 4 + 14);
		assert_eq!(rules.unfollow(at(5, 4)), Err(Refusal::Unknown));
		for k in 2..4 {
			rules.unfollow(at(5, k)).unwrap();
		}
		for k in 2..15 {
			rules.unfollow(at(4, k)).unwrap();
		}
		// Kept; one given at startup over the one it overlaps, for the run.
		assert!(rules.page().is_changed());
		rules.save().unwrap();
		// (What's refused, or was so already, is nothing to write.)
		assert_eq!(rules.unfollow(at(5, 4)), Err(Refusal::Unknown));
		rules.follow(rule("4 15 keep=20").unwrap()).unwrap();
		assert!(!rules.page().is_changed());
		drop(rules);
		let given = rule("8 0 keep=5").unwrap();
		let mut rules = open(&[given]);
		let all: Vec<Rule> = rules.all().copied().collect();
		assert_eq!(all.len(), 3);
		assert_eq!(all[0], given);
		assert_eq!(all[1].at, at(5, 1));
		assert_eq!((all[2].at, all[2].keep), (at(4, 15), 20));
		assert_eq!(rules.over(at(12, 0)), Some(&given));
		assert_eq!(rules.over(at(4, 9)), None);
		let follows = rules.follows();
		assert_eq!(follows[0], Some(given.follow()));
		assert_eq!(follows[3], None);
		// One beside the given one, but not beside the kept one that gives way to it: the
		// two can't be kept together.
		let hidden = Err(Refusal::Overlaps(at(5, 0)));
		assert_eq!(rules.follow(rule("8 1").unwrap()), hidden);
		// Nor more than four, for those given.
		for k in 4..6 {
			(rules.follow(rule(&format!("5 {k}")).unwrap())).unwrap();
		}
		assert_eq!(rules.follow(rule("5 6").unwrap()), Err(Refusal::Full));
		rules.save().unwrap();
		let all = ats(&open(&[])).0;
		assert_eq!(all, [at(5, 0), at(5, 1), at(4, 15), at(5, 4), at(5, 5)]);
		// Nor are more than four kept, if some aren't followed in this run.
		let mut hiding = open(&[rule("3 0").unwrap()]);
		assert_eq!(ats(&hiding).0, [at(3, 0), at(4, 15), at(5, 4), at(5, 5)]);
		assert_eq!(hiding.follow(rule("5 6").unwrap()), Err(Refusal::Full));
		// (What's given leaves room for fewer of those kept.)
		let more: Vec<Rule> = (8..11).map(|k| rule(&format!("5 {k}")).unwrap()).collect();
		let all = ats(&open(&more)).0;
		assert_eq!(all[3..], [at(5, 0), at(4, 15)]);
		// Unfollowing the given one: for the run, and the kept one is back.
		rules.unfollow(at(8, 0)).unwrap();
		assert_eq!(rules.all().count(), 5);
		assert!(rules.all().any(|rule| rule.at == at(5, 0)));
		// A damaged file is said to be.
		fs::write(dir.join(FILE), [VERSION, 1, 0, 4]).unwrap();
		assert!(Rules::open(&dir, &[], true).is_err());
		fs::remove_dir_all(&dir).unwrap();
	}

	/// A file that isn't our rules, or can't be read, stops the node: it
	/// would go on without them.
	#[test]
	fn a_file_that_isnt_our_rules_is_refused() {
		let rules = ["4 0 files keep=3", "8 32"].map(|text| rule(text).unwrap());
		let good = encoded(&rules, 0x8001);
		assert_eq!(decode(&good), Some((rules.to_vec(), 0x8001)));
		for len in 0..good.len() {
			assert!(decode(&good[..len]).is_none(), "{len}");
		}
		// The version, the count; and of the first rule, its depth, whether files, and the
		// least max there is.
		for (at, byte) in [(0, 9), (3, 1), (4, 33), (4, 0), (9, 2), (12, 0)] {
			let mut bad = good.clone();
			bad[at] = byte;
			assert!(decode(&bad).is_none(), "{at}");
		}
		let dir = dir("aux-follow-damaged");
		let code = || {
			let opened = Rules::open(&dir, &[], true);
			opened.err().unwrap().code().clone()
		};
		fs::write(dir.join(FILE), &good[1..]).unwrap();
		assert_eq!(code(), Code::FollowRulesCorrupt);
		fs::remove_file(dir.join(FILE)).unwrap();
		fs::create_dir(dir.join(FILE)).unwrap();
		assert!(matches!(code(), Code::UnknownIOError { .. }));
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn rules_given_at_startup_may_not_overlap() {
		let dir = dir("aux-follow-given");
		let is_taken = |rules: &[Rule]| Rules::open(&dir, rules, true).is_ok();
		assert!(!is_taken(&[rule("4 0").unwrap(), rule("8 0").unwrap()]));
		let at_depth = |depth: u8, many: u32| -> Vec<Rule> {
			let rules = (0..many).map(|k| rule(&format!("{depth} {k}")).unwrap());
			rules.collect()
		};
		assert!(!is_taken(&at_depth(6, 5)));
		// Those at the defaults' places are besides.
		let mut all = at_depth(6, 4);
		all.extend(&at_depth(4, 16)[1..]);
		assert!(is_taken(&all));
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn follows_are_written_and_read_and_wrong_ones_refused() {
		let mut follows: Follows = [None; MOST];
		for (follow, (at, files)) in follows
			.iter_mut()
			.zip([(at(4, 0), true), (at(32, u32::MAX), false)])
		{
			*follow = Some(Follow { at, files });
		}
		let mut body = [0; FOLLOWS_MOST];
		let len = write_follows(&follows, &mut body);
		assert_eq!(len, 1 + 2 * FOLLOW_BYTES);
		assert_eq!(read_follows(&body[..len]), Some(follows));
		assert_eq!(read_follows(&[0]), Some([None; MOST]));
		assert_eq!(read_follows(&body[..len - 1]), None);
		assert_eq!(read_follows(&[]), None);
		// As many as there can be, and one more.
		let mut full: Follows = [None; MOST];
		for (k, follow) in full.iter_mut().enumerate() {
			let at = at(8, k as u32);
			*follow = Some(Follow { at, files: true });
		}
		let mut all = [0; FOLLOWS_MOST + FOLLOW_BYTES];
		assert_eq!(write_follows(&full, &mut all), FOLLOWS_MOST);
		assert_eq!(read_follows(&all[..FOLLOWS_MOST]), Some(full));
		(all[0], all[FOLLOWS_MOST]) = (MOST as u8 + 1, 9);
		assert_eq!(read_follows(&all), None);
		// Overlapping, or a flag that isn't one, or a position that isn't.
		let mut bad = body;
		bad[7] = 8;
		bad[8..12].copy_from_slice(&0u32.to_le_bytes());
		assert_eq!(read_follows(&bad[..len]), None);
		let mut bad = body;
		bad[6] = 2;
		assert_eq!(read_follows(&bad[..len]), None);
		let mut bad = body;
		bad[1] = 2;
		bad[2] = 4;
		assert_eq!(read_follows(&bad[..len]), None);
	}
}
