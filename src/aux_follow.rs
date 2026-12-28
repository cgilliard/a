//! Follow rules (`aux follow`, `--follow`): the subtrees of blocks' aux
//! trees a node fetches as each block comes, keeps and serves, and tells
//! its peers it follows (`FOLLOWS`). See `docs/aux-leaves.md`, "Following".
//!
//! At most [`MOST`] rules, none overlapping another: a `FOLLOWS` carries
//! them all. Those set at the prompt are kept (`follow_rules.dat`);
//! those given at startup hold for the run, over any kept one they
//! overlap.

use crate::aux_tree::Position;
use crate::error::{Code, Error};
use crate::platform;
use crate::units::parse_size;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

/// The file's name, in the data dir.
pub const FILE: &str = "follow_rules.dat";
const VERSION: u8 = 1;
const ENTRY: usize = 1 + 4 + 1 + 8 + 4;

/// The most rules a node has, and so a `FOLLOWS` carries.
pub const MOST: usize = 4;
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
	/// There are [`MOST`] already.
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

/// The node's rules.
pub struct Rules {
	path: PathBuf,
	tmp: PathBuf,
	/// Set at the prompt, and kept.
	set: Vec<Rule>,
	/// Given at startup: for the run.
	given: Vec<Rule>,
}

fn io_error(e: &io::Error) -> Error {
	Error::new(Code::UnknownIOError {
		kind: e.kind(),
		errno: e.raw_os_error(),
	})
}

impl Rules {
	/// The rules kept in `dir`, with those `given` at startup over any
	/// they overlap. Allocates: made once.
	pub fn open(dir: &Path, given: &[Rule]) -> Result<Self, Error> {
		let mut rules = Self {
			path: dir.join(FILE),
			tmp: dir.join(format!("{FILE}.tmp")),
			set: Vec::with_capacity(MOST),
			given: Vec::with_capacity(MOST),
		};
		if platform::exists(&rules.path) {
			let bytes = fs::read(&rules.path).map_err(|e| io_error(&e))?;
			rules.set = decode(&bytes).ok_or(Error::new(Code::FollowRulesCorrupt))?;
		}
		for rule in given {
			if rules.given.iter().any(|other| other.at.overlaps(rule.at))
				|| rules.given.len() == MOST
			{
				return Err(Error::new(Code::InvalidFollow));
			}
			rules.given.push(*rule);
		}
		Ok(rules)
	}

	/// The rules followed now: those given, then those set that none
	/// given overlaps, to [`MOST`].
	pub fn all(&self) -> impl Iterator<Item = &Rule> {
		let given = &self.given;
		let set = (self.set.iter()).filter(|rule| !given.iter().any(|g| g.at.overlaps(rule.at)));
		given.iter().chain(set).take(MOST)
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

	/// Follows `rule`, kept: in place of one at its position. Allocates.
	pub fn follow(&mut self, rule: Rule) -> Result<Result<(), Refusal>, Error> {
		if let Some(other) = self
			.all()
			.find(|other| other.at.overlaps(rule.at) && other.at != rule.at)
		{
			return Ok(Err(Refusal::Overlaps(other.at)));
		}
		self.given.retain(|other| other.at != rule.at);
		let full = self.all().count() == MOST;
		match self.set.iter_mut().find(|other| other.at == rule.at) {
			Some(other) => *other = rule,
			None if full => return Ok(Err(Refusal::Full)),
			None => self.set.push(rule),
		}
		self.save()?;
		Ok(Ok(()))
	}

	/// Follows the subtree at `at` no more: kept, or for the run if it was
	/// given at startup.
	pub fn unfollow(&mut self, at: Position) -> Result<Result<(), Refusal>, Error> {
		let (set, given) = (self.set.len(), self.given.len());
		self.set.retain(|rule| rule.at != at);
		self.given.retain(|rule| rule.at != at);
		if (set, given) == (self.set.len(), self.given.len()) {
			return Ok(Err(Refusal::Unknown));
		}
		if set != self.set.len() {
			self.save()?;
		}
		Ok(Ok(()))
	}

	fn save(&self) -> Result<(), Error> {
		let bytes = encode(&self.set);
		let written = platform::create(&self.tmp)
			.and_then(|mut file| file.write_all(&bytes).and_then(|()| file.sync_all()))
			.and_then(|()| platform::rename(&self.tmp, &self.path));
		written.map_err(|e| {
			let _ = fs::remove_file(&self.tmp);
			io_error(&e)
		})
	}
}

fn encode(rules: &[Rule]) -> Vec<u8> {
	let mut out = vec![VERSION, rules.len() as u8];
	for rule in rules {
		out.push(rule.at.depth);
		out.extend(rule.at.index.to_le_bytes());
		out.push(u8::from(rule.files));
		out.extend(rule.max.to_le_bytes());
		out.extend(rule.keep.to_le_bytes());
	}
	out
}

fn decode(bytes: &[u8]) -> Option<Vec<Rule>> {
	let (&[version, count], rest) = bytes.split_first_chunk::<2>()?;
	let (entries, tail) = rest.as_chunks::<ENTRY>();
	if version != VERSION
		|| !tail.is_empty()
		|| entries.len() != usize::from(count)
		|| entries.len() > MOST
	{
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
		if rules.iter().any(|other| other.at.overlaps(at))
			|| !(LEAST_MAX..=MOST_MAX).contains(&rule.max)
		{
			return None;
		}
		rules.push(rule);
	}
	Some(rules)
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
	fn rules_are_kept_and_given_ones_hold_for_the_run() {
		let dir = dir("aux-follow");
		let mut rules = Rules::open(&dir, &[]).unwrap();
		rules.follow(rule("4 0").unwrap()).unwrap().unwrap();
		rules
			.follow(rule("4 15 keep=10").unwrap())
			.unwrap()
			.unwrap();
		// The same position: in its place.
		rules
			.follow(rule("4 15 keep=20").unwrap())
			.unwrap()
			.unwrap();
		assert_eq!(rules.all().count(), 2);
		assert_eq!(
			rules.follow(rule("8 1").unwrap()).unwrap(),
			Err(Refusal::Overlaps(at(4, 0)))
		);
		rules.follow(rule("4 1").unwrap()).unwrap().unwrap();
		rules.follow(rule("4 2").unwrap()).unwrap().unwrap();
		assert_eq!(
			rules.follow(rule("4 3").unwrap()).unwrap(),
			Err(Refusal::Full)
		);
		assert_eq!(rules.unfollow(at(4, 3)).unwrap(), Err(Refusal::Unknown));
		rules.unfollow(at(4, 2)).unwrap().unwrap();
		// Kept; one given at startup over the one it overlaps, for the run.
		drop(rules);
		let given = rule("8 0 keep=5").unwrap();
		let mut rules = Rules::open(&dir, &[given]).unwrap();
		let all: Vec<Rule> = rules.all().copied().collect();
		assert_eq!(all.len(), 3);
		assert_eq!(all[0], given);
		assert_eq!(all[1].at, at(4, 15));
		assert_eq!(all[1].keep, 20);
		assert_eq!(rules.over(at(12, 0)), Some(&given));
		assert_eq!(rules.over(at(4, 9)), None);
		let follows = rules.follows();
		assert_eq!(follows[0], Some(given.follow()));
		assert_eq!(follows[3], None);
		// Unfollowing the given one: for the run, and the kept one is back.
		rules.unfollow(at(8, 0)).unwrap().unwrap();
		assert_eq!(rules.all().count(), 3);
		assert!(rules.all().any(|rule| rule.at == at(4, 0)));
		// A damaged file is said to be.
		fs::write(dir.join(FILE), [VERSION, 1, 4]).unwrap();
		assert!(Rules::open(&dir, &[]).is_err());
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn rules_given_at_startup_may_not_overlap() {
		let dir = dir("aux-follow-given");
		let two = [rule("4 0").unwrap(), rule("8 0").unwrap()];
		assert!(Rules::open(&dir, &two).is_err());
		let five: Vec<Rule> = (0..5).map(|k| rule(&format!("4 {k}")).unwrap()).collect();
		assert!(Rules::open(&dir, &five).is_err());
		fs::remove_dir_all(&dir).unwrap();
	}

	#[test]
	fn follows_are_written_and_read_and_wrong_ones_refused() {
		let follows: Follows = [
			Some(Follow {
				at: at(4, 0),
				files: true,
			}),
			Some(Follow {
				at: at(32, u32::MAX),
				files: false,
			}),
			None,
			None,
		];
		let mut body = [0; FOLLOWS_MOST];
		let len = write_follows(&follows, &mut body);
		assert_eq!(len, 1 + 2 * FOLLOW_BYTES);
		assert_eq!(read_follows(&body[..len]), Some(follows));
		assert_eq!(read_follows(&[0]), Some([None; MOST]));
		assert_eq!(read_follows(&body[..len - 1]), None);
		assert_eq!(read_follows(&[]), None);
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
