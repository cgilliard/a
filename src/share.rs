//! The prompt's commands for what aux leaves are for (see
//! `docs/aux-leaves.md`): files shared at a position (`publish`, `follow`,
//! `show`), and timestamps (`stamp`, `verify`). `aux` and `file` are the
//! parts these are made of ([`crate::aux_console`]).

use crate::aux_console::{self, block, file_place, hex, place, position, rule_text};
use crate::aux_file::Why as FileWhy;
use crate::aux_follow::Rule;
use crate::aux_kept::Why;
use crate::aux_own::{self, Kind, Own, Place, Which};
use crate::aux_tree::Position;
use crate::console::Reply;
use crate::domain::Hash;
use crate::keeper::Keeper;
use crate::logger::UtcTime;
use crate::mining::Hex;
use crate::page_file::Disk;
use crate::stamp::{self, BRANCH, Stamp};
use std::fmt::Write as _;
use std::path::Path;
use std::time::{Duration, UNIX_EPOCH};

/// The blocks back from the tip `show` and `publish` count.
const LAST: u32 = 100;
/// The blocks a followed file is kept, unless told.
const KEEP: &str = "keep=100";

const NO_AUX: &str = "This node keeps no aux leaves";
const NOT_MINING: &str = "This node doesn't mine";

/// `line` after its first `n` words: a path, spaces and all.
pub(crate) fn after(line: &str, n: usize) -> &str {
	let mut rest = line.trim();
	for _ in 0..n {
		let end = rest.find(char::is_whitespace).unwrap_or(rest.len());
		rest = rest[end..].trim_start();
	}
	rest
}

/// Whether `command` is one of these.
pub fn is_command(command: &str) -> bool {
	[
		"publish",
		"published",
		"unpublish",
		"follow",
		"unfollow",
		"show",
		"stamp",
		"stamped",
		"verify",
	]
	.contains(&command)
}

/// The answer to `line`, whose first word is `command`, one of these.
/// Allocates.
pub fn answer<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	command: &str,
	line: &str,
) -> Reply {
	if keeper.aux().is_none() {
		return Reply::Text(String::from(NO_AUX));
	}
	let words: Vec<&str> = line.split_whitespace().skip(1).collect();
	let said = match (command, &words[..]) {
		("publish", []) => published(keeper),
		("publish", [depth, index, _, ..]) => {
			match position(depth, index).and_then(|at| may_publish(keeper, at)) {
				Ok(()) => {
					return Reply::Import {
						dir: keeper.aux().expect("kept").files.dir().to_path_buf(),
						path: after(line, 3).to_string(),
						then: format!("published {depth} {index}"),
					};
				}
				Err(said) => Err(said),
			}
		}
		("publish", _) => Err(String::from("publish DEPTH INDEX PATH")),
		// The prompt's: the file's here now.
		("published", [depth, index, hash]) => position(depth, index)
			.and_then(|at| Ok((at, hex(hash).ok_or("not a hash")?)))
			.and_then(|(at, hash)| publish(keeper, at, &hash)),
		("unpublish", [depth, index]) => {
			position(depth, index).and_then(|at| unpublish(keeper, at))
		}
		("unpublish", _) => Err(String::from("unpublish DEPTH INDEX")),
		("follow", []) => Ok(following(keeper)),
		("follow", rule) => follow(keeper, rule),
		("unfollow", [depth, index]) => {
			position(depth, index).and_then(|at| aux_console::unfollow_rule(keeper, at))
		}
		("unfollow", _) => Err(String::from("unfollow DEPTH INDEX")),
		("show", [depth, index]) => position(depth, index).and_then(|at| show(keeper, at)),
		("show", _) => Err(String::from("show DEPTH INDEX")),
		("stamp", []) => Ok(stamps(keeper)),
		("stamp", _) => match to_stamp(keeper, after(line, 1)) {
			Ok(reply) => return reply,
			Err(said) => Err(said),
		},
		// The prompt's: the document's hash, and where it is.
		("stamped", [hash, _, ..]) => hex(hash)
			.ok_or(String::from("not a hash"))
			.and_then(|hash| stamp(keeper, &hash, Some(after(line, 2)))),
		("verify", [_, ..]) => {
			return Reply::Verify {
				path: after(line, 1).to_string(),
				stamps: keeper.aux().expect("kept").stamps.dir().to_path_buf(),
			};
		}
		("verify", _) => Err(String::from("verify PATH")),
		_ => Err(format!("There's no command '{command}' like that")),
	};
	Reply::Text(said.unwrap_or_else(|said| said))
}

/// Whether a file can be published at `at`; or why not.
fn may_publish<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &Keeper<D, P>,
	at: Position,
) -> Result<(), String> {
	if at.overlaps(BRANCH) {
		return Err(format!(
			"{} is where stamps go, or on the way there: publish elsewhere",
			place(BRANCH)
		));
	}
	(keeper.aux().expect("kept").mine)
		.may_publish(at)
		.map_err(aux_console::refusal_text)
}

fn publish<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	at: Position,
	hash: &Hash,
) -> Result<String, String> {
	may_publish(keeper, at)?;
	let files = &mut keeper.aux_mut().expect("kept").files;
	files
		.adopt(hash, FileWhy::Ours, 0)
		.map_err(|e| format!("The file couldn't be held: {e}"))?;
	let len = files.get(hash).map_or(0, |held| held.len);
	let was = (keeper
		.aux_mine(|mine| mine.publish(at, *hash))
		.expect("kept"))
	.map_err(|e| format!("The file of our leaves couldn't be written: {e}"))?
	.map_err(aux_console::refusal_text)?;
	let mut said = format!(
		"Publishing {} ({len} bytes) at {}: our blocks name it from the next one made",
		Hex(hash),
		place(at)
	);
	if was.is_some_and(|was| was != *hash) {
		said.push_str(", in place of the one before");
	}
	if !keeper.aux().expect("kept").mines {
		let _ = write!(
			said,
			"\n{NOT_MINING}, so no block of ours will name it: it's held and served, for when a miner's do"
		);
	}
	Ok(said)
}

fn unpublish<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	at: Position,
) -> Result<String, String> {
	let mine = &keeper.aux().expect("kept").mine;
	if !(mine.leaves().iter()).any(|own| own.kind == Kind::Standing && own.place == Place::At(at)) {
		return Err(format!("Nothing's published at {}", place(at)));
	}
	(keeper
		.aux_mine(|mine| mine.remove(Which::At(at)))
		.expect("kept"))
	.map_err(|e| format!("The file of our leaves couldn't be written: {e}"))?
	.map_err(aux_console::refusal_text)?;
	Ok(format!(
		"No longer publishing at {}: the file is served for {} blocks yet",
		place(at),
		crate::state::MAX_REORG
	))
}

/// What we publish, and which of our last blocks named each: so it's seen
/// if they don't.
fn published<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
) -> Result<String, String> {
	let from = (keeper.tip().height + 1).saturating_sub(LAST);
	let mut ours = Vec::new();
	for one in keeper.aux().expect("kept").kept.held() {
		if one.is(Why::Mined)
			&& one.height >= from
			&& block(keeper, one.height).is_ok_and(|(id, _)| id == one.id)
		{
			let kept = &mut keeper.aux_mut().expect("kept").kept;
			let leaves = (kept.leaves(&one.id)).map_err(unreadable)?;
			ours.push((one.height, leaves));
		}
	}
	let aux = keeper.aux().expect("kept");
	let mut said = Vec::new();
	for own in aux.mine.leaves() {
		let (Kind::Standing, Place::At(at)) = (own.kind, own.place) else {
			continue;
		};
		let named = |leaves: &[crate::aux_tree::Leaf]| {
			(leaves.iter()).any(|leaf| leaf.at == at && leaf.value == own.value)
		};
		let named: Vec<u32> = (ours.iter())
			.filter(|(_, leaves)| named(leaves))
			.map(|(height, _)| *height)
			.collect();
		let blocks = match named.last() {
			None => String::from("in no block of ours yet"),
			Some(last) => format!(
				"in {} of the last {LAST} blocks, the latest {last}",
				named.len()
			),
		};
		let off = if own.on { "" } else { "off; " };
		said.push(format!(
			"{} {}: {off}{blocks}; {}",
			place(at),
			Hex(&own.value),
			file_place(&aux.files, &own.value)
		));
	}
	if said.is_empty() {
		said.push(String::from(
			"Nothing's published: publish DEPTH INDEX PATH",
		));
	}
	if !aux.mines {
		said.push(format!("{NOT_MINING}, so no block of ours names a file"));
	}
	Ok(said.join("\n"))
}

fn unreadable(e: crate::error::Error) -> String {
	format!("The held leaves couldn't be read: {e}")
}

fn following<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(keeper: &Keeper<D, P>) -> String {
	let rules: Vec<String> = (keeper.aux().expect("kept").rules.all())
		.map(rule_text)
		.collect();
	match rules.is_empty() {
		true => String::from("Following nothing: follow DEPTH INDEX [keep=BLOCKS] [max=SIZE]"),
		false => format!("Following:\n{}", rules.join("\n")),
	}
}

fn follow<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	words: &[&str],
) -> Result<String, String> {
	let mut words = words.to_vec();
	if !(words.iter()).any(|word| word.to_ascii_lowercase().starts_with("keep=")) {
		words.push(KEEP);
	}
	if !(words.iter()).any(|word| word.eq_ignore_ascii_case("files")) {
		words.push("files");
	}
	let rule = Rule::parse(words.into_iter())
		.map_err(|why| format!("follow DEPTH INDEX [keep=BLOCKS] [max=SIZE]: {why}"))?;
	if rule.at.overlaps(BRANCH) {
		return Err(format!(
			"{} is where stamps go, which name no files",
			place(BRANCH)
		));
	}
	let said = aux_console::follow_rule(keeper, rule)?;
	Ok(format!(
		"{said}\n'show {} {}' says what's there",
		rule.at.depth, rule.at.index
	))
}

/// What the last blocks name at or under `at`: each file, how many name it,
/// and where it is. It counts and no more: which of them to go by is for
/// whatever reads the file. Allocates.
fn show<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	at: Position,
) -> Result<String, String> {
	struct Named {
		at: Position,
		value: Hash,
		blocks: u32,
		last: u32,
	}
	let tip = keeper.tip().height;
	if tip == 0 {
		return Ok(String::from("There are no blocks yet"));
	}
	let from = (tip + 1).saturating_sub(LAST).max(1);
	let (mut named, mut none, mut unknown): (Vec<Named>, u32, u32) = (Vec::new(), 0, 0);
	for height in from..=tip {
		let (id, root) = block(keeper, height)?;
		if root == [0; 32] {
			none += 1;
			continue;
		}
		let kept = &mut keeper.aux_mut().expect("kept").kept;
		let mut any = false;
		if kept.holds(&id) {
			for leaf in kept.leaves(&id).map_err(unreadable)? {
				if !at.contains(leaf.at) {
					continue;
				}
				any = true;
				match (named.iter_mut()).find(|one| one.at == leaf.at && one.value == leaf.value) {
					Some(one) => (one.blocks, one.last) = (one.blocks + 1, height),
					None => named.push(Named {
						at: leaf.at,
						value: leaf.value,
						blocks: 1,
						last: height,
					}),
				}
			}
			if !any && kept.hash_of(&id, at).map_err(unreadable)? == Some([0; 32]) {
				none += 1;
				continue;
			}
		}
		unknown += u32::from(!any);
	}
	named.sort_by_key(|one| std::cmp::Reverse((one.blocks, one.last)));
	let aux = keeper.aux().expect("kept");
	let blocks = (tip + 1).saturating_sub(from);
	let mut said = Vec::new();
	for one in &named {
		said.push(format!(
			"{} {}: in {} of the last {blocks} blocks, the latest {}; {}",
			place(one.at),
			Hex(&one.value),
			one.blocks,
			one.last,
			file_place(&aux.files, &one.value)
		));
	}
	if none > 0 || named.is_empty() {
		said.push(format!(
			"{none} of the last {blocks} blocks have nothing at {}",
			place(at)
		));
	}
	if unknown > 0 {
		let why = match aux.rules.all().any(|rule| rule.at.contains(at)) {
			true => String::from("they're from before it was followed, or no peer has had them"),
			false => format!("'follow {} {}' fetches them", at.depth, at.index),
		};
		said.push(format!("What {unknown} have there isn't known here: {why}"));
	}
	Ok(said.join("\n"))
}

/// `stamp`'s `what`: a document's path, or its hash.
fn to_stamp<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	what: &str,
) -> Result<Reply, String> {
	if !keeper.aux().expect("kept").mines {
		return Err(format!(
			"{NOT_MINING}, and only a miner puts stamps in blocks: 'stamp' on one that does takes the document, or its BLAKE3 hash alone"
		));
	}
	match hex(what) {
		Some(hash) => stamp(keeper, &hash, None).map(Reply::Text),
		None => Ok(Reply::Hash {
			path: what.to_string(),
			then: String::from("stamped"),
		}),
	}
}

fn stamp<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	hash: &Hash,
	path: Option<&str>,
) -> Result<String, String> {
	// One made already is older, so better.
	if let Some(stamp) = keeper.aux().expect("kept").stamps.get(hash)
		&& stands(keeper, &stamp).is_ok()
	{
		return Ok(format!(
			"That's stamped already, in block {}: {}",
			stamp.block.1,
			keeper.aux().expect("kept").stamps.dir().display()
		));
	}
	let aux = keeper.aux().expect("kept");
	if let Some(path) = path {
		(aux.stamps.is_at(hash, path)).map_err(|e| format!("The stamp couldn't be begun: {e}"))?;
	}
	let own = Own {
		value: *hash,
		place: Place::Under(BRANCH),
		kind: Kind::Once,
		on: true,
		went: None,
	};
	let added = (keeper.aux_mine(|mine| mine.add(own)).expect("kept"))
		.map_err(|e| format!("The file of our leaves couldn't be written: {e}"))?;
	match added {
		Ok(()) | Err(aux_own::Refusal::Known) => Ok(format!(
			"Stamping {} in the next block of ours. Then its stamp is written: {}",
			Hex(hash),
			match path {
				Some(path) => stamp::beside(Path::new(path)).display().to_string(),
				None => (keeper.aux().expect("kept").stamps.dir())
					.display()
					.to_string(),
			}
		)),
		Err(refusal) => Err(aux_console::refusal_text(refusal)),
	}
}

fn stamps<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(keeper: &Keeper<D, P>) -> String {
	let aux = keeper.aux().expect("kept");
	let mut said = Vec::new();
	for own in aux.mine.leaves() {
		if own.kind != Kind::Once {
			continue;
		}
		let state = match own.went {
			Some(went) => format!("in block {}", went.height),
			None => String::from("waiting for a block of ours"),
		};
		said.push(format!("{} {state}", Hex(&own.value)));
	}
	if said.is_empty() {
		said.push(String::from("Nothing's being stamped: stamp PATH"));
	}
	said.push(format!("Stamps are kept in {}", aux.stamps.dir().display()));
	said.join("\n")
}

/// When the block of `stamp` was made, if it's our chain's and has the
/// stamp's leaf; or why it doesn't stand.
fn stands<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &Keeper<D, P>,
	stamp: &Stamp,
) -> Result<u64, String> {
	let (id, height) = stamp.block;
	let tip = keeper.tip().height;
	let header = match keeper.store().header(height) {
		Ok(Some(header)) => header,
		Ok(None) => {
			return Err(format!(
				"it's of block {height}, and our chain is only at {tip}: try again once it's there"
			));
		}
		Err(e) => return Err(format!("block {height} couldn't be read: {e}")),
	};
	if header.id() != id {
		return Err(format!(
			"it's of a block {height} that isn't in our chain: undone by a reorg, or another network's"
		));
	}
	match stamp.holds(&header.aux) {
		true => Ok(header.time),
		false => Err(format!("block {height} doesn't have what it says")),
	}
}

/// What `verify` says of the document called `name`, whose hash is that of
/// `stamp`. Allocates.
pub fn verified<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &Keeper<D, P>,
	name: &str,
	stamp: &Stamp,
) -> String {
	match stands(keeper, stamp) {
		Ok(time) => {
			let height = stamp.block.1;
			let made = UNIX_EPOCH
				.checked_add(Duration::from_secs(time))
				.map_or(String::from("at no time"), |at| {
					format!("{} UTC", UtcTime(at))
				});
			let after = keeper.tip().height - height;
			let settled = match after as usize >= crate::state::MAX_REORG {
				true => "for good",
				false => "a reorg could still undo it, less likely with each block",
			};
			format!(
				"Good: '{name}' was there, as it is now, when block {height} was made, {made}. {after} blocks since: {settled}"
			)
		}
		Err(why) => format!("Not good: '{name}' is what was stamped, but {why}"),
	}
}
