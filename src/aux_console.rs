//! The prompt's `aux` commands (see `docs/aux-leaves.md`): our miner's leaves,
//! fetching a block's, following subtrees, and what's held.
//!
//! A value is 64 digits of base sixteen, or a file's path: the file's plain
//! BLAKE3 hash is used, as `b3sum` gives it. The prompt's thread reads the
//! file ([`resolve`]), so the chain thread never waits on a disk for it.

use crate::aux_file::{self, Why as FileWhy};
use crate::aux_follow::{self, Rule};
use crate::aux_kept::{FOREVER, Why};
use crate::aux_own::{self, Kind, Own, Place, Refusal, Which};
use crate::aux_tree::{self, Position};
use crate::console::Reply;
use crate::domain::Hash;
use crate::keeper::{Fetching, FileFetching, Keeper};
use crate::mining::Hex;
use crate::page_file::Disk;
use std::fmt::Write as _;
use std::path::Path;

pub const USAGE: &str = "\
aux                             Our miner's aux leaves, what its blocks commit to, and our
                                follow rules
aux keep DEPTH INDEX VALUE      A leaf at (DEPTH, INDEX) in every block our miner makes. VALUE is
                                64 hex digits, or a file: its BLAKE3 hash (./NAME for a file
                                named as 64 hex digits), which is held and served too, until
                                1008 blocks after the leaf's last block
aux once VALUE [under] DEPTH INDEX
                                A leaf in our blocks until one is the chain's: at (DEPTH, INDEX),
                                or anywhere under it. A file is held and served, as for keep
aux off|on|remove DEPTH INDEX|VALUE
                                Switch one of our leaves off or on, or take it out
aux get HEIGHT|tip [DEPTH INDEX [files [max=SIZE]]]
                                Fetch a block's leaves from peers, or those under a position; with
                                files, then the file the leaf there names, if it isn't held (max
                                default 1G)
aux HEIGHT                      The leaves held of block HEIGHT
aux proof HEIGHT DEPTH INDEX    A held leaf's proof: the hashes beside its path, from it up
aux drop HEIGHT                 Let go of block HEIGHT's fetched leaves
aux follow DEPTH INDEX [files] [max=SIZE] [keep=BLOCKS]
                                Fetch, keep and serve each block's leaves under (DEPTH, INDEX),
                                and tell peers we do. max: bytes fetched a block (default 1M);
                                keep: blocks kept after their own (default 0, for good; needed
                                with files)
aux unfollow DEPTH INDEX        Stop: what was fetched goes as its keep says
aux list                        What's held of blocks' leaves";

pub const FILE_USAGE: &str = "\
file                            The files held: each one's hash, bytes, and why it's held
file at HEIGHT|tip DEPTH INDEX  Where the file is that the block's leaf at (DEPTH, INDEX), or each
                                under it, names
file at DEPTH INDEX             The same of every block whose leaves are held, the latest first
file add PATH                   Hold and serve the file at PATH: a copy, in the data dir
file get HASH [max=SIZE]        Fetch the file whose BLAKE3 hash is HASH from peers (max default 1G)
file remove HASH                Let go of a file held by file add or file get";

/// The most bytes `file get` fetches, if it isn't told.
pub const FILE_MAX: u64 = 1 << 30;

/// The answer to `file` and its `args`. Allocates.
pub fn file_answer<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	args: &[&str],
) -> Reply {
	let Some(aux) = keeper.aux() else {
		return Reply::Text(String::from("This node keeps no aux leaves, nor files"));
	};
	let verb = args.first().map(|verb| verb.to_ascii_lowercase());
	let said = match (verb.as_deref(), &args[args.len().min(1)..]) {
		(None | Some("list"), []) => Ok(files_text(keeper)),
		(Some("at"), [h, depth, index]) => height_or_tip(keeper, h)
			.and_then(|h| Ok((h, position(depth, index)?)))
			.and_then(|(h, at)| file_at(keeper, h, at)),
		(Some("at"), [depth, index]) => position(depth, index).and_then(|at| files_at(keeper, at)),
		(Some("add"), path) if !path.is_empty() => {
			return Reply::Import {
				dir: aux.files.dir().to_path_buf(),
				path: path.join(" "),
			};
		}
		(Some(told @ ("added" | "ours")), [hash]) => value(hash).and_then(|hash| {
			let why = match told {
				"ours" => FileWhy::Ours,
				_ => FileWhy::Added,
			};
			let files = &mut keeper.aux_mut().expect("kept").files;
			files
				.adopt(&hash, why, 0)
				.map_err(|e| format!("The file couldn't be held: {e}"))?;
			let len = files.get(&hash).map_or(0, |held| held.len);
			Ok(format!(
				"Holding file {}: {len} bytes, served to peers who ask",
				Hex(&hash)
			))
		}),
		(Some("get"), [hash, rest @ ..]) if rest.len() <= 1 => {
			value(hash).and_then(|hash| file_get(keeper, &hash, most(rest.first())?))
		}
		(Some("remove"), [hash]) => value(hash).and_then(|hash| {
			let aux = keeper.aux_mut().expect("kept");
			let named = aux.mine.names(&hash);
			let files = &mut aux.files;
			let mut was = false;
			// Ours too, if it's only held for a while yet.
			for why in [FileWhy::Added, FileWhy::Fetched, FileWhy::Ours] {
				was |= (why != FileWhy::Ours || !named)
					&& files
						.release(&hash, why)
						.map_err(|e| format!("The index of held files couldn't be written: {e}"))?;
			}
			match (was, files.get(&hash)) {
				(_, Some(held)) if named && held.is(FileWhy::Ours) => Ok(format!(
					"File {} is held still, as a leaf of ours names it: aux remove takes that out",
					Hex(&hash)
				)),
				(false, _) => Err(format!(
					"File {} isn't held by file add or file get",
					Hex(&hash)
				)),
				(true, Some(_)) => Ok(format!(
					"File {} is held still, as a rule follows it",
					Hex(&hash)
				)),
				(true, None) => Ok(format!("Let go of file {}", Hex(&hash))),
			}
		}),
		_ => Err(String::from(FILE_USAGE)),
	};
	Reply::Text(said.unwrap_or_else(|said| said))
}

/// The file `hash`: its bytes and where it is, in full; or that it isn't
/// held.
fn file_place(files: &aux_file::Files, hash: &Hash) -> String {
	let Some(held) = files.get(hash) else {
		return String::from("not held");
	};
	let path = files.dir().join(Hex(hash).to_string());
	let path = std::path::absolute(&path).unwrap_or(path);
	format!("{} bytes, {}", held.len, path.display())
}

/// Where the files are that the leaves at or under `at` of the block at
/// `height` name. Allocates.
fn file_at<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	height: u32,
	at: Position,
) -> Result<String, String> {
	let (id, root) = block(keeper, height)?;
	if root == [0; 32] {
		return Ok(format!("Block {height} has no aux leaves"));
	}
	let aux = keeper.aux_mut().expect("kept");
	let mut leaves =
		(aux.kept.leaves(&id)).map_err(|e| format!("The held leaves couldn't be read: {e}"))?;
	leaves.retain(|leaf| at.contains(leaf.at));
	let get = format!("'aux get {height} {} {} files'", at.depth, at.index);
	if leaves.is_empty() {
		return Ok(format!(
			"No leaf of block {height} is held at ({}, {}): {get} asks peers for one, and its file",
			at.depth, at.index
		));
	}
	let mut said = Vec::new();
	for leaf in &leaves {
		said.push(format!(
			"({}, {}) {}: {}",
			leaf.at.depth,
			leaf.at.index,
			Hex(&leaf.value),
			file_place(&aux.files, &leaf.value)
		));
	}
	if leaves
		.iter()
		.any(|leaf| aux.files.get(&leaf.value).is_none())
	{
		said.push(match leaves.len() {
			1 => format!("{get} fetches it"),
			_ => String::from("'file get HASH' fetches one"),
		});
	}
	Ok(said.join("\n"))
}

/// The most rows [`files_at`] says.
const ROWS: usize = 20;

/// Which files the leaves at or under `at` have named in our chain's blocks
/// whose leaves are held, and where they are: a row for each run of blocks
/// naming the same, the latest first. Allocates.
fn files_at<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	at: Position,
) -> Result<String, String> {
	struct Run {
		at: Position,
		value: Hash,
		first: u32,
		last: u32,
		blocks: u32,
	}
	let mut held = keeper.aux().expect("kept").kept.held();
	held.sort_by_key(|one| one.height);
	let mut runs: Vec<Run> = Vec::new();
	for one in held {
		if !block(keeper, one.height).is_ok_and(|(id, _)| id == one.id) {
			continue;
		}
		let kept = &mut keeper.aux_mut().expect("kept").kept;
		let leaves =
			(kept.leaves(&one.id)).map_err(|e| format!("The held leaves couldn't be read: {e}"))?;
		for leaf in leaves.iter().filter(|leaf| at.contains(leaf.at)) {
			match runs.iter_mut().rev().find(|run| run.at == leaf.at) {
				Some(run) if run.value == leaf.value => {
					run.last = one.height;
					run.blocks += 1;
				}
				_ => runs.push(Run {
					at: leaf.at,
					value: leaf.value,
					first: one.height,
					last: one.height,
					blocks: 1,
				}),
			}
		}
	}
	if runs.is_empty() {
		return Ok(format!(
			"No block's leaf is held at ({}, {}): 'aux follow' or 'aux get' fetches them",
			at.depth, at.index
		));
	}
	runs.sort_by_key(|run| std::cmp::Reverse((run.last, run.first)));
	let files = &keeper.aux().expect("kept").files;
	let mut said = Vec::new();
	for run in runs.iter().take(ROWS) {
		said.push(format!(
			"blocks {} to {} ({} held) ({}, {}) {}: {}",
			run.first,
			run.last,
			run.blocks,
			run.at.depth,
			run.at.index,
			Hex(&run.value),
			file_place(files, &run.value)
		));
	}
	if runs.len() > ROWS {
		said.push(format!("and {} before", runs.len() - ROWS));
	}
	Ok(said.join("\n"))
}

/// The most bytes of a file `max=SIZE` says, or if there's none
/// [`FILE_MAX`].
fn most(max: Option<&&str>) -> Result<u64, String> {
	let Some(max) = max else {
		return Ok(FILE_MAX);
	};
	(max.split_once('='))
		.filter(|(word, _)| word.eq_ignore_ascii_case("max"))
		.and_then(|(_, size)| crate::units::parse_size(size))
		.ok_or(format!("'{max}' isn't max=SIZE: 1G, 512M, 65536"))
}

fn file_get<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	hash: &Hash,
	max: u64,
) -> Result<String, String> {
	match keeper.file_get(hash, max) {
		Ok(FileFetching::Begun) => Ok(format!(
			"Fetching file {}: the log says when it's here",
			Hex(hash)
		)),
		Ok(FileFetching::Held) => Ok(format!("File {} is held already", Hex(hash))),
		Ok(FileFetching::Busy(other)) => Err(format!(
			"File {} is being fetched: one at a time",
			Hex(&other)
		)),
		Ok(FileFetching::NoAux) => Err(String::from("This node keeps no aux leaves, nor files")),
		Err(e) => Err(format!("The index of held files couldn't be written: {e}")),
	}
}

fn files_text<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(keeper: &Keeper<D, P>) -> String {
	let files = &keeper.aux().expect("kept").files;
	if files.held().is_empty() {
		return String::from("No files are held");
	}
	let mut said = String::from(
		"file                                                             bytes        held for",
	);
	let mut bytes = 0;
	for held in files.held() {
		let mut whys = Vec::new();
		if held.is(FileWhy::Added) {
			whys.push(String::from("added"));
		}
		if held.is(FileWhy::Fetched) {
			whys.push(String::from("fetched"));
		}
		if held.is(FileWhy::Ours) {
			whys.push(match held.ours_until {
				0 => String::from("ours"),
				until => format!("ours to {until}"),
			});
		}
		if held.is(FileWhy::Followed) {
			whys.push(match held.until {
				FOREVER => String::from("followed"),
				until => format!("followed to {until}"),
			});
		}
		let _ = write!(
			said,
			"\n{} {:<12} {}",
			Hex(&held.hash),
			held.len,
			whys.join(", ")
		);
		bytes += held.len + aux_file::tree_bytes(held.len);
	}
	let _ = write!(
		said,
		"\n{} files, {bytes} bytes with their trees",
		files.held().len()
	);
	said
}

/// The 32 bytes 64 digits of base sixteen are.
pub(crate) fn hex(text: &str) -> Option<Hash> {
	if text.len() != 64 || !text.is_ascii() {
		return None;
	}
	let mut out = [0; 32];
	for (at, byte) in out.iter_mut().enumerate() {
		*byte = u8::from_str_radix(&text[2 * at..2 * at + 2], 16).ok()?;
	}
	Some(out)
}

/// Which word of an `aux` line, if any, is a value.
fn value_word(words: &[&str]) -> Option<usize> {
	match (
		words.get(1).map(|w| w.to_ascii_lowercase()).as_deref(),
		words.len(),
	) {
		(Some("keep"), 5) => Some(4),
		(Some("once"), 5 | 6) => Some(2),
		(Some("off" | "on" | "remove"), 3) => Some(2),
		_ => None,
	}
}

/// The file an `aux keep` or `aux once` names in its value's place, if one
/// does and the rest of `line` reads: to be held, and its hash put in its
/// place ([`with_value`]). Allocates.
pub fn file_named(line: &str) -> Option<String> {
	let words: Vec<&str> = line.split_whitespace().collect();
	let is = |at: usize, word: &str| words[at].eq_ignore_ascii_case(word);
	let place = match words.len() {
		5 if is(1, "keep") => 2,
		5 if is(1, "once") => 3,
		6 if is(1, "once") && is(3, "under") => 4,
		_ => return None,
	};
	let word = words[value_word(&words)?];
	let reads = is(0, "aux") && position(words[place], words[place + 1]).is_ok();
	(reads && hex(word).is_none()).then(|| word.to_string())
}

/// `line`, its value put as `hash`. Allocates.
pub fn with_value(line: &str, hash: &Hash) -> String {
	let mut words: Vec<&str> = line.split_whitespace().collect();
	let value = Hex(hash).to_string();
	if let Some(at) = value_word(&words) {
		words[at] = &value;
	}
	words.join(" ")
}

/// `line`, with a file in a value's place put as its hash: on the prompt's
/// thread, before the line's asked of the chain thread. Or what to say, if
/// the file can't be read. Allocates.
pub fn resolve(line: &str) -> Result<String, String> {
	let words: Vec<&str> = line.split_whitespace().collect();
	let is_aux = words.first().is_some_and(|w| w.eq_ignore_ascii_case("aux"));
	let Some(at) = value_word(&words).filter(|_| is_aux) else {
		return Ok(line.to_string());
	};
	let word = words[at];
	if hex(word).is_some() {
		return Ok(line.to_string());
	}
	match aux_own::file_hash(Path::new(word)) {
		Ok(hash) => Ok(with_value(line, &hash)),
		Err(e) => Err(format!(
			"'{word}' isn't 64 hex digits, nor a file that can be read: {e}"
		)),
	}
}

fn position(depth: &str, index: &str) -> Result<Position, String> {
	let at = depth.parse::<u8>().ok().zip(index.parse::<u32>().ok());
	at.and_then(|(depth, index)| Position::new(depth, index))
		.ok_or(format!(
			"({depth}, {index}) isn't a position: a depth up to 32, and an index below 2^depth"
		))
}

fn value(text: &str) -> Result<Hash, String> {
	hex(text).ok_or(format!("'{text}' isn't 64 hex digits"))
}

fn height(text: &str) -> Result<u32, String> {
	text.parse()
		.map_err(|_| format!("'{text}' isn't a block's height"))
}

/// The height `text` is, or our tip's if it's `tip`.
fn height_or_tip<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &Keeper<D, P>,
	text: &str,
) -> Result<u32, String> {
	match text.eq_ignore_ascii_case("tip") {
		true => Ok(keeper.tip().height),
		false => height(text),
	}
}

fn place_text(place: Place) -> String {
	match place {
		Place::At(at) => format!("({}, {})", at.depth, at.index),
		Place::Under(at) => format!("under ({}, {})", at.depth, at.index),
	}
}

fn refusal_text(refusal: Refusal) -> String {
	match refusal {
		Refusal::Overlaps(at) => format!(
			"That's on the path of our leaf at ({}, {}), or it's on its",
			at.depth, at.index
		),
		Refusal::Full(at) => format!(
			"There's no room for another under ({}, {})",
			at.depth, at.index
		),
		Refusal::Known => String::from("That leaf is ours already"),
		Refusal::Unknown => String::from("There's no such leaf of ours"),
	}
}

/// The answer to `aux` and its `args`. Allocates.
pub fn answer<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	args: &[&str],
) -> String {
	if keeper.aux().is_none() {
		return String::from("This node keeps no aux leaves");
	}
	let said = match args {
		[] => Ok(ours(keeper)),
		[keep, depth, index, v] if keep.eq_ignore_ascii_case("keep") => position(depth, index)
			.and_then(|at| Ok((at, value(v)?)))
			.and_then(|(at, value)| add(keeper, value, Place::At(at), Kind::Standing)),
		[once, v, under, depth, index]
			if once.eq_ignore_ascii_case("once") && under.eq_ignore_ascii_case("under") =>
		{
			position(depth, index)
				.and_then(|at| Ok((at, value(v)?)))
				.and_then(|(at, value)| add(keeper, value, Place::Under(at), Kind::Once))
		}
		[once, v, depth, index] if once.eq_ignore_ascii_case("once") => position(depth, index)
			.and_then(|at| Ok((at, value(v)?)))
			.and_then(|(at, value)| add(keeper, value, Place::At(at), Kind::Once)),
		[verb, which @ ..]
			if ["off", "on", "remove"]
				.iter()
				.any(|v| verb.eq_ignore_ascii_case(v))
				&& (1..=2).contains(&which.len()) =>
		{
			let which = match which {
				[depth, index] => position(depth, index).map(Which::At),
				[v] => value(v).map(Which::Value),
				_ => unreachable!("one or two"),
			};
			which.and_then(|which| change(keeper, &verb.to_ascii_lowercase(), which))
		}
		[get, h] if get.eq_ignore_ascii_case("get") => {
			height_or_tip(keeper, h).and_then(|h| fetch(keeper, h, Position::ROOT, None))
		}
		[get, h, depth, index] if get.eq_ignore_ascii_case("get") => height_or_tip(keeper, h)
			.and_then(|h| Ok((h, position(depth, index)?)))
			.and_then(|(h, at)| fetch(keeper, h, at, None)),
		[get, h, depth, index, files, max @ ..]
			if get.eq_ignore_ascii_case("get")
				&& files.eq_ignore_ascii_case("files")
				&& max.len() <= 1 =>
		{
			height_or_tip(keeper, h)
				.and_then(|h| Ok((h, position(depth, index)?, most(max.first())?)))
				.and_then(|(h, at, max)| fetch(keeper, h, at, Some(max)))
		}
		[proof, h, depth, index] if proof.eq_ignore_ascii_case("proof") => height(h)
			.and_then(|h| Ok((h, position(depth, index)?)))
			.and_then(|(h, at)| proof_text(keeper, h, at)),
		[drop, h] if drop.eq_ignore_ascii_case("drop") => {
			height(h).and_then(|h| drop_block(keeper, h))
		}
		[list] if list.eq_ignore_ascii_case("list") => Ok(list_text(keeper)),
		[follow, rule @ ..] if follow.eq_ignore_ascii_case("follow") => {
			Rule::parse(rule.iter().copied())
				.map_err(|why| format!("That isn't a rule: {why}"))
				.and_then(|rule| follow_rule(keeper, rule))
		}
		[unfollow, depth, index] if unfollow.eq_ignore_ascii_case("unfollow") => {
			position(depth, index).and_then(|at| unfollow_rule(keeper, at))
		}
		[h] if h.parse::<u32>().is_ok() => height(h).and_then(|h| block_text(keeper, h)),
		_ => Err(String::from(USAGE)),
	};
	said.unwrap_or_else(|said| said)
}

fn rule_text(rule: &Rule) -> String {
	let keep = match rule.keep {
		0 => String::from("kept for good"),
		keep => format!("kept {keep} blocks"),
	};
	let files = if rule.files { ", files" } else { "" };
	format!(
		"({}, {}){files}, at most {} bytes a block, {keep}",
		rule.at.depth, rule.at.index, rule.max
	)
}

fn follow_rule<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	rule: Rule,
) -> Result<String, String> {
	match keeper.aux_rules(|rules| rules.follow(rule)).expect("kept") {
		Ok(Ok(())) => Ok(format!(
			"Following {}: each block's leaves under it are fetched, from the last {} on{}",
			rule_text(&rule),
			crate::aux_node::BACK,
			if rule.files {
				", and the files they name"
			} else {
				""
			}
		)),
		Ok(Err(aux_follow::Refusal::Overlaps(at))) => Err(format!(
			"That overlaps the rule following ({}, {}): unfollow it first",
			at.depth, at.index
		)),
		Ok(Err(aux_follow::Refusal::Full)) => Err(format!(
			"There are {} rules already, the most",
			aux_follow::MOST
		)),
		Ok(Err(aux_follow::Refusal::Unknown)) => Err(String::from("No such rule")),
		Err(e) => Err(format!("The file of our rules couldn't be written: {e}")),
	}
}

fn unfollow_rule<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	at: Position,
) -> Result<String, String> {
	match keeper.aux_rules(|rules| rules.unfollow(at)).expect("kept") {
		Ok(Ok(())) => Ok(format!(
			"No longer following ({}, {}): what was fetched goes as its keep says",
			at.depth, at.index
		)),
		Ok(Err(_)) => Err(format!("No rule follows ({}, {})", at.depth, at.index)),
		Err(e) => Err(format!("The file of our rules couldn't be written: {e}")),
	}
}

fn ours<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(keeper: &Keeper<D, P>) -> String {
	let mut said = mine_text(keeper);
	let rules: Vec<String> = keeper
		.aux()
		.expect("kept")
		.rules
		.all()
		.map(rule_text)
		.collect();
	match rules.is_empty() {
		true => said.push_str("\nWe follow nothing"),
		false => {
			said.push_str("\nWe follow:");
			for rule in rules {
				let _ = write!(said, "\n{rule}");
			}
		}
	}
	said
}

fn mine_text<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(keeper: &Keeper<D, P>) -> String {
	let mine = &keeper.aux().expect("kept").mine;
	let count = mine.layout().count();
	let mut said = match count {
		0 => String::from("Our blocks commit to no leaves"),
		_ => format!(
			"Our blocks commit to the root {} ({count} leaves)",
			Hex(&mine.root())
		),
	};
	if mine.leaves().is_empty() {
		return said;
	}
	said.push_str("\nkind      state                    place            value");
	for own in mine.leaves() {
		let kind = match own.kind {
			Kind::Standing => "standing",
			Kind::Once => "once",
		};
		let state = match (own.on, own.went) {
			(_, Some(went)) => format!(
				"in block {} at ({}, {})",
				went.height, went.at.depth, went.at.index
			),
			(false, None) => String::from("off"),
			(true, None) if own.kind == Kind::Once => String::from("waiting"),
			(true, None) => String::from("on"),
		};
		let _ = write!(
			said,
			"\n{kind:<9} {state:<24} {:<16} {}",
			place_text(own.place),
			Hex(&own.value)
		);
	}
	said
}

fn add<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	value: Hash,
	place: Place,
	kind: Kind,
) -> Result<String, String> {
	let own = Own {
		value,
		place,
		kind,
		on: true,
		went: None,
	};
	match keeper.aux_mine(|mine| mine.add(own)).expect("kept") {
		Ok(Ok(())) => Ok(format!(
			"Our blocks have the leaf {} from the next one made. The root they commit to: {}",
			Hex(&value),
			Hex(&keeper.aux().expect("kept").mine.root())
		)),
		Ok(Err(refusal)) => Err(refusal_text(refusal)),
		Err(e) => Err(format!("The file of our leaves couldn't be written: {e}")),
	}
}

fn change<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	verb: &str,
	which: Which,
) -> Result<String, String> {
	let done = keeper
		.aux_mine(|mine| match verb {
			"remove" => mine.remove(which).map(|r| r.map(|_| ())),
			_ => mine.switch(which, verb == "on"),
		})
		.expect("kept");
	match done {
		Ok(Ok(())) => {
			let root = keeper.aux().expect("kept").mine.root();
			Ok(match root == [0; 32] {
				true => String::from("Our blocks commit to no leaves from the next one made"),
				false => format!(
					"Our blocks commit to the root {} from the next one made",
					Hex(&root)
				),
			})
		}
		Ok(Err(refusal)) => Err(refusal_text(refusal)),
		Err(e) => Err(format!("The file of our leaves couldn't be written: {e}")),
	}
}

fn fetch<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	height: u32,
	at: Position,
	file: Option<u64>,
) -> Result<String, String> {
	match keeper.aux_get(height, at, file) {
		Ok(Fetching::Begun) => Ok(format!(
			"Fetching block {height}'s aux leaves under ({}, {}): the log says when they're here",
			at.depth, at.index
		)),
		Ok(Fetching::Busy(other)) => Err(format!(
			"Block {other}'s aux leaves are being fetched: one at a time"
		)),
		Ok(Fetching::NoBlock) => Err(format!("There's no block {height}")),
		Ok(Fetching::NoLeaves) => Ok(format!("Block {height} has no aux leaves")),
		Ok(Fetching::NoAux) => Err(String::from("This node keeps no aux leaves")),
		Err(e) => Err(format!("Block {height} couldn't be read: {e}")),
	}
}

/// The block at `height` of our chain: its id and `aux`.
fn block<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &Keeper<D, P>,
	height: u32,
) -> Result<(Hash, Hash), String> {
	match keeper.store().header(height) {
		Ok(Some(header)) => Ok((header.id(), header.aux)),
		Ok(None) => Err(format!("There's no block {height}")),
		Err(e) => Err(format!("Block {height} couldn't be read: {e}")),
	}
}

fn block_text<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	height: u32,
) -> Result<String, String> {
	let (id, aux) = block(keeper, height)?;
	if aux == [0; 32] {
		return Ok(format!("Block {height} has no aux leaves"));
	}
	let kept = &mut keeper.aux_mut().expect("kept").kept;
	if !kept.holds(&id) {
		return Ok(format!(
			"Block {height} commits to {}; none of its leaves are held here: 'aux get {height}' fetches them",
			Hex(&aux)
		));
	}
	let leaves = kept
		.leaves(&id)
		.map_err(|e| format!("Its leaves couldn't be read: {e}"))?;
	let mut said = format!(
		"Block {height} commits to {}; {} of its leaves are held:",
		Hex(&aux),
		leaves.len()
	);
	said.push_str("\nplace          value");
	for leaf in leaves {
		let place = format!("({}, {})", leaf.at.depth, leaf.at.index);
		let _ = write!(said, "\n{place:<14} {}", Hex(&leaf.value));
	}
	Ok(said)
}

fn proof_text<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	height: u32,
	at: Position,
) -> Result<String, String> {
	let (id, aux) = block(keeper, height)?;
	let kept = &mut keeper.aux_mut().expect("kept").kept;
	let proof = kept
		.proof(&id, at)
		.map_err(|e| format!("Its leaves couldn't be read: {e}"))?;
	let Some((value, beside)) = proof else {
		return Err(format!(
			"No leaf at ({}, {}) of block {height} is held here",
			at.depth, at.index
		));
	};
	if !aux_tree::verify(&value, at, &beside, &aux) {
		return Err(String::from(
			"What's held doesn't rebuild to the block's aux",
		));
	}
	let mut said = format!(
		"The leaf at ({}, {}) of block {height}: {}\nIts proof, the hashes beside its path from it up to the block's aux {}:",
		at.depth,
		at.index,
		Hex(&value),
		Hex(&aux)
	);
	for hash in beside {
		let _ = write!(said, "\n{}", Hex(&hash));
	}
	Ok(said)
}

fn drop_block<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<D, P>,
	height: u32,
) -> Result<String, String> {
	let (id, _) = block(keeper, height)?;
	let kept = &mut keeper.aux_mut().expect("kept").kept;
	match kept.drop_block(&id, Why::Fetched) {
		Ok(0) => Ok(format!("No fetched leaves of block {height} are held")),
		Ok(n) => Ok(format!(
			"Let go of block {height}'s fetched leaves ({n} answers)"
		)),
		Err(e) => Err(format!("The file of held leaves couldn't be written: {e}")),
	}
}

fn list_text<D: Disk, P: FnMut(&[u8], &Hash, &Hash) -> bool>(keeper: &Keeper<D, P>) -> String {
	let held = keeper.aux().expect("kept").kept.held();
	if held.is_empty() {
		return String::from("No blocks' leaves are held");
	}
	let mut said = String::from("block    held for                              leaves  bytes");
	let (mut leaves, mut bytes) = (0, 0);
	for one in &held {
		let mut whys = Vec::new();
		if one.is(Why::Mined) {
			whys.push(String::from("mined here"));
		}
		if one.is(Why::Fetched) {
			whys.push(String::from("fetched (aux drop)"));
		}
		if one.is(Why::Followed) {
			whys.push(match one.until {
				FOREVER => String::from("followed"),
				until => format!("followed to {until}"),
			});
		}
		let why = whys.join(", ");
		let _ = write!(
			said,
			"\n{:<8} {why:<37} {:<7} {}",
			one.height,
			one.leaves,
			one.bytes()
		);
		leaves += one.leaves;
		bytes += one.bytes();
	}
	let _ = write!(
		said,
		"\n{} blocks, {leaves} leaves, {bytes} bytes",
		held.len()
	);
	said
}
