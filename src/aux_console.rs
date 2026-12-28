//! The prompt's `aux` commands (see `docs/aux.md`): our miner's leaves,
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
                                named as 64 hex digits)
aux once VALUE [under] DEPTH INDEX
                                A leaf in our blocks until one is the chain's: at (DEPTH, INDEX),
                                or anywhere under it
aux off|on|remove DEPTH INDEX|VALUE
                                Switch one of our leaves off or on, or take it out
aux get HEIGHT [DEPTH INDEX]    Fetch block HEIGHT's leaves from peers, or those under a position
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
		(Some("add"), path) if !path.is_empty() => {
			return Reply::Import {
				dir: aux.files.dir().to_path_buf(),
				path: path.join(" "),
			};
		}
		(Some("added"), [hash]) => value(hash).and_then(|hash| {
			let files = &mut keeper.aux_mut().expect("kept").files;
			files
				.adopt(&hash, FileWhy::Added, 0)
				.map_err(|e| format!("The file couldn't be held: {e}"))?;
			let len = files.get(&hash).map_or(0, |held| held.len);
			Ok(format!(
				"Holding file {}: {len} bytes, served to peers who ask",
				Hex(&hash)
			))
		}),
		(Some("get"), [hash, rest @ ..]) if rest.len() <= 1 => value(hash).and_then(|hash| {
			let max = match rest {
				[] => Ok(FILE_MAX),
				[max] => (max.to_ascii_lowercase().strip_prefix("max="))
					.and_then(|_| crate::units::parse_size(&max[4..]))
					.ok_or(format!("'{max}' isn't max=SIZE: 1G, 512M, 65536")),
				_ => unreachable!("one at most"),
			}?;
			file_get(keeper, &hash, max)
		}),
		(Some("remove"), [hash]) => value(hash).and_then(|hash| {
			let files = &mut keeper.aux_mut().expect("kept").files;
			let mut was = false;
			for why in [FileWhy::Added, FileWhy::Fetched] {
				was |= files
					.release(&hash, why)
					.map_err(|e| format!("The index of held files couldn't be written: {e}"))?;
			}
			match (was, files.get(&hash)) {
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
		Ok(hash) => {
			let mut words: Vec<String> = words.iter().map(|w| w.to_string()).collect();
			words[at] = Hex(&hash).to_string();
			Ok(words.join(" "))
		}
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
			height(h).and_then(|h| fetch(keeper, h, Position::ROOT))
		}
		[get, h, depth, index] if get.eq_ignore_ascii_case("get") => height(h)
			.and_then(|h| Ok((h, position(depth, index)?)))
			.and_then(|(h, at)| fetch(keeper, h, at)),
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
			"Our blocks commit to {} ({count} leaves)",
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
			"Our blocks commit to {} from the next one made",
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
				false => format!("Our blocks commit to {} from the next one made", Hex(&root)),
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
) -> Result<String, String> {
	match keeper.aux_get(height, at) {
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
