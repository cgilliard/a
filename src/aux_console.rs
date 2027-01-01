//! The prompt's `aux` commands (see `docs/aux-leaves.md`): our miner's leaves,
//! fetching a block's, following subtrees, and what's held.
//!
//! These show and move the parts, for developers: what they're for is
//! `publish`, `follow`, `show`, `stamp` and `verify` ([`crate::share`]). A
//! value is 64 digits of base sixteen.

use crate::aux_file::{self, Why as FileWhy};
use crate::aux_follow::{self, Rule, Rules};
use crate::aux_kept::{FOREVER, Why};
use crate::aux_own::{Kind, Own, Place, Refusal, Which};
use crate::aux_tree::{self, Position};
use crate::console::Reply;
use crate::domain::Hash;
use crate::keeper::{Fetching, FileFetching, Keeper};
use crate::mining::Hex;
use std::fmt::Write as _;

pub const USAGE: &str = "\
aux                             Our miner's aux leaves, what its blocks commit to, and our
                                follow rules
aux keep DEPTH INDEX VALUE      A leaf at (DEPTH, INDEX) in every block our miner makes: VALUE is 64
                                hex digits ('publish' takes a file)
aux once VALUE [under] DEPTH INDEX
                                A leaf in our blocks until one is the chain's: at (DEPTH, INDEX),
                                or anywhere under it ('stamp' takes a document)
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
file add PATH                   Hold and serve the file at PATH: a copy, in the data dir
file get HASH [max=SIZE]        Fetch the file whose BLAKE3 hash is HASH from peers (max default 1G)
file remove HASH                Let go of a file held by file add or file get
file refuse HASH                Let go of a file, whatever it's held for, and never hold, fetch or
                                serve it again
file refused                    The files refused
file allow HASH                 Refuse it no longer";

/// The most bytes `file get` fetches, if it isn't told.
pub const FILE_MAX: u64 = 1 << 30;

/// The answer to `file` and its `args`. Allocates.
pub fn file_answer<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
	line: &str,
) -> Reply {
	let args: Vec<&str> = line.split_whitespace().skip(1).collect();
	let Some(aux) = keeper.aux() else {
		return Reply::Text(String::from("This node keeps no aux leaves, nor files"));
	};
	let verb = args.first().map(|verb| verb.to_ascii_lowercase());
	let said = match (verb.as_deref(), &args[args.len().min(1)..]) {
		(None | Some("list"), []) => Ok(files_text(keeper)),
		(Some("at"), [h, depth, index]) => height_or_tip(keeper, h)
			.and_then(|h| Ok((h, position(depth, index)?)))
			.and_then(|(h, at)| file_at(keeper, h, at)),
		(Some("add"), path) if !path.is_empty() => {
			return Reply::Import {
				dir: aux.files.dir().to_path_buf(),
				// As it was typed, spaces and all.
				path: crate::share::after(line, 2).to_string(),
				then: String::from("file added"),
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
				was |= (why != FileWhy::Ours || !named) && files.release(&hash, why);
			}
			match (was, files.get(&hash)) {
				(_, Some(held)) if named && held.is(FileWhy::Ours) => Ok(format!(
					"File {} is held still, as a leaf of ours names it: 'unpublish' takes that out",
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
		(Some("refuse"), [hash]) => value(hash).and_then(|hash| file_refuse(keeper, &hash)),
		(Some("refused"), []) => Ok(refused_text(aux.files.refused.all())),
		(Some("allow"), [hash]) => {
			value(hash).and_then(|hash| match keeper.aux_mut().expect("kept").allow(&hash) {
				true => Ok(format!(
					"File {} is refused no longer: it's fetched if a block names it where we \
					 follow files, or one of the last {} did",
					Hex(&hash),
					crate::aux_follow::FILES_KEEP
				)),
				false => Err(format!("File {} isn't refused", Hex(&hash))),
			})
		}
		_ => Err(String::from(FILE_USAGE)),
	};
	Reply::Text(said.unwrap_or_else(|said| said))
}

/// Refuses the file `hash`, unless a leaf of ours names it.
fn file_refuse<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
	hash: &Hash,
) -> Result<String, String> {
	let aux = keeper.aux_mut().expect("kept");
	let hex = Hex(hash);
	if aux.mine.names(hash) {
		return Err(format!(
			"A leaf of ours names file {hex}: 'unpublish' takes that out, and then it can be refused"
		));
	}
	if aux.files.refused.has(hash) {
		return Err(format!("File {hex} is refused already"));
	}
	let went = match aux.refuse(hash) {
		Some(len) => format!("Let go of file {hex}, {len} bytes: it"),
		None => format!("File {hex}"),
	};
	Ok(format!(
		"{went} won't be held, fetched or served, till 'file allow' takes that back"
	))
}

/// The files `refused`. Allocates.
fn refused_text(refused: &[Hash]) -> String {
	if refused.is_empty() {
		return String::from("No files are refused");
	}
	let mut said = format!("Files refused: {}", refused.len());
	for hash in refused {
		let _ = write!(said, "\n{}", Hex(hash));
	}
	said
}

/// The file `hash`: its bytes and where it is, in full; or that it isn't
/// held.
pub(crate) fn file_place(files: &aux_file::Files, hash: &Hash) -> String {
	let Some(held) = files.get(hash) else {
		return String::from(match files.refused.has(hash) {
			true => "refused",
			false => "not held",
		});
	};
	let path = files.dir().join(Hex(hash).to_string());
	let path = std::path::absolute(&path).unwrap_or(path);
	format!("{} bytes, {}", held.len, path.display())
}

/// Where the files are that the leaves at or under `at` of the block at
/// `height` name. Allocates.
fn file_at<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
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
		.any(|leaf| aux.files.get(&leaf.value).is_none() && !aux.files.refused.has(&leaf.value))
	{
		said.push(match leaves.len() {
			1 => format!("{get} fetches it"),
			_ => String::from("'file get HASH' fetches one"),
		});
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

fn file_get<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
	hash: &Hash,
	max: u64,
) -> Result<String, String> {
	match keeper.file_get(hash, max) {
		FileFetching::Begun => Ok(format!(
			"Fetching file {}: the log says when it's here",
			Hex(hash)
		)),
		FileFetching::Held => Ok(format!("File {} is held already", Hex(hash))),
		FileFetching::Refused => Err(format!(
			"File {} is refused: 'file allow' takes that back",
			Hex(hash)
		)),
		FileFetching::Busy(other) => Err(format!(
			"File {} is being fetched: one at a time",
			Hex(&other)
		)),
		FileFetching::NoAux => Err(String::from("This node keeps no aux leaves, nor files")),
	}
}

fn files_text<P: FnMut(&[u8], &Hash, &Hash) -> bool>(keeper: &Keeper<P>) -> String {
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

pub(crate) fn position(depth: &str, index: &str) -> Result<Position, String> {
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
fn height_or_tip<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &Keeper<P>,
	text: &str,
) -> Result<u32, String> {
	match text.eq_ignore_ascii_case("tip") {
		true => Ok(keeper.tip().height),
		false => height(text),
	}
}

/// `at` as it's told.
pub(crate) fn place(at: Position) -> String {
	format!("({}, {})", at.depth, at.index)
}

fn place_text(place: Place) -> String {
	match place {
		Place::At(at) => format!("({}, {})", at.depth, at.index),
		Place::Under(at) => format!("under ({}, {})", at.depth, at.index),
	}
}

pub(crate) fn refusal_text(refusal: Refusal) -> String {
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
pub fn answer<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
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
	format!("{}{}", place(rule.at), terms(rule))
}

/// What a rule says but for where it is.
fn terms(rule: &Rule) -> String {
	let keep = match rule.keep {
		0 => String::from("kept for good"),
		keep => format!("kept {keep} blocks"),
	};
	let files = if rule.files { ", files" } else { "" };
	format!("{files}, at most {} bytes a block, {keep}", rule.max)
}

pub(crate) fn follow_rule<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
	rule: Rule,
) -> Result<String, String> {
	let rules = &keeper.aux().expect("kept").rules;
	let instead: Vec<Rule> = (rules.by_default().iter())
		.filter(|default| default.at != rule.at && default.at.overlaps(rule.at))
		.copied()
		.collect();
	match keeper.aux_rules(|rules| rules.follow(rule)).expect("kept") {
		Ok(()) => {
			let mut said = format!(
				"Following {}: each block's leaves under it are fetched, from the last {} on{}",
				rule_text(&rule),
				rule.back(),
				if rule.files {
					", and the files they name"
				} else {
					""
				}
			);
			if let [default, ..] = instead[..] {
				let _ = write!(said, "\nIt takes the place of what's followed by default: ");
				let _ = match default.at.contains(rule.at) {
					true => write!(
						said,
						"{}, the rest of which isn't any more",
						place(default.at)
					),
					false => write!(said, "{}", places(&instead)),
				};
			}
			Ok(said)
		}
		Err(aux_follow::Refusal::Overlaps(at)) => Err(format!(
			"That overlaps the rule following ({}, {}): unfollow it first",
			at.depth, at.index
		)),
		Err(aux_follow::Refusal::Full) => Err(format!(
			"There are {} rules already, the most besides those at (4, 0) to (4, 15)",
			aux_follow::RULES
		)),
		Err(aux_follow::Refusal::Unknown) => Err(String::from("No such rule")),
	}
}

pub(crate) fn unfollow_rule<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
	at: Position,
) -> Result<String, String> {
	match keeper.aux_rules(|rules| rules.unfollow(at)).expect("kept") {
		Ok(()) => {
			let mut said = format!(
				"No longer following {}: what was fetched goes as its keep says",
				place(at)
			);
			// (Those that a rule for more, or less, than one of them took the place of.)
			let rules = &keeper.aux().expect("kept").rules;
			let again = rules
				.by_default()
				.iter()
				.filter(|rule| rule.at.overlaps(at));
			let again: Vec<Rule> = again.copied().collect();
			if !again.is_empty() {
				let _ = write!(
					said,
					"\nWhat's followed by default there is again: {}",
					places(&again)
				);
			}
			Ok(said)
		}
		Err(_) => Err(format!("No rule follows ({}, {})", at.depth, at.index)),
	}
}

fn ours<P: FnMut(&[u8], &Hash, &Hash) -> bool>(keeper: &Keeper<P>) -> String {
	let mut said = mine_text(keeper);
	let _ = write!(said, "\n{}", rules_text(&keeper.aux().expect("kept").rules));
	said
}

/// What's followed: the operator's rules, then the defaults, those beside each other that
/// are alike in one line; and which of these aren't.
pub(crate) fn rules_text(rules: &Rules) -> String {
	let (own, by_default) = (rules.own(), rules.by_default());
	let mut said = match own.is_empty() && by_default.is_empty() {
		true => String::from("Following nothing"),
		false => String::from("Following:"),
	};
	for rule in own {
		let _ = write!(said, "\n{}", rule_text(rule));
	}
	if !by_default.is_empty() {
		said.push_str("\nBy default:");
	}
	for alike in runs(by_default) {
		let text = terms(&alike[0]);
		let _ = write!(said, "\n{}{text}", places(alike));
	}
	let stopped: Vec<Rule> = rules.stopped().copied().collect();
	if !stopped.is_empty() {
		let _ = write!(
			said,
			"\nStopped, of the defaults: {} ('follow DEPTH INDEX' takes one up again)",
			places(&stopped)
		);
	}
	if rules.has_no_defaults() {
		said.push_str("\nThe defaults aren't followed in this run: --no-default-follow");
	}
	said
}

/// `rules`, in order, in those runs that are beside each other and alike but for where
/// they are.
fn runs(rules: &[Rule]) -> impl Iterator<Item = &[Rule]> {
	rules.chunk_by(|a, b| {
		let next = (a.at.depth, a.at.index + 1) == (b.at.depth, b.at.index);
		next && Rule { at: b.at, ..*a } == *b
	})
}

/// Where `rules` are, in order: `(4, 0) to (4, 2), (4, 15)`.
fn places(rules: &[Rule]) -> String {
	let of = |run: &[Rule]| match run {
		[first, .., last] => format!("{} to {}", place(first.at), place(last.at)),
		_ => place(run[0].at),
	};
	runs(rules).map(of).collect::<Vec<_>>().join(", ")
}

fn mine_text<P: FnMut(&[u8], &Hash, &Hash) -> bool>(keeper: &Keeper<P>) -> String {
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

fn add<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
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
		Ok(()) => Ok(format!(
			"Our blocks have the leaf {} from the next one made. The root they commit to: {}",
			Hex(&value),
			Hex(&keeper.aux().expect("kept").mine.root())
		)),
		Err(refusal) => Err(refusal_text(refusal)),
	}
}

fn change<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
	verb: &str,
	which: Which,
) -> Result<String, String> {
	let done = keeper
		.aux_mine(|mine| match verb {
			"remove" => mine.remove(which).map(|_| ()),
			_ => mine.switch(which, verb == "on"),
		})
		.expect("kept");
	match done {
		Ok(()) => {
			let root = keeper.aux().expect("kept").mine.root();
			Ok(match root == [0; 32] {
				true => String::from("Our blocks commit to no leaves from the next one made"),
				false => format!(
					"Our blocks commit to the root {} from the next one made",
					Hex(&root)
				),
			})
		}
		Err(refusal) => Err(refusal_text(refusal)),
	}
}

fn fetch<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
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

/// The block at `height` of our chain: its id and `aux`. (The first's is a
/// message: it has no leaves.)
pub(crate) fn block<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &Keeper<P>,
	height: u32,
) -> Result<(Hash, Hash), String> {
	match keeper.header(height) {
		Ok(Some(header)) if height == 0 => Ok((header.id(), [0; 32])),
		Ok(Some(header)) => Ok((header.id(), header.aux)),
		Ok(None) => Err(format!("There's no block {height}")),
		Err(e) => Err(format!("Block {height} couldn't be read: {e}")),
	}
}

fn block_text<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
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

fn proof_text<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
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

fn drop_block<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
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

fn list_text<P: FnMut(&[u8], &Hash, &Hash) -> bool>(keeper: &Keeper<P>) -> String {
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
			one.height, one.leaves, one.bytes
		);
		leaves += one.leaves;
		bytes += one.bytes;
	}
	let _ = write!(
		said,
		"\n{} blocks, {leaves} leaves, {bytes} bytes",
		held.len()
	);
	said
}
