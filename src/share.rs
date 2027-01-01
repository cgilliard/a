//! The prompt's commands for what aux leaves are for (see
//! `docs/aux-leaves.md`): files shared at a position (`publish`, `follow`,
//! `show`), and timestamps (`stamp`, `verify`, `verify-proof`). `aux` and `file` are the
//! parts these are made of ([`crate::aux_console`]).

use crate::aux_console::{self, block, file_place, hex, place, position};
use crate::aux_file::{Files, Why as FileWhy};
use crate::aux_follow::{DEFAULTS, FILES_KEEP, MAX, Rule};
use crate::aux_kept::Why;
use crate::aux_own::{self, Kind, Mine, Own, Place, Which};
use crate::aux_tree::{LEAF_BYTES, Position};
use crate::console::{Reply, Request, StampToPay};
use crate::domain::Hash;
use crate::keeper::Keeper;
use crate::logger::UtcTime;
use crate::mining::Hex;
use crate::pool::Rules;
use crate::stamp::{BRANCH, Stamp};
use crate::wallet::{Stage, Wallet};
use std::fmt::Write as _;
use std::time::{Duration, UNIX_EPOCH};

/// The blocks back from the tip `show` and `publish` count.
const LAST: u32 = 100;
/// The blocks a followed file is kept, unless told.
const KEEP: &str = "keep=100";
const _: () = assert!(FILES_KEEP == 100);
/// And blocks' stamps.
const KEEP_STAMPS: &str = "keep=1008";
const _: () = assert!(crate::state::MAX_REORG == 1008);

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

/// `path` without the quotes around it, if it has any.
fn unquoted(path: &str) -> &str {
	(path.strip_prefix('"'))
		.and_then(|path| path.strip_suffix('"'))
		.unwrap_or(path)
}

/// The document of `FILE [> PROOF]`, and where its proof is to go: a `>`
/// after a space, out of quotes, as a shell has it. `None` if either's
/// missing.
fn document_and_place(text: &str) -> Option<(String, Option<String>)> {
	let (mut quoted, mut spaced, mut split) = (false, true, None);
	for (k, c) in text.char_indices() {
		match c {
			'"' => quoted = !quoted,
			'>' if spaced && !quoted => split = Some(k),
			_ => {}
		}
		spaced = c.is_whitespace();
	}
	let part = |text: &str| Some(unquoted(text.trim()).to_string()).filter(|s| !s.is_empty());
	match split {
		None => Some((part(text)?, None)),
		Some(k) => Some((part(&text[..k])?, Some(part(&text[k + 1..])?))),
	}
}

/// The paths of `PROOF [FILE]`: apart by spaces, but for those in quotes,
/// and one path with spaces that `is_there`. `None` if they're more than
/// two.
pub fn proof_and_document(
	text: &str,
	is_there: impl Fn(&str) -> bool,
) -> Option<(String, Option<String>)> {
	if is_there(text) {
		return Some((text.to_string(), None));
	}
	let mut rest = text.trim();
	let mut paths = Vec::new();
	while !rest.is_empty() {
		let (path, after) = match rest.strip_prefix('"') {
			Some(quoted) => quoted.split_once('"')?,
			None => rest.split_at(rest.find(char::is_whitespace).unwrap_or(rest.len())),
		};
		paths.push(path.to_string());
		rest = after.trim_start();
	}
	let mut paths = paths.into_iter();
	let two = (paths.next()?, paths.next());
	paths.next().is_none().then_some(two)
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
		"stamp-paid",
		"verify",
		"verify-proof",
		"stamp-of",
	]
	.contains(&command)
}

/// The answer to `line`, whose first word is `command`, one of these.
/// Allocates.
pub fn answer<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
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
						path: unquoted(after(line, 3)).to_string(),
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
		// The prompt's: the document's hash, and what it's called.
		("stamped", [hash, _, ..]) => hex(hash)
			.ok_or(String::from("not a hash"))
			.and_then(|hash| stamp(keeper, &hash, Some(after(line, 2)))),
		("stamp-paid", [fee, hash, _, ..]) => {
			let fee = fee.parse().ok();
			match hex(hash).ok_or(String::from("not a hash")) {
				Ok(hash) => match pay_stamp(keeper, &hash, Some(after(line, 3)), fee) {
					Ok(reply) => return reply,
					Err(said) => Err(said),
				},
				Err(said) => Err(said),
			}
		}
		("stamp-of", [hash, _, ..]) => match hex(hash) {
			Some(hash) => return stamp_of(keeper, &hash, after(line, 2)),
			None => Err(String::from("not a hash")),
		},
		("verify", [_, ..]) => match document_and_place(after(line, 1)) {
			Some((path, to)) => {
				return Reply::Verify { path, to };
			}
			None => Err(String::from("verify FILE|HASH [> PROOF]")),
		},
		("verify", _) => Err(String::from("verify FILE|HASH [> PROOF]")),
		("verify-proof", [_, ..]) => return Reply::VerifyProof(after(line, 1).to_string()),
		("verify-proof", _) => Err(String::from("verify-proof PROOF [FILE|HASH]")),
		_ => Err(format!("There's no command '{command}' like that")),
	};
	Reply::Text(said.unwrap_or_else(|said| said))
}

/// Whether a file can be published at `at`; or why not.
fn may_publish<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &Keeper<P>,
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

fn publish<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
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
	.map_err(aux_console::refusal_text)?;
	let mut said = format!(
		"Publishing {} ({len} bytes) at {}: our blocks name it from the next one made",
		Hex(hash),
		place(at)
	);
	if was.is_some_and(|was| was != *hash) {
		said.push_str(", in place of the one before");
	}
	let aux = keeper.aux().expect("kept");
	if let Some(why) = not_by_default(&aux.mine, &aux.files, at) {
		let _ = write!(said, "\n{why}");
	}
	if !keeper.aux().expect("kept").mines {
		let _ = write!(
			said,
			"\n{NOT_MINING}, so no block of ours will name it: it's held and served, for when a miner's do"
		);
	}
	Ok(said)
}

/// Why nodes that follow by default won't fetch what we publish at `at`, if they won't:
/// it's published all the same, as followers can agree on more, or elsewhere.
fn not_by_default(mine: &Mine, files: &Files, at: Position) -> Option<String> {
	let Some(rule) = DEFAULTS.iter().find(|rule| rule.at.contains(at)) else {
		return Some(format!(
			"Nodes don't follow {} by default, but what's at or under {} to {}: so only those told to ('follow {} {}') will fetch it",
			place(at),
			place(DEFAULTS[0].at),
			place(DEFAULTS[DEFAULTS.len() - 2].at),
			at.depth,
			at.index
		));
	};
	// (The leaves that name them come out of the same budget.)
	let ours = (mine.leaves().iter())
		.filter(|own| own.on && matches!(own.place, Place::At(of) if rule.at.contains(of)));
	let (mut count, mut bytes) = (0, 0);
	for own in ours {
		count += 1;
		bytes += LEAF_BYTES as u64 + files.get(&own.value).map_or(0, |held| held.len);
	}
	let with = match count {
		_ if bytes <= MAX => return None,
		1 => "",
		_ => "With what else we publish there, ",
	};
	Some(format!(
		"{with}{bytes} bytes a block is more than nodes fetch by default, {MAX} for all there is at {} (and {LEAF_BYTES} of them go to each file's place): only those told to take more ('follow {} {} max=SIZE') will have it all",
		place(rule.at),
		rule.at.depth,
		rule.at.index
	))
}

fn unpublish<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
	at: Position,
) -> Result<String, String> {
	let mine = &keeper.aux().expect("kept").mine;
	if !(mine.leaves().iter()).any(|own| own.kind == Kind::Standing && own.place == Place::At(at)) {
		return Err(format!("Nothing's published at {}", place(at)));
	}
	(keeper
		.aux_mine(|mine| mine.remove(Which::At(at)))
		.expect("kept"))
	.map_err(aux_console::refusal_text)?;
	Ok(format!(
		"No longer publishing at {}: the file is served for {} blocks yet",
		place(at),
		crate::state::MAX_REORG
	))
}

/// What we publish, and which of our last blocks named each: so it's seen
/// if they don't.
fn published<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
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

fn following<P: FnMut(&[u8], &Hash, &Hash) -> bool>(keeper: &Keeper<P>) -> String {
	aux_console::rules_text(&keeper.aux().expect("kept").rules)
}

fn follow<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
	words: &[&str],
) -> Result<String, String> {
	let mut words = words.to_vec();
	// Stamps name no files.
	if let [depth, index, ..] = words[..]
		&& position(depth, index) == Ok(BRANCH)
	{
		if !(words.iter()).any(|word| word.to_ascii_lowercase().starts_with("keep=")) {
			words.push(KEEP_STAMPS);
		}
		let rule = Rule::parse(words.into_iter())
			.map_err(|why| format!("follow DEPTH INDEX [keep=BLOCKS] [max=SIZE]: {why}"))?;
		return match rule.files {
			true => Err(format!(
				"{} is where stamps go, which name no files",
				place(BRANCH)
			)),
			false => aux_console::follow_rule(keeper, rule),
		};
	}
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
fn show<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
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

const STAMP_USAGE: &str = "stamp FILE|HASH [FEE|mine]";

/// What `stamp FILE|HASH [FEE|mine]` says.
#[derive(Debug, PartialEq, Eq)]
struct ToStamp {
	what: String,
	mine: bool,
	fee: Option<u64>,
}

/// `stamp`'s words: a path in quotes, or all of them if a file of that name
/// `is_there`, or what's before `mine` or a number at the end.
fn stamp_words(text: &str, is_there: impl Fn(&str) -> bool) -> Option<ToStamp> {
	let text = text.trim();
	let whole = |what: &str| ToStamp {
		what: what.to_string(),
		mine: false,
		fee: None,
	};
	if is_there(text) {
		return Some(whole(text));
	}
	let quoted = (text.strip_prefix('"')).and_then(|rest| rest.split_once('"'));
	let (path, mut rest) = match quoted {
		Some((path, rest)) => (Some(path), rest),
		None => (None, text),
	};
	let last = |rest: &str| {
		let at = rest.rfind(char::is_whitespace).map_or(0, |at| at + 1);
		// (Without quotes, the first word is the document's.)
		(at > 0 || path.is_some()).then_some(at)
	};
	let mut said = whole("");
	if let Some(at) = last(rest)
		&& let Ok(fee) = rest[at..].parse::<u64>()
	{
		said.fee = Some(fee);
		rest = rest[..at].trim_end();
	}
	if let Some(at) = last(rest)
		&& rest[at..].eq_ignore_ascii_case("mine")
	{
		// (A block of our own takes no fee.)
		if said.fee.is_some() {
			return None;
		}
		said.mine = true;
		rest = rest[..at].trim_end();
	}
	said.what = match path {
		Some(path) if rest.trim().is_empty() => path.to_string(),
		Some(_) => return None,
		None => rest.to_string(),
	};
	(!said.what.is_empty()).then_some(said)
}

/// `stamp`, of `text`: a document's path, or its hash, to go with a payment
/// in whoever's block takes it; or, if it says so, in a block of ours alone.
fn to_stamp<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
	text: &str,
) -> Result<Reply, String> {
	let is_there = |path: &str| std::path::Path::new(path).is_file();
	let ToStamp { what, mine, fee } = stamp_words(text, is_there).ok_or(STAMP_USAGE)?;
	// (Before a large document is read for nothing.)
	match mine {
		true if !keeper.aux().expect("kept").mines => {
			return Err(String::from(
				"This node doesn't mine: 'stamp FILE' sends it with a payment, for any miner",
			));
		}
		true => {}
		false => may_pay(keeper)?,
	}
	match hex(&what) {
		Some(hash) if mine => stamp(keeper, &hash, None).map(Reply::Text),
		Some(hash) => pay_stamp(keeper, &hash, None, fee),
		None => Ok(Reply::Hash {
			path: what,
			then: match (mine, fee) {
				(true, _) => String::from("stamped"),
				(false, None) => String::from("stamp-paid -"),
				(false, Some(fee)) => format!("stamp-paid {fee}"),
			},
		}),
	}
}

/// `why` a stamp can't be sent; and, if the node `mines`, what can be done instead.
fn or_mine(mines: bool, why: &str) -> String {
	match mines {
		true => format!("{why}. This node mines: 'stamp FILE mine' puts it in its own next block"),
		false => String::from(why),
	}
}

/// Whether a stamp can be sent with a payment, and its proof got back.
fn may_pay<P: FnMut(&[u8], &Hash, &Hash) -> bool>(keeper: &Keeper<P>) -> Result<(), String> {
	let aux = keeper.aux().expect("kept");
	if !aux.pays {
		let why = format!(
			"{} A stamp is sent with a payment",
			crate::console::NO_WALLET
		);
		return Err(or_mine(aux.mines, &why));
	}
	match aux.rules.over(BRANCH) {
		Some(rule) if rule.at.contains(BRANCH) => Ok(()),
		_ => Err(or_mine(
			aux.mines,
			"This node doesn't follow (4, 15), where stamps go, so the proof wouldn't get here: 'follow 4 15' first",
		)),
	}
}

/// The document `hash`, called `name`, to be stamped with a payment of
/// `fee` units a byte, or the pool's least: the wallet's to go on with ([`to_pay`]).
fn pay_stamp<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &Keeper<P>,
	hash: &Hash,
	name: Option<&str>,
	fee: Option<u64>,
) -> Result<Reply, String> {
	may_pay(keeper)?;
	if let Some(said) = stamped_already(keeper, hash, name) {
		return Err(said);
	}
	if let Some((state, true)) = sent_state(keeper, hash) {
		return Err(format!("That's being stamped already: {state}"));
	}
	Ok(Reply::Ask(Request::Stamp(StampToPay {
		hash: *hash,
		name: name.map(String::from),
		fee,
		mines: keeper.aux().expect("kept").mines,
	})))
}

/// The payment `wallet` sends `stamp` with, by the pool's `rules`: to be agreed to; or
/// why there's none.
pub(crate) fn to_pay(wallet: &Wallet, rules: &Rules, stamp: &StampToPay) -> Reply {
	let plan = wallet.plan_stamp(&stamp.hash, stamp.fee.unwrap_or(rules.min_fee), rules);
	let mut reply = crate::console::to_sign(wallet, plan);
	match &mut reply {
		Reply::Sign { plan, ask, .. } => {
			let what = match &stamp.name {
				Some(name) => format!("'{name}'"),
				None => Hex(&stamp.hash).to_string(),
			};
			*ask = format!(
				"Stamp {what} with a payment to yourself, fee: {}?",
				crate::console::coins(plan.fee)
			);
		}
		Reply::Text(why) => *why = or_mine(stamp.mines, why),
		_ => {}
	}
	reply
}

/// What there is to say once a stamp's been sent with a payment.
pub(crate) const SENT: &str = "\nThe stamp is made once a block has it: 'stamp' says how far it is";

/// How far the stamp of `hash` last sent with a payment is, if there's one
/// that may be made still, or that came to nothing in the last week; and
/// whether there's nothing to do but wait.
fn sent_state<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &Keeper<P>,
	hash: &Hash,
) -> Option<(String, bool)> {
	let aux = keeper.aux().expect("kept");
	// (One replaced by a payment that pays more is that one's.)
	let sent = (aux.sent.all.iter()).rfind(|sent| sent.hash == *hash)?;
	let tip = keeper.tip();
	let number = sent.row;
	Some(match sent.stage {
		Stage::Pending => (
			format!(
				"waiting for a block to take its payment, row {number} ('bump {number}' pays more)"
			),
			true,
		),
		Stage::Confirmed(height) => {
			let height = height as u32;
			let deep = tip.height.saturating_sub(height);
			let header = keeper.header(height).ok().flatten()?;
			let id = header.id();
			if (aux.stamps.get(hash)).is_some_and(|stamp| stamp.block.0 == id) {
				(format!("in block {height}"), true)
			} else if aux.left_out.contains(&(id, *hash)) {
				(
					format!(
						"block {height} took its payment, but not the stamp, or it had more than nodes keep: 'stamp' it again"
					),
					false,
				)
			} else if deep >= crate::state::MAX_REORG as u32 {
				return None;
			} else {
				(
					format!("in block {height}, waiting for a peer to send that block's stamps"),
					true,
				)
			}
		}
		_ if sent.secs + 7 * 86_400 > tip.time => (
			String::from("its payment was dropped before a block took it: 'stamp' it again"),
			false,
		),
		_ => return None,
	})
}

/// What to say if `hash` has a stamp that stands: one made already is older,
/// so better.
fn stamped_already<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &Keeper<P>,
	hash: &Hash,
	name: Option<&str>,
) -> Option<String> {
	let stamp = keeper.aux().expect("kept").stamps.get(hash)?;
	stands(keeper, &stamp).ok()?;
	Some(format!(
		"That's stamped already, in block {}: {} gives its proof",
		stamp.block.1,
		verify_text(name, hash)
	))
}

fn verify_text(name: Option<&str>, hash: &Hash) -> String {
	match name {
		Some(name) => format!("'verify {name}'"),
		None => format!("'verify {}'", Hex(hash)),
	}
}

fn stamp<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
	hash: &Hash,
	name: Option<&str>,
) -> Result<String, String> {
	let proof = verify_text(name, hash);
	if let Some(said) = stamped_already(keeper, hash, name) {
		return Ok(said);
	}
	if let Some((state, true)) = sent_state(keeper, hash) {
		return Err(format!("That's being stamped already: {state}"));
	}
	let own = Own {
		value: *hash,
		place: Place::Under(BRANCH),
		kind: Kind::Once,
		on: true,
		went: None,
	};
	match keeper.aux_mine(|mine| mine.add(own)).expect("kept") {
		Ok(()) | Err(aux_own::Refusal::Known) => Ok(format!(
			"Stamping {} in the next block of ours. Once it's there, {proof} gives its proof",
			Hex(hash)
		)),
		Err(refusal) => Err(aux_console::refusal_text(refusal)),
	}
}

fn stamps<P: FnMut(&[u8], &Hash, &Hash) -> bool>(keeper: &Keeper<P>) -> String {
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
	// Those sent with payments: the last week's, each once.
	let since = keeper
		.tip()
		.height
		.saturating_sub(crate::state::MAX_REORG as u32);
	let mut seen = Vec::new();
	for sent in &aux.sent.all {
		let old = matches!(sent.stage, Stage::Confirmed(height) if height < u64::from(since));
		if old || seen.contains(&sent.hash) {
			continue;
		}
		seen.push(sent.hash);
		if let Some((state, _)) = sent_state(keeper, &sent.hash) {
			said.push(format!("{} {state}", Hex(&sent.hash)));
		}
	}
	if said.is_empty() {
		said.push(String::from("Nothing's being stamped: stamp FILE"));
	}
	said.push(format!(
		"'verify FILE' gives a document's proof. They're kept in {}",
		aux.stamps.dir().display()
	));
	said.join("\n")
}

/// When the block of `stamp` was made, if it's our chain's and has the
/// stamp's leaf; or why it doesn't stand.
fn stands<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &Keeper<P>,
	stamp: &Stamp,
) -> Result<u64, String> {
	let (id, height) = stamp.block;
	let tip = keeper.tip().height;
	let header = match keeper.header(height) {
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

/// When it was, and whether that can change, for a stamp of `height` whose
/// block was made at `time`.
fn when<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &Keeper<P>,
	height: u32,
	time: u64,
) -> String {
	let made = UNIX_EPOCH
		.checked_add(Duration::from_secs(time))
		.map_or(String::from("no time"), |at| format!("{} UTC", UtcTime(at)));
	let since = keeper.tip().height - height;
	let left = (crate::state::MAX_REORG as u32).saturating_sub(since);
	let last = match left {
		0 => String::from("Final."),
		left => format!("Final in {left} more blocks: until then a reorg could undo it."),
	};
	format!("existed by {made} (block {height}). {last}")
}

/// How what was told as `name` is said: a document's path, or a hash.
fn called(name: &str) -> String {
	match hex(name) {
		Some(hash) => format!("the hash {}", Hex(&hash)),
		None => format!("'{name}'"),
	}
}

/// What `verify` says of the document called `name`, by what this node has,
/// and its proof, if there's one. Allocates.
fn stamp_of<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &Keeper<P>,
	hash: &Hash,
	name: &str,
) -> Reply {
	let name = called(name);
	let aux = keeper.aux().expect("kept");
	let stamp = aux.stamps.get(hash);
	let why = match stamp.as_ref().map(|stamp| stands(keeper, stamp)) {
		Some(Ok(time)) => {
			let stamp = stamp.expect("there's one");
			return Reply::Proof {
				said: format!("Proven: {name} {}", when(keeper, stamp.block.1, time)),
				proof: stamp.text(),
			};
		}
		Some(Err(why)) => Some(why),
		None => None,
	};
	let waits = (aux.mine.leaves().iter()).any(|own| own.kind == Kind::Once && own.value == *hash);
	if !waits && let Some((state, waiting)) = sent_state(keeper, hash) {
		return Reply::Text(match waiting {
			true => format!("Not yet: {name} is {state}"),
			false => format!("Not stamped: {name}: {state}"),
		});
	}
	Reply::Text(match (waits, why) {
		(true, None) => format!("Not yet: {name} is waiting for a block of ours"),
		(true, Some(why)) => {
			format!("Not now: {name} was stamped, but {why}. It's to go in another block of ours")
		}
		(false, Some(why)) => format!("Not proven: {name} was stamped, but {why}"),
		(false, None) => format!(
			"{name} has no stamp made here, as it is now. If you have its proof: verify-proof PROOF FILE|HASH"
		),
	})
}

/// The way from the hash of `stamp`, that holds, up to its block's header:
/// each hash as it's worked out, and the one beside it that the next takes,
/// with where they are.
fn path_text(stamp: &Stamp) -> String {
	let mut said = format!(
		"Its Merkle path, up to the header of block {}. Each node is the hash of the two lines before it:",
		stamp.block.1
	);
	let mut value = stamp.hash;
	for (k, (at, beside)) in stamp.paths.iter().enumerate() {
		let tree = match k + 1 == stamp.paths.len() {
			true => "the block's aux tree",
			false => "a tree of documents",
		};
		let _ = write!(said, "\n  In {tree}:");
		// (No place above the leaf's is longer.)
		let wide = place(*at).len();
		let mut line = |what: &str, at: Position, hash: &Hash| {
			let at = place(at);
			let _ = match *hash == [0; 32] {
				true => write!(said, "\n  {what:<15}{at:<wide$}  empty"),
				false => write!(said, "\n  {what:<15}{at:<wide$}  {}", Hex(hash)),
			};
		};
		line("value", *at, &value);
		let mut beside = beside.iter();
		let root = crate::aux_tree::path_of(&value, *at, beside.as_slice(), |pos, hash| {
			let what = match pos {
				Position::ROOT => "root",
				_ if pos == *at => "leaf",
				_ => "node",
			};
			line(what, pos, hash);
			if let Some(other) = beside.next() {
				let side = match pos.index & 1 {
					0 => "beside, right",
					_ => "beside, left",
				};
				line(side, pos.sibling(), other);
			}
		});
		value = root.expect("it holds");
	}
	let _ = write!(
		said,
		"\n  The root is the aux in the header of block {}",
		Hex(&stamp.block.0)
	);
	said
}

/// What `verify-proof` says of `stamp`: of the document called `name`, whose
/// hash it's been found to have; or of the hash alone. Allocates.
pub fn proven<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &Keeper<P>,
	stamp: &Stamp,
	name: Option<&str>,
) -> String {
	match (stands(keeper, stamp), name) {
		(Ok(time), Some(name)) => {
			let name = called(name);
			format!("Proven: {name} {}", when(keeper, stamp.block.1, time))
		}
		(Ok(time), None) => format!(
			"Valid: the hash {} {}\n{}\nNo document was checked against it: verify-proof PROOF FILE|HASH does",
			Hex(&stamp.hash),
			when(keeper, stamp.block.1, time),
			path_text(stamp)
		),
		(Err(why), _) => format!("Not proven: {why}"),
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	/// The path of a document in a tree of them, stamped as one, with where
	/// each hash is. (The hashes were worked out by another BLAKE3.)
	#[test]
	fn a_proofs_path_is_told_line_by_line() {
		let paths = [(1, 0, vec![2]), (4, 13, vec![0, 4, 0, 3])];
		let stamp = Stamp {
			hash: [1; 32],
			block: ([9; 32], 111),
			paths: (paths.into_iter())
				.map(|(depth, index, beside)| {
					let beside = beside.into_iter().map(|byte| [byte; 32]).collect();
					(Position::new(depth, index).unwrap(), beside)
				})
				.collect(),
		};
		let of = |byte: u8| Hex(&[byte; 32]).to_string();
		let expected = [
			"Its Merkle path, up to the header of block 111. Each node is the hash of the two lines before it:",
			"  In a tree of documents:",
			&format!("  value          (1, 0)  {}", of(1)),
			"  leaf           (1, 0)  46eafbf7a20862845bd476f0f4ca1e36307edd4234f0568a144c1da5a728d9b5",
			&format!("  beside, right  (1, 1)  {}", of(2)),
			"  root           (0, 0)  5e28cee12b1281c0a16a390149b55a6d4441e3d0d5ca63c8fc56d3cf60368a9d",
			"  In the block's aux tree:",
			"  value          (4, 13)  5e28cee12b1281c0a16a390149b55a6d4441e3d0d5ca63c8fc56d3cf60368a9d",
			"  leaf           (4, 13)  4f9b59b3dc6b9c4d37ef896cd8e4ba661c4b141d787a30e1fbd167574ccb645d",
			"  beside, left   (4, 12)  empty",
			"  node           (3, 6)   6629449801f0ca97595d6fa640980198d2799535bc47313b58fda4775555ac44",
			&format!("  beside, right  (3, 7)   {}", of(4)),
			"  node           (2, 3)   6f4adb042fb7512e5ed8d61e217e82331669b769664b338205206cd13f061639",
			"  beside, left   (2, 2)   empty",
			"  node           (1, 1)   13972052423423f6ca1e7ee30956b25cce0aede008b344efffda979101cb718d",
			&format!("  beside, left   (1, 0)   {}", of(3)),
			"  root           (0, 0)   5572779b761d81d998d455a280060df0792410611d45acd144285bb6c527dbbd",
			&format!("  The root is the aux in the header of block {}", of(9)),
		];
		assert_eq!(path_text(&stamp), expected.join("\n"));
	}

	#[test]
	fn a_stamps_document_and_how_it_goes_are_told_apart() {
		let split = |text| {
			let there = |path: &str| ["report 5", "gold mine"].contains(&path);
			stamp_words(text, there).map(|to| (to.what, to.mine, to.fee))
		};
		let is = |what: &str, mine, fee| Some((what.to_string(), mine, fee));
		assert_eq!(split("a.pdf"), is("a.pdf", false, None));
		assert_eq!(split("my file.pdf"), is("my file.pdf", false, None));
		assert_eq!(split("my file.pdf 30"), is("my file.pdf", false, Some(30)));
		assert_eq!(split("a.pdf mine"), is("a.pdf", true, None));
		assert_eq!(split("my file.pdf  MINE "), is("my file.pdf", true, None));
		// A block of our own takes no fee.
		assert_eq!(split("a.pdf mine 30"), None);
		// A file of that name, or in quotes; and one called what they are.
		assert_eq!(split("report 5"), is("report 5", false, None));
		assert_eq!(split("gold mine"), is("gold mine", false, None));
		assert_eq!(split("gold mine mine"), is("gold mine", true, None));
		assert_eq!(split("report 5 6"), is("report 5", false, Some(6)));
		assert_eq!(split("\"a 5\""), is("a 5", false, None));
		assert_eq!(split("\"a 5\" 6"), is("a 5", false, Some(6)));
		assert_eq!(split("\"a mine\" mine"), is("a mine", true, None));
		assert_eq!(split("\"a\" mine 6"), None);
		assert_eq!(split("mine"), is("mine", false, None));
		assert_eq!(split("5"), is("5", false, None));
		assert_eq!(split("\"a\" b"), None);
		assert_eq!(split("\"\""), None);
		assert_eq!(split(""), None);
	}

	#[test]
	fn a_documents_path_and_its_proofs_are_told_apart() {
		let two = |a: &str, b: &str| Some((a.to_string(), Some(b.to_string())));
		let one = |a: &str| Some((a.to_string(), None));
		let split = document_and_place;
		assert_eq!(split("a.pdf"), one("a.pdf"));
		assert_eq!(split("my file.pdf"), one("my file.pdf"));
		assert_eq!(split("a.pdf > a.proof"), two("a.pdf", "a.proof"));
		assert_eq!(
			split("my file.pdf >my own.proof"),
			two("my file.pdf", "my own.proof")
		);
		assert_eq!(split("\"a > b\" > \"c > d\""), two("a > b", "c > d"));
		assert_eq!(split("a->b"), one("a->b"));
		assert_eq!(split("a >"), None);
		assert_eq!(split("> a"), None);
		assert_eq!(split("\"\""), None);
		let split = |text| proof_and_document(text, |path| path == "a mail.txt");
		assert_eq!(split("a.proof"), one("a.proof"));
		assert_eq!(split("a.proof  a.pdf"), two("a.proof", "a.pdf"));
		assert_eq!(split("a mail.txt"), one("a mail.txt"));
		assert_eq!(
			split("\"a mail.txt\" \"my file\""),
			two("a mail.txt", "my file")
		);
		assert_eq!(split("a.proof my file.pdf"), None);
		assert_eq!(split("\"a.proof"), None);
	}
}
