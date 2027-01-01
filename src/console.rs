//! The node's prompt: what's typed at its terminal, and what's said back.
//!
//! A line typed goes to the thread that has what it's about ([`Request::is_for_wallet`]):
//! the wallet's own ([`answer_of_wallet`]), or the network thread, for all else
//! ([`answer`]). That answers with text, or with what's to be done here first, or asked
//! of the other. Neither waits for a block to be applied, so there's an answer at once.
//! Signing is done here, on the prompt's own thread, as it takes about a quarter of a
//! second a key; and so is anything that needs the wallet's password, which is asked for
//! here and kept no longer than it's needed. The keys are made from the secret as they're
//! needed, and let go after.
//!
//! What's said goes to stdout. Where stdin is no terminal (a node run in
//! the background, with its input from nowhere), there's no prompt: lines
//! are read as they come, and at the end of them the prompt ends; the node
//! goes on.
//!
//! As the reference has it (`tmp/z/src/console.rs`), without slates: a
//! payment is `send`, one transaction given to the pool.

use crate::address;
use crate::coins::COIN;
use crate::domain::Hash;
use crate::error::Code;
use crate::keeper::Keeper;
use crate::mining::Hex;
use crate::name::{self, Name, Record};
use crate::network::Network;
use crate::peers::{self, Peers, Report, Shown, State};
use crate::platform;
use crate::pool::{Refusal, Rules, Texts};
use crate::rand::Rng;
use crate::sphincs::{self, SIGNATURE_SIZE};
use crate::state::Reading;
use crate::state_tree::Pages;
use crate::transaction::{self, MEMO, Memo};
use crate::wallet::{
	self, Amount, Entropy, GIVE, Incoming, Keys, Kind, Naming, Plan, Stage, Unpaid, Wallet,
};
use std::fmt::Write as _;
use std::io::{self, BufRead, Write};
use std::sync::Mutex;
use std::time::{Duration, Instant};

/// What the prompt asks of the network thread, or the wallet's.
pub enum Request {
	/// A line typed.
	Line(String),
	/// A plan, signed: to be given to the pool.
	Signed(Box<Plan>, Vec<u8>),
	/// The wallet's secret, locked anew.
	Record(Vec<u8>),
	/// Whether this stamp stands (`verify-proof`), and the document it was
	/// found to be of, if one was given.
	Proof(crate::stamp::Stamp, Option<String>),
	/// What the network thread says of the chain (`status`): for the wallet's part, after
	/// that.
	Status(String),
	/// A stamp the network thread says can be sent, to be paid for.
	Stamp(StampToPay),
}

/// A stamp to be sent with a payment.
pub struct StampToPay {
	pub hash: Hash,
	/// What the document's called, if that's known.
	pub name: Option<String>,
	/// Units a byte, or the pool's least.
	pub fee: Option<u64>,
	/// Whether the node mines: then there's another way.
	pub mines: bool,
}

impl Request {
	/// Whether it's the wallet thread that answers it.
	pub fn is_for_wallet(&self) -> bool {
		match self {
			Self::Line(line) => {
				let command = line.split_whitespace().next().unwrap_or_default();
				let command = command.to_ascii_lowercase();
				let others = ["help", "status", "peers", "aux", "file"];
				!others.contains(&&*command) && !crate::share::is_command(&command)
			}
			Self::Signed(..) | Self::Record(_) | Self::Status(_) | Self::Stamp(_) => true,
			Self::Proof(..) => false,
		}
	}
}

/// What's answered.
pub enum Reply {
	Text(String),
	/// This is to be asked, and answers it.
	Ask(Request),
	/// A plan to be signed, once `ask` is said yes to; and the wallet's
	/// secret, for its keys.
	Sign {
		plan: Box<Plan>,
		ask: String,
		record: Vec<u8>,
	},
	/// The wallet's secret: for its phrase to be shown, or, if `set`, its
	/// password to be set.
	Secret {
		record: Vec<u8>,
		set: bool,
	},
	/// The file at `path` to be held: copied into `dir`, with its tree, on
	/// the prompt's thread (`aux_file::import`), then told of
	/// (`then HASH`).
	Import {
		dir: std::path::PathBuf,
		path: String,
		then: String,
	},
	/// The file at `path` to be hashed, on the prompt's thread, then told
	/// of (`then HASH PATH`, the path in full).
	Hash {
		path: String,
		then: String,
	},
	/// The document at `path` to be hashed, unless that's its hash, then asked about (`stamp-of
	/// HASH PATH`); its proof goes to the file at `to`, if that's told.
	Verify {
		path: String,
		to: Option<String>,
	},
	/// What `verify` found: what to say, and the proof, to show or save.
	Proof {
		said: String,
		proof: String,
	},
	/// The proof, and the document if there's one, that `verify-proof` was
	/// told, to be read; then asked about ([`Request::Proof`]).
	VerifyProof(String),
}

impl Reply {
	/// With `more` after what's said.
	pub fn and(self, more: &str) -> Self {
		match self {
			Self::Text(said) => Self::Text(said + more),
			other => other,
		}
	}
}

pub const HELP: &str = "\
status                          The chain's tip, the pool, and the wallet's balance
pool                            What the pool holds
peers [all]                     The peer table: who we're connected to and who we're trying, and
                                who's banned; with all, the address book's other addresses too
address [N]                     The wallet's address N (0 if not given), to be paid to
balance                         What the wallet holds, and what of it can be spent now
outputs [all]                   The wallet's outputs; with all, those spent too
txs [ROW|pending|all]           The wallet's history: the last 20 rows, one, those in the pool, or all
send AMOUNT|all ADDRESS [MEMO] [FEE]
                                Pay AMOUNT coins (or all that can be spent) to ADDRESS, with the
                                number MEMO (0x and its digits in base sixteen will do), paying
                                FEE units a byte [default: the pool's least].
                                ADDRESS may be @NAME: the address the name stands for
bump ROW [FEE]                  Pay more for row ROW's payment, still in the pool
cancel ROW [FEE]                Replace row ROW's payment with one paying it all back
resend ROW                      Give row ROW's payment to the pool again
name NAME                       NAME's record, if it's registered
names                           The wallet's names, and those it's committed to
commit NAME [ADDRESS] [FEE]     Commit to registering NAME, to stand for ADDRESS [default: address 0]
reveal NAME [ADDRESS] [FEE]     Register NAME, committed to 6 to 288 blocks before (ADDRESS, if
                                not the one committed to: as for a wallet made again from its phrase)
update NAME ADDRESS [FEE]       Make the wallet's name NAME stand for ADDRESS
give NAME ADDRESS [FEE]         Hand the wallet's name NAME on to ADDRESS, to own and stand for
publish DEPTH INDEX PATH        Share a file: our blocks name it at (DEPTH, INDEX), and followers
                                fetch it. Again, with a new file, to put it in place of the old
publish                         What we publish, and how many of our last blocks named it
unpublish DEPTH INDEX           Stop
follow DEPTH INDEX [keep=BLOCKS] [max=SIZE]
                                Fetch the files blocks name at or under (DEPTH, INDEX) whenever
                                they change, and serve them. Each is kept BLOCKS after the last
                                block naming it (default 100); max is the bytes fetched a block
                                (default 1M). Nodes follow (4, 0) to (4, 14) by default, and the
                                stamps at (4, 15); this takes the place of those it overlaps
follow                          What we follow
unfollow DEPTH INDEX            Stop, for good: one of those followed by default too
show DEPTH INDEX                What the last 100 blocks name there, and where each file is
stamp FILE|HASH [FEE]           Prove a document was there by now: its hash goes in a block. Nobody
                                sees the document. It's sent with a payment to yourself, at FEE
                                units a byte, once you agree to it (stamps go under (4, 15))
stamp FILE|HASH mine            The same, free, in the next block this node mines itself
stamp                           What's being stamped, and what it waits for
verify FILE|HASH [> PROOF]      Whether a document's stamped, and its proof: shown, or saved to PROOF
verify-proof PROOF [FILE|HASH]  Check a proof, and that it's of FILE, or of HASH (paths with spaces
                                in quotes)
aux ...                         For developers: aux leaves, block by block ('aux help')
file ...                        For developers: the files held, by hash ('file help')
seed                            Print the wallet recovery phrase
password                        Set the wallet's password, or take it away
quit, exit                      Stop the node, at once
help                            This";

/// How many rows `txs` shows unless told.
const ROWS: usize = 20;

/// `units` as coins: the fraction to as few places as it needs.
pub fn coins(units: u64) -> String {
	let (whole, part) = (units / COIN, units % COIN);
	if part == 0 {
		return format!("{whole}");
	}
	let part = format!("{part:010}");
	format!("{whole}.{}", part.trim_end_matches('0'))
}

/// The units that `text` says in coins: up to ten places after the point.
pub fn units(text: &str) -> Option<u64> {
	let (whole, part) = text.split_once('.').unwrap_or((text, ""));
	let digits = |s: &str| s.bytes().all(|b| b.is_ascii_digit());
	if (whole.is_empty() && part.is_empty()) || !digits(whole) || !digits(part) || part.len() > 10 {
		return None;
	}
	let whole: u64 = if whole.is_empty() {
		0
	} else {
		whole.parse().ok()?
	};
	let part: u64 = format!("{part:0<10}").parse().ok()?;
	whole.checked_mul(COIN)?.checked_add(part)
}

/// A memo as it's typed: a number below 2^128, or that in base sixteen, after `0x`. Its
/// highest byte is first, so 16 bytes typed as digits are those bytes, in their order.
fn memo_of(text: &str) -> Option<Memo> {
	let number = match text.strip_prefix("0x") {
		// (Else a sign after it would be taken.)
		Some(digits) if digits.starts_with('+') => return None,
		Some(digits) => u128::from_str_radix(digits, 16),
		None => text.parse(),
	};
	Some(number.ok()?.to_be_bytes())
}

/// And as it's told: one below 2^64 as a number that was handed out, a longer one as one
/// drawn at random, all its digits in base sixteen.
fn memo_text(memo: &Memo) -> String {
	let number = u128::from_be_bytes(*memo);
	match u64::try_from(number) {
		Ok(number) => number.to_string(),
		Err(_) => format!("{number:#034x}"),
	}
}

/// The network thread's answer to `request`, with `keeper`'s chain and aux leaves, and
/// the peer table `peers` if there's one.
pub fn answer<P: FnMut(&[u8], &Hash, &Hash) -> bool>(
	keeper: &mut Keeper<P>,
	request: Request,
	peers: Option<&Mutex<Peers>>,
) -> Reply {
	match request {
		Request::Line(line) => match peers_line(&line) {
			Some(all) => Reply::Text(match (all, peers) {
				(None, _) => String::from("peers [all]"),
				(Some(_), None) => String::from("There's no peer table."),
				(Some(all), Some(peers)) => {
					// The lock only to copy the table: the text is made after.
					let report = peers.lock().unwrap().report(Instant::now(), all);
					peers_text(&report, all)
				}
			}),
			None => line_answer(keeper, &line),
		},
		Request::Proof(stamp, name) => {
			Reply::Text(crate::share::proven(keeper, &stamp, name.as_deref()))
		}
		request => Reply::Ask(request),
	}
}

/// How a transaction's given to the pool: what came of it, or none if it has stopped.
pub type Offer<'a> = dyn FnMut(&[u8]) -> Option<Result<Hash, Refusal>> + 'a;

/// What the wallet thread answers by.
pub struct Desk<'a, P> {
	/// The node's wallet, if it has one; and how much of the state it has read so far, in
	/// hundredths, if it's reading it.
	pub wallet: Option<(&'a mut Wallet, Option<u64>)>,
	/// The state, as after the last block applied.
	pub state: Reading<'a, P>,
	/// What the pool holds, by which rules; and how it's given more.
	pub pool: (&'a Texts, Rules),
	pub offer: &'a mut Offer<'a>,
	/// How many of the wallet's addresses are given out.
	pub give_out: u32,
	/// The time, in seconds.
	pub secs: u64,
}

/// The wallet thread's answer to `request`, by what's at `desk`.
pub fn answer_of_wallet<P: Pages>(desk: Desk<P>, request: Request) -> Reply {
	let text = |text: &str| Reply::Text(text.into());
	let request = match request {
		Request::Line(line) => return wallet_line(desk, &line),
		request => request,
	};
	let Some((wallet, reading)) = desk.wallet else {
		return match request {
			Request::Status(said) => Reply::Text(said),
			_ => text(NO_WALLET),
		};
	};
	let (texts, rules) = desk.pool;
	match request {
		Request::Signed(plan, bytes) => {
			Reply::Text(signed(wallet, desk.offer, &plan, bytes, desk.secs))
		}
		Request::Record(record) => {
			wallet.set_record(record);
			text("The wallet's password is set.")
		}
		Request::Status(said) => {
			let coming = unconfirmed(wallet, texts, &desk.state);
			Reply::Text(said + &wallet_status(wallet, &coming) + &so_far(reading))
		}
		Request::Stamp(stamp) => match reading {
			Some(read) => Reply::Text(not_yet(read)),
			None => crate::share::to_pay(wallet, &rules, &stamp),
		},
		request => Reply::Ask(request),
	}
}

/// What's said with what the wallet holds, while it's reading the state for it: `read`
/// hundredths of it so far.
fn so_far(read: Option<u64>) -> String {
	read.map_or_else(String::new, |read| {
		format!("\nThe wallet is reading the state for what it holds: this is of the first {read}%")
	})
}

/// What's said to what can't be done till it has.
fn not_yet(read: u64) -> String {
	format!(
		"The wallet is reading the state for what it holds, and has read {read}% of it: try again once it's done ('status' says)"
	)
}

/// What the pool's transactions pay `wallet`, held to `state`. Allocates.
fn unconfirmed<P: Pages>(wallet: &Wallet, texts: &Texts, state: &Reading<P>) -> Vec<Incoming> {
	// (One at a time, so the pool can change meanwhile.)
	let held = texts.ids().into_iter().filter_map(|id| texts.get(&id));
	// Those our tip's block took may be in the pool for a moment more.
	let there = |position| matches!(state.get(position), Ok(Some(_)));
	wallet.unconfirmed(held, |transaction| transaction.positions().all(there))
}

/// The mempool stops only as the chain does, which is logged.
const NO_POOL: &str = "The pool couldn't take it: it has stopped (see the main log).";

pub(crate) const NO_WALLET: &str = "There's no wallet: the node was started with --no-wallet.";

/// Whether `line` is `peers`: if so, with `all` or not, or `None` for
/// anything else after it.
fn peers_line(line: &str) -> Option<Option<bool>> {
	let mut words = line.split_whitespace();
	if !words.next()?.eq_ignore_ascii_case("peers") {
		return None;
	}
	Some(match (words.next(), words.next()) {
		(None, _) => Some(false),
		(Some(all), None) if all.eq_ignore_ascii_case("all") => Some(true),
		_ => None,
	})
}

/// A length of time as `peers` tells it: to the second under an hour, to
/// the minute under a day, else to the hour.
fn span(d: Duration) -> String {
	let s = d.as_secs();
	if s < 60 {
		format!("{s}s")
	} else if s < 3600 {
		format!("{}m {:02}s", s / 60, s % 60)
	} else if s < 86_400 {
		format!("{}h {:02}m", s / 3600, s % 3600 / 60)
	} else {
		format!("{}d {:02}h", s / 86_400, s % 86_400 / 3600)
	}
}

/// A round trip, in milliseconds.
fn millis(d: Duration) -> String {
	format!("{:.2} ms", d.as_secs_f64() * 1000.0)
}

/// What a peer table entry is, by why it's there; and where it is: active
/// (connected, and it took us as a peer), answered (connected, but it
/// hasn't shown it took us yet), or inactive (we're introducing ourselves
/// to it, and it hasn't answered).
fn kind_text(peer: &Shown) -> (&'static str, &'static str) {
	let kind = match peer.kind {
		peers::Kind::Fixed => "fixed",
		peers::Kind::Dialed => "dialed",
		peers::Kind::Seed => "seed",
		peers::Kind::Inbound => "inbound",
	};
	let state = match (peer.state, peer.accepted) {
		(State::Introducing, _) => "inactive",
		(State::Connected, true) => "active",
		(State::Connected, false) => "answered",
	};
	(kind, state)
}

/// The peer table, as `peers` tells it: a line of counts, then an entry a
/// line, then who's banned; and with `all`, the book's other addresses.
fn peers_text(report: &Report, all: bool) -> String {
	let connected = |inbound: bool| {
		let of = report.peers.iter().filter(|p| p.state == State::Connected);
		of.filter(|p| p.kind.outbound() != inbound).count()
	};
	let (outbound, inbound) = (connected(false), connected(true));
	let trying = report.peers.len() - outbound - inbound;
	let mut said = format!(
		"{} connected ({outbound} outbound, {inbound} inbound), {trying} inactive; \
		 {} addresses known ({} tried); {} banned",
		outbound + inbound,
		report.book,
		report.tried,
		report.bans.len()
	);
	if !report.peers.is_empty() {
		let _ = write!(
			said,
			"\n{:<21}  {:<7}  {:<8}  {:>7}  {:>7}  ping",
			"address", "kind", "state", "for", "heard"
		);
	}
	for peer in &report.peers {
		let (kind, state) = kind_text(peer);
		let connected = peer.state == State::Connected;
		let heard = match connected {
			true => span(peer.heard),
			false => String::from("-"),
		};
		let ping = match (connected, peer.rtt) {
			(true, Some(rtt)) => format!("{} (least {})", millis(rtt.last), millis(rtt.min)),
			(false, _) if peer.attempts > 0 => format!("- ({} tries)", peer.attempts),
			_ => String::from("-"),
		};
		let _ = write!(
			said,
			"\n{:<21}  {kind:<7}  {state:<8}  {:>7}  {heard:>7}  {ping}",
			peer.addr.to_string(),
			span(peer.since),
		);
	}
	for &(ip, port, left) in &report.bans {
		let who = match port {
			0 => format!("{ip} (all its ports)"),
			port => format!("{ip}:{port}"),
		};
		let _ = write!(said, "\nbanned {who} for {} more", span(left));
	}
	if all {
		match report.known.is_empty() {
			true => said += "\nThe address book has no other addresses.",
			false => {
				let _ = write!(
					said,
					"\nThe address book's other addresses:\n{:<21}  {:<7}  {:>7}  failed",
					"address", "", "seen"
				);
			}
		}
		for known in &report.known {
			let tried = if known.tried { "tried" } else { "untried" };
			let _ = write!(
				said,
				"\n{:<21}  {tried:<7}  {:>7}  {}",
				known.addr.to_string(),
				span(known.seen),
				known.attempts
			);
		}
	}
	said
}

fn line_answer<P: FnMut(&[u8], &Hash, &Hash) -> bool>(keeper: &mut Keeper<P>, line: &str) -> Reply {
	let words: Vec<&str> = line.split_whitespace().collect();
	let (command, args) = words.split_first().unwrap_or((&"", &[]));
	match command.to_ascii_lowercase().as_str() {
		"help" => Reply::Text(String::from(HELP)),
		"status" => Reply::Ask(Request::Status(status(keeper))),
		"aux" => Reply::Text(crate::aux_console::answer(keeper, args)),
		"file" => crate::aux_console::file_answer(keeper, line),
		command if crate::share::is_command(command) => crate::share::answer(keeper, command, line),
		_ => Reply::Ask(Request::Line(line.into())),
	}
}

/// How the pool stands, `held` being how many it holds and their bytes.
fn pool_text((count, bytes): (usize, usize)) -> String {
	format!("The pool holds {count} transactions, {bytes} bytes")
}

fn wallet_line<P: Pages>(desk: Desk<P>, line: &str) -> Reply {
	let words: Vec<&str> = line.split_whitespace().collect();
	let Some((&command, args)) = words.split_first() else {
		return Reply::Text(String::new());
	};
	let command = command.to_ascii_lowercase();
	let text = |text: String| Reply::Text(text);
	let (state, (texts, rules)) = (&desk.state, desk.pool);
	match command.as_str() {
		"pool" => return text(pool_text(texts.held())),
		"name" => {
			let Some(name) = args.first() else {
				return text(String::from("name NAME"));
			};
			return text(
				match name_of(name).and_then(|name| record_of(state, &name)) {
					Ok((name, None)) => format!("{name} isn't registered"),
					Ok((_, Some(record))) => record_text(&record),
					Err(said) => said,
				},
			);
		}
		_ => {}
	}
	let Some((wallet, reading)) = desk.wallet else {
		let known = [
			"address", "balance", "outputs", "txs", "send", "bump", "cancel", "resend", "seed",
			"password", "names", "commit", "reveal", "update", "give",
		];
		return text(match known.contains(&command.as_str()) {
			true => String::from(NO_WALLET),
			false => format!("There's no command '{command}': 'help' says what there are"),
		});
	};
	let fee_of = |at: usize| match args.get(at) {
		None => Some(rules.min_fee),
		Some(fee) => fee.parse::<u64>().ok(),
	};
	let row_of = |at: usize| args.get(at).and_then(|row| row.parse::<u32>().ok());
	let pays = [
		"send", "bump", "cancel", "resend", "commit", "reveal", "update", "give",
	];
	if let Some(read) = reading.filter(|_| pays.contains(&command.as_str())) {
		return text(not_yet(read));
	}
	// What the pool's payments pay the wallet: read only where it's shown.
	let coming = |wallet: &Wallet| unconfirmed(wallet, texts, state);
	match command.as_str() {
		"address" => {
			let number = match args.first() {
				None => Some(0),
				Some(n) => n.parse::<u32>().ok(),
			};
			let count = desk.give_out.min(wallet.addresses().len() as u32);
			match number.filter(|n| *n < count) {
				Some(n) => text(address::encode(&wallet.addresses()[n as usize])),
				None => text(format!("An address is a number from 0 to {}", count - 1)),
			}
		}
		"balance" => text(balance(wallet, &coming(wallet)) + &so_far(reading)),
		"outputs" => match args.first().copied() {
			None => text(outputs(wallet, &coming(wallet), false) + &so_far(reading)),
			Some("all") => text(outputs(wallet, &coming(wallet), true) + &so_far(reading)),
			Some(_) => text(String::from("outputs [all]")),
		},
		"txs" => text(rows(wallet, &coming(wallet), args.first().copied())),
		"send" => {
			let (Some(amount), Some(to)) = (args.first(), args.get(1)) else {
				return text(String::from("send AMOUNT|all ADDRESS [MEMO] [FEE]"));
			};
			let amount = match amount.eq_ignore_ascii_case("all") {
				true => Some(Amount::All),
				false => units(amount).map(Amount::Units),
			};
			let Some(amount) = amount else {
				return text(format!("'{}' isn't an amount of coins", args[0]));
			};
			let to = match address_of(state, to) {
				Ok(to) => to,
				Err(said) => return text(said),
			};
			let memo = match args.get(2) {
				None => Some([0; MEMO]),
				Some(memo) => memo_of(memo),
			};
			let Some(memo) = memo else {
				return text(format!(
					"'{}' isn't a memo: a number below 2^128, or 0x and up to 32 digits in base sixteen",
					args[2]
				));
			};
			let Some(fee) = fee_of(3) else {
				return text(format!(
					"'{}' isn't a fee: a number of units a byte",
					args[3]
				));
			};
			to_sign(wallet, wallet.plan(&to, &memo, amount, fee, &rules))
		}
		"bump" | "cancel" => {
			let Some(row) = row_of(0) else {
				return text(format!("{command} ROW [FEE]"));
			};
			let Some(fee) = fee_of(1) else {
				return text(format!(
					"'{}' isn't a fee: a number of units a byte",
					args[1]
				));
			};
			let plan = match command.as_str() {
				"bump" => wallet.bump(row, fee, &rules),
				_ => wallet.cancel(row, fee, &rules),
			};
			to_sign(wallet, plan)
		}
		"resend" => {
			let Some(row) = row_of(0) else {
				return text(String::from("resend ROW"));
			};
			let pending = wallet
				.row(row)
				.is_some_and(|r| matches!(r.stage, Stage::Pending | Stage::Dropped));
			let bytes = wallet.bytes_of(row).filter(|_| pending).map(<[u8]>::to_vec);
			let Some(bytes) = bytes else {
				return text(format!(
					"Row {row} is no payment of the wallet's that isn't in a block"
				));
			};
			text(match (desk.offer)(&bytes) {
				Some(Ok(_) | Err(Refusal::Known)) => {
					wallet.resent(row);
					format!("Row {row} is in the pool")
				}
				Some(Err(refusal)) => format!("The pool refused it: {refusal:?}"),
				None => String::from(NO_POOL),
			})
		}
		"names" => text(names(state, wallet) + &so_far(reading)),
		"commit" | "reveal" => {
			let Some(name) = args.first() else {
				return text(format!("{command} NAME [ADDRESS] [FEE]"));
			};
			let value = match args.get(1) {
				None => None,
				Some(to) => match address_of(state, to) {
					Ok(to) => Some(to),
					Err(said) => return text(said),
				},
			};
			let Some(fee) = fee_of(2) else {
				return text(format!(
					"'{}' isn't a fee: a number of units a byte",
					args[2]
				));
			};
			let naming = match command.as_str() {
				"commit" => to_commit(state, wallet, name, value),
				_ => to_reveal(state, wallet, name, value),
			};
			match naming {
				Ok(naming) => to_sign(wallet, wallet.plan_names(naming, fee, &rules)),
				Err(said) => text(said),
			}
		}
		"update" | "give" => {
			let (Some(name), Some(to)) = (args.first(), args.get(1)) else {
				return text(format!("{command} NAME ADDRESS [FEE]"));
			};
			let to = match address_of(state, to) {
				Ok(to) => to,
				Err(said) => return text(said),
			};
			let Some(fee) = fee_of(2) else {
				return text(format!(
					"'{}' isn't a fee: a number of units a byte",
					args[2]
				));
			};
			match to_update(state, wallet, name, to, command == "give") {
				Ok(naming) => to_sign(wallet, wallet.plan_names(naming, fee, &rules)),
				Err(said) => text(said),
			}
		}
		"seed" | "password" => Reply::Secret {
			record: wallet.record().to_vec(),
			set: command == "password",
		},
		_ => text(format!(
			"There's no command '{command}': 'help' says what there are"
		)),
	}
}

/// The name `text` is; or why it isn't one.
fn name_of(text: &str) -> Result<Name, String> {
	Name::new(text).ok_or_else(|| format!("'{text}' isn't a name: 1 to 32 of a to z, 0 to 9 and _"))
}

/// The height of the last block `state` is after.
fn height_of<P: Pages>(state: &Reading<P>) -> u32 {
	u32::try_from(state.blocks()).unwrap_or(u32::MAX)
}

/// The record of `name` in the state, if it's registered.
fn record_of<P: Pages>(state: &Reading<P>, name: &Name) -> Result<(Name, Option<Record>), String> {
	match state.name(name.place()) {
		Ok(held) => Ok((*name, held.and_then(|held| Record::from_bytes(&held)))),
		Err(e) => Err(format!("The state couldn't be read: {e}")),
	}
}

/// The height of the block of the commitment `commitment`, if its slot keeps
/// it: of the blocks whose commitments may still be revealed.
fn committed_at<P: Pages>(state: &Reading<P>, commitment: &Hash) -> Result<Option<u32>, String> {
	let tip = height_of(state);
	for height in tip.saturating_sub(name::REVEAL_UNTIL - 1)..=tip {
		let slot = state
			.slot_of(height)
			.map_err(|e| format!("The state couldn't be read: {e}"))?;
		if slot.is_some_and(|slot| slot.commitment == *commitment) {
			return Ok(Some(height));
		}
	}
	Ok(None)
}

/// The address `text` says: an address, or `@NAME`, the one the name stands
/// for.
fn address_of<P: Pages>(state: &Reading<P>, text: &str) -> Result<transaction::Address, String> {
	let Some(name) = text.strip_prefix('@') else {
		return address::of(text).ok_or_else(|| format!("'{text}' isn't an address"));
	};
	match record_of(state, &name_of(name)?)? {
		(_, Some(record)) => Ok(record.value),
		(name, None) => Err(format!("{name} isn't registered")),
	}
}

fn record_text(record: &Record) -> String {
	format!(
		"{}\nowner  {}\nvalue  {}\ndata   {}",
		record.name,
		address::encode(&record.owner),
		address::encode(&record.value),
		Hex(&record.data)
	)
}

/// What a record of `name` the wallet registers is: owned by its address 0,
/// standing for `value` or address 0.
fn new_record(wallet: &Wallet, name: Name, value: Option<transaction::Address>) -> Record {
	let owner = wallet.addresses()[0];
	Record {
		name,
		owner,
		value: value.unwrap_or(owner),
		data: [0; 32],
	}
}

/// A commitment to `name`, to stand for `value`: if it isn't registered, nor
/// committed to by the wallet still.
fn to_commit<P: Pages>(
	state: &Reading<P>,
	wallet: &Wallet,
	name: &str,
	value: Option<transaction::Address>,
) -> Result<Naming, String> {
	let (name, held) = record_of(state, &name_of(name)?)?;
	if held.is_some() {
		return Err(format!("{name} is registered already"));
	}
	let record = new_record(wallet, name, value);
	let salt = wallet.salt(&name);
	if let Some(height) = committed_at(state, &record.commit(&salt))? {
		return Err(format!(
			"The wallet committed to {name} in block {height}: reveal it, from block {}",
			height + name::REVEAL_FROM
		));
	}
	Ok(Naming::Commit(record))
}

/// The reveal of the wallet's commitment to `name`: the record it committed
/// to, or one standing for `value` if that's given; found in the state's
/// slots, and in time.
fn to_reveal<P: Pages>(
	state: &Reading<P>,
	wallet: &Wallet,
	name: &str,
	value: Option<transaction::Address>,
) -> Result<Naming, String> {
	let (name, held) = record_of(state, &name_of(name)?)?;
	if held.is_some() {
		return Err(format!("{name} is registered already"));
	}
	let committed = wallet.committed().iter().find(|c| c.record.name == name);
	let record = match (value, committed) {
		(None, Some(committed)) => committed.record,
		_ => new_record(wallet, name, value),
	};
	let salt = wallet.salt(&name);
	let Some(height) = committed_at(state, &record.commit(&salt))? else {
		return Err(format!(
			"The state has no commitment of the wallet's to {name}{}: it isn't in a block yet, or it's too old, or it was to another address (reveal {name} ADDRESS)",
			match value {
				Some(value) => format!(" standing for {}", address::encode(&value)),
				None => String::new(),
			}
		));
	};
	let next = height_of(state) + 1;
	if next < height + name::REVEAL_FROM {
		return Err(format!(
			"{name} was committed to in block {height}: it can be revealed from block {}",
			height + name::REVEAL_FROM
		));
	}
	Ok(Naming::Reveal { record, height })
}

/// A new record of the wallet's name `name`, standing for `to`; and, if
/// `give`, owned by it.
fn to_update<P: Pages>(
	state: &Reading<P>,
	wallet: &Wallet,
	name: &str,
	to: transaction::Address,
	give: bool,
) -> Result<Naming, String> {
	let (name, held) = record_of(state, &name_of(name)?)?;
	let Some(was) = held else {
		return Err(format!("{name} isn't registered"));
	};
	let Some(owner) = wallet.number(&was.owner) else {
		return Err(format!(
			"{name} isn't the wallet's: its owner is {}",
			address::encode(&was.owner)
		));
	};
	let record = Record {
		owner: if give { to } else { was.owner },
		value: to,
		..was
	};
	if record == was {
		return Err(format!("{name} is that already"));
	}
	Ok(Naming::Update { record, owner })
}

/// The wallet's names, and what it's committed to.
fn names<P: Pages>(state: &Reading<P>, wallet: &Wallet) -> String {
	let mut said = String::new();
	for name in wallet.names() {
		let record = match record_of(state, name) {
			Ok((_, record)) => record,
			Err(e) => return e,
		};
		// (One handed on since isn't shown.)
		if let Some(record) = record
			&& let Some(number) = wallet.number(&record.owner)
		{
			let _ = write!(
				said,
				"\n{name}  stands for {}, owned by address {number}",
				address::encode(&record.value)
			);
		}
	}
	let next = height_of(state) + 1;
	for committed in wallet.committed() {
		let name = committed.record.name;
		let salt = wallet.salt(&name);
		let at = match committed_at(state, &committed.record.commit(&salt)) {
			Ok(at) => at,
			Err(e) => return e,
		};
		let _ = match at {
			Some(height) if next < height + name::REVEAL_FROM => write!(
				said,
				"\n{name}  committed to in block {height}: it can be revealed from block {}",
				height + name::REVEAL_FROM
			),
			Some(height) => write!(
				said,
				"\n{name}  committed to in block {height}: it can be revealed now, until block {}",
				height + name::REVEAL_UNTIL
			),
			None => write!(said, "\n{name}  committed to: not in a block"),
		};
	}
	match said.strip_prefix('\n') {
		Some(said) => String::from(said),
		None => String::from("The wallet has no names, nor commitments to any"),
	}
}

/// What a row of [`Kind::Named`] did, and to which name.
fn named_text(row: &wallet::Row) -> (&'static str, String) {
	let what = match row.memo[0] {
		name::COMMIT => "commit",
		name::REVEAL => "reveal",
		name::UPDATE => "update",
		GIVE => "give",
		_ => "name",
	};
	let name = Name::from_bytes(&row.to).map_or_else(String::new, |name| name.to_string());
	(what, name)
}

fn status<P: FnMut(&[u8], &Hash, &Hash) -> bool>(keeper: &Keeper<P>) -> String {
	let tip = keeper.tip();
	let mut said = format!("Block {} {}", tip.height, Hex(&tip.id()));
	if let Some(to) = keeper.syncing_to() {
		let _ = write!(said, ", syncing to {to}");
	}
	said + "\n" + &pool_text(keeper.pool_size())
}

/// What `status` says of `wallet`, which the pool's payments bring `coming`.
fn wallet_status(wallet: &Wallet, coming: &[Incoming]) -> String {
	let (all, free) = wallet.balance();
	let mut said = format!("\nThe wallet: {} spendable", coins(free));
	let unconfirmed = sum(coming);
	if unconfirmed > 0 {
		let _ = write!(said, ", {} unconfirmed", coins(unconfirmed));
	}
	if all > free {
		let _ = write!(said, ", {} locked", coins(all - free));
	}
	said
}

/// What the wallet holds, a line each: what can be spent; what the pool's
/// payments bring it, `unconfirmed`; and what its own payments in the pool
/// spend. The last two only if there's any.
fn balance(wallet: &Wallet, coming: &[Incoming]) -> String {
	let (all, free) = wallet.balance();
	let unconfirmed = sum(coming);
	let outputs = wallet.outputs().len() - wallet.locked_outputs();
	let mut said = format!(
		"spendable    {}  (in {outputs} output{})",
		coins(free),
		if outputs == 1 { "" } else { "s" }
	);
	if unconfirmed > 0 {
		let _ = write!(
			said,
			"\nunconfirmed  {}  (paid to the wallet by payments in the pool, in no block yet)",
			coins(unconfirmed)
		);
	}
	if all > free {
		let _ = write!(
			said,
			"\nlocked       {}  (spent by the wallet's payments in the pool, in no block yet)",
			coins(all - free)
		);
	}
	said
}

/// What `coming` comes to.
fn sum(coming: &[Incoming]) -> u64 {
	(coming.iter()).fold(0u64, |all, coming| all.saturating_add(coming.value()))
}

/// The wallet's outputs, those in a block first; then what payments in the
/// pool pay it, `pending`, with no position yet. With `all`, those blocks
/// spent too, by position among the others, each marked with the block that
/// spent it.
fn outputs(wallet: &Wallet, coming: &[Incoming], all: bool) -> String {
	let mut held: Vec<(&wallet::Owned, Option<u64>)> = (wallet.outputs().iter())
		.map(|owned| (owned, None))
		.collect();
	if all {
		held.extend(wallet.spent().map(|(height, owned)| (owned, Some(height))));
		held.sort_by_key(|(owned, _)| owned.position);
	}
	if held.is_empty() && coming.is_empty() {
		return String::from("The wallet has no outputs");
	}
	let mut said = String::from("position        block  address  value");
	if all {
		said.push_str("           spent");
	}
	for (owned, spent) in held {
		let number = wallet
			.number(transaction::address(&owned.output))
			.unwrap_or(0);
		let block = match owned.height {
			0 => String::from("?"),
			height => height.to_string(),
		};
		let _ = write!(
			said,
			"\n{:<12}  {block:>7}  {number:>7}  {}",
			owned.position,
			coins(owned.value())
		);
		if let Some(height) = spent {
			let pad = 16usize.saturating_sub(coins(owned.value()).len());
			let _ = write!(said, "{:pad$}in block {height}", "");
		}
	}
	for coming in coming {
		let _ = write!(
			said,
			"\n{:<12}  {:>7}  {:>7}  {}",
			"-",
			"pending",
			coming.number,
			coins(coming.value())
		);
	}
	said
}

/// The wallet's rows, as `which` says; after them, unless one row is asked
/// for, what others' payments in the pool pay it (`coming`): `pending`,
/// with no row until a block has them.
fn rows(wallet: &Wallet, coming: &[Incoming], which: Option<&str>) -> String {
	let all = wallet.rows();
	let theirs: Vec<&Incoming> = coming.iter().filter(|coming| !coming.own).collect();
	let shown: Vec<&wallet::Row> = match which {
		None => all.iter().rev().take(ROWS).rev().collect(),
		Some("all") => all.iter().collect(),
		Some("pending") => all
			.iter()
			.filter(|row| row.stage == Stage::Pending)
			.collect(),
		Some(n) => match n.parse::<u32>().ok().and_then(|n| wallet.row(n)) {
			Some(row) => return row_whole(wallet, row),
			None => return format!("There's no row '{n}'"),
		},
	};
	if shown.is_empty() && theirs.is_empty() {
		return String::from("There are no rows");
	}
	let mut said = String::from("row   kind      amount          fee             stage");
	for row in shown {
		let (kind, amount) = match row.kind {
			Kind::Sent => ("sent", coins(row.amount)),
			Kind::Received => ("received", coins(row.amount)),
			Kind::Named => named_text(row),
			// (The whole of it is in the row's own.)
			Kind::Stamped => ("stamp", format!("{:.12}..", Hex(&row.to).to_string())),
		};
		let fee = match row.kind {
			Kind::Sent | Kind::Named | Kind::Stamped => coins(row.fee),
			Kind::Received => String::new(),
		};
		let _ = write!(
			said,
			"\n{:<5} {kind:<9} {amount:<15} {fee:<15} {}",
			row.number,
			stage(&row.stage)
		);
	}
	for coming in theirs {
		let _ = write!(
			said,
			"\n{:<5} {:<9} {:<15} {:<15} pending",
			"-",
			"received",
			coins(coming.value()),
			""
		);
	}
	// The last rows alone: what's left out, said.
	if which.is_none() && all.len() > ROWS {
		let more = all.len() - ROWS;
		let rows = if more == 1 { "row" } else { "rows" };
		let _ = write!(
			said,
			"\n{more} additional {rows}. Use txs all to see all transactions."
		);
	}
	said
}

fn stage(stage: &Stage) -> String {
	match stage {
		Stage::Pending => String::from("pending"),
		Stage::Confirmed(height) => format!("in block {height}"),
		Stage::Replaced(by) => format!("replaced by row {by}"),
		Stage::Dropped => String::from("dropped"),
	}
}

fn row_whole(wallet: &Wallet, row: &wallet::Row) -> String {
	let mut said = format!("Row {}: ", row.number);
	match row.kind {
		Kind::Sent => {
			let _ = write!(
				said,
				"sent {} to {}, fee {}",
				coins(row.amount),
				address::encode(&row.to),
				coins(row.fee)
			);
		}
		Kind::Received => {
			let number = wallet.number(&row.to).unwrap_or(0);
			let _ = write!(said, "received {} at address {number}", coins(row.amount));
		}
		Kind::Named => {
			let (what, name) = named_text(row);
			let _ = write!(
				said,
				"{what} {name}, fee {}, {}",
				coins(row.fee),
				stage(&row.stage)
			);
		}
		Kind::Stamped => {
			let _ = write!(
				said,
				"stamp {}, fee {}, {}",
				Hex(&row.to),
				coins(row.fee),
				stage(&row.stage)
			);
		}
	}
	if matches!(row.kind, Kind::Sent | Kind::Received) {
		let _ = write!(
			said,
			", memo {}, {}",
			memo_text(&row.memo),
			stage(&row.stage)
		);
	}
	let what = match row.kind {
		Kind::Sent | Kind::Named | Kind::Stamped => "transaction",
		Kind::Received => "output",
	};
	let _ = write!(said, "\nThe {what}'s ID: {}", Hex(&row.id));
	said
}

/// What's to be asked of the one who signs `plan`; or why there's none.
pub(crate) fn to_sign(wallet: &Wallet, plan: Result<Plan, Unpaid>) -> Reply {
	let plan = match plan {
		Ok(plan) => plan,
		Err(unpaid) => return Reply::Text(unpaid_text(unpaid)),
	};
	let named = plan.naming.filter(|_| !plan.cancels).map(|naming| {
		let record = naming.record();
		let (name, to) = (record.name, address::encode(&record.value));
		match naming {
			Naming::Commit(_) => format!("Commit to registering {name}, to stand for {to}"),
			Naming::Reveal { .. } => format!("Register {name}, to stand for {to}"),
			Naming::Update { owner, .. } if wallet.number(&record.owner) == Some(owner) => {
				format!("Make {name} stand for {to}")
			}
			Naming::Update { .. } => format!("Give {name} to {to}"),
		}
	});
	let stamped = (plan.stamp.filter(|_| plan.amount == 0))
		.map(|stamp| format!("Send the stamp {} for a block to have", Hex(&stamp)));
	let named = named.or(stamped);
	let mut ask = match (plan.replaces, named) {
		(Some(row), Some(named)) => format!("Replace row {row}: {named}"),
		(None, Some(named)) => named,
		(Some(row), None) if plan.cancels => {
			format!(
				"Cancel row {row}: pay {} back to the wallet",
				coins(plan.amount)
			)
		}
		(Some(row), None) => format!(
			"Replace row {row}: pay {} to {}",
			coins(plan.amount),
			address::encode(&plan.to)
		),
		(None, None) => format!(
			"Pay {} to {}",
			coins(plan.amount),
			address::encode(&plan.to)
		),
	};
	// (The row of what's done to a name keeps what that is there.)
	if plan.naming.is_none() && plan.memo != [0; MEMO] {
		let _ = write!(ask, ", memo {}", memo_text(&plan.memo));
	}
	let _ = write!(ask, ", fee: {}?", coins(plan.fee));
	Reply::Sign {
		plan: Box::new(plan),
		ask,
		record: wallet.record().to_vec(),
	}
}

fn unpaid_text(unpaid: Unpaid) -> String {
	match unpaid {
		Unpaid::Short { have, need } => format!(
			"There's not enough to be spent now: {} with the fee, and {} can be",
			coins(need),
			coins(have)
		),
		Unpaid::Dust => String::from("That's less than the least an output can be worth"),
		Unpaid::TooMany => String::from(
			"That would take more outputs than a transaction can spend: send less, or send all and then the rest",
		),
		Unpaid::NoRow => String::from("That's no row of a payment of the wallet's in the pool"),
		Unpaid::FeeTooLow => String::from("That fee is no more than it pays now"),
	}
}

/// `plan`, signed as `bytes`, given to the pool by `offer`, and kept by `wallet`.
fn signed(
	wallet: &mut Wallet,
	offer: &mut Offer,
	plan: &Plan,
	bytes: Vec<u8>,
	secs: u64,
) -> String {
	match offer(&bytes) {
		Some(Ok(id)) => {
			let row = wallet.sent(plan, bytes, secs);
			let stamp = plan.stamp.filter(|_| plan.amount == 0);
			let then = stamp.map_or("", |_| crate::share::SENT);
			format!("Sent, as row {row}: {}{then}", Hex(&id))
		}
		Some(Err(refusal)) => format!("The pool refused it: {refusal:?}"),
		None => String::from(NO_POOL),
	}
}

/// Where the prompt reads and says: a terminal, or a test's.
pub trait Terminal {
	/// A line typed after `prompt`: none at the end of what's typed.
	fn line(&mut self, prompt: &str) -> Option<String>;
	/// The same, with what's typed not shown, as a password is.
	fn secret(&mut self, prompt: &str) -> Option<String>;
	fn say(&mut self, text: &str);
}

/// The node's own terminal: stdin and stdout. A prompt is shown only where
/// stdin is a terminal.
pub struct Stdio {
	typed: bool,
}

impl Stdio {
	pub fn new() -> Self {
		Self {
			typed: platform::typed(),
		}
	}

	fn read(&mut self, prompt: &str) -> Option<String> {
		if self.typed {
			print!("{prompt}");
			let _ = io::stdout().flush();
		}
		let mut line = String::new();
		match io::stdin().lock().read_line(&mut line) {
			Ok(0) | Err(_) => None,
			Ok(_) => Some(line.trim_end_matches(['\n', '\r']).to_string()),
		}
	}
}

impl Default for Stdio {
	fn default() -> Self {
		Self::new()
	}
}

impl Terminal for Stdio {
	fn line(&mut self, prompt: &str) -> Option<String> {
		self.read(prompt)
	}

	fn secret(&mut self, prompt: &str) -> Option<String> {
		let hidden = self.typed && platform::echo(false);
		let line = self.read(prompt);
		if hidden {
			platform::echo(true);
			println!();
		}
		line
	}

	fn say(&mut self, text: &str) {
		if !text.is_empty() {
			println!("{text}");
		}
	}
}

/// The prompt: each line typed at `terminal` is asked by `chain` of the thread it's for,
/// and its answer said, until there's no more typed or no thread to answer, or `quit` or
/// `exit` is typed: whether it was. Signs with keys of `H` on `network`.
pub fn prompt<H: sphincs::Params<Signature = [u8; SIGNATURE_SIZE]>>(
	terminal: &mut dyn Terminal,
	network: &Network,
	chain: &mut dyn FnMut(Request) -> Option<Reply>,
) -> bool {
	while let Some(line) = terminal.line("> ") {
		if matches!(line.trim(), "quit" | "exit") {
			return true;
		}
		if !typed::<H>(terminal, network, chain, Request::Line(line)) {
			return false;
		}
	}
	false
}

/// Asks `request`, whose answer is text, and says it: whether there's still a thread to
/// answer.
fn asked(
	terminal: &mut dyn Terminal,
	chain: &mut dyn FnMut(Request) -> Option<Reply>,
	request: Request,
) -> bool {
	match chain(request) {
		Some(Reply::Text(text)) => terminal.say(&text),
		Some(_) => {}
		None => return false,
	}
	true
}

/// The proof `told` of (`PROOF [FILE]`), read, to ask the network thread of;
/// or what to say.
fn to_prove(told: &str) -> Result<Request, String> {
	use crate::stamp::{self, Unread};
	use std::path::Path;
	let is_there = |path: &str| Path::new(path).is_file();
	let (proof, document) = crate::share::proof_and_document(told, is_there)
		.ok_or("verify-proof PROOF [FILE|HASH]: a path with spaces goes in quotes")?;
	let stamp = stamp::read_file(Path::new(&proof))
		.map_err(|e| format!("'{proof}' couldn't be read: {e}"))?
		.map_err(|why| match why {
			Unread::Missing => format!("'{proof}' has no stamp proof in it"),
			Unread::Damaged => format!("The proof in '{proof}' is damaged, or not all there"),
		})?;
	if let Some(document) = &document {
		let known = crate::aux_console::hex(document);
		let hash = match known {
			Some(hash) => hash,
			None => crate::aux_own::file_hash(Path::new(document))
				.map_err(|e| format!("'{document}' couldn't be read: {e}"))?,
		};
		if known.is_some_and(|hash| hash != stamp.hash) {
			return Err(format!(
				"Not proven: this proof is of another hash, {}",
				Hex(&stamp.hash)
			));
		}
		if hash != stamp.hash {
			return Err(format!(
				"Not proven: '{document}' isn't what this proof is of, or it has changed since"
			));
		}
	}
	Ok(Request::Proof(stamp, document))
}

/// `request`, asked as something was typed: whether there's still a thread to answer.
fn typed<H: sphincs::Params<Signature = [u8; SIGNATURE_SIZE]>>(
	terminal: &mut dyn Terminal,
	network: &Network,
	chain: &mut dyn FnMut(Request) -> Option<Reply>,
	request: Request,
) -> bool {
	let Some(reply) = chain(request) else {
		return false;
	};
	match reply {
		Reply::Text(text) => terminal.say(&text),
		Reply::Ask(request) => return typed::<H>(terminal, network, chain, request),
		Reply::Sign { plan, ask, record } => {
			let yes = terminal.line(&format!("{ask} [y/N] "));
			if !yes
				.is_some_and(|yes| ["y", "yes"].contains(&yes.trim().to_ascii_lowercase().as_str()))
			{
				terminal.say("Not sent.");
				return true;
			}
			let Some(entropy) = unlock(terminal, &record) else {
				return true;
			};
			let keys = Keys::<H>::of(&entropy, network, plan.signers.iter().copied());
			let bytes = keys.sign(&plan, network);
			match chain(Request::Signed(plan, bytes)) {
				Some(Reply::Text(text)) => terminal.say(&text),
				Some(_) => {}
				None => return false,
			}
		}
		Reply::Import { dir, path, then } => {
			match crate::aux_file::import(&dir, std::path::Path::new(&path)) {
				Ok((hash, _)) => {
					let line = format!("{then} {}", Hex(&hash));
					return asked(terminal, chain, Request::Line(line));
				}
				Err(e) => terminal.say(&format!("'{path}' couldn't be held: {e}")),
			}
		}
		Reply::Hash { path, then } => {
			let document = std::path::Path::new(&path);
			match crate::aux_own::file_hash(document) {
				Ok(hash) => {
					let line = format!("{then} {} {path}", Hex(&hash));
					return typed::<H>(terminal, network, chain, Request::Line(line));
				}
				Err(e) => terminal.say(&format!("'{path}' couldn't be read: {e}")),
			}
		}
		Reply::Verify { path, to } => {
			let hash = match crate::aux_console::hex(&path) {
				Some(hash) => Ok(hash),
				None => crate::aux_own::file_hash(std::path::Path::new(&path)),
			};
			let hash = match hash {
				Ok(hash) => hash,
				Err(e) => {
					terminal.say(&format!("'{path}' couldn't be read: {e}"));
					return true;
				}
			};
			let line = format!("stamp-of {} {path}", Hex(&hash));
			match (chain(Request::Line(line)), to) {
				(Some(Reply::Proof { said, proof }), None) => terminal.say(&format!(
					"{said}\n{proof}Keep a copy: only this node has it"
				)),
				(Some(Reply::Proof { said, proof }), Some(to)) => {
					match crate::stamp::save_proof(std::path::Path::new(&to), &proof) {
						Ok(()) => terminal.say(&format!("{said}\nIts proof is saved in '{to}'")),
						Err(e) => terminal.say(&format!("{said}\n{e}")),
					}
				}
				(Some(Reply::Text(text)), _) => terminal.say(&text),
				(Some(_), _) => {}
				(None, _) => return false,
			}
		}
		Reply::VerifyProof(told) => match to_prove(&told) {
			Ok(request) => return asked(terminal, chain, request),
			Err(said) => terminal.say(&said),
		},
		// Only ever the answer to what `verify` asks.
		Reply::Proof { said, .. } => terminal.say(&said),
		Reply::Secret { record, set: false } => {
			if let Some(entropy) = unlock(terminal, &record) {
				let words = crate::phrase::phrase(&entropy);
				terminal.say(shown_phrase(&words).trim_end());
			}
		}
		Reply::Secret { record, set: true } => {
			let Some(entropy) = unlock(terminal, &record) else {
				return true;
			};
			let Some(password) = new_password(terminal) else {
				return true;
			};
			let Ok(mut rng) = Rng::new() else {
				terminal.say("There's no random number source to lock the wallet with.");
				return true;
			};
			match chain(Request::Record(wallet::seal(&entropy, &password, &mut rng))) {
				Some(Reply::Text(text)) => terminal.say(&text),
				Some(_) => {}
				None => return false,
			}
		}
	}
	true
}

/// The entropy of the secret `record`, its password asked for if it has
/// one: none if it isn't given, or isn't the password.
fn unlock(terminal: &mut dyn Terminal, record: &[u8]) -> Option<Entropy> {
	let password = match wallet::locked(record) {
		true => terminal.secret("The wallet's password: ")?,
		false => String::new(),
	};
	match wallet::unseal(record, &password) {
		Ok(entropy) => Some(entropy),
		Err(e) if *e.code() == Code::WalletPassword => {
			terminal.say("That's not the wallet's password.");
			None
		}
		Err(e) => {
			terminal.say(&format!("The wallet's secret couldn't be opened: {e}"));
			None
		}
	}
}

/// A new password, typed twice the same: none for none.
pub fn new_password(terminal: &mut dyn Terminal) -> Option<String> {
	loop {
		let first = terminal.secret("A password for the wallet (nothing, for none): ")?;
		if first.is_empty() || terminal.secret("The same again: ")? == first {
			return Some(first);
		}
		terminal.say("They aren't the same.");
	}
}

/// The words of a wallet's phrase, as `--restore` asks for them: again
/// until they're a phrase, or none at the end of what's typed.
pub fn ask_phrase(terminal: &mut dyn Terminal) -> Option<Entropy> {
	loop {
		let words = terminal.line("The wallet's 12 words: ")?;
		match crate::phrase::entropy(&words) {
			Ok(entropy) => return Some(entropy),
			Err(why) => terminal.say(&format!("{why}: type them again.")),
		}
	}
}

/// How the wallet's phrase is shown: as a new wallet's is when the node
/// starts, and at `seed`.
pub fn shown_phrase(words: &str) -> String {
	format!("Recovery phrase: {words}\n")
}

#[cfg(test)]
pub(crate) mod tests {
	use super::*;

	#[test]
	fn coins_are_written_and_read() {
		assert_eq!(coins(0), "0");
		assert_eq!(coins(COIN), "1");
		assert_eq!(coins(15 * COIN / 10), "1.5");
		assert_eq!(coins(1), "0.0000000001");
		assert_eq!(coins(u64::MAX), "1844674407.3709551615");
		for text in [
			"0",
			"1",
			"1.5",
			"0.0000000001",
			"1844674407.3709551615",
			"12.25",
		] {
			assert_eq!(coins(units(text).unwrap()), text);
		}
		assert_eq!(units(".5"), Some(COIN / 2));
		assert_eq!(units("2."), Some(2 * COIN));
		assert_eq!(units("007"), Some(7 * COIN));
		for wrong in [
			"",
			".",
			"1.00000000001",
			"-1",
			"1e3",
			"1,5",
			" 1",
			"1844674407.3709551616",
			"99999999999",
		] {
			assert_eq!(units(wrong), None, "{wrong}");
		}
	}

	#[test]
	fn peers_tells_the_table() {
		assert_eq!(peers_line("peers"), Some(Some(false)));
		assert_eq!(peers_line(" PEERS  All "), Some(Some(true)));
		assert_eq!(peers_line("peers x"), Some(None));
		assert_eq!(peers_line("peers all x"), Some(None));
		assert_eq!(peers_line("status"), None);
		assert_eq!(peers_line(""), None);
		let (s, ms) = (Duration::from_secs, Duration::from_micros);
		assert_eq!(
			[s(0), s(59), s(61), s(3599), s(3600), s(86_399), s(90_000)].map(span),
			[
				"0s", "59s", "1m 01s", "59m 59s", "1h 00m", "23h 59m", "1d 01h"
			]
		);
		let addr =
			|d, port| std::net::SocketAddrV4::new(std::net::Ipv4Addr::new(10, 0, 0, d), port);
		let shown = |at, kind, state, accepted, attempts| Shown {
			addr: addr(at, 3737),
			kind,
			state,
			accepted,
			since: s(125),
			heard: s(2),
			rtt: (at == 1).then_some(peers::RoundTrip {
				last: ms(410),
				min: ms(380),
			}),
			attempts,
		};
		let report = Report {
			peers: vec![
				shown(1, peers::Kind::Fixed, State::Connected, true, 0),
				shown(2, peers::Kind::Inbound, State::Connected, false, 0),
				shown(3, peers::Kind::Seed, State::Introducing, false, 3),
				shown(5, peers::Kind::Dialed, State::Introducing, false, 0),
			],
			known: vec![peers::Known {
				addr: addr(4, 3737),
				tried: true,
				attempts: 1,
				seen: s(7200),
			}],
			book: 9,
			tried: 4,
			bans: vec![
				(std::net::Ipv4Addr::new(198, 51, 100, 7), 0, s(540)),
				(std::net::Ipv4Addr::LOCALHOST, 62003, s(30)),
			],
		};
		let lines = [
			"2 connected (1 outbound, 1 inbound), 2 inactive; 9 addresses known (4 tried); 2 banned",
			"address                kind     state         for    heard  ping",
			"10.0.0.1:3737          fixed    active     2m 05s       2s  0.41 ms (least 0.38 ms)",
			"10.0.0.2:3737          inbound  answered   2m 05s       2s  -",
			"10.0.0.3:3737          seed     inactive   2m 05s        -  - (3 tries)",
			"10.0.0.5:3737          dialed   inactive   2m 05s        -  -",
			"banned 198.51.100.7 (all its ports) for 9m 00s more",
			"banned 127.0.0.1:62003 for 30s more",
		];
		assert_eq!(peers_text(&report, false), lines.join("\n"));
		let all = [
			"The address book's other addresses:",
			"address                            seen  failed",
			"10.0.0.4:3737          tried     2h 00m  1",
		];
		let with_all = [&lines[..], &all[..]].concat().join("\n");
		assert_eq!(peers_text(&report, true), with_all);
		let empty = Report::default();
		assert_eq!(
			peers_text(&empty, true),
			"0 connected (0 outbound, 0 inbound), 0 inactive; 0 addresses known (0 tried); 0 banned\n\
			 The address book has no other addresses."
		);
	}

	#[test]
	fn a_memo_is_a_number() {
		let number = |number: u128| Some(number.to_be_bytes());
		assert_eq!(memo_of("7"), number(7));
		assert_eq!(memo_of("0x101"), number(257));
		let most = "340282366920938463463374607431768211455";
		assert_eq!(memo_of(most), Some([0xff; MEMO]));
		assert_eq!(memo_of(&format!("0x{}", "fF".repeat(MEMO))), memo_of(most));
		let over = [
			"340282366920938463463374607431768211456",
			"0x100000000000000000000000000000000",
		];
		for wrong in over
			.iter()
			.chain(&["-1", "", "0x", "0x+1", "0x-1", "ff", "1.5"])
		{
			assert_eq!(memo_of(wrong), None, "{wrong}");
		}
		// Any 16 bytes, as they are.
		let bytes: Memo = std::array::from_fn(|at| 0xa0 + at as u8);
		let text = "0xa0a1a2a3a4a5a6a7a8a9aaabacadaeaf";
		assert_eq!(
			(memo_of(text), memo_text(&bytes)),
			(Some(bytes), text.into())
		);
		// What's told can be typed: a random one with all its digits.
		let told = [
			(257, "257"),
			(u64::MAX.into(), "18446744073709551615"),
			(1 << 64, "0x00000000000000010000000000000000"),
			(u128::MAX, "0xffffffffffffffffffffffffffffffff"),
		];
		for (number, text) in told {
			assert_eq!(memo_text(&number.to_be_bytes()), text);
			assert_eq!(memo_of(text), Some(number.to_be_bytes()));
		}
	}

	use crate::network::DEV;
	use crate::pool::Rules;
	use crate::sphincs::tests::Quick;
	use crate::test_support::temp_dir;
	use std::collections::VecDeque;

	/// A terminal that types what it's given, in turn, and keeps what's said
	/// and asked.
	pub(crate) struct Script {
		pub(crate) typed: VecDeque<&'static str>,
		pub(crate) said: Vec<String>,
		asked: Vec<(bool, String)>,
	}

	impl Script {
		pub(crate) fn new(typed: &[&'static str]) -> Self {
			Self {
				typed: typed.iter().copied().collect(),
				said: Vec::new(),
				asked: Vec::new(),
			}
		}
	}

	impl Terminal for Script {
		fn line(&mut self, prompt: &str) -> Option<String> {
			self.asked.push((false, prompt.into()));
			self.typed.pop_front().map(String::from)
		}

		fn secret(&mut self, prompt: &str) -> Option<String> {
			self.asked.push((true, prompt.into()));
			self.typed.pop_front().map(String::from)
		}

		fn say(&mut self, text: &str) {
			self.said.push(text.into());
		}
	}

	/// What answers, of a wallet whose password is `password`, holding one
	/// output: what it was given signed, and its secret as set.
	struct Chain {
		dir: std::path::PathBuf,
		wallet: Wallet,
		signed: Vec<Vec<u8>>,
		records: Vec<Vec<u8>>,
	}

	impl Drop for Chain {
		fn drop(&mut self) {
			let _ = std::fs::remove_dir_all(&self.dir);
		}
	}

	impl Chain {
		fn new(name: &str, password: &str) -> Self {
			let dir = temp_dir(name);
			let entropy = [4; 16];
			let record = wallet::seal(&entropy, password, &mut Rng::new().unwrap());
			let addresses = Keys::<Quick>::new(&entropy, &DEV, 2).addresses();
			let mut wallet = Wallet::new(&dir.join(wallet::FILE), &DEV, record, addresses, [6; 32]);
			let paid = transaction::output(&wallet.addresses()[1], 5 * COIN, &[0; 16]);
			wallet.taken((1, &[1; 32]), &[], (0, &[paid]), 5, 0);
			std::fs::write(dir.join("a file"), b"held").unwrap();
			Self {
				dir,
				wallet,
				signed: Vec::new(),
				records: Vec::new(),
			}
		}

		fn answer(&mut self, request: Request) -> Option<Reply> {
			Some(match request {
				Request::Line(line) if line == "send" => {
					let plan = self.wallet.plan(
						&[9; 32],
						&[0; 16],
						Amount::Units(COIN),
						25,
						&Rules::DEFAULT,
					);
					to_sign(&self.wallet, plan)
				}
				Request::Line(line) if line == "seed" || line == "password" => Reply::Secret {
					record: self.wallet.record().to_vec(),
					set: line == "password",
				},
				Request::Line(line) if line == "gone" => return None,
				// (One thread's part, and then another's.)
				Request::Line(line) if line == "both" => {
					Reply::Ask(Request::Status(String::from("one")))
				}
				Request::Status(said) => Reply::Text(said + ", and the other"),
				Request::Line(line) => Reply::Text(format!("said: {line}")),
				Request::Signed(_, bytes) => {
					let transaction = Transaction::read(&bytes).unwrap();
					transaction.verify_with::<Quick>(&DEV).unwrap();
					self.signed.push(bytes);
					Reply::Text(String::from("Sent"))
				}
				Request::Record(record) => {
					self.records.push(record);
					Reply::Text(String::from("Set"))
				}
				Request::Proof(..) | Request::Stamp(_) => unreachable!("no stamps here"),
			})
		}
	}

	use crate::transaction::Transaction;

	fn run(chain: &mut Chain, typed: &[&'static str]) -> Script {
		let mut script = Script::new(typed);
		assert!(!prompt::<Quick>(&mut script, &DEV, &mut |request| chain.answer(request)));
		script
	}

	#[test]
	fn what_is_typed_is_asked_and_its_answer_said() {
		let mut chain = Chain::new("console-lines", "");
		let script = run(&mut chain, &["status", "x y", "both"]);
		let said = ["said: status", "said: x y", "one, and the other"];
		assert_eq!(script.said, said);
		assert!(
			script
				.asked
				.iter()
				.all(|(hidden, prompt)| !hidden && prompt == "> ")
		);
		// Until there's no thread to answer.
		let script = run(&mut chain, &["gone", "status"]);
		assert!(script.said.is_empty());
		assert_eq!(script.typed, ["status"]);
		// Or until it's told to stop, which is the node's quitting.
		for quit in [" quit", "exit "] {
			let mut script = Script::new(&["status", quit, "status"]);
			assert!(prompt::<Quick>(&mut script, &DEV, &mut |request| chain.answer(request)));
			assert_eq!((script.said.len(), script.typed.len()), (1, 1));
		}
		let mut script = Script::new(&["status"]);
		assert!(!prompt::<Quick>(&mut script, &DEV, &mut |request| chain.answer(request)));
	}

	#[test]
	fn a_payment_is_signed_here_once_it_is_said_yes_to() {
		let mut chain = Chain::new("console-sign", "pass");
		// Not said yes to: nothing's signed, nor the password asked.
		let script = run(&mut chain, &["send", "n", "send", ""]);
		assert_eq!(script.said, ["Not sent.", "Not sent."]);
		assert!(
			script.asked[1].1.starts_with("Pay 1 to tab1"),
			"{:?}",
			script.asked
		);
		let asked = &script.asked[1].1;
		let fee = asked
			.split(", fee: ")
			.nth(1)
			.and_then(|fee| fee.strip_suffix("? [y/N] "));
		assert!(fee.is_some_and(|fee| units(fee).is_some()), "{asked}");
		// A wrong password: nothing's signed.
		let script = run(&mut chain, &["send", "y", "wrong"]);
		assert_eq!(script.said, ["That's not the wallet's password."]);
		assert_eq!(
			script.asked[2],
			(true, String::from("The wallet's password: "))
		);
		assert!(chain.signed.is_empty());
		// Yes, and the password: signed, and given.
		let script = run(&mut chain, &["send", "YES", "pass"]);
		assert_eq!(script.said, ["Sent"]);
		assert_eq!(chain.signed.len(), 1);
		// With no password, none is asked for.
		let mut open = Chain::new("console-sign-open", "");
		let script = run(&mut open, &["send", "y"]);
		assert_eq!(script.said, ["Sent"]);
		assert!(script.asked.iter().all(|(hidden, _)| !hidden));
		// The end of what's typed as it's asked: not sent.
		let script = run(&mut chain, &["send"]);
		assert_eq!(script.said, ["Not sent."]);
		let script = run(&mut chain, &["send", "y"]);
		assert!(script.said.is_empty());
		assert_eq!(chain.signed.len(), 1);
	}

	#[test]
	fn the_words_and_the_password_are_had_with_the_password() {
		let mut chain = Chain::new("console-secret", "pass");
		let script = run(&mut chain, &["seed", "pass"]);
		let words = crate::phrase::phrase(&[4; 16]);
		assert!(
			script.said[0] == format!("Recovery phrase: {words}"),
			"{:?}",
			script.said
		);
		let script = run(&mut chain, &["seed", "nope"]);
		assert_eq!(script.said, ["That's not the wallet's password."]);
		// Set, typed twice the same; again if it isn't.
		let script = run(
			&mut chain,
			&["password", "pass", "new", "other", "new", "new"],
		);
		assert_eq!(script.said, ["They aren't the same.", "Set"]);
		let set = chain.records.pop().unwrap();
		assert_eq!(wallet::unseal(&set, "new").unwrap(), [4; 16]);
		// Taken away.
		run(&mut chain, &["password", "pass", ""]);
		let set = chain.records.pop().unwrap();
		assert!(!wallet::locked(&set));
		assert_eq!(wallet::unseal(&set, "").unwrap(), [4; 16]);
		// Not, at the end of what's typed.
		run(&mut chain, &["password", "pass", "new"]);
		assert!(chain.records.is_empty());
	}

	#[test]
	fn a_row_says_what_it_was_and_how_it_is() {
		let mut chain = Chain::new("console-rows", "");
		let wallet = &mut chain.wallet;
		let plan = wallet.plan_stamp(&[7; 32], 25, &Rules::DEFAULT).unwrap();
		let keys = Keys::<Quick>::new(&[4; 16], &DEV, 2);
		let row = wallet.sent(&plan, keys.sign(&plan, &DEV), 0);
		let fee = coins(plan.fee);
		let says = |wallet: &Wallet, stage: &str| {
			let whole = format!("Row {row}: stamp {}, fee {fee}, {stage}", Hex(&[7; 32]));
			let told = rows(wallet, &[], Some(&row.to_string()));
			assert_eq!(told.lines().next(), Some(&whole[..]));
			let all = rows(wallet, &[], Some("all"));
			let words: Vec<&str> = all.lines().last().unwrap().split_whitespace().collect();
			let number = row.to_string();
			assert_eq!(words, [&number, "stamp", "070707070707..", &fee, stage]);
		};
		says(wallet, "pending");
		// The pool holds it no more.
		let missing = wallet.missing(|_| false);
		assert_eq!(missing, [row]);
		wallet.dropped(&missing);
		says(wallet, "dropped");
		assert_eq!(rows(wallet, &[], Some("pending")), "There are no rows");
	}

	/// A thread that stops as it's asked, after it answered: nothing
	/// more is asked of it.
	#[test]
	fn the_prompt_ends_when_what_answers_it_does() {
		let mut chain = Chain::new("console-stops", "");
		for typed in [
			&["send", "y", "status"][..],
			&["password", "", "status"],
			&["held", "status"],
			&["verify", "status"],
		] {
			let mut script = Script::new(typed);
			let mut asked = 0;
			let went = prompt::<Quick>(&mut script, &DEV, &mut |request| {
				asked += 1;
				match request {
					_ if asked > 1 => None,
					Request::Line(line) if line == "verify" => Some(Reply::Verify {
						path: "0".repeat(64),
						to: None,
					}),
					Request::Line(line) if line == "held" => Some(Reply::Import {
						dir: chain.dir.clone(),
						path: chain.dir.join("a file").display().to_string(),
						then: String::from("file added"),
					}),
					request => chain.answer(request),
				}
			});
			assert!(!went && asked == 2, "{typed:?}: {asked}");
			assert_eq!((script.said.len(), script.typed.len()), (0, 1));
		}
	}

	#[test]
	fn a_secret_that_isnt_one_is_told() {
		let mut script = Script::new(&["seed"]);
		prompt::<Quick>(&mut script, &DEV, &mut |_| {
			Some(Reply::Secret {
				record: vec![9; 3],
				set: false,
			})
		});
		assert_eq!(script.said.len(), 1);
		assert!(script.said[0].starts_with("The wallet's secret couldn't be opened: "));
	}

	#[test]
	fn the_words_are_asked_until_they_are_a_phrase() {
		let words = crate::phrase::phrase(&[6; 16]);
		let words: &'static str = Box::leak(words.into_boxed_str());
		let mut script = Script::new(&["one two", words]);
		assert_eq!(ask_phrase(&mut script), Some([6; 16]));
		assert_eq!(
			script.said,
			["a phrase is 12 words, not 2: type them again."]
		);
		assert_eq!(ask_phrase(&mut Script::new(&[])), None);
		assert_eq!(shown_phrase("a b"), "Recovery phrase: a b\n");
	}
}
