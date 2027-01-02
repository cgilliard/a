//! What came of it, beside what the log says of the node that wrote it.

use crate::measure::{Kind, Times};
use crate::play::Played;
use crate::traffic::Traffic;
use std::collections::BTreeMap;
use std::fmt::Write;
use std::time::Duration;

/// What a run may not go over.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Limits {
	/// How long until the first part of any answer.
	pub longest_wait: Option<Duration>,
	/// The same of what's small ([`is_small`]), which nobody has to wait in line for.
	pub small_wait: Option<Duration>,
	/// How long until a block is told of.
	pub block_told: Option<Duration>,
	/// How long until a transaction is.
	pub transaction_told: Option<Duration>,
	/// How long until a file is, or some leaves.
	pub file_told: Option<Duration>,
	/// How many transactions, and files or parts of leaves, the node may not pass on that
	/// the log's did. (With one host telling of it, a transaction is lost if a packet of it
	/// is.)
	pub lost: usize,
	pub unanswered: Option<usize>,
	pub ended: Option<usize>,
	/// How many megabytes more than it began with the node may have at the most: it's to
	/// take all it needs as it starts.
	pub grown: Option<usize>,
}

impl Limits {
	/// These, but as slow as it likes, and as large as it grows to.
	pub fn untimed(&self) -> Self {
		Self {
			longest_wait: None,
			small_wait: None,
			grown: None,
			block_told: None,
			transaction_told: None,
			file_told: None,
			..*self
		}
	}
}

/// A time as it's said: `4.21 ms`, `1.30 s`, or `-` for none.
pub fn said(time: Option<Duration>) -> String {
	match time.map(|time| time.as_secs_f64()) {
		None => "-".to_string(),
		Some(time) if time < 1.0 => format!("{:.2} ms", time * 1000.0),
		Some(time) => format!("{time:.2} s"),
	}
}

/// So many bytes as they're said: `511 MB`.
pub fn megabytes(bytes: u64) -> String {
	format!("{:.0} MB", bytes as f64 / 1e6)
}

/// How many of each kind: `3 GET_TX, 1 GET_BLOCK`, or `none`.
fn counts(kinds: &BTreeMap<String, usize>) -> String {
	let kinds: Vec<_> = kinds
		.iter()
		.map(|(kind, n)| format!("{n} {kind}"))
		.collect();
	match kinds.is_empty() {
		true => "none".to_string(),
		false => kinds.join(", "),
	}
}

/// Whether an answer of this kind is small: all are but what's downloaded, which is given to
/// a few at a time.
fn is_small(kind: &str) -> bool {
	let large = [
		"GET_BLOCK",
		"GET_HEADERS",
		"GET_STATE",
		"GET_LEAVES",
		"GET_FILE",
	];
	!large.contains(&kind)
}

/// The longest of the waits for a first part, and what for.
fn longest_wait<'a>(
	kinds: impl IntoIterator<Item = (&'a String, &'a Kind)>,
) -> Option<(Duration, &'a str)> {
	let waits = kinds.into_iter();
	waits
		.filter_map(|(kind, how)| Some((how.first.longest()?, kind.as_str())))
		.max()
}

/// What's printed of `played`, that was `traffic`.
pub fn report(traffic: &Traffic, played: &Played) -> String {
	let mut out = String::new();
	let mut line = |text: String| {
		let _ = writeln!(out, "{}", text.trim_end());
	};
	let (now, logged) = (played.measured.by_kind(), traffic.measured.by_kind());
	line(format!(
		"{} hosts, {} connections, {:.1} s; in the log, {:.1} s.",
		traffic.hosts,
		played.connected,
		played.took.as_secs_f64(),
		traffic.length.as_secs_f64(),
	));
	line(String::new());
	line(format!(
		"{:<23}{:>8}{:>9}{:>12}{:>8} |{:>36} |{:>36}",
		"Asked of the node",
		"asked",
		"refused",
		"unanswered",
		"partly",
		"until the first part",
		"until the last"
	));
	let times = |times: &Times| {
		let [half, most] = [(1, 2), (99, 100)].map(|(part, of)| said(times.within(part, of)));
		format!("{half:>12}{most:>12}{:>12}", said(times.longest()))
	};
	let row = |what: &str, how: &Kind| {
		format!(
			"{what:<23}{:>8}{:>9}{:>12}{:>8} |{} |{}",
			how.asked,
			how.refused,
			how.unanswered,
			how.partly,
			times(&how.first),
			times(&how.last)
		)
	};
	line(format!(
		"{:<60} |{:>12}{:>12}{:>12} |{:>12}{:>12}{:>12}",
		"", "half", "99 of 100", "longest", "half", "99 of 100", "longest"
	));
	let none = Kind::default();
	let mut kinds: Vec<_> = now.keys().chain(logged.keys()).collect();
	kinds.sort_unstable();
	kinds.dedup();
	for kind in kinds {
		line(row(kind, now.get(kind).unwrap_or(&none)));
		// (A made log has no answers.)
		let logged = logged.get(kind).unwrap_or(&none);
		if !logged.first.0.is_empty() || logged.asked == 0 {
			line(row("  in the log", logged));
		}
	}
	line(String::new());
	let wait = |wait: Option<(Duration, &str)>| match wait {
		Some((time, kind)) => format!("{}, for a {kind}", said(Some(time))),
		None => "none".to_string(),
	};
	line(format!(
		"The longest wait of all: {}; in the log, {}.",
		wait(longest_wait(&now)),
		wait(longest_wait(&logged))
	));
	let (mine, theirs) = (played.measured.blocks(), traffic.measured.blocks());
	let blocks = |(told, out): &(Times, Times)| {
		format!(
			"{} told of, half of them within {} and all within {}; \
			 the first hosts to ask had one within {}, half of the time, and always within {}",
			told.0.len(),
			said(told.within(1, 2)),
			said(told.longest()),
			said(out.within(1, 2)),
			said(out.longest())
		)
	};
	line(format!("Blocks given to the node: {}.", blocks(&mine)));
	line(format!("  in the log: {}.", blocks(&theirs)));
	let passed = |(offered, told): (usize, Times)| {
		format!(
			"{offered} told of; the node passed on {}, half of them within {}, \
			 99 of 100 within {} and all within {}",
			told.0.len(),
			said(told.within(1, 2)),
			said(told.within(99, 100)),
			said(told.longest())
		)
	};
	let (now, logged) = (&played.measured, &traffic.measured);
	line(format!("Transactions: {}.", passed(now.transactions())));
	line(format!("  in the log: {}.", passed(logged.transactions())));
	if logged.files().0 > 0 {
		line(format!("Files: {}.", passed(now.files())));
		line(format!("  in the log: {}.", passed(logged.files())));
	}
	if logged.leaves().0 > 0 {
		line(format!(
			"Blocks' leaves, by the part: {}.",
			passed(now.leaves())
		));
		line(format!("  in the log: {}.", passed(logged.leaves())));
	}
	if let Some((missing, going, extra)) = pool(traffic, played) {
		let going = match going {
			0 => String::new(),
			_ => format!(" (And {going} of the last block's, which it was still applying.)"),
		};
		line(format!(
			"What the node had at the end, by what it told the last to connect: {} \
			 transactions. Of the log's {}, {missing} missing; and {extra} others.{going}",
			played.pool.len(),
			traffic.pool.as_ref().map_or(0, |pool| pool.ids.len()),
		));
	}
	line(format!(
		"The node ended {} connections; in the log, {}.",
		played.ended, traffic.ended
	));
	line(format!(
		"Of the parts it sent, {} could be compared with the log's. Wrong: {}.",
		played.compared,
		counts(&played.wrong)
	));
	line(format!(
		"It asked for what isn't in the log: {}.",
		counts(&played.lacking)
	));
	line(format!(
		"{} asks waited for it to tell of what they were for, {} at the most; \
		 {} waited in vain.",
		played.held,
		said(Some(played.longest_held)),
		played.never
	));
	line(format!(
		"{} asks waited as their host had as many out as a node may have, {} at the most.",
		played.queued,
		said(Some(played.longest_queued))
	));
	line(format!(
		"{} tips weren't told of, as their blocks aren't in the log, and {} packets \
		 weren't sent, as their connection had ended. The rest were no more than {} late.",
		traffic.left_out,
		played.unsent,
		said(Some(played.late))
	));
	if let Some((node, hosts)) = played.lost {
		line(format!(
			"Packets that came faster than they were taken in, and were lost: \
			 {node} of the node's, {hosts} of the hosts'."
		));
	}
	for did in &played.hostile {
		line(format!(
			"Hostile, {}: {} connections, {} of them ended by the node; {} packets sent; and \
			 it sent them {}.",
			did.name(),
			did.connected,
			did.ended,
			did.sent,
			counts(&did.got)
		));
	}
	if let Some(memory) = &played.memory {
		line(format!(
			"The node's memory: {} at its peak; {} as this began, and {} at its end.",
			megabytes(memory.peak),
			megabytes(memory.before),
			megabytes(memory.after)
		));
	}
	let tip = |tip: Option<crate::traffic::Tip>| match tip {
		Some(tip) => {
			let id: String = tip.id.iter().map(|byte| format!("{byte:02x}")).collect();
			format!("block {} ({id})", tip.height)
		}
		None => "none".to_string(),
	};
	line(format!("The node's tip: {}.", tip(played.tip)));
	line(format!("  in the log: {}.", tip(traffic.tip)));
	out
}

/// How many transactions the node hadn't at the end that the log's had; how many
/// it had that the last block takes, as it was still applying that; and how many
/// others the log's hadn't: if the log has a host that shows it.
fn pool(traffic: &Traffic, played: &Played) -> Option<(usize, usize, usize)> {
	let pool = traffic.pool.as_ref()?;
	let missing = pool.ids.difference(&played.pool).count();
	let going = pool.going.intersection(&played.pool).count();
	let extra = played.pool.difference(&pool.ids).count() - going;
	Some((missing, going, extra))
}

/// What's wrong with how it went: what's never right, and what's over
/// `limits`.
pub fn faults(traffic: &Traffic, played: &Played, limits: &Limits) -> Vec<String> {
	let mut faults = Vec::new();
	let kinds = played.measured.by_kind();
	if !played.wrong.is_empty() {
		faults.push(format!("parts were wrong: {}", counts(&played.wrong)));
	}
	if traffic.tip.is_some() && played.tip.map(|tip| tip.id) != traffic.tip.map(|tip| tip.id) {
		faults.push("the node didn't come to the tip the log ends with".to_string());
	}
	for did in played.hostile.iter().filter(|did| did.in_vain()) {
		let name = did.name();
		faults.push(format!("hostile hosts ({name}) did nothing to the node"));
	}
	let lost = traffic.measured.lost(&played.measured);
	if lost > limits.lost {
		faults.push(format!(
			"{lost} transactions weren't passed on, over {}",
			limits.lost
		));
	}
	let lost = traffic.measured.lost_files(&played.measured);
	if lost > limits.lost {
		faults.push(format!(
			"{lost} files or parts of leaves weren't passed on, over {}",
			limits.lost
		));
	}
	if let Some((missing, _, extra)) = pool(traffic, played)
		&& (missing, extra) != (0, 0)
	{
		faults.push(format!(
			"the node's transactions at the end weren't the log's: {missing} missing, {extra} others"
		));
	}
	let mut over = |what: &str, value: Option<Duration>, limit: Option<Duration>| {
		if let (Some(value), Some(limit)) = (value, limit)
			&& value > limit
		{
			let (value, limit) = (said(Some(value)), said(Some(limit)));
			faults.push(format!("{what} took {value}, over {limit}"));
		}
	};
	let longest = longest_wait(&kinds).map(|(time, _)| time);
	over("an answer", longest, limits.longest_wait);
	let small = longest_wait(kinds.iter().filter(|(kind, _)| is_small(kind)));
	let small = small.map(|(time, _)| time);
	over("an answer to a small request", small, limits.small_wait);
	let told = played.measured.blocks().0.longest();
	over("telling of a block", told, limits.block_told);
	let told = played.measured.transactions().1.longest();
	over("telling of a transaction", told, limits.transaction_told);
	let told = played.measured.files().1.longest();
	over("telling of a file", told, limits.file_told);
	let told = played.measured.leaves().1.longest();
	over("telling of leaves", told, limits.file_told);
	let unanswered = kinds
		.values()
		.map(|kind| kind.unanswered + kind.partly)
		.sum();
	let grown = (played.memory).map_or(0, |memory| memory.peak.saturating_sub(memory.before));
	let grown = (grown / 1_000_000) as usize;
	for (what, value, limit) in [
		("asks weren't answered whole", unanswered, limits.unanswered),
		("connections were ended", played.ended, limits.ended),
		(
			"MB of memory were taken after the start",
			grown,
			limits.grown,
		),
	] {
		if let Some(limit) = limit.filter(|limit| value > *limit) {
			faults.push(format!("{value} {what}, over {limit}"));
		}
	}
	faults
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::made::{Block, Made};
	use crate::memory::Memory;
	use crate::traffic::{Pool, Told};
	use tabminer::packet::{Header, Type};

	#[test]
	fn whats_downloaded_isnt_small() {
		let kinds = |small| {
			let all = [
				"GET_BLOCK",
				"GET_FILE",
				"GET_PEERS",
				"GET_TX",
				"HELLO",
				"PING",
			];
			all.into_iter().filter(move |kind| is_small(kind) == small)
		};
		assert!(kinds(false).eq(["GET_BLOCK", "GET_FILE"]));
		assert!(kinds(true).eq(["GET_PEERS", "GET_TX", "HELLO", "PING"]));
	}

	#[test]
	fn whats_wrong_or_over_a_limit_is_a_fault() {
		let block = Block::after(None, 1);
		let mut log = Made::default();
		log.shakes(0, 1, 5, 200);
		log.sent(9, 1, &block.tip([5; 16]));
		let mut traffic = Traffic::default();
		traffic.add(&log.0);
		let mut played = Played {
			tip: traffic.tip,
			ended: 2,
			..Played::default()
		};
		let (ping, ms) = (Header::single(Type::Ping, [1; 16]), Duration::from_millis);
		played.measured.asked(0, ms(10), (&ping, &[]));
		let pong = Header::single(Type::Pong, [1; 16]);
		played.measured.answered(0, ms(40), &pong);
		played.measured.asked(0, ms(50), (&ping, &[]));
		played.measured.gave(block.id(), ms(50), (0, 1));
		played.measured.told(block.id(), ms(1550));
		played.measured.offered(Told::Tx([1; 32]), ms(50));
		played.measured.passed_on(Told::Tx([1; 32]), ms(300));
		played.measured.offered(Told::File([1; 32]), ms(50));
		played.measured.passed_on(Told::File([1; 32]), ms(450));
		let mut limits = Limits::default();
		assert_eq!(faults(&traffic, &played, &limits), [""; 0]);
		limits = Limits {
			longest_wait: Some(ms(30)),
			small_wait: Some(ms(30)),
			block_told: Some(ms(1500)),
			transaction_told: Some(ms(250)),
			file_told: Some(ms(400)),
			lost: 0,
			unanswered: Some(1),
			ended: Some(2),
			grown: None,
		};
		assert_eq!(faults(&traffic, &played, &limits), [""; 0]);
		limits = Limits {
			longest_wait: Some(ms(29)),
			small_wait: Some(ms(29)),
			block_told: Some(ms(1499)),
			transaction_told: Some(ms(249)),
			file_told: Some(ms(399)),
			lost: 0,
			unanswered: Some(0),
			ended: Some(1),
			grown: None,
		};
		limits.unanswered = Some(1);
		limits.ended = Some(2);
		assert_eq!(faults(&traffic, &played, &limits).len(), 5);
		assert_eq!(faults(&traffic, &played, &limits.untimed()), [""; 0]);
		limits.unanswered = Some(0);
		limits.ended = Some(1);
		assert_eq!(faults(&traffic, &played, &limits.untimed()).len(), 2);
		played.tip = None;
		for what in [Told::Tx([2; 32]), Told::File([3; 32]), Told::File([4; 32])] {
			traffic.measured.offered(what, ms(0));
			traffic.measured.passed_on(what, ms(9));
		}
		traffic.pool = Some(Pool {
			host: 0,
			ids: [[1; 32], [2; 32]].into(),
			going: [[5; 32], [6; 32]].into(),
		});
		// (One the last block takes is no fault: it's still applying that.)
		played.pool = [[1; 32], [3; 32], [4; 32], [5; 32]].into();
		played.wrong.insert("HEADERS".to_string(), 3);
		assert_eq!(
			faults(&traffic, &played, &limits),
			[
				"parts were wrong: 3 HEADERS",
				"the node didn't come to the tip the log ends with",
				"1 transactions weren't passed on, over 0",
				"2 files or parts of leaves weren't passed on, over 0",
				"the node's transactions at the end weren't the log's: 1 missing, 2 others",
				"an answer took 30.00 ms, over 29.00 ms",
				"an answer to a small request took 30.00 ms, over 29.00 ms",
				"telling of a block took 1.50 s, over 1.50 s",
				"telling of a transaction took 250.00 ms, over 249.00 ms",
				"telling of a file took 400.00 ms, over 399.00 ms",
				"1 asks weren't answered whole, over 0",
				"2 connections were ended, over 1",
			]
		);
		limits.lost = 2;
		let few = faults(&traffic, &played, &limits);
		assert!(!few.iter().any(|fault| fault.contains("passed on")));
		assert!(!report(&traffic, &played).contains("memory"));
		let at_the_end = "Of the log's 2, 1 missing; and 2 others. (And 1 of the last block's, \
		                  which it was still applying.)";
		assert!(report(&traffic, &played).contains(at_the_end));
		played.memory = Some(Memory {
			peak: 511_400_000,
			before: 90_000_000,
			after: 500_600_000,
		});
		let said = report(&traffic, &played);
		let memory = "The node's memory: 511 MB at its peak; 90 MB as this began, and 501 MB at";
		assert!(said.contains(memory), "{said}");
		let at_most = |grown| Limits {
			grown,
			..Limits::default()
		};
		let grown = |limits: &Limits| {
			let over = "421 MB of memory were taken after the start, over 420";
			faults(&traffic, &played, limits)
				.iter()
				.any(|fault| fault == over)
		};
		assert!(!grown(&at_most(None)) && !grown(&at_most(Some(421))));
		assert!(grown(&at_most(Some(420))));
		// (That's no reason not to compare how fast it was.)
		assert!(!grown(&at_most(Some(420)).untimed()));
		assert!(
			said.contains("The longest wait of all: 30.00 ms, for a PING;"),
			"{said}"
		);
		assert!(said.contains("Wrong: 3 HEADERS."), "{said}");
	}
}
