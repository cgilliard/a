//! What a run measured, kept in a file, so another can be compared with it.

use crate::measure::Times;
use crate::play::Played;
use crate::report::{megabytes, said};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::time::Duration;

/// A time is clearly longer than another if it's this many times as long, and
/// longer by this much too: a millisecond is easily doubled.
const TIMES: f64 = 1.5;
const LONGER: Duration = Duration::from_millis(100);
/// So many times as much memory is clearly more.
const MORE: f64 = 1.2;

/// What the most memory the node had is called in the file. (All else is times.)
const PEAK: &str = "bytes of memory at its peak";

/// How long things took, by what they are; and the most memory the node had, if
/// that's known.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Numbers {
	times: BTreeMap<String, Duration>,
	peak: Option<u64>,
}

impl Numbers {
	/// Those of `played`: until the first part of each kind of ask's answer, and
	/// until blocks, transactions, files and leaves were passed on.
	pub fn of(played: &Played) -> Self {
		let mut numbers = Self {
			peak: played.memory.map(|memory| memory.peak),
			..Self::default()
		};
		for (kind, how) in played.measured.by_kind() {
			numbers.add(&kind, &how.first);
		}
		numbers.add("a block passed on", &played.measured.blocks().0);
		numbers.add("a payment passed on", &played.measured.transactions().1);
		numbers.add("a file passed on", &played.measured.files().1);
		numbers.add("leaves passed on", &played.measured.leaves().1);
		numbers
	}

	fn add(&mut self, what: &str, times: &Times) {
		for (which, time) in [
			("half", times.within(1, 2)),
			("99 of 100", times.within(99, 100)),
			("the longest", times.longest()),
		] {
			let name = format!("{what}, {which}");
			self.times.extend(time.map(|time| (name, time)));
		}
	}

	/// A line for each: its microseconds, and what it is.
	pub fn write(&self) -> String {
		let times = self.times.iter();
		let times = times.map(|(what, time)| format!("{} {what}\n", time.as_micros()));
		let peak = self.peak.map(|peak| format!("{peak} {PEAK}\n"));
		times.chain(peak).collect()
	}

	/// What [`Self::write`] wrote.
	pub fn read(text: &str) -> Option<Self> {
		let mut numbers = Self::default();
		for line in text.lines() {
			let (number, what) = line.split_once(' ')?;
			let number = number.parse().ok()?;
			if what == PEAK {
				numbers.peak = Some(number);
				continue;
			}
			let time = Duration::from_micros(number);
			numbers.times.insert(what.to_string(), time);
		}
		(!numbers.times.is_empty()).then_some(numbers)
	}

	/// The least of each, in several runs: what else the machine did only makes
	/// them longer.
	pub fn best(runs: &[Self]) -> Self {
		let mut best = Self {
			peak: runs.iter().filter_map(|run| run.peak).min(),
			..Self::default()
		};
		for (what, time) in runs.iter().flat_map(|run| &run.times) {
			let least = best.times.entry(what.clone()).or_insert(*time);
			*least = (*least).min(*time);
		}
		best
	}
}

/// Today's numbers beside an older node's, and those that are clearly longer, or
/// more.
/// (Not all runs have all: a ping comes only after 25 s.)
pub fn compare(older: &Numbers, today: &Numbers) -> (String, Vec<String>) {
	let (mut table, mut faults) = (String::new(), Vec::new());
	let _ = writeln!(table, "{:<36}{:>12}{:>12}", "", "older", "today's");
	let mut all: Vec<_> = older.times.keys().chain(today.times.keys()).collect();
	all.sort_unstable();
	all.dedup();
	for what in all {
		let (was, is) = (
			older.times.get(what).copied(),
			today.times.get(what).copied(),
		);
		let (old, new) = (said(was), said(is));
		let _ = writeln!(table, "{what:<36}{old:>12}{new:>12}");
		match (was, is) {
			(Some(was), Some(is)) if is > was.mul_f64(TIMES) && is > was + LONGER => {
				faults.push(format!("{what}: {new} now, {old} before"));
			}
			_ => {}
		}
	}
	let said = |peak: Option<u64>| peak.map_or("-".to_string(), megabytes);
	let (old, new) = (said(older.peak), said(today.peak));
	let what = "the node's memory at its peak";
	let _ = writeln!(table, "{what:<36}{old:>12}{new:>12}");
	if let (Some(was), Some(is)) = (older.peak, today.peak)
		&& is as f64 > was as f64 * MORE
	{
		faults.push(format!("{what}: {new} now, {old} before"));
	}
	(table, faults)
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::measure::Measured;
	use crate::memory::Memory;
	use crate::traffic::Told;
	use tabminer::packet::{self, Header};

	fn numbers(times: &[(&str, u64)]) -> Numbers {
		let time = |&(what, ms): &(&str, u64)| (what.to_string(), Duration::from_millis(ms));
		Numbers {
			times: times.iter().map(time).collect(),
			peak: None,
		}
	}

	#[test]
	fn a_runs_numbers_are_read_as_they_were_written() {
		let ms = Duration::from_millis;
		let mut measured = Measured::default();
		let ping = packet::ping([1; 16], [2; 8]);
		let ask = (&Header::parse(&ping).unwrap(), &ping[..]);
		let pong = Header::parse(&packet::pong([1; 16], [2; 8])).unwrap();
		measured.asked(0, ms(10), ask);
		measured.answered(0, ms(17), &pong);
		for (id, took) in [(1, 100), (2, 300), (3, 200)] {
			measured.offered(Told::Tx([id; 32]), ms(0));
			measured.passed_on(Told::Tx([id; 32]), ms(took));
		}
		let played = Played {
			measured,
			..Played::default()
		};
		let of = Numbers::of(&played);
		let expected = [
			("PING, 99 of 100", 7),
			("PING, half", 7),
			("PING, the longest", 7),
			("a payment passed on, 99 of 100", 300),
			("a payment passed on, half", 200),
			("a payment passed on, the longest", 300),
		];
		assert_eq!(of, numbers(&expected));
		assert!(of.write().starts_with("7000 PING, 99 of 100\n"));
		assert_eq!(Numbers::read(&of.write()), Some(of.clone()));
		let memory = Memory {
			peak: 7 << 30,
			..Memory::default()
		};
		let played = Played {
			memory: Some(memory),
			..played
		};
		let with = Numbers::of(&played);
		assert_eq!((with.peak, &with.times), (Some(7 << 30), &of.times));
		assert_eq!(Numbers::read(&with.write()), Some(with));
		for wrong in ["", "\n", "7000", "seven PING, half\n", "7 a\n\n"] {
			assert_eq!(Numbers::read(wrong), None, "{wrong:?}");
		}
	}

	#[test]
	fn whats_clearly_slower_is_a_fault() {
		let older = [
			numbers(&[("a", 200), ("b", 4000), ("c", 1), ("d", 50), ("gone", 5)]),
			numbers(&[("a", 900), ("b", 2000), ("c", 2), ("d", 80), ("gone", 7)]),
		];
		let older = Numbers::best(&older);
		let best = [("a", 200), ("b", 2000), ("c", 1), ("d", 50), ("gone", 5)];
		assert_eq!(older, numbers(&best));
		// As long as it may be; and a new one is no fault.
		let least = [("a", 300), ("b", 3000), ("c", 101), ("d", 150), ("gone", 0)];
		let mut today = numbers(&least);
		today
			.times
			.insert("new".to_string(), Duration::from_secs(9));
		let (table, faults) = compare(&older, &today);
		assert_eq!(faults, [""; 0]);
		assert_eq!(table.lines().count(), 8);
		assert!(table.contains(&format!("\n{:<36}{:>12}{:>12}\n", "b", "2.00 s", "3.00 s")));
		assert!(table.contains(&format!("\n{:<36}{:>12}{:>12}\n", "new", "-", "9.00 s")));
		// A little longer: that's each of them, but not one there's none of.
		let more = [("a", 301), ("b", 3001), ("c", 102), ("d", 151)];
		let (_, faults) = compare(&older, &numbers(&more));
		assert_eq!(
			faults,
			[
				"a: 301.00 ms now, 200.00 ms before",
				"b: 3.00 s now, 2.00 s before",
				"c: 102.00 ms now, 1.00 ms before",
				"d: 151.00 ms now, 50.00 ms before",
			]
		);
	}

	#[test]
	fn clearly_more_memory_is_a_fault() {
		let of = |peak| Numbers {
			peak,
			..numbers(&[("a", 1)])
		};
		let mb = |n: u64| Some(n * 1_000_000);
		let older = Numbers::best(&[of(mb(520)), of(None), of(mb(500))]);
		assert_eq!(older.peak, mb(500));
		for (today, faults) in [(mb(600), 0), (mb(601), 1), (mb(1), 0), (None, 0)] {
			let (table, found) = compare(&older, &of(today));
			assert_eq!(found.len(), faults, "{today:?}");
			assert!(table.contains("  500 MB"), "{table}");
		}
		let (_, faults) = compare(&older, &of(mb(700)));
		let said = "the node's memory at its peak: 700 MB now, 500 MB before";
		assert_eq!(faults, [said]);
		assert_eq!(compare(&of(None), &of(mb(700))).1, [""; 0]);
	}
}
