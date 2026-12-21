//! Sizes, durations and counts the way people write them: parsing for
//! command-line options, and display for the startup log. Nothing here
//! allocates.

use std::fmt;
use std::time::Duration;

const KIB: u64 = 1024;
const MIB: u64 = 1024 * KIB;
const GIB: u64 = 1024 * MIB;

/// Parses a size: a whole number of bytes, optionally followed by `K`, `M`
/// or `G` (also written `KiB`, `MiB`, `GiB`), which are powers of 1,024:
/// `512K`, `10M`, `1G`. Zero, and anything too big for a `u64`, are
/// rejected.
pub fn parse_size(s: &str) -> Option<u64> {
	let (number, unit) = split_number(s)?;
	let scale = match unit {
		"" | "B" => 1,
		"K" | "KiB" => KIB,
		"M" | "MiB" => MIB,
		"G" | "GiB" => GIB,
		_ => return None,
	};
	number.checked_mul(scale).filter(|&n| n > 0)
}

/// Parses a duration: a whole number of seconds, optionally followed by
/// `s`, `m`, `h` or `d`: `30s`, `10m`, `1h`, `7d`. Zero is rejected.
pub fn parse_duration(s: &str) -> Option<Duration> {
	let (number, unit) = split_number(s)?;
	let scale = match unit {
		"" | "s" => 1,
		"m" => 60,
		"h" => 60 * 60,
		"d" => 24 * 60 * 60,
		_ => return None,
	};
	let secs = number.checked_mul(scale).filter(|&n| n > 0)?;
	Some(Duration::from_secs(secs))
}

/// Splits `10M` into 10 and `M`. There must be at least one digit, and
/// nothing before it (no sign or spaces).
fn split_number(s: &str) -> Option<(u64, &str)> {
	let end = s.find(|c: char| !c.is_ascii_digit()).unwrap_or(s.len());
	let (digits, unit) = s.split_at(end);
	Some((digits.parse().ok()?, unit))
}

/// A size for display, in the largest unit it's a whole number of:
/// `1 MiB`, `512 KiB`, `1,000 bytes`.
pub struct Size(pub u64);

impl fmt::Display for Size {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		let n = self.0;
		for (unit, name) in [(GIB, "GiB"), (MIB, "MiB"), (KIB, "KiB")] {
			if n >= unit && n.is_multiple_of(unit) {
				return write!(f, "{} {name}", Count(n / unit));
			}
		}
		write!(f, "{} bytes", Count(n))
	}
}

/// A duration for display, in the largest of hours, minutes and seconds
/// it's a whole number of: `1 hr`, `168 hr`, `30 min`, `90 sec`. Fractions
/// of a second are left out.
pub struct Span(pub Duration);

impl fmt::Display for Span {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		let secs = self.0.as_secs();
		for (unit, name) in [(60 * 60, "hr"), (60, "min")] {
			if secs >= unit && secs.is_multiple_of(unit) {
				return write!(f, "{} {name}", Count(secs / unit));
			}
		}
		write!(f, "{} sec", Count(secs))
	}
}

/// A whole number with thousands separators: `8,192`, `65,535`.
pub struct Count(pub u64);

impl fmt::Display for Count {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		let n = self.0;
		if n < 1000 {
			write!(f, "{n}")
		} else {
			write!(f, "{},{:03}", Count(n / 1000), n % 1000)
		}
	}
}

/// `1 address`, `2 addresses`.
pub struct Addresses(pub usize);

impl fmt::Display for Addresses {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		let s = if self.0 == 1 { "" } else { "es" };
		write!(f, "{} address{s}", self.0)
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn sizes() {
		assert_eq!(parse_size("1048576"), Some(1 << 20));
		assert_eq!(parse_size("100B"), Some(100));
		assert_eq!(parse_size("512K"), Some(512 * 1024));
		assert_eq!(parse_size("512KiB"), Some(512 * 1024));
		assert_eq!(parse_size("10M"), Some(10 << 20));
		assert_eq!(parse_size("10MiB"), Some(10 << 20));
		assert_eq!(parse_size("1G"), Some(1 << 30));
		assert_eq!(parse_size("1GiB"), Some(1 << 30));
		for bad in [
			"",
			"0",
			"0M",
			"M",
			"-1M",
			"+1M",
			" 1M",
			"1 M",
			"1m",
			"1k",
			"1MB",
			"1.5M",
			"1T",
			"99999999999G",
		] {
			assert_eq!(parse_size(bad), None, "{bad:?}");
		}
	}

	#[test]
	fn durations() {
		let s = Duration::from_secs;
		assert_eq!(parse_duration("90"), Some(s(90)));
		assert_eq!(parse_duration("30s"), Some(s(30)));
		assert_eq!(parse_duration("10m"), Some(s(600)));
		assert_eq!(parse_duration("1h"), Some(s(3600)));
		assert_eq!(parse_duration("7d"), Some(s(7 * 86400)));
		for bad in [
			"",
			"0",
			"0h",
			"h",
			"-1h",
			"1 h",
			"1H",
			"1hr",
			"1.5h",
			"1w",
			"99999999999999999999d",
		] {
			assert_eq!(parse_duration(bad), None, "{bad:?}");
		}
	}

	#[test]
	fn display() {
		let size = |n| Size(n).to_string();
		assert_eq!(size(1 << 20), "1 MiB");
		assert_eq!(size(512 * 1024), "512 KiB");
		assert_eq!(size(3 << 30), "3 GiB");
		assert_eq!(size(1536 * 1024), "1,536 KiB");
		assert_eq!(size(1000), "1,000 bytes");
		assert_eq!(size(1), "1 bytes");
		let span = |s| Span(Duration::from_secs(s)).to_string();
		assert_eq!(span(3600), "1 hr");
		assert_eq!(span(168 * 3600), "168 hr");
		assert_eq!(span(60), "1 min");
		assert_eq!(span(90), "90 sec");
		assert_eq!(span(0), "0 sec");
		let count = |n| Count(n).to_string();
		assert_eq!(count(0), "0");
		assert_eq!(count(999), "999");
		assert_eq!(count(8192), "8,192");
		assert_eq!(count(1_000_000), "1,000,000");
		assert_eq!(count(u64::MAX), "18,446,744,073,709,551,615");
	}

	#[test]
	fn display_round_trips_through_parsing() {
		for n in [1u64, 1000, 4096, 1 << 20, 10 << 30] {
			let shown = Size(n).to_string().replace(',', "");
			let (number, unit) = shown.split_once(' ').unwrap();
			let unit = if unit == "bytes" { "" } else { unit };
			assert_eq!(parse_size(&format!("{number}{unit}")), Some(n));
		}
	}
}
