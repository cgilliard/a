//! A verbose request log, read: a line for each packet that came to the node
//! or that it sent (see `src/request_log.rs` of the node, which writes it).

use std::io::{self, Write};
use std::net::SocketAddrV4;
use tabminer::packet::Type;

/// Which way a packet went.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Way {
	/// A host sent it, and the node took it.
	Came,
	/// A host sent it, and the node dropped it.
	Dropped,
	/// The node sent it.
	Sent,
}

/// A packet that came or went.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Line {
	/// When, in milliseconds since 1970.
	pub at: u64,
	pub host: SocketAddrV4,
	pub way: Way,
	/// Its bytes: of a part of something the node served, only the header.
	pub bytes: Vec<u8>,
}

impl Line {
	/// Its type, if it has one.
	pub fn kind(&self) -> Option<Type> {
		self.bytes.get(1).and_then(|&kind| Type::from_u8(kind))
	}
}

/// A log.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Log {
	/// Its packets, in the order of their times.
	pub lines: Vec<Line>,
	/// How many it says it's missing, as it fell behind.
	pub missing: u64,
	/// What its first line says of the node, if that's a comment.
	pub node: Option<String>,
	/// Transactions for hostile hosts to give (see `hostile`), if it was made with any: each
	/// a comment too.
	pub costly: Vec<Vec<u8>>,
}

/// What a comment begins with that is one of those.
const COSTLY: &str = "costly ";

impl Log {
	/// The log `text`, or which of its lines isn't one, and why.
	pub fn read(text: &str) -> Result<Self, String> {
		let mut log = Self::default();
		for (n, text) in text.lines().enumerate() {
			let wrong = |why| format!("line {}: {why}", n + 1);
			let (at, rest) = match text.strip_prefix('[') {
				Some(text) => {
					let (at, rest) = text.split_once("] ").ok_or_else(|| wrong("no time"))?;
					(time(at).ok_or_else(|| wrong("not a time"))?, rest)
				}
				None => (0, text),
			};
			if let Some(said) = rest.strip_prefix('#') {
				let said = said.trim();
				if let Some(hex) = said.strip_prefix(COSTLY) {
					let bytes = bytes(hex).ok_or_else(|| wrong("not a transaction's bytes"))?;
					log.costly.push(bytes);
				} else if let Some((count, _)) = said.split_once(" packets missing") {
					log.missing += count.parse().unwrap_or(0);
				} else if n == 0 {
					log.node = Some(said.to_string());
				}
			} else if !rest.is_empty() {
				log.lines.push(line(at, rest).map_err(wrong)?);
			}
		}
		// Threads write to it at once, so its lines can be a little out of
		// order.
		log.lines.sort_by_key(|line| line.at);
		Ok(log)
	}
}

impl Log {
	/// Writes it, as a node does, for a log that's made: its times are from the
	/// start of 2026, and no more than a day of them. `about` is what's said of
	/// it first, each a line: the first is of the node it's for.
	pub fn write(&self, about: &[&str], out: &mut impl Write) -> io::Result<()> {
		for about in about {
			writeln!(out, "# {about}")?;
		}
		let mut hex = Vec::new();
		for bytes in &self.costly {
			write!(out, "# {COSTLY}")?;
			hex_into(bytes, &mut hex);
			out.write_all(&hex)?;
		}
		for line in &self.lines {
			let kind = match line.kind() {
				Some(kind) => format!("{kind} {}", kind as u8),
				None => "? 0".to_string(),
			};
			let said = match line.way {
				Way::Came => format!("{kind} -> queued 0us"),
				Way::Dropped => format!("{kind} -> dropped 0us"),
				Way::Sent => format!("<- {kind}"),
			};
			let (seconds, milli) = (line.at / 1000, line.at % 1000);
			let (hour, minute, second) = (seconds / 3600, seconds / 60 % 60, seconds % 60);
			assert!(hour < 24, "a log of more than a day");
			write!(
				out,
				"[2026-01-01 {hour:02}:{minute:02}:{second:02}:{milli:03}] {} {said} data=",
				line.host
			)?;
			hex_into(&line.bytes, &mut hex);
			out.write_all(&hex)?;
		}
		out.flush()
	}
}

/// The line `text`, of the time `at`: e.g.
/// `127.0.0.1:3738 HAVE 18 -> queued 4us data=0112a4...` or
/// `127.0.0.1:3738 <- BLOCK_FRAGMENT 6 data=0106...+1378`.
fn line(at: u64, text: &str) -> Result<Line, &'static str> {
	let (said, data) = text
		.split_once(" data=")
		.ok_or("no packet: was the node given --verbose-request-log?")?;
	let (host, said) = said.split_once(' ').ok_or("no address")?;
	let way = match said.split_once(" -> ") {
		_ if said.starts_with("<- ") => Way::Sent,
		Some((_, fate)) if fate.starts_with("dropped") => Way::Dropped,
		Some(_) => Way::Came,
		None => return Err("neither came nor sent"),
	};
	let hex = data.split_once('+').map_or(data, |(hex, _)| hex);
	Ok(Line {
		at,
		host: host.parse().map_err(|_| "not an address")?,
		way,
		bytes: bytes(hex).ok_or("not the bytes of a packet")?,
	})
}

/// `bytes` as a line of a log has them, and its end, into `hex`.
fn hex_into(bytes: &[u8], hex: &mut Vec<u8>) {
	hex.clear();
	let digits = bytes.iter().flat_map(|byte| [byte >> 4, byte & 15]);
	hex.extend(digits.map(|digit| b"0123456789abcdef"[usize::from(digit)]));
	hex.push(b'\n');
}

fn bytes(hex: &str) -> Option<Vec<u8>> {
	let digit = |c: u8| char::from(c).to_digit(16).map(|d| d as u8);
	let (pairs, rest) = hex.as_bytes().as_chunks::<2>();
	let bytes = pairs
		.iter()
		.map(|[high, low]| Some(digit(*high)? << 4 | digit(*low)?));
	rest.is_empty().then(|| bytes.collect())?
}

/// `2026-12-28 16:35:04:303` in milliseconds since 1970.
fn time(text: &str) -> Option<u64> {
	let mut numbers = text.split(['-', ' ', ':']).map(|n| n.parse::<u64>().ok());
	let mut next = || numbers.next().flatten();
	let (year, month, day) = (next()?, next()?, next()?);
	let (hour, minute, second, milli) = (next()?, next()?, next()?, next()?);
	if year < 1970 || !(1..=12).contains(&month) {
		return None;
	}
	// Days from 1970, the year beginning in March so a leap day is its last.
	let (year, month) = match month {
		1 | 2 => (year - 1, month + 9),
		_ => (year, month - 3),
	};
	let days = year * 365 + year / 4 - year / 100 + year / 400 + (153 * month + 2) / 5 + day;
	let days = days.checked_sub(719_469)?;
	Some((((days * 24 + hour) * 60 + minute) * 60 + second) * 1000 + milli)
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn a_logs_lines_are_read() {
		let log = "\
# tabminer --network dev --no-proofs
[2026-12-28 16:35:04:303] 159.54.172.190:3737 PING 1 -> PONG 23us data=0101ab
[2026-12-28 16:35:04:312] 159.54.172.190:3737 <- GET_TX 19 data=0113c7
[2026-12-28 16:35:04:310] 10.0.0.1:5 HAVE 18 -> queued 4us data=0112a4
[2026-12-28 16:35:05:000] # 12 packets missing: the log fell behind
[2026-12-28 16:35:05:001] 10.0.0.1:5 ? 0 -> dropped 2us data=ff
[2026-12-28 16:35:05:002] 10.0.0.1:5 <- BLOCK_FRAGMENT 6 data=0106b2+1378
";
		let log = Log::read(log).unwrap();
		assert_eq!(log.missing, 12);
		assert_eq!(
			log.node.as_deref(),
			Some("tabminer --network dev --no-proofs")
		);
		let first = log.lines[0].at;
		let read = log.lines.iter().map(|line| {
			(
				line.at - first,
				line.host.port(),
				line.way,
				line.kind(),
				line.bytes.len(),
			)
		});
		assert_eq!(
			read.collect::<Vec<_>>(),
			[
				(0, 3737, Way::Came, Some(Type::Ping), 3),
				(7, 5, Way::Came, Some(Type::Have), 3),
				(9, 3737, Way::Sent, Some(Type::GetTx), 3),
				(698, 5, Way::Dropped, None, 1),
				(699, 5, Way::Sent, Some(Type::BlockFragment), 3),
			]
		);
	}

	#[test]
	fn times_are_read() {
		for (text, expected) in [
			("1970-01-01 00:00:00:000", Some(0)),
			("2000-02-29 00:00:00:001", Some(951_782_400_001)),
			("2000-03-01 00:00:00:000", Some(951_868_800_000)),
			("2026-12-28 16:35:04:303", Some(1_798_475_704_303)),
			("2026-13-28 16:35:04:303", None),
			("2026-12-28", None),
		] {
			assert_eq!(time(text), expected, "{text}");
		}
	}

	#[test]
	fn what_isnt_a_line_is_said() {
		for (text, why) in [
			(
				"[2026-12-28 16:35:04:303] 1.2.3.4:5 PING 1 -> PONG 9us",
				"--verbose-request-log",
			),
			("[2026] 1.2.3.4:5 <- PING 1 data=01", "not a time"),
			(
				"[2026-12-28 16:35:04:303] host <- PING 1 data=01",
				"not an address",
			),
			(
				"[2026-12-28 16:35:04:303] 1.2.3.4:5 PING data=01",
				"neither",
			),
			(
				"[2026-12-28 16:35:04:303] 1.2.3.4:5 <- PING 1 data=011",
				"bytes",
			),
			(
				"[2026-12-28 16:35:04:303] 1.2.3.4:5 <- PING 1 data=0g",
				"bytes",
			),
			("# costly 0", "a transaction's bytes"),
		] {
			let said = Log::read(&format!("\n{text}")).unwrap_err();
			assert!(said.starts_with("line 2: ") && said.contains(why), "{said}");
		}
	}

	#[test]
	fn a_log_thats_written_is_read_as_it_was() {
		let line = |at, way, bytes: &[u8]| Line {
			at,
			host: "10.0.0.7:3737".parse().unwrap(),
			way,
			bytes: bytes.to_vec(),
		};
		let mut log = Log {
			lines: vec![
				line(5, Way::Dropped, &[0xff]),
				line(5, Way::Sent, &[1, 10, 0, 9]),
				line(3_723_004, Way::Came, &[1, 18, 0xa4]),
			],
			costly: vec![vec![0, 0x2f], vec![7]],
			..Log::default()
		};
		let mut out = Vec::new();
		log.write(&["tabminer --network dev", "of nothing"], &mut out)
			.unwrap();
		let text = String::from_utf8(out).unwrap();
		assert_eq!(
			text,
			"# tabminer --network dev\n\
			 # of nothing\n\
			 # costly 002f\n\
			 # costly 07\n\
			 [2026-01-01 00:00:00:005] 10.0.0.7:3737 ? 0 -> dropped 0us data=ff\n\
			 [2026-01-01 00:00:00:005] 10.0.0.7:3737 <- TIP 10 data=010a0009\n\
			 [2026-01-01 01:02:03:004] 10.0.0.7:3737 HAVE 18 -> queued 0us data=0112a4\n"
		);
		let read = Log::read(&text).unwrap();
		let begins = read.lines[0].at - 5;
		log.lines.iter_mut().for_each(|line| line.at += begins);
		assert_eq!(read.lines, log.lines);
		assert_eq!(read.costly, log.costly);
		assert_eq!(read.node.as_deref(), Some("tabminer --network dev"));
	}
}
