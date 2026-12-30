//! What the programs are told as they're started.

use std::time::Duration;

/// A time: `50ms`, `2s` or `5m`.
pub fn time(text: &str) -> Option<Duration> {
	let units = [("ms", 0.001), ("s", 1.0), ("m", 60.0)];
	let mut units = units.into_iter();
	let (number, unit) = units.find_map(|(name, unit)| Some((text.strip_suffix(name)?, unit)))?;
	Duration::try_from_secs_f64(number.parse::<f64>().ok()? * unit).ok()
}

#[cfg(test)]
mod tests {
	use super::*;

	#[test]
	fn times_are_read() {
		let read = |text| time(text).map(|time| time.as_millis());
		assert_eq!(read("50ms"), Some(50));
		assert_eq!(read("1.5s"), Some(1500));
		assert_eq!(read("2m"), Some(120_000));
		for wrong in ["", "5", "s", "-1s", "5h", "ms"] {
			assert_eq!(read(wrong), None, "{wrong}");
		}
	}
}
