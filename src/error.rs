use std::backtrace::{Backtrace, BacktraceStatus};
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Code {
	UnknownArgument(String),
	MissingListenerValue,
	InvalidListenerAddress,
}

impl fmt::Display for Code {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			Code::UnknownArgument(arg) => write!(f, "unknown argument '{arg}'"),
			Code::MissingListenerValue => f.write_str("--listener requires a value"),
			Code::InvalidListenerAddress => {
				f.write_str("--listener expects an address like 0.0.0.0:3737")
			}
		}
	}
}

pub struct Error {
	code: Code,
	backtrace: Backtrace,
}

impl Error {
	/// Creates an error and captures a backtrace at the call site.
	///
	/// Capture follows std's rules: it's on when `RUST_LIB_BACKTRACE=1` (or
	/// `RUST_BACKTRACE=1` with `RUST_LIB_BACKTRACE` unset), and otherwise
	/// costs almost nothing.
	pub fn new(code: Code) -> Self {
		Self {
			code,
			backtrace: Backtrace::capture(),
		}
	}

	pub fn code(&self) -> &Code {
		&self.code
	}

	pub fn backtrace(&self) -> &Backtrace {
		&self.backtrace
	}
}

impl fmt::Display for Error {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		fmt::Display::fmt(&self.code, f)
	}
}

/// Prints the code, followed by the backtrace when one was captured. This is
/// what `main` prints when it returns `Err(Error)`.
impl fmt::Debug for Error {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		fmt::Debug::fmt(&self.code, f)?;
		if self.backtrace.status() == BacktraceStatus::Captured {
			write!(f, "\n\nStack backtrace:\n{}", self.backtrace)?;
		}
		Ok(())
	}
}

impl std::error::Error for Error {}

#[cfg(test)]
mod tests {
	use super::*;

	#[inline(never)]
	fn open_config() -> Error {
		Error::new(Code::MissingListenerValue)
	}

	#[test]
	fn new_records_code_and_call_site() {
		let e = open_config();
		assert_eq!(e.code(), &Code::MissingListenerValue);
		assert_eq!(e.to_string(), "--listener requires a value");
		// Only checked when backtraces are enabled (RUST_LIB_BACKTRACE=1).
		if e.backtrace().status() == BacktraceStatus::Captured {
			assert!(e.backtrace().to_string().contains("open_config"));
		}
	}
}
