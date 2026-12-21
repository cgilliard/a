use std::backtrace::{Backtrace, BacktraceStatus};
use std::fmt;
use std::io;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Code {
	UnknownArgument(String),
	MissingListenerValue,
	InvalidListenerAddress,
	ListenerIsIpv6,
	ListenerAddressInUse,
	ListenerAddressNotAvailable,
	ListenerPermissionDenied,
	MissingPeerValue,
	InvalidPeerAddress,
	PeerIsIpv6,
	MissingMaxPeersValue,
	InvalidMaxPeers,
	LoggerNotSync,
	LogDirNotFound,
	LogFilePermissionDenied,
	LogFileIsDirectory,
	LogRotatePermissionDenied,
	/// The OS's random number source isn't there (on Unix, `/dev/urandom`,
	/// e.g. in a chroot or container without `/dev`).
	EntropySourceNotFound,
	/// Not allowed to read the OS's random number source.
	EntropySourcePermissionDenied,
	/// The OS's random number source reported a failure with this status (on
	/// Windows, `BCryptGenRandom`'s NTSTATUS).
	EntropySourceFailed(i32),
	/// An I/O failure we didn't map to a specific code. Seeing this means the
	/// mapping should probably get a new, more precise code.
	UnknownIOError {
		kind: io::ErrorKind,
		/// The raw OS error code, when the error came from the OS.
		errno: Option<i32>,
	},
}

impl fmt::Display for Code {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			Code::UnknownArgument(arg) => write!(f, "unknown argument '{arg}'"),
			Code::MissingListenerValue => f.write_str("--listener requires a value"),
			Code::InvalidListenerAddress => {
				f.write_str("--listener expects an address like 0.0.0.0:3737")
			}
			Code::ListenerIsIpv6 => f.write_str("--listener must be IPv4; IPv6 isn't supported"),
			Code::ListenerAddressInUse => f.write_str("listener address is already in use"),
			Code::ListenerAddressNotAvailable => {
				f.write_str("listener IP address isn't assigned to this machine")
			}
			Code::ListenerPermissionDenied => {
				f.write_str("permission denied binding the listener address")
			}
			Code::MissingPeerValue => f.write_str("--peer requires a value"),
			Code::InvalidPeerAddress => {
				f.write_str("--peer expects an address like 203.0.113.5:3737")
			}
			Code::PeerIsIpv6 => f.write_str("--peer must be IPv4; IPv6 isn't supported"),
			Code::MissingMaxPeersValue => f.write_str("--max-peers requires a value"),
			Code::InvalidMaxPeers => f.write_str("--max-peers expects a number from 1 to 65535"),
			Code::LoggerNotSync => f.write_str(
				"logger is not sync; create it with LogConfig { sync: true } to share it",
			),
			Code::LogDirNotFound => f.write_str("log file directory does not exist"),
			Code::LogFilePermissionDenied => f.write_str("permission denied opening log file"),
			Code::LogFileIsDirectory => f.write_str("log file path is a directory"),
			Code::LogRotatePermissionDenied => {
				f.write_str("permission denied renaming log file to rotate it")
			}
			Code::EntropySourceNotFound => f.write_str("OS random number source not found"),
			Code::EntropySourcePermissionDenied => {
				f.write_str("permission denied reading OS random number source")
			}
			Code::EntropySourceFailed(status) => write!(
				f,
				"OS random number source failed with status {:#010X}",
				*status as u32
			),
			Code::UnknownIOError {
				errno: Some(errno), ..
			} => write!(
				f,
				"unknown I/O error: {}",
				io::Error::from_raw_os_error(*errno)
			),
			Code::UnknownIOError { kind, errno: None } => write!(f, "unknown I/O error: {kind}"),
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
		// The call site is only recorded when backtraces are enabled
		// (RUST_LIB_BACKTRACE=1 or RUST_BACKTRACE=1, as in CI).
		assert!(
			e.backtrace().status() != BacktraceStatus::Captured
				|| e.backtrace().to_string().contains("open_config")
		);
	}

	#[test]
	fn every_code_has_a_message() {
		let cases = [
			(
				Code::UnknownArgument("--bogus".into()),
				"unknown argument '--bogus'",
			),
			(Code::MissingListenerValue, "--listener requires a value"),
			(
				Code::InvalidListenerAddress,
				"--listener expects an address like 0.0.0.0:3737",
			),
			(
				Code::ListenerIsIpv6,
				"--listener must be IPv4; IPv6 isn't supported",
			),
			(
				Code::ListenerAddressInUse,
				"listener address is already in use",
			),
			(
				Code::ListenerAddressNotAvailable,
				"listener IP address isn't assigned to this machine",
			),
			(
				Code::ListenerPermissionDenied,
				"permission denied binding the listener address",
			),
			(Code::MissingPeerValue, "--peer requires a value"),
			(
				Code::InvalidPeerAddress,
				"--peer expects an address like 203.0.113.5:3737",
			),
			(
				Code::PeerIsIpv6,
				"--peer must be IPv4; IPv6 isn't supported",
			),
			(Code::MissingMaxPeersValue, "--max-peers requires a value"),
			(
				Code::InvalidMaxPeers,
				"--max-peers expects a number from 1 to 65535",
			),
			(
				Code::LoggerNotSync,
				"logger is not sync; create it with LogConfig { sync: true } to share it",
			),
			(Code::LogDirNotFound, "log file directory does not exist"),
			(
				Code::LogFilePermissionDenied,
				"permission denied opening log file",
			),
			(Code::LogFileIsDirectory, "log file path is a directory"),
			(
				Code::LogRotatePermissionDenied,
				"permission denied renaming log file to rotate it",
			),
			(
				Code::EntropySourceNotFound,
				"OS random number source not found",
			),
			(
				Code::EntropySourcePermissionDenied,
				"permission denied reading OS random number source",
			),
			(
				// STATUS_INVALID_PARAMETER, as a signed NTSTATUS.
				Code::EntropySourceFailed(0xC000_000D_u32 as i32),
				"OS random number source failed with status 0xC000000D",
			),
		];
		for (code, message) in cases {
			// Stops compiling when a code is added, as a reminder to list it
			// above. UnknownIOError has its own test below.
			match code {
				Code::UnknownArgument(_)
				| Code::MissingListenerValue
				| Code::InvalidListenerAddress
				| Code::ListenerIsIpv6
				| Code::ListenerAddressInUse
				| Code::ListenerAddressNotAvailable
				| Code::ListenerPermissionDenied
				| Code::MissingPeerValue
				| Code::InvalidPeerAddress
				| Code::PeerIsIpv6
				| Code::MissingMaxPeersValue
				| Code::InvalidMaxPeers
				| Code::LoggerNotSync
				| Code::LogDirNotFound
				| Code::LogFilePermissionDenied
				| Code::LogFileIsDirectory
				| Code::LogRotatePermissionDenied
				| Code::EntropySourceNotFound
				| Code::EntropySourcePermissionDenied
				| Code::EntropySourceFailed(_)
				| Code::UnknownIOError { .. } => {}
			}
			assert_eq!(code.to_string(), message);
			// An Error displays as its code.
			assert_eq!(Error::new(code).to_string(), message);
		}
	}

	#[test]
	fn debug_without_a_backtrace_is_just_the_code() {
		let e = Error {
			code: Code::LogDirNotFound,
			backtrace: Backtrace::disabled(),
		};
		assert_eq!(format!("{e:?}"), "LogDirNotFound");
	}

	#[inline(never)]
	fn rotate_log() -> Error {
		Error {
			code: Code::LoggerNotSync,
			backtrace: Backtrace::force_capture(),
		}
	}

	#[test]
	fn debug_with_a_backtrace_appends_it() {
		let debug = format!("{:?}", rotate_log());
		let (code, backtrace) = debug.split_once("\n\nStack backtrace:\n").unwrap();
		assert_eq!(code, "LoggerNotSync");
		assert!(backtrace.contains("rotate_log"), "{backtrace}");
	}

	#[test]
	fn unknown_io_error_shows_os_error_or_kind() {
		let with_errno = Code::UnknownIOError {
			kind: io::ErrorKind::Other,
			errno: Some(24),
		};
		// The OS's description of error 24 differs by platform.
		let text = with_errno.to_string();
		assert!(text.starts_with("unknown I/O error: ") && text.ends_with("(os error 24)"));

		let without_errno = Code::UnknownIOError {
			kind: io::ErrorKind::InvalidInput,
			errno: None,
		};
		assert_eq!(
			without_errno.to_string(),
			format!("unknown I/O error: {}", io::ErrorKind::InvalidInput)
		);
	}
}
