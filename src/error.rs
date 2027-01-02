use crate::logger::LogName;
use crate::units::Count;
use std::backtrace::{Backtrace, BacktraceStatus};
use std::fmt;
use std::io;
use std::path::Path;

/// What's wrong with the peers file; see `Code::PeersFile`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PeersFileProblem {
	/// It doesn't start with the peers file's magic bytes.
	NotAPeersFile,
	/// A format version this build can't read.
	UnsupportedVersion(u32),
	/// Records of this size, not the format's.
	WrongRecordSize(u32),
	/// Reserved header bytes aren't zero.
	BadHeader,
	/// Shorter than its header, or not as long as its record count says.
	WrongLength,
	/// More addresses than the address book holds.
	TooManyAddresses(u32),
	/// The contents don't match the checksum.
	BadChecksum,
	/// This record (counting from 0) is invalid: unknown flags, reserved
	/// bytes that aren't zero, no address or port, or an address already
	/// listed.
	BadRecord(u32),
	IsDirectory,
	PermissionDenied,
	/// Writing it: the disk is full.
	DiskFull,
}

impl PeersFileProblem {
	/// The file was read, but what it holds is invalid, as opposed to a
	/// problem reading or writing it.
	pub fn is_invalid_contents(self) -> bool {
		!matches!(
			self,
			Self::IsDirectory | Self::PermissionDenied | Self::DiskFull
		)
	}
}

impl fmt::Display for PeersFileProblem {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			Self::NotAPeersFile => f.write_str("not a tabminer peers file"),
			Self::UnsupportedVersion(v) => {
				write!(f, "format version {v}, which this tabminer can't read")
			}
			Self::WrongRecordSize(n) => write!(f, "records of {n} bytes, not the format's"),
			Self::BadHeader => f.write_str("reserved header bytes aren't zero"),
			Self::WrongLength => f.write_str("its length doesn't match its record count"),
			Self::TooManyAddresses(n) => write!(
				f,
				"{} addresses, more than the address book holds",
				Count(u64::from(*n))
			),
			Self::BadChecksum => f.write_str("its checksum doesn't match: the file is damaged"),
			Self::BadRecord(i) => write!(f, "record {i} is invalid"),
			Self::IsDirectory => f.write_str("it's a directory"),
			Self::PermissionDenied => f.write_str("permission denied"),
			Self::DiskFull => f.write_str("the disk is full"),
		}
	}
}

/// What's wrong with a file of the node's state; see `Code::StoreFile`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreFileProblem {
	/// It isn't a file of this kind.
	WrongKind,
	/// A format version this build can't read.
	UnsupportedVersion(u32),
	/// Neither of its root records is valid.
	NoRoot,
	/// The page at this offset isn't the one that was written, or can't be a
	/// page at all.
	BadPage(u64),
	/// Its free-space map doesn't match the pages in use.
	WrongMap,
	NotFound,
	AlreadyExists,
	IsDirectory,
	PermissionDenied,
	/// Writing it: the disk is full.
	DiskFull,
	/// It would grow past the most a page file can be (`page_file::MOST`).
	TooLarge,
	/// An earlier write failed, so nothing more is written until the file is
	/// opened again.
	EarlierFailure,
	/// The chain in it begins at another network's beginning.
	OtherNetwork,
	/// It isn't in step with the chain's other files: what they need of it
	/// isn't there.
	NotInStep,
}

impl fmt::Display for StoreFileProblem {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			Self::WrongKind => f.write_str("not a tabminer file of this kind"),
			Self::UnsupportedVersion(v) => {
				write!(f, "format version {v}, which this tabminer can't read")
			}
			Self::NoRoot => f.write_str("no valid root record: the file is damaged"),
			Self::BadPage(offset) => {
				write!(f, "bad page at byte {offset}: the file is damaged")
			}
			Self::WrongMap => f.write_str("its free-space map is wrong"),
			Self::NotFound => f.write_str("not found"),
			Self::AlreadyExists => f.write_str("it already exists"),
			Self::IsDirectory => f.write_str("it's a directory"),
			Self::PermissionDenied => f.write_str("permission denied"),
			Self::DiskFull => f.write_str("the disk is full"),
			Self::EarlierFailure => f.write_str("an earlier write failed"),
			Self::TooLarge => f.write_str("it would be larger than a file of this kind can be"),
			Self::OtherNetwork => f.write_str("its chain is another network's"),
			Self::NotInStep => f.write_str("it isn't in step with the chain's other files"),
		}
	}
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Code {
	UnknownArgument(String),
	/// This option needs a value, but came last (or, in a config file, is
	/// alone on its line).
	MissingValue(&'static str),
	/// `@` on the command line, with no config file's path after it.
	ConfigFileNameMissing,
	ConfigFileNotFound,
	ConfigFilePermissionDenied,
	/// A config file's path is a directory.
	ConfigFileIsDirectory,
	/// A config file isn't UTF-8 text.
	ConfigFileNotUtf8,
	/// A config file names another (`@<file>`); only the command line can.
	NestedConfigFile,
	/// This option can't be used in a config file (`--help`, `--version`).
	NotInConfigFile(&'static str),
	/// This option takes no value, but a config file gave it one.
	UnexpectedValue(&'static str),
	/// This option was already set by a config file, at `path` and `line`.
	/// Only `--peer` can be repeated across config files. (`Box<Path>`, not
	/// `PathBuf`, to keep `Code` small: see `config::ParseError`.)
	DuplicateOption {
		option: &'static str,
		path: Box<Path>,
		line: usize,
	},
	InvalidListenerAddress,
	ListenerIsIpv6,
	ListenerAddressInUse,
	ListenerAddressNotAvailable,
	ListenerPermissionDenied,
	InvalidPeerAddress,
	PeerIsIpv6,
	InvalidExternalAddress,
	ExternalIsIpv6,
	InvalidMaxPeers,
	InvalidMaxOutboundPeers,
	/// `--max-outbound-peers` is more than `--max-peers`.
	MaxOutboundOverMaxPeers,
	InvalidMaxInboundPerIp,
	InvalidMaxInboundPer16,
	/// `--seed` isn't `host:port` or `none`.
	InvalidSeed,
	InvalidEnoughPeers,
	InvalidRequestLogQueue,
	InvalidFetchRooms,
	InvalidFetchPeers,
	InvalidServePeers,
	/// `--fetch-peers` is more than `--max-peers`.
	FetchPeersOverMaxPeers,
	/// `--network` isn't `main` or `dev` (dev builds only).
	InvalidNetwork,
	/// This option is only for a dev network (`--network dev`).
	NotDevNetwork(&'static str),
	/// This option expects a whole number in its range (dev builds only).
	InvalidDevNumber(&'static str),
	/// `--debug-fill-outputs` and `--debug-genesis-outputs` were both given.
	FillAndGenesisOutputs,
	/// `--blocks` with `--no-mine`.
	BlocksWithoutMine,
	/// `--debug-block-every` with `--no-mine`.
	BlockEveryWithoutMine,
	/// `--debug-fill-blocks` without `--no-proofs`.
	FillBlocksWithProofs,
	/// `--debug-fill-blocks` with `--debug-genesis-outputs`.
	FillBlocksWithoutState,
	/// `--debug-full-blocks` with no such block to make, or too few outputs to spend.
	FullBlocksWithoutOutputs,
	/// The dev network's first state was left half made, as the node was
	/// stopped while making it.
	DevStateHalfMade,
	/// `--verbose-request-log` with `--disable-request-log`.
	VerboseWithoutRequestLog,
	/// This option expects a size, like `10M`.
	InvalidSize(&'static str),
	/// `--pool-size` isn't from 1M to 64G.
	InvalidPoolSize,
	/// `--max-tx` isn't from the smallest transaction relayed to 128K.
	InvalidMaxTx,
	/// A `--follow` that isn't a rule, or rules given that overlap, or more
	/// than four.
	InvalidFollow,
	/// This option expects a whole number of units (`--min-fee`, `--dust`).
	InvalidUnits(&'static str),
	InvalidMineLeaves,
	InvalidMaxAddresses,
	/// `--restore` with `--no-wallet`.
	RestoreWithoutWallet,
	/// `--no-wallet` without `--no-mine`: there's nothing to mine to.
	MineWithoutWallet,
	/// This option expects a duration, like `1h`.
	InvalidDuration(&'static str),
	/// There's no default data directory: no home directory, or on Windows
	/// no `%LOCALAPPDATA%`.
	DataDirUnknown,
	/// Something that isn't a directory has the data directory's path.
	DataDirNotADirectory,
	/// Not allowed to create the data directory, or something in it (the
	/// lock file, the state directory).
	DataDirPermissionDenied,
	/// Another node holds the data directory's lock: two nodes sharing one
	/// would overwrite each other's state.
	DataDirInUse,
	/// Something that isn't a directory has the state directory's path
	/// (`<data dir>/state`).
	StateDirNotADirectory,
	/// The peers file (`<data dir>/state/peers.dat`, the address book) at
	/// `path` can't be read or written, or what it holds is invalid.
	PeersFile {
		path: Box<Path>,
		problem: PeersFileProblem,
	},
	/// A file of the node's state at `path` (see `page_file`) can't be read or
	/// written, or is damaged.
	StoreFile {
		path: Box<Path>,
		problem: StoreFileProblem,
	},
	/// There's no output at this position to spend.
	OutputMissing(u64),
	/// There's an output at this position already.
	OutputExists(u64),
	/// A name is revealed that's registered already.
	NameTaken,
	/// A name is updated that isn't registered.
	NameNotRegistered,
	/// A name is updated by a transaction its owner doesn't sign.
	NameNotOwned,
	/// A reveal's commitment isn't in its slot: never made, revealed already,
	/// or past its time.
	CommitmentMissing,
	/// A block, or a transaction, has more commits or reveals than a block
	/// may.
	NameOpsTooMany,
	/// A block, or a transaction, changes a name twice.
	NameTwice,
	/// A transaction's operations on names aren't in their order.
	NameOpsOutOfOrder,
	/// A transaction has operations on names but spends nothing, so it
	/// could be put in a block again.
	NamesWithoutInput,
	/// The outputs a block spends aren't by position, or one is there twice.
	SpentOutOfOrder,
	/// The state after a block doesn't have the hash its header says.
	StateHashWrong,
	/// The last block applied can't be undone: it's past the horizon.
	NothingToUndo,
	/// A transaction's bytes aren't as many as it says it has.
	TransactionLength,
	/// A transaction with no signers and no outputs.
	TransactionEmpty,
	/// A transaction's signers aren't by key, or one is there twice.
	SignersOutOfOrder,
	/// A transaction has a signer who spends nothing.
	SignerWithoutInputs,
	/// A signer's inputs aren't by position, or one is there twice.
	InputsOutOfOrder,
	/// What's shown of a policy isn't of one: a way that isn't, keys that
	/// aren't as many as it needs, or outputs that aren't there.
	PolicyMalformed,
	/// A transaction's policies aren't by address, one is there twice, or one
	/// that binds the outputs isn't the last.
	PoliciesOutOfOrder,
	/// A policy's way can't be used before this height.
	PolicyTooEarly(u32),
	/// The output at this position isn't as old as its policy's way asks.
	OutputTooYoung(u64),
	/// A transaction makes an output worth nothing.
	OutputWithoutValue,
	/// This signer (counting from 0) didn't sign the transaction.
	SignatureInvalid(u32),
	/// The output at this position isn't what the input says: another owner,
	/// value or nonce.
	OutputDiffers(u64),
	/// A block spends the output at this position twice.
	SpentTwice(u64),
	/// There's no room in the block.
	BlockTooLong,
	/// A block's outputs aren't worth its inputs and new coins together.
	BlockUnbalanced,
	/// There are no blocks at this height: the chain has ended.
	PastLastBlock(u32),
	/// The proof of a block this node made couldn't be: its prover refused
	/// what its own rules let in, which only a bug does.
	BlockNotProven,
	/// `--logs-dir` doesn't exist. Unlike the data directory, it isn't
	/// created.
	LogsDirNotFound,
	/// `--logs-dir` names something that isn't a directory.
	LogsDirNotADirectory,
	LoggerNotSync,
	/// The directory this log goes in doesn't exist.
	LogDirNotFound(LogName),
	LogFilePermissionDenied(LogName),
	/// This log's path is a directory.
	LogFileIsDirectory(LogName),
	/// This log's path is a link, a device or a pipe, say, which can't be
	/// rotated.
	LogFileNotRegular(LogName),
	/// Two logs with one file: each would rotate it away from the other.
	LogFileShared(LogName, LogName),
	/// This log's path is one of the node's own files.
	LogFileReserved(LogName),
	LogRotatePermissionDenied(LogName),
	/// The OS's random number source isn't there (on Unix, `/dev/urandom`,
	/// e.g. in a chroot or container without `/dev`).
	EntropySourceNotFound,
	/// Not allowed to read the OS's random number source.
	EntropySourcePermissionDenied,
	/// The OS's random number source reported a failure with this status (on
	/// Windows, `BCryptGenRandom`'s NTSTATUS).
	EntropySourceFailed(i32),
	/// The wallet's file isn't a wallet: cut short, written over, or of a
	/// cost to open that no wallet is made with.
	WalletCorrupt,
	/// The password doesn't open the wallet.
	WalletPassword,
	/// The file of our miner's aux leaves (`own_leaves.dat`) isn't one.
	OwnLeavesCorrupt,
	/// The file of the node's follow rules is damaged.
	FollowRulesCorrupt,
	/// The index of the node's held files is damaged, or a held file's tree
	/// isn't as long as its file needs.
	FilesIndexCorrupt,
	/// The list of the files the operator refused is damaged.
	RefusedFilesCorrupt,
	/// The operator refused the file (`file refuse`).
	FileRefused,
	/// The wallet is of another network than the node's.
	WalletOtherNetwork,
	/// `--password-file` names no file.
	PasswordFileNotFound,
	/// `--restore` was given, and there's a wallet already: it's never
	/// written over.
	WalletExists,
	/// The wallet has a password, and there's no terminal to type it at nor
	/// `--password-file`.
	WalletNoTerminal,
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
			Code::MissingValue(option) => write!(f, "{option} requires a value"),
			Code::ConfigFileNameMissing => {
				f.write_str("'@' needs a config file's path after it, like @node.conf")
			}
			Code::ConfigFileNotFound => f.write_str("config file not found"),
			Code::ConfigFilePermissionDenied => {
				f.write_str("permission denied reading config file")
			}
			Code::ConfigFileIsDirectory => f.write_str("config file path is a directory"),
			Code::ConfigFileNotUtf8 => f.write_str("config file isn't UTF-8 text"),
			Code::NestedConfigFile => f.write_str(
				"a config file can't load another; @<file> works only on the command line",
			),
			Code::NotInConfigFile(option) => write!(f, "{option} can't be used in a config file"),
			Code::UnexpectedValue(option) => write!(f, "{option} doesn't take a value"),
			Code::DuplicateOption { option, path, line } => write!(
				f,
				"{option} is already set at {}:{line}; only --peer and --seed can be repeated in config files",
				path.display()
			),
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
			Code::InvalidPeerAddress => {
				f.write_str("--peer expects host:port, like 203.0.113.5:3737 or node.example:3737")
			}
			Code::PeerIsIpv6 => f.write_str("--peer must be IPv4; IPv6 isn't supported"),
			Code::InvalidExternalAddress => {
				f.write_str("--external expects an address like 203.0.113.5:3737")
			}
			Code::ExternalIsIpv6 => f.write_str("--external must be IPv4; IPv6 isn't supported"),
			Code::InvalidMaxPeers => f.write_str("--max-peers expects a number from 1 to 65535"),
			Code::InvalidMaxOutboundPeers => {
				f.write_str("--max-outbound-peers expects a number from 0 to 65535")
			}
			Code::MaxOutboundOverMaxPeers => {
				f.write_str("--max-outbound-peers can't be more than --max-peers")
			}
			Code::InvalidMaxInboundPerIp => {
				f.write_str("--max-inbound-per-ip expects a number from 1 to 65535")
			}
			Code::InvalidSeed => {
				f.write_str("--seed expects a host and port like tabernacle1.root.sx:3737, or none")
			}
			Code::InvalidEnoughPeers => {
				f.write_str("--enough-peers expects a number from 0 to 65535")
			}
			Code::InvalidMaxInboundPer16 => {
				f.write_str("--max-inbound-per-16 expects a number from 1 to 65535")
			}
			Code::InvalidRequestLogQueue => {
				f.write_str("--request-log-queue expects a number from 1 to 1048576")
			}
			Code::InvalidFetchRooms => f.write_str("--fetch-rooms expects a number from 1 to 64"),
			Code::InvalidServePeers => f.write_str("--serve-peers expects a number from 1 to 64"),
			Code::InvalidFetchPeers => {
				f.write_str("--fetch-peers expects a number from 1 to 65535")
			}
			Code::FetchPeersOverMaxPeers => {
				f.write_str("--fetch-peers can't be more than --max-peers")
			}
			Code::InvalidNetwork => f.write_str("--network expects main or dev"),
			Code::NotDevNetwork(option) => write!(f, "{option} is only for --network dev"),
			Code::InvalidDevNumber(option) => write!(f, "{option} expects a number in its range"),
			Code::FillAndGenesisOutputs => {
				f.write_str("--debug-fill-outputs and --debug-genesis-outputs can't both be given")
			}
			Code::BlocksWithoutMine => {
				f.write_str("--blocks is the height mined to: not with --no-mine")
			}
			Code::BlockEveryWithoutMine => {
				f.write_str("--debug-block-every is how often to mine: not with --no-mine")
			}
			Code::FillBlocksWithProofs => {
				f.write_str("--debug-fill-blocks makes blocks without proofs: only with --no-proofs")
			}
			Code::FillBlocksWithoutState => f.write_str(
				"--debug-fill-blocks needs the state: not with --debug-genesis-outputs",
			),
			Code::FullBlocksWithoutOutputs => f.write_str(
				"--debug-full-blocks needs --debug-fill-outputs of 25402 at least, and --debug-fill-blocks, or mining with --no-proofs",
			),
			Code::VerboseWithoutRequestLog => {
				f.write_str("--verbose-request-log is of the request log: not with --disable-request-log")
			}
			Code::DevStateHalfMade => f.write_str(
				"the dev network's first state was left half made; start again from an empty data directory",
			),
			Code::InvalidSize(option) => {
				write!(f, "{option} expects a size like 512K, 10M or 1G")
			}
			Code::InvalidPoolSize => f.write_str("--pool-size expects a size from 1M to 64G"),
			Code::InvalidMaxTx => f.write_str("--max-tx expects a size from 6344 to 128K"),
			Code::InvalidFollow => f.write_str(
				"--follow expects DEPTH:INDEX[:files][:max=SIZE][:keep=BLOCKS] (with files, a keep), at most 4 besides 4:0 to 4:15, none overlapping another",
			),
			Code::InvalidUnits(option) => write!(f, "{option} expects a whole number of units"),
			Code::InvalidMineLeaves => f.write_str("--mine-leaves expects a number from 1 to 16"),
			Code::InvalidMaxAddresses => {
				f.write_str("--max-addresses expects a number from 1 to 10000")
			}
			Code::RestoreWithoutWallet => {
				f.write_str("--restore and --no-wallet can't both be given")
			}
			Code::MineWithoutWallet => f.write_str(
				"what's mined pays the wallet, and --no-wallet says there's none: give --no-mine too",
			),
			Code::InvalidDuration(option) => {
				write!(
					f,
					"{option} expects a time like 90s, 30m, 1h or 7d, at most 365d"
				)
			}
			Code::DataDirUnknown => f.write_str(
				"can't find a home directory for the default data directory; set one with --data-dir",
			),
			Code::DataDirNotADirectory => {
				f.write_str("data directory path exists but isn't a directory")
			}
			Code::DataDirPermissionDenied => {
				f.write_str("permission denied creating the data directory or a file in it")
			}
			Code::DataDirInUse => {
				f.write_str("the data directory is in use by another tabminer node")
			}
			Code::StateDirNotADirectory => {
				f.write_str("the data directory's state path exists but isn't a directory")
			}
			Code::PeersFile { path, problem } => {
				write!(f, "peers file '{}': {problem}", path.display())?;
				if problem.is_invalid_contents() {
					f.write_str(
						"; move it out of the way (rename or delete it) to start with an empty address book",
					)?;
				}
				Ok(())
			}
			Code::StoreFile { path, problem } => {
				write!(f, "state file '{}': {problem}", path.display())
			}
			Code::OutputMissing(position) => write!(f, "no unspent output at {position}"),
			Code::OutputExists(position) => write!(f, "already an output at {position}"),
			Code::NameTaken => f.write_str("the name is registered already"),
			Code::NameNotRegistered => f.write_str("the name isn't registered"),
			Code::CommitmentMissing => f.write_str("no such commitment to a name is kept"),
			Code::NameNotOwned => f.write_str("a name is updated without its owner"),
			Code::NameOpsTooMany => {
				f.write_str("more commits or reveals of names than a block may have")
			}
			Code::NameTwice => f.write_str("a name is changed twice"),
			Code::NameOpsOutOfOrder => f.write_str("operations on names are out of order"),
			Code::NamesWithoutInput => {
				f.write_str("a transaction with operations on names spends nothing")
			}
			Code::SpentOutOfOrder => f.write_str("spent outputs are out of order"),
			Code::StateHashWrong => f.write_str("the state after the block has the wrong hash"),
			Code::NothingToUndo => f.write_str("no block that can be undone"),
			Code::TransactionLength => {
				f.write_str("a transaction's length doesn't match its contents")
			}
			Code::TransactionEmpty => f.write_str("a transaction does nothing"),
			Code::SignersOutOfOrder => f.write_str("a transaction's signers are out of order"),
			Code::SignerWithoutInputs => f.write_str("a transaction's signer has no inputs"),
			Code::InputsOutOfOrder => f.write_str("a transaction's inputs are out of order"),
			Code::PolicyMalformed => f.write_str("a transaction's policy isn't one"),
			Code::PoliciesOutOfOrder => f.write_str("a transaction's policies are out of order"),
			Code::PolicyTooEarly(n) => write!(f, "a policy can't be spent this way before {n}"),
			Code::OutputTooYoung(n) => write!(f, "the output at {n} can't be spent this way yet"),
			Code::OutputWithoutValue => f.write_str("a transaction's output has no value"),
			Code::SignatureInvalid(n) => write!(f, "signature {n} of a transaction is invalid"),
			Code::OutputDiffers(n) => write!(f, "the output at {n} isn't the one the input spends"),
			Code::SpentTwice(n) => write!(f, "the output at {n} is spent twice"),
			Code::BlockTooLong => f.write_str("the block is too long"),
			Code::BlockUnbalanced => {
				f.write_str("the block's outputs don't match its inputs and new coins")
			}
			Code::PastLastBlock(n) => write!(f, "no block can be at height {n}"),
			Code::BlockNotProven => f.write_str("the block's proof couldn't be made"),
			Code::LogsDirNotFound => f.write_str("--logs-dir directory does not exist"),
			Code::LogsDirNotADirectory => f.write_str("--logs-dir path isn't a directory"),
			Code::LoggerNotSync => f.write_str(
				"logger is not sync; create it with LogConfig { sync: true } to share it",
			),
			Code::LogDirNotFound(log) => write!(f, "{log} directory does not exist"),
			Code::LogFilePermissionDenied(log) => write!(f, "permission denied opening {log}"),
			Code::LogFileIsDirectory(log) => write!(f, "{log} path is a directory"),
			Code::LogFileNotRegular(log) => {
				write!(
					f,
					"{log} path is not a regular file (a link, a device or a pipe?)"
				)
			}
			Code::LogFileShared(a, b) => write!(f, "{a} and {b} are the same file"),
			Code::LogFileReserved(log) => write!(
				f,
				"{log} path is one the node keeps its own data in; choose another"
			),
			Code::LogRotatePermissionDenied(log) => {
				write!(f, "permission denied renaming {log} to rotate it")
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
			Code::WalletCorrupt => f.write_str("the wallet's file is damaged"),
			Code::OwnLeavesCorrupt => f.write_str("the file of the miner's aux leaves is damaged"),
			Code::FollowRulesCorrupt => f.write_str("the file of the node's aux follow rules is damaged"),
			Code::FilesIndexCorrupt => f.write_str("the index of the node's held files is damaged"),
			Code::RefusedFilesCorrupt => f.write_str("the list of the files refused is damaged"),
			Code::FileRefused => f.write_str("it's refused, and 'file allow' takes that back"),
			Code::WalletPassword => f.write_str("that is not the wallet's password"),
			Code::WalletOtherNetwork => f.write_str("the wallet is of another network"),
			Code::PasswordFileNotFound => f.write_str("--password-file names no file"),
			Code::WalletExists => {
				f.write_str("there's a wallet already; --restore never writes over one")
			}
			Code::WalletNoTerminal => f.write_str(
				"the wallet has a password, and there's no terminal to type it at; give --password-file",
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
		Error::new(Code::MissingValue("--listener"))
	}

	#[test]
	fn new_records_code_and_call_site() {
		let e = open_config();
		assert_eq!(e.code(), &Code::MissingValue("--listener"));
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
			(
				Code::MissingValue("--listener"),
				"--listener requires a value",
			),
			(
				Code::ConfigFileNameMissing,
				"'@' needs a config file's path after it, like @node.conf",
			),
			(Code::ConfigFileNotFound, "config file not found"),
			(
				Code::ConfigFilePermissionDenied,
				"permission denied reading config file",
			),
			(
				Code::ConfigFileIsDirectory,
				"config file path is a directory",
			),
			(Code::ConfigFileNotUtf8, "config file isn't UTF-8 text"),
			(
				Code::NestedConfigFile,
				"a config file can't load another; @<file> works only on the command line",
			),
			(
				Code::NotInConfigFile("--help"),
				"--help can't be used in a config file",
			),
			(
				Code::UnexpectedValue("--debug"),
				"--debug doesn't take a value",
			),
			(
				Code::DuplicateOption {
					option: "--listener",
					path: Path::new("base.conf").into(),
					line: 2,
				},
				"--listener is already set at base.conf:2; only --peer and --seed can be repeated in config files",
			),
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
			(
				Code::InvalidPeerAddress,
				"--peer expects host:port, like 203.0.113.5:3737 or node.example:3737",
			),
			(
				Code::PeerIsIpv6,
				"--peer must be IPv4; IPv6 isn't supported",
			),
			(
				Code::InvalidExternalAddress,
				"--external expects an address like 203.0.113.5:3737",
			),
			(
				Code::ExternalIsIpv6,
				"--external must be IPv4; IPv6 isn't supported",
			),
			(
				Code::InvalidMaxPeers,
				"--max-peers expects a number from 1 to 65535",
			),
			(
				Code::InvalidMaxOutboundPeers,
				"--max-outbound-peers expects a number from 0 to 65535",
			),
			(
				Code::MaxOutboundOverMaxPeers,
				"--max-outbound-peers can't be more than --max-peers",
			),
			(
				Code::InvalidMaxInboundPerIp,
				"--max-inbound-per-ip expects a number from 1 to 65535",
			),
			(
				Code::InvalidMaxInboundPer16,
				"--max-inbound-per-16 expects a number from 1 to 65535",
			),
			(
				Code::InvalidSeed,
				"--seed expects a host and port like tabernacle1.root.sx:3737, or none",
			),
			(
				Code::InvalidEnoughPeers,
				"--enough-peers expects a number from 0 to 65535",
			),
			(
				Code::InvalidRequestLogQueue,
				"--request-log-queue expects a number from 1 to 1048576",
			),
			(
				Code::InvalidFetchRooms,
				"--fetch-rooms expects a number from 1 to 64",
			),
			(
				Code::InvalidServePeers,
				"--serve-peers expects a number from 1 to 64",
			),
			(
				Code::InvalidFetchPeers,
				"--fetch-peers expects a number from 1 to 65535",
			),
			(
				Code::FetchPeersOverMaxPeers,
				"--fetch-peers can't be more than --max-peers",
			),
			(Code::InvalidNetwork, "--network expects main or dev"),
			(
				Code::NotDevNetwork("--blocks"),
				"--blocks is only for --network dev",
			),
			(
				Code::InvalidDevNumber("--blocks"),
				"--blocks expects a number in its range",
			),
			(
				Code::FillAndGenesisOutputs,
				"--debug-fill-outputs and --debug-genesis-outputs can't both be given",
			),
			(
				Code::BlocksWithoutMine,
				"--blocks is the height mined to: not with --no-mine",
			),
			(
				Code::BlockEveryWithoutMine,
				"--debug-block-every is how often to mine: not with --no-mine",
			),
			(
				Code::FillBlocksWithProofs,
				"--debug-fill-blocks makes blocks without proofs: only with --no-proofs",
			),
			(
				Code::FillBlocksWithoutState,
				"--debug-fill-blocks needs the state: not with --debug-genesis-outputs",
			),
			(
				Code::FullBlocksWithoutOutputs,
				"--debug-full-blocks needs --debug-fill-outputs of 25402 at least, and --debug-fill-blocks, or mining with --no-proofs",
			),
			(
				Code::VerboseWithoutRequestLog,
				"--verbose-request-log is of the request log: not with --disable-request-log",
			),
			(
				Code::DevStateHalfMade,
				"the dev network's first state was left half made; start again from an empty data directory",
			),
			(
				Code::InvalidSize("--main-log-max-size"),
				"--main-log-max-size expects a size like 512K, 10M or 1G",
			),
			(
				Code::InvalidPoolSize,
				"--pool-size expects a size from 1M to 64G",
			),
			(
				Code::InvalidMaxTx,
				"--max-tx expects a size from 6344 to 128K",
			),
			(
				Code::InvalidFollow,
				"--follow expects DEPTH:INDEX[:files][:max=SIZE][:keep=BLOCKS] (with files, a keep), at most 4 besides 4:0 to 4:15, none overlapping another",
			),
			(
				Code::InvalidUnits("--dust"),
				"--dust expects a whole number of units",
			),
			(
				Code::InvalidMaxAddresses,
				"--max-addresses expects a number from 1 to 10000",
			),
			(
				Code::RestoreWithoutWallet,
				"--restore and --no-wallet can't both be given",
			),
			(
				Code::MineWithoutWallet,
				"what's mined pays the wallet, and --no-wallet says there's none: give --no-mine too",
			),
			(
				Code::InvalidMineLeaves,
				"--mine-leaves expects a number from 1 to 16",
			),
			(
				Code::InvalidDuration("--stat-log-max-age"),
				"--stat-log-max-age expects a time like 90s, 30m, 1h or 7d, at most 365d",
			),
			(
				Code::DataDirUnknown,
				"can't find a home directory for the default data directory; set one with --data-dir",
			),
			(
				Code::DataDirNotADirectory,
				"data directory path exists but isn't a directory",
			),
			(
				Code::DataDirPermissionDenied,
				"permission denied creating the data directory or a file in it",
			),
			(
				Code::DataDirInUse,
				"the data directory is in use by another tabminer node",
			),
			(
				Code::StateDirNotADirectory,
				"the data directory's state path exists but isn't a directory",
			),
			(
				Code::PeersFile {
					path: Path::new("peers.dat").into(),
					problem: PeersFileProblem::BadChecksum,
				},
				"peers file 'peers.dat': its checksum doesn't match: the file is damaged; move it out of the way (rename or delete it) to start with an empty address book",
			),
			(
				Code::PeersFile {
					path: Path::new("peers.dat").into(),
					problem: PeersFileProblem::DiskFull,
				},
				"peers file 'peers.dat': the disk is full",
			),
			(Code::OutputMissing(7), "no unspent output at 7"),
			(Code::OutputExists(7), "already an output at 7"),
			(Code::NameTaken, "the name is registered already"),
			(Code::NameNotRegistered, "the name isn't registered"),
			(
				Code::CommitmentMissing,
				"no such commitment to a name is kept",
			),
			(Code::NameNotOwned, "a name is updated without its owner"),
			(
				Code::NameOpsTooMany,
				"more commits or reveals of names than a block may have",
			),
			(Code::NameTwice, "a name is changed twice"),
			(
				Code::NameOpsOutOfOrder,
				"operations on names are out of order",
			),
			(
				Code::NamesWithoutInput,
				"a transaction with operations on names spends nothing",
			),
			(Code::SpentOutOfOrder, "spent outputs are out of order"),
			(
				Code::StateHashWrong,
				"the state after the block has the wrong hash",
			),
			(Code::NothingToUndo, "no block that can be undone"),
			(
				Code::TransactionLength,
				"a transaction's length doesn't match its contents",
			),
			(Code::TransactionEmpty, "a transaction does nothing"),
			(
				Code::SignersOutOfOrder,
				"a transaction's signers are out of order",
			),
			(
				Code::SignerWithoutInputs,
				"a transaction's signer has no inputs",
			),
			(
				Code::InputsOutOfOrder,
				"a transaction's inputs are out of order",
			),
			(Code::PolicyMalformed, "a transaction's policy isn't one"),
			(
				Code::PoliciesOutOfOrder,
				"a transaction's policies are out of order",
			),
			(
				Code::PolicyTooEarly(7),
				"a policy can't be spent this way before 7",
			),
			(
				Code::OutputTooYoung(7),
				"the output at 7 can't be spent this way yet",
			),
			(
				Code::OutputWithoutValue,
				"a transaction's output has no value",
			),
			(
				Code::SignatureInvalid(7),
				"signature 7 of a transaction is invalid",
			),
			(
				Code::OutputDiffers(7),
				"the output at 7 isn't the one the input spends",
			),
			(Code::SpentTwice(7), "the output at 7 is spent twice"),
			(Code::BlockTooLong, "the block is too long"),
			(
				Code::BlockUnbalanced,
				"the block's outputs don't match its inputs and new coins",
			),
			(Code::PastLastBlock(7), "no block can be at height 7"),
			(Code::BlockNotProven, "the block's proof couldn't be made"),
			(
				Code::StoreFile {
					path: Path::new("a.dat").into(),
					problem: StoreFileProblem::WrongKind,
				},
				"state file 'a.dat': not a tabminer file of this kind",
			),
			(
				Code::StoreFile {
					path: Path::new("a.dat").into(),
					problem: StoreFileProblem::UnsupportedVersion(9),
				},
				"state file 'a.dat': format version 9, which this tabminer can't read",
			),
			(
				Code::StoreFile {
					path: Path::new("a.dat").into(),
					problem: StoreFileProblem::NoRoot,
				},
				"state file 'a.dat': no valid root record: the file is damaged",
			),
			(
				Code::StoreFile {
					path: Path::new("a.dat").into(),
					problem: StoreFileProblem::BadPage(8192),
				},
				"state file 'a.dat': bad page at byte 8192: the file is damaged",
			),
			(
				Code::StoreFile {
					path: Path::new("a.dat").into(),
					problem: StoreFileProblem::WrongMap,
				},
				"state file 'a.dat': its free-space map is wrong",
			),
			(
				Code::StoreFile {
					path: Path::new("a.dat").into(),
					problem: StoreFileProblem::NotFound,
				},
				"state file 'a.dat': not found",
			),
			(
				Code::StoreFile {
					path: Path::new("a.dat").into(),
					problem: StoreFileProblem::AlreadyExists,
				},
				"state file 'a.dat': it already exists",
			),
			(
				Code::StoreFile {
					path: Path::new("a.dat").into(),
					problem: StoreFileProblem::IsDirectory,
				},
				"state file 'a.dat': it's a directory",
			),
			(
				Code::StoreFile {
					path: Path::new("a.dat").into(),
					problem: StoreFileProblem::PermissionDenied,
				},
				"state file 'a.dat': permission denied",
			),
			(
				Code::StoreFile {
					path: Path::new("a.dat").into(),
					problem: StoreFileProblem::DiskFull,
				},
				"state file 'a.dat': the disk is full",
			),
			(
				Code::StoreFile {
					path: Path::new("a.dat").into(),
					problem: StoreFileProblem::EarlierFailure,
				},
				"state file 'a.dat': an earlier write failed",
			),
			(
				Code::StoreFile {
					path: Path::new("a.dat").into(),
					problem: StoreFileProblem::TooLarge,
				},
				"state file 'a.dat': it would be larger than a file of this kind can be",
			),
			(
				Code::StoreFile {
					path: Path::new("a.dat").into(),
					problem: StoreFileProblem::OtherNetwork,
				},
				"state file 'a.dat': its chain is another network's",
			),
			(
				Code::StoreFile {
					path: Path::new("a.dat").into(),
					problem: StoreFileProblem::NotInStep,
				},
				"state file 'a.dat': it isn't in step with the chain's other files",
			),
			(Code::LogsDirNotFound, "--logs-dir directory does not exist"),
			(
				Code::LogsDirNotADirectory,
				"--logs-dir path isn't a directory",
			),
			(
				Code::LoggerNotSync,
				"logger is not sync; create it with LogConfig { sync: true } to share it",
			),
			(
				Code::LogDirNotFound(LogName::Main),
				"main log directory does not exist",
			),
			(
				Code::LogFilePermissionDenied(LogName::Request),
				"permission denied opening request log",
			),
			(
				Code::LogFileIsDirectory(LogName::Stat),
				"stat log path is a directory",
			),
			(
				Code::LogFileNotRegular(LogName::Request),
				"request log path is not a regular file (a link, a device or a pipe?)",
			),
			(
				Code::LogFileShared(LogName::Main, LogName::Stat),
				"main log and stat log are the same file",
			),
			(
				Code::LogFileReserved(LogName::Main),
				"main log path is one the node keeps its own data in; choose another",
			),
			(
				Code::LogRotatePermissionDenied(LogName::Main),
				"permission denied renaming main log to rotate it",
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
			(Code::WalletCorrupt, "the wallet's file is damaged"),
			(
				Code::OwnLeavesCorrupt,
				"the file of the miner's aux leaves is damaged",
			),
			(
				Code::FollowRulesCorrupt,
				"the file of the node's aux follow rules is damaged",
			),
			(
				Code::FilesIndexCorrupt,
				"the index of the node's held files is damaged",
			),
			(
				Code::RefusedFilesCorrupt,
				"the list of the files refused is damaged",
			),
			(
				Code::FileRefused,
				"it's refused, and 'file allow' takes that back",
			),
			(Code::WalletPassword, "that is not the wallet's password"),
			(Code::WalletOtherNetwork, "the wallet is of another network"),
			(Code::PasswordFileNotFound, "--password-file names no file"),
			(
				Code::WalletExists,
				"there's a wallet already; --restore never writes over one",
			),
			(
				Code::WalletNoTerminal,
				"the wallet has a password, and there's no terminal to type it at; give --password-file",
			),
		];
		for (code, message) in cases {
			// Stops compiling when a code is added, as a reminder to list it
			// above. UnknownIOError has its own test below.
			match code {
				Code::UnknownArgument(_)
				| Code::MissingValue(_)
				| Code::ConfigFileNameMissing
				| Code::ConfigFileNotFound
				| Code::ConfigFilePermissionDenied
				| Code::ConfigFileIsDirectory
				| Code::ConfigFileNotUtf8
				| Code::NestedConfigFile
				| Code::NotInConfigFile(_)
				| Code::UnexpectedValue(_)
				| Code::DuplicateOption { .. }
				| Code::InvalidListenerAddress
				| Code::ListenerIsIpv6
				| Code::ListenerAddressInUse
				| Code::ListenerAddressNotAvailable
				| Code::ListenerPermissionDenied
				| Code::InvalidPeerAddress
				| Code::PeerIsIpv6
				| Code::InvalidExternalAddress
				| Code::ExternalIsIpv6
				| Code::InvalidMaxPeers
				| Code::InvalidMaxOutboundPeers
				| Code::MaxOutboundOverMaxPeers
				| Code::InvalidMaxInboundPerIp
				| Code::InvalidMaxInboundPer16
				| Code::InvalidSeed
				| Code::InvalidEnoughPeers
				| Code::InvalidRequestLogQueue
				| Code::InvalidFetchRooms
				| Code::InvalidFetchPeers
				| Code::InvalidServePeers
				| Code::FetchPeersOverMaxPeers
				| Code::InvalidNetwork
				| Code::NotDevNetwork(_)
				| Code::InvalidDevNumber(_)
				| Code::FillAndGenesisOutputs
				| Code::BlocksWithoutMine
				| Code::BlockEveryWithoutMine
				| Code::FillBlocksWithProofs
				| Code::FillBlocksWithoutState
				| Code::FullBlocksWithoutOutputs
				| Code::VerboseWithoutRequestLog
				| Code::DevStateHalfMade
				| Code::InvalidSize(_)
				| Code::InvalidPoolSize
				| Code::InvalidMaxTx
				| Code::InvalidFollow
				| Code::InvalidUnits(_)
				| Code::InvalidMineLeaves
				| Code::InvalidMaxAddresses
				| Code::RestoreWithoutWallet
				| Code::MineWithoutWallet
				| Code::InvalidDuration(_)
				| Code::DataDirUnknown
				| Code::DataDirNotADirectory
				| Code::DataDirPermissionDenied
				| Code::DataDirInUse
				| Code::StateDirNotADirectory
				| Code::PeersFile { .. }
				| Code::OutputMissing(_)
				| Code::OutputExists(_)
				| Code::NameTaken
				| Code::NameNotRegistered
				| Code::CommitmentMissing
				| Code::NameNotOwned
				| Code::NameOpsTooMany
				| Code::NameTwice
				| Code::NameOpsOutOfOrder
				| Code::NamesWithoutInput
				| Code::SpentOutOfOrder
				| Code::StateHashWrong
				| Code::NothingToUndo
				| Code::TransactionLength
				| Code::TransactionEmpty
				| Code::SignersOutOfOrder
				| Code::SignerWithoutInputs
				| Code::InputsOutOfOrder
				| Code::PolicyMalformed
				| Code::PoliciesOutOfOrder
				| Code::PolicyTooEarly(_)
				| Code::OutputTooYoung(_)
				| Code::OutputWithoutValue
				| Code::SignatureInvalid(_)
				| Code::OutputDiffers(_)
				| Code::SpentTwice(_)
				| Code::BlockTooLong
				| Code::BlockUnbalanced
				| Code::PastLastBlock(_)
				| Code::BlockNotProven
				| Code::StoreFile { .. }
				| Code::LogsDirNotFound
				| Code::LogsDirNotADirectory
				| Code::LoggerNotSync
				| Code::LogDirNotFound(_)
				| Code::LogFilePermissionDenied(_)
				| Code::LogFileIsDirectory(_)
				| Code::LogFileNotRegular(_)
				| Code::LogFileShared(..)
				| Code::LogFileReserved(_)
				| Code::LogRotatePermissionDenied(_)
				| Code::EntropySourceNotFound
				| Code::EntropySourcePermissionDenied
				| Code::EntropySourceFailed(_)
				| Code::WalletCorrupt
				| Code::OwnLeavesCorrupt
				| Code::FollowRulesCorrupt
				| Code::FilesIndexCorrupt
				| Code::RefusedFilesCorrupt
				| Code::FileRefused
				| Code::WalletPassword
				| Code::WalletOtherNetwork
				| Code::PasswordFileNotFound
				| Code::WalletExists
				| Code::WalletNoTerminal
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
			code: Code::LogDirNotFound(LogName::Main),
			backtrace: Backtrace::disabled(),
		};
		assert_eq!(format!("{e:?}"), "LogDirNotFound(Main)");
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
	fn every_peers_file_problem_has_a_message() {
		use PeersFileProblem::*;
		// (problem, message, whether it's about the contents)
		let cases = [
			(NotAPeersFile, "not a tabminer peers file", true),
			(
				UnsupportedVersion(2),
				"format version 2, which this tabminer can't read",
				true,
			),
			(
				WrongRecordSize(32),
				"records of 32 bytes, not the format's",
				true,
			),
			(BadHeader, "reserved header bytes aren't zero", true),
			(
				WrongLength,
				"its length doesn't match its record count",
				true,
			),
			(
				TooManyAddresses(70_000),
				"70,000 addresses, more than the address book holds",
				true,
			),
			(
				BadChecksum,
				"its checksum doesn't match: the file is damaged",
				true,
			),
			(BadRecord(3), "record 3 is invalid", true),
			(IsDirectory, "it's a directory", false),
			(PermissionDenied, "permission denied", false),
			(DiskFull, "the disk is full", false),
		];
		for (problem, message, contents) in cases {
			// Stops compiling when a problem is added, as a reminder.
			match problem {
				NotAPeersFile
				| UnsupportedVersion(_)
				| WrongRecordSize(_)
				| BadHeader
				| WrongLength
				| TooManyAddresses(_)
				| BadChecksum
				| BadRecord(_)
				| IsDirectory
				| PermissionDenied
				| DiskFull => {}
			}
			assert_eq!(problem.to_string(), message);
			assert_eq!(problem.is_invalid_contents(), contents, "{problem:?}");
		}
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
