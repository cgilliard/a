//! The node's wallet: its keys, what's paid to them, and what it pays.
//!
//! # Keys
//!
//! A wallet is its phrase ([`crate::phrase`]): 16 bytes of entropy, whose
//! hash with the network's nonce is its seed. Address `n`, for `n` from 0
//! to under `--max-addresses`, is the public key of the SPHINCS+ key made
//! from the seed and `n` ([`key`]). A key signs about 2^30 times safely,
//! more than a wallet ever does, so nothing is kept of which key signed what,
//! and a wallet made again from its phrase has all of its keys. Change goes
//! to address 0.
//!
//! # Following the chain
//!
//! A thread of its own keeps the wallet ([`crate::wallet_thread`]), and tells it of each
//! block taken ([`Wallet::taken`]) and undone ([`Wallet::undone`]). An output paid to
//! one of its addresses is its own; one of its own that a block spends is
//! spent. What blocks that can still be undone spent is kept, so an undone
//! block gives it back, and a transaction of its own in an undone block is
//! given to the pool again: only the wallet can, as blocks don't hold
//! signatures. When the node takes a state at a sync point, or the wallet
//! is made again from its phrase, it reads all of the state's outputs
//! instead ([`Wallet::read_anew`]): the balance comes back, and not the history.
//!
//! An output can be spent from the block after the one that made it, as the
//! pool takes no transaction that spends one that isn't in a block.
//!
//! # Paying
//!
//! [`Wallet::plan`] chooses what to spend: as few outputs as pay it, the
//! largest first, so the rest stay spendable while it waits for a block
//! (`send all` to oneself gathers them, some 4,150 at a time). The fee is so much a byte of the
//! whole transaction. Change less than dust is left to the fee. Whoever
//! holds the keys signs the plan ([`Keys::sign`]), which takes about a
//! quarter of a second a key: not on the wallet's thread. What's spent is held
//! back while the pool has the transaction. A transaction can be replaced
//! by one that pays more ([`Wallet::bump`]), or by one that pays all of it
//! back to the wallet ([`Wallet::cancel`]); the pool takes a replacement
//! that pays at least the fee it replaces and its own floor besides.
//!
//! # Names
//!
//! The wallet commits to a name ([`Naming::Commit`]), reveals it 6 to 288
//! blocks after ([`Naming::Reveal`]), and changes or hands on the names its
//! addresses own ([`Naming::Update`]): each a transaction of its own, which
//! spends an output for the fee and is signed as a payment is. The salt of
//! a commitment is of the wallet's names key and the name ([`Wallet::salt`]),
//! and the names key of its seed ([`names_key`]): so a wallet made again from
//! its phrase can still reveal what it committed to, finding its commitment
//! in the state's slots. The names key is kept in the file, so the wallet
//! thread works out commitments without the password; it shows only salts,
//! and nothing of the keys. The wallet keeps the records it's committed to
//! and the names its addresses have owned, to show them; what's so of each
//! is read from the state.
//!
//! # The file
//!
//! `wallet.dat` in the data directory, written whole to `wallet.dat.tmp`, synced, and
//! renamed over it ([`crate::filing::Small`]). In it are the secret,
//! plain or locked under a password ([`seal`]), and what the wallet holds:
//! its outputs, what blocks that can be undone spent, the history, the
//! transactions not yet beyond undoing, and its names key, the records it's
//! committed to and the names it's owned. All of it but the secret is plain, as the
//! chain is. It ends with a hash of the rest, so a file written over is found to be.
//!
//! As the reference has it (`tmp/z/src/wallet.rs`), without slates: a
//! payment is one transaction that the payer makes and gives to the pool.

use crate::aead;
use crate::blake3;
use crate::coins;
use crate::domain::{self, Domain, Hash};
use crate::error::{Code, Error};
use crate::filing::{self, Page, Small, io_error};
use crate::name::{self, Name, Op};
use crate::network::Network;
use crate::phrase::{self, ENTROPY_BYTES};
use crate::platform;
use crate::pool::Rules;
use crate::rand::Rng;
use crate::scrypt;
use crate::sphincs::{self, SIGNATURE_SIZE, SecretKey};
use crate::state_tree::{OUTPUT, Output};
use crate::transaction::{
	self, Address, COUNTS, Draft, INPUT, Input, MEMO, Memo, SIGNER, STAMP, Transaction,
};
use std::fs;
use std::io;
use std::ops::Deref;
use std::path::Path;

/// The wallet's file, in the data directory.
pub const FILE: &str = "wallet.dat";
/// How many addresses a wallet has, unless `--max-addresses` says.
pub const DEFAULT_ADDRESSES: u32 = 20;
/// The most `--max-addresses` can be: each is a key made as the node starts.
pub const MAX_ADDRESSES: u32 = 10_000;

/// What a wallet's keys are made from: the entropy of its phrase.
pub type Entropy = [u8; ENTROPY_BYTES];

/// What the key that the secret is locked under costs to make from a
/// password, by scrypt: `2^17` blocks of eight, once, which is 128 MiB held
/// for about half a second. So each guess at the password costs that much.
/// (A test's, next to nothing.) Kept with what's locked, so it can change.
const COST: (u32, u32, u32) = if cfg!(test) { (4, 1, 1) } else { (17, 8, 1) };
/// The most a file may say its key costs: a gibibyte held, and no more
/// times over than a few. A file that says more isn't opened by doing so.
const COST_MOST: u64 = 1 << 30;
const TIMES_MOST: u32 = 4;
/// What's before the sealed entropy of a locked secret: its kind, the cost,
/// the salt and the nonce.
const LOCKED_HEAD: usize = 1 + 3 + 16 + aead::NONCE_LEN;

/// What [`open`] asks a password for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ask {
	/// A wallet being made: none, for none.
	New,
	/// A wallet that has one.
	Unlock,
}

/// The secret as it's kept: the entropy plain, or locked under `password`.
///
/// ```text
/// 0 | entropy (16)                                         no password
/// 2 | log n | r | p | salt (16) | nonce (12) | sealed (16 + 16)
/// ```
///
/// Sealed with ChaCha20-Poly1305 under the key scrypt makes of the password
/// and the salt, at the cost the three numbers say; what's before the
/// sealed bytes is sealed with them.
pub fn seal(entropy: &Entropy, password: &str, rng: &mut Rng) -> Vec<u8> {
	if password.is_empty() {
		return [&[0][..], entropy].concat();
	}
	let (salt, nonce): ([u8; 16], [u8; aead::NONCE_LEN]) = (rng.bytes(), rng.bytes());
	let (log_n, r, p) = COST;
	let mut out = vec![2, log_n as u8, r as u8, p as u8];
	out.extend(salt);
	out.extend(nonce);
	let key = password_key(password, &salt, COST);
	let sealed = aead::seal(&key, &nonce, &out, entropy);
	out.extend(sealed);
	out
}

fn password_key(password: &str, salt: &[u8], cost: (u32, u32, u32)) -> [u8; 32] {
	let key = scrypt::scrypt(password.as_bytes(), salt, cost, 32);
	key.try_into().expect("32 bytes")
}

/// Whether the secret `record` is locked.
pub fn locked(record: &[u8]) -> bool {
	record.first() == Some(&2)
}

/// The entropy the secret `record` is, opened with `password` if it's
/// locked.
pub fn unseal(record: &[u8], password: &str) -> Result<Entropy, Error> {
	let corrupt = || Error::new(Code::WalletCorrupt);
	let plain = match record.first() {
		Some(0) => record[1..].to_vec(),
		Some(2) if record.len() > LOCKED_HEAD => {
			let cost = (record[1].into(), record[2].into(), record[3].into());
			// Not at whatever cost a file says: one written over could have
			// the node hold more than it has, or work for ever.
			let held = scrypt::memory(cost.0, cost.1, cost.2);
			let sound = cost.0 >= 1 && cost.1 >= 1 && (1..=TIMES_MOST).contains(&cost.2);
			if !sound || held.is_none_or(|held| held > COST_MOST) {
				return Err(corrupt());
			}
			let nonce = record[20..LOCKED_HEAD].try_into().expect("a nonce");
			let key = password_key(password, &record[4..20], cost);
			let head = &record[..LOCKED_HEAD];
			aead::open(&key, &nonce, head, &record[LOCKED_HEAD..])
				.ok_or_else(|| Error::new(Code::WalletPassword))?
		}
		_ => return Err(corrupt()),
	};
	plain.try_into().map_err(|_| corrupt())
}

/// The key of address `number`, of the wallet whose seed is `seed`.
pub fn key<H: sphincs::Params>(seed: &Hash, number: u32) -> SecretKey<H> {
	let half =
		|which: u8| domain::hash(Domain::WalletKey, &[seed, &number.to_le_bytes(), &[which]]);
	let (first, second) = (half(0), half(1));
	let (secret, prf) = first.split_at(16);
	SecretKey::from_seeds(
		secret.try_into().unwrap(),
		prf.try_into().unwrap(),
		second[..16].try_into().unwrap(),
	)
}

/// The key to the salts of the wallet's commitments to names, of its seed.
pub fn names_key(seed: &Hash) -> Hash {
	domain::hash(Domain::NamesKey, &[seed])
}

/// Some of the wallet's keys, made from its entropy as they're needed: making
/// one takes about a quarter as long as signing. Whoever signs holds them,
/// and not for longer than that.
pub struct Keys<H: sphincs::Params = sphincs::Blake3> {
	entropy: Entropy,
	keys: Vec<(u32, SecretKey<H>)>,
}

impl<H: sphincs::Params<Signature = [u8; SIGNATURE_SIZE]>> Keys<H> {
	/// The first `count` keys of the wallet of `entropy` on `network`.
	pub fn new(entropy: &Entropy, network: &Network, count: u32) -> Self {
		Self::of(entropy, network, 0..count)
	}

	/// The keys of the addresses `numbers`.
	pub fn of(
		entropy: &Entropy,
		network: &Network,
		numbers: impl IntoIterator<Item = u32>,
	) -> Self {
		let seed = phrase::seed(entropy, network);
		Self {
			entropy: *entropy,
			keys: numbers.into_iter().map(|n| (n, key(&seed, n))).collect(),
		}
	}

	/// Their addresses, in the order they were made.
	pub fn addresses(&self) -> Vec<Address> {
		self.keys
			.iter()
			.map(|(_, key)| key.public_key().to_bytes())
			.collect()
	}

	/// The phrase.
	pub fn phrase(&self) -> String {
		phrase::phrase(&self.entropy)
	}

	pub fn entropy(&self) -> &Entropy {
		&self.entropy
	}

	/// `plan` signed by each of its signers, whose keys these are: the
	/// transaction's bytes.
	pub fn sign(&self, plan: &Plan, network: &Network) -> Vec<u8> {
		let mut draft = plan.draft.clone();
		for signer in &plan.signers {
			let (_, key) = self
				.keys
				.iter()
				.find(|(n, _)| n == signer)
				.expect("a signer's key");
			assert!(draft.sign(network, key), "a signer of the plan's");
		}
		draft.as_bytes().to_vec()
	}
}

/// An output of the wallet's, unspent in the state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Owned {
	pub position: u64,
	pub output: Output,
	/// The block that made it: 0 if it was found by reading the state.
	pub height: u64,
}

impl Owned {
	pub fn value(&self) -> u64 {
		transaction::value(&self.output)
	}
}

/// One of the wallet's, spent by the block at `height`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Spent {
	height: u64,
	owned: Owned,
}

/// What a transaction does besides paying: operations on names, updates of
/// them (each under the wallet's address of that number), what those come
/// to, and its stamp.
#[derive(Clone, Copy, Default)]
struct Does<'a> {
	ops: &'a [Op],
	updates: &'a [(u32, name::Record)],
	naming: Option<Naming>,
	stamp: Option<Hash>,
}

/// What a row of the history is of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Kind {
	/// A payment the wallet made: to an address, or all of it back to itself
	/// to cancel one.
	Sent = 0,
	/// An output paid to it, by another's transaction or a block's reward.
	Received = 1,
	/// An operation on a name: its `to` is the name's 32 bytes, and the
	/// first byte of its memo what's done ([`name::COMMIT`],
	/// [`name::REVEAL`], [`name::UPDATE`], or [`GIVE`]).
	Named = 2,
	/// A stamp sent for a block to have, and nothing paid but the fee: its
	/// `to` is the stamp.
	Stamped = 3,
}

/// What a row of [`Kind::Named`] says of a name handed on to another owner.
pub const GIVE: u8 = 4;

/// What's done to a name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Naming {
	/// A commitment to the record, with the wallet's salt for its name.
	Commit(name::Record),
	/// The record revealed, committed to at `height`.
	Reveal { record: name::Record, height: u32 },
	/// The record put in place of the name's, which the wallet's address
	/// `owner` owns: it signs.
	Update { record: name::Record, owner: u32 },
}

impl Naming {
	pub fn record(&self) -> &name::Record {
		match self {
			Self::Commit(record) | Self::Reveal { record, .. } | Self::Update { record, .. } => {
				record
			}
		}
	}
}

/// A record the wallet's committed to, and the block it had followed when it
/// did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Committed {
	pub record: name::Record,
	pub since: u64,
}

/// Where a row's transaction is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
	/// The pool has it.
	Pending,
	/// In the block at this height.
	Confirmed(u64),
	/// Another of the wallet's took its place: this row's.
	Replaced(u32),
	/// Not in the pool, nor in a block: what it spent is the wallet's again.
	Dropped,
}

/// A row of the history.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row {
	/// Never changes, nor is another row's.
	pub number: u32,
	pub kind: Kind,
	/// What was paid, but for the fee and change.
	pub amount: u64,
	pub fee: u64,
	/// To whom it was paid, and the memo.
	pub to: Address,
	pub memo: Memo,
	/// For one sent, the transaction's ID; for one received, the output's
	/// hash.
	pub id: Hash,
	pub stage: Stage,
	/// When it was made: seconds since 1970.
	pub secs: u64,
}

/// A transaction of the wallet's, kept as long as the pool has it or it's in
/// a block that can be undone.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Sending {
	row: u32,
	/// The block it's in, if any.
	height: Option<u64>,
	bytes: Vec<u8>,
}

impl Sending {
	fn transaction(&self) -> Transaction<'_> {
		Transaction::read(&self.bytes).expect("checked when kept")
	}
}

/// An output paying the wallet, of a transaction in the pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Incoming {
	pub output: Output,
	/// The number of the wallet's address it pays.
	pub number: u32,
	/// Whether it's of one of the wallet's own payments: its change.
	pub own: bool,
}

impl Incoming {
	pub fn value(&self) -> u64 {
		transaction::value(&self.output)
	}
}

/// A payment of the wallet's that sends a stamp.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StampSent {
	/// Its row, and the stamp's hash.
	pub row: u32,
	pub hash: Hash,
	pub stage: Stage,
	/// When it was made, in seconds.
	pub secs: u64,
}

/// Those there are, as after the block `at` ([`crate::follow::At`]): what the network
/// thread knows of the wallet.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StampsSent {
	pub at: (u32, Hash),
	pub all: Vec<StampSent>,
}

/// How much is to be paid.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Amount {
	Units(u64),
	/// All that can be spent, less the fee.
	All,
}

/// Why a payment can't be made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unpaid {
	/// There's not enough that can be spent: this much, and this much was
	/// needed (with the fee).
	Short { have: u64, need: u64 },
	/// What would be paid is less than dust.
	Dust,
	/// It would need more inputs than a transaction can hold.
	TooMany,
	/// There's no such row, or it's not one that can be changed: not the
	/// wallet's payment, or not in the pool.
	NoRow,
	/// The fee asked for is no more than the one it would replace.
	FeeTooLow,
}

/// A transaction chosen, for its signers to sign.
#[derive(Clone, Debug)]
pub struct Plan {
	pub draft: Draft,
	/// The numbers of the addresses that sign it.
	pub signers: Vec<u32>,
	pub to: Address,
	pub memo: Memo,
	pub amount: u64,
	pub fee: u64,
	/// The row it replaces, if any; and whether it does so to pay all of it
	/// back to the wallet.
	pub replaces: Option<u32>,
	pub cancels: bool,
	/// What it does to a name, if anything.
	pub naming: Option<Naming>,
	/// The stamp it sends, if any.
	pub stamp: Option<Hash>,
}

/// How many bytes a transaction of these counts is.
pub const fn bytes(signers: usize, inputs: usize, outputs: usize) -> usize {
	COUNTS + signers * (SIGNER + SIGNATURE_SIZE) + inputs * INPUT + outputs * OUTPUT
}

/// The wallet, as its thread holds it.
pub struct Wallet {
	/// Where its file stands: but for the block followed last, if that's all it doesn't
	/// have.
	page: Page,
	network: Network,
	/// The secret, as kept: never opened here.
	record: Vec<u8>,
	addresses: Vec<Address>,
	index: Vec<(Address, u32)>,
	/// The last block followed, and its ID. A zero ID: the wallet is to read
	/// the state.
	followed: (u64, Hash),
	/// Its outputs, by position.
	outputs: Vec<Owned>,
	/// What blocks spent of its, by height: kept, to be shown (`outputs
	/// all`), and given back if a block that spent it is undone.
	spent: Vec<Spent>,
	rows: Vec<Row>,
	next_row: u32,
	sending: Vec<Sending>,
	/// The key to its salts, of its seed ([`names_key`]).
	names_key: Hash,
	/// The records it's committed to that aren't revealed, nor too old to be.
	committed: Vec<Committed>,
	/// The names its addresses have owned, in order.
	names: Vec<Name>,
	/// The block followed last as the file was written.
	saved_followed: (u64, Hash),
	/// Made just now, from new entropy: nothing's been paid to it.
	fresh: bool,
	/// It's reading the state, and what it holds may not all be found yet. Its file says
	/// that it's to read it: cut short, it begins again.
	reading: bool,
}

/// What the file begins with.
const MAGIC: &[u8; 16] = b"tabminer wallet\n";
const VERSION: u32 = 1;
/// What a row is, in the file.
const ROW: usize = 4 + 1 + 1 + 8 + 8 + 8 + 32 + 4 + 32 + 8;
const OWNED: usize = 8 + 8 + OUTPUT;

impl Wallet {
	/// A new wallet, of `record` (see [`seal`]), `addresses` and the names key of its seed
	/// ([`names_key`]), at `path`: not written yet.
	pub fn new(
		path: &Path,
		network: &Network,
		record: Vec<u8>,
		addresses: Vec<Address>,
		names_key: Hash,
	) -> Self {
		let mut wallet = Self {
			page: Page::new(path),
			network: *network,
			record,
			addresses,
			index: Vec::new(),
			followed: (0, [0; 32]),
			outputs: Vec::new(),
			spent: Vec::new(),
			rows: Vec::new(),
			next_row: 0,
			sending: Vec::new(),
			names_key,
			committed: Vec::new(),
			names: Vec::new(),
			saved_followed: (0, [0; 32]),
			fresh: false,
			reading: false,
		};
		wallet.page.change();
		wallet.reindex();
		wallet
	}

	/// The wallet in `path`, if there's one. A file left from a write cut
	/// short is removed first.
	pub fn read(path: &Path, network: &Network) -> Result<Option<Self>, Error> {
		let _ = fs::remove_file(filing::beside(path));
		let bytes = match fs::read(path) {
			Ok(bytes) => bytes,
			Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
			Err(e) => return Err(io_error(&e)),
		};
		let mut wallet = Self::new(path, network, Vec::new(), Vec::new(), [0; 32]);
		wallet.decode(&bytes)?;
		// (It has all there is.)
		wallet.page = Page::new(path);
		wallet.saved_followed = wallet.followed;
		Ok(Some(wallet))
	}

	/// The secret, as kept.
	pub fn record(&self) -> &[u8] {
		&self.record
	}

	/// Its secret, locked again: as it is when its password is set.
	pub fn set_record(&mut self, record: Vec<u8>) {
		self.record = record;
		self.page.change();
	}

	/// The salt of its commitment to `name`.
	pub fn salt(&self, name: &Name) -> Hash {
		domain::hash(Domain::NameSalt, &[&self.names_key, name.bytes()])
	}

	/// The records it's committed to, that aren't revealed nor too old to be.
	pub fn committed(&self) -> &[Committed] {
		&self.committed
	}

	/// The names its addresses have owned, in order: whose they are now is
	/// the state's to say.
	pub fn names(&self) -> &[Name] {
		&self.names
	}

	/// A name one of its addresses owns now, to be shown.
	fn owns(&mut self, name: Name) {
		if let Err(at) = self.names.binary_search(&name) {
			self.names.insert(at, name);
			self.page.change_if(!self.reading);
		}
	}

	/// What the block at `height` did to names, `ops`: those it registered or
	/// handed to the wallet's addresses are shown as its, and what it's
	/// committed to is let go once revealed, by whoever, or too old to be.
	pub fn named(&mut self, height: u64, ops: impl Iterator<Item = Op>) {
		for op in ops {
			let record = match op {
				Op::Reveal { record, .. } => {
					let len = self.committed.len();
					self.committed.retain(|c| c.record.name != record.name);
					self.page.change_if(self.committed.len() != len);
					record
				}
				Op::Update { record } => record,
				Op::Commit { .. } => continue,
			};
			if self.number(&record.owner).is_some() {
				self.owns(record.name);
			}
		}
		// Its block, if any, is in this many of the one it followed, and
		// its reveal in this many more.
		let most = 2 * u64::from(name::REVEAL_UNTIL);
		let len = self.committed.len();
		self.committed
			.retain(|c| height <= c.since.saturating_add(most));
		self.page.change_if(self.committed.len() != len);
	}

	pub fn addresses(&self) -> &[Address] {
		&self.addresses
	}

	/// The number of the address `address` if it's one of the wallet's.
	pub fn number(&self, address: &Address) -> Option<u32> {
		number_in(&self.index, address)
	}

	/// Its addresses sorted, with their numbers, for [`Wallet::number`].
	fn reindex(&mut self) {
		self.index = (self.addresses.iter().copied()).zip(0..).collect();
		self.index.sort_unstable();
	}

	/// How many of its outputs its payments in the pool spend.
	pub fn locked_outputs(&self) -> usize {
		self.outputs.len() - self.spendable().count()
	}

	/// What `transactions` (the pool's) pay to the wallet: coming, in no
	/// block yet, from others and its own change alike. Of one that pays it,
	/// `waits` says whether it does wait for a block.
	pub fn unconfirmed(
		&self,
		transactions: impl Iterator<Item = impl Deref<Target = [u8]>>,
		waits: impl Fn(&Transaction) -> bool,
	) -> Vec<Incoming> {
		let mut coming = Vec::new();
		for bytes in transactions {
			let Ok(transaction) = Transaction::read(&bytes) else {
				continue;
			};
			let mine = |output| self.number(transaction::address(output)).is_some();
			if !transaction.outputs().iter().any(mine) || !waits(&transaction) {
				continue;
			}
			let own = (self.pending()).any(|sending| sending.bytes == *bytes);
			for output in transaction.outputs() {
				if let Some(number) = self.number(transaction::address(output)) {
					coming.push(Incoming {
						output: *output,
						number,
						own,
					});
				}
			}
		}
		coming
	}

	/// The block it followed last: its height and ID; none if it's to read
	/// the state, or hasn't read all of it.
	pub fn followed(&self) -> Option<(u64, Hash)> {
		(self.followed.1 != [0; 32] && !self.reading).then_some(self.followed)
	}

	pub fn outputs(&self) -> &[Owned] {
		&self.outputs
	}

	/// What blocks spent of its: the height of the block that spent each,
	/// and the output.
	pub fn spent(&self) -> impl Iterator<Item = (u64, &Owned)> {
		self.spent.iter().map(|spent| (spent.height, &spent.owned))
	}

	pub fn rows(&self) -> &[Row] {
		&self.rows
	}

	pub fn row(&self, number: u32) -> Option<&Row> {
		self.rows.iter().find(|row| row.number == number)
	}

	/// What it holds: all of it, and what of that can be spent now (not held
	/// back for a transaction in the pool).
	pub fn balance(&self) -> (u64, u64) {
		let all = self.outputs.iter().map(Owned::value).sum();
		let free = self.spendable().map(Owned::value).sum();
		(all, free)
	}

	/// Whether `position` is spent by a transaction of its in the pool.
	fn held_back(&self, position: u64) -> bool {
		self.pending()
			.any(|sending| sending.transaction().positions().any(|p| p == position))
	}

	/// Its transactions in the pool.
	fn pending(&self) -> impl Iterator<Item = &Sending> {
		let stage = |sending: &&Sending| self.row(sending.row).map(|row| row.stage);
		self.sending
			.iter()
			.filter(move |sending| stage(sending) == Some(Stage::Pending))
	}

	fn spendable(&self) -> impl Iterator<Item = &Owned> {
		self.outputs
			.iter()
			.filter(|owned| !self.held_back(owned.position))
	}

	/// The block at `height` with the ID `id` was taken: it spent `spent`, in
	/// order, and made `outputs`, the first at the position `first`. Spends
	/// that can be undone are those of the last `undoable` blocks. Allocates
	/// nothing unless the block pays or spends the wallet's.
	pub fn taken(
		&mut self,
		(height, id): (u64, &Hash),
		spent: &[u64],
		(first, outputs): (u64, &[Output]),
		undoable: usize,
		secs: u64,
	) {
		self.followed = (height, *id);
		// Its transactions in the block: each that spends what the block
		// does, and makes what it does.
		for at in 0..self.sending.len() {
			if self.sending[at].height.is_some() {
				continue;
			}
			let transaction = self.sending[at].transaction();
			let in_it = transaction
				.positions()
				.any(|p| spent.binary_search(&p).is_ok())
				&& transaction
					.outputs()
					.iter()
					.all(|output| outputs.contains(output));
			if !in_it {
				continue;
			}
			let positions: Vec<u64> = transaction.positions().collect();
			let row = self.sending[at].row;
			self.sending[at].height = Some(height);
			self.set_stage(row, Stage::Confirmed(height));
			// Any other that spent the same is replaced, if it wasn't.
			for other in 0..self.sending.len() {
				let theirs = &self.sending[other];
				let overlaps = || {
					theirs
						.transaction()
						.positions()
						.any(|p| positions.contains(&p))
				};
				let number = theirs.row;
				let replaced = matches!(
					self.row(number),
					Some(Row {
						stage: Stage::Replaced(_),
						..
					})
				);
				if other != at && theirs.height.is_none() && !replaced && overlaps() {
					self.set_stage(number, Stage::Replaced(row));
				}
			}
			self.page.change();
		}
		for &position in spent {
			if let Ok(at) = self
				.outputs
				.binary_search_by_key(&position, |owned| owned.position)
			{
				let owned = self.outputs.remove(at);
				self.spent.push(Spent { height, owned });
				self.page.change();
			}
		}
		for (k, output) in outputs.iter().enumerate() {
			if self.number(transaction::address(output)).is_none() {
				continue;
			}
			let owned = Owned {
				position: first + k as u64,
				output: *output,
				height,
			};
			self.outputs.push(owned);
			// A row, but for what its own transactions made.
			let ours = (self.sending.iter()).any(|sending| {
				sending.height == Some(height) && sending.transaction().outputs().contains(output)
			});
			if !ours {
				self.add_row(Row {
					number: 0,
					kind: Kind::Received,
					amount: owned.value(),
					fee: 0,
					to: *transaction::address(output),
					memo: transaction::memo(output),
					id: domain::hash(Domain::Output, &[output]),
					stage: Stage::Confirmed(height),
					secs,
				});
			}
			self.page.change();
		}
		self.forget(height, undoable);
	}

	/// Lets go of what no block that can be undone is of; and of what was
	/// replaced, once what replaced it last is in a block, or gone.
	fn forget(&mut self, height: u64, undoable: usize) {
		let kept = |at: u64| at + undoable as u64 > height;
		let sending = self.sending.len();
		let gone: Vec<usize> = (0..self.sending.len())
			.filter(|at| {
				let sending = &self.sending[*at];
				match (sending.height, self.row(sending.row).map(|row| row.stage)) {
					(Some(at), _) => !kept(at),
					(None, Some(Stage::Replaced(_))) => {
						(self.last(sending.row)).is_none_or(|last| last.height.is_some())
					}
					(None, Some(Stage::Pending)) => false,
					(None, _) => true,
				}
			})
			.collect();
		for at in gone.into_iter().rev() {
			self.sending.remove(at);
		}
		self.page.change_if(sending != self.sending.len());
	}

	/// What replaced row `number`'s transaction last, if it's kept.
	fn last(&self, mut number: u32) -> Option<&Sending> {
		for _ in 0..=self.sending.len() {
			match self.row(number)?.stage {
				Stage::Replaced(by) => number = by,
				_ => return self.sending.iter().find(|s| s.row == number),
			}
		}
		None
	}

	/// The blocks after the one at `height` with the ID `id` were undone: it's the last
	/// now, and the next position after it is `next`. The wallet's transactions that
	/// were in them: to be given to the pool again.
	pub fn undone(&mut self, (height, id): (u64, &Hash), next: u64) -> Vec<Vec<u8>> {
		self.followed = (height, *id);
		self.outputs.retain(|owned| owned.position < next);
		// (By the row's own block: what was spent since isn't among the outputs any more,
		// and there may be another just like it in a block that stays.)
		(self.rows).retain(|row| match (row.kind, row.stage) {
			(Kind::Received, Stage::Confirmed(at)) => at <= height,
			_ => true,
		});
		for at in (0..self.spent.len()).rev() {
			if self.spent[at].height <= height {
				continue;
			}
			let Spent { owned, .. } = self.spent.remove(at);
			// (One made since went with its block.)
			if owned.position < next {
				self.holds(owned);
			}
		}
		let mut again = Vec::new();
		for at in 0..self.sending.len() {
			if self.sending[at].height.is_none_or(|at| at <= height) {
				continue;
			}
			self.sending[at].height = None;
			let row = self.sending[at].row;
			self.set_stage(row, Stage::Pending);
			again.push(self.sending[at].bytes.clone());
		}
		self.page.change();
		again
	}

	/// `owned` is its own, if that wasn't known.
	fn holds(&mut self, owned: Owned) {
		let at = (self.outputs).binary_search_by_key(&owned.position, |owned| owned.position);
		if let Err(at) = at {
			self.outputs.insert(at, owned);
		}
	}

	/// It's to read the state from the start, for what it holds: each output and name
	/// there is to be given it ([`Wallet::found`], [`Wallet::found_name`]), and then
	/// [`Wallet::all_read`]. Its transactions not in a block are let go. It can go on
	/// following blocks meanwhile, if what it's given is of the state after the last.
	pub fn read_anew(&mut self) {
		(self.reading, self.fresh) = (true, false);
		self.outputs.clear();
		self.spent.clear();
		let stale: Vec<u32> = self.pending().map(|sending| sending.row).collect();
		self.dropped(&stale);
		self.sending.clear();
		self.page.change();
	}

	/// The state has `output`, at `position`: it's its own, if it's paid to it. (Which
	/// block made it, the state doesn't say.) It's for one that reads the state, or that
	/// blocks were undone of. Allocates nothing if it isn't its own.
	pub fn found(&mut self, position: u64, output: &Output) {
		if self.number(transaction::address(output)).is_some() {
			let owned = Owned {
				position,
				output: *output,
				height: 0,
			};
			self.holds(owned);
		}
	}

	/// The state has the name of `record`: it's to be shown, if one of its addresses
	/// owns it.
	pub fn found_name(&mut self, record: &name::Record) {
		if self.number(&record.owner).is_some() {
			self.owns(record.name);
		}
	}

	/// It has read all of the state, as after the block at `height` with the ID `id`.
	pub fn all_read(&mut self, (height, id): (u64, &Hash)) {
		(self.followed, self.reading) = ((height, *id), false);
		self.page.change();
	}

	/// Reads a state of `outputs`, each with its position, at once, as
	/// [`Wallet::read_anew`] and those after it do.
	pub fn scan(&mut self, at: (u64, &Hash), outputs: impl IntoIterator<Item = (u64, Output)>) {
		self.read_anew();
		for (position, output) in outputs {
			self.found(position, &output);
		}
		self.all_read(at);
	}

	/// The rows of its transactions in the pool that `held` says the pool doesn't have.
	/// Allocates only if there are any.
	pub fn missing(&self, mut held: impl FnMut(&Hash) -> bool) -> Vec<u32> {
		let network = self.network;
		self.pending()
			.filter(|sending| !held(&sending.transaction().commitment(&network)))
			.map(|sending| sending.row)
			.collect()
	}

	/// The transactions of `rows` were let go by the pool: what they spent is the
	/// wallet's to spend again.
	pub fn dropped(&mut self, rows: &[u32]) {
		for row in rows {
			self.set_stage(*row, Stage::Dropped);
		}
	}

	/// Its payments that send stamps, in the order they were sent, for whoever finds the
	/// stamps' proofs: but those that others took the place of, or that are in a block
	/// below the height `since`. Allocates only if there are any.
	pub fn stamps_sent(&self, since: u64) -> Vec<StampSent> {
		let is_done = |stage| match stage {
			Stage::Replaced(_) => true,
			Stage::Confirmed(height) => height < since,
			Stage::Pending | Stage::Dropped => false,
		};
		(self.rows.iter())
			.filter(|row| row.kind == Kind::Stamped && !is_done(row.stage))
			.map(|row| StampSent {
				row: row.number,
				hash: row.to,
				stage: row.stage,
				secs: row.secs,
			})
			.collect()
	}

	fn set_stage(&mut self, number: u32, stage: Stage) {
		if let Some(row) = self.rows.iter_mut().find(|row| row.number == number) {
			self.page.change_if(row.stage != stage);
			row.stage = stage;
		}
	}

	fn add_row(&mut self, mut row: Row) -> u32 {
		row.number = self.next_row;
		self.next_row += 1;
		self.rows.push(row);
		self.page.change();
		row.number
	}

	/// A payment of `amount` to `to` with `memo`, paying `rate` units a byte:
	/// what's to be signed.
	pub fn plan(
		&self,
		to: &Address,
		memo: &Memo,
		amount: Amount,
		rate: u64,
		rules: &Rules,
	) -> Result<Plan, Unpaid> {
		let mut free: Vec<(u32, Owned)> = (self.spendable())
			.map(|owned| {
				(
					self.number(transaction::address(&owned.output)).unwrap(),
					*owned,
				)
			})
			.collect();
		// The largest first: as few inputs as pay it (no k outputs hold more
		// than the k largest).
		free.sort_by(|(_, a), (_, b)| {
			(b.value().cmp(&a.value())).then(a.position.cmp(&b.position))
		});
		let mut chosen: Vec<(u32, Owned)> = Vec::new();
		let mut signers = 0;
		let mut have: u128 = 0;
		let fee =
			|signers, inputs, outputs| rate.saturating_mul(bytes(signers, inputs, outputs) as u64);
		for (number, owned) in free {
			let new_signer = chosen.iter().all(|(n, _)| *n != number);
			let more = signers + usize::from(new_signer);
			if bytes(more, chosen.len() + 1, 2) > rules.max_tx {
				continue;
			}
			signers = more;
			have += u128::from(owned.value());
			chosen.push((number, owned));
			// Enough: the rest stay spendable while this waits for a block.
			if let Amount::Units(amount) = amount
				&& have >= u128::from(amount) + u128::from(fee(signers, chosen.len(), 1))
			{
				break;
			}
		}
		let have = u64::try_from(have).unwrap_or(u64::MAX);
		let (inputs, payee_and_change) = (chosen.len(), fee(signers, chosen.len(), 2));
		let (amount, fee, change) = match amount {
			Amount::All => {
				let fee = fee(signers, inputs, 1);
				let amount = have.checked_sub(fee).filter(|amount| *amount > 0);
				let Some(amount) = amount else {
					return Err(Unpaid::Short {
						have,
						need: fee.max(1),
					});
				};
				(amount, fee, 0)
			}
			Amount::Units(amount) => {
				// (With nothing to spend: what one input would cost.)
				let alone = fee(signers.max(1), inputs.max(1), 1);
				let need = amount.saturating_add(alone);
				if inputs == 0 || have < need {
					// Any left out were for want of room.
					return Err(match self.spendable().count() > inputs {
						true => Unpaid::TooMany,
						false => Unpaid::Short { have, need },
					});
				}
				match have.checked_sub(amount.saturating_add(payee_and_change)) {
					Some(change) if change >= rules.dust => (amount, payee_and_change, change),
					// What's left is less than dust: to the fee.
					_ => (amount, have - amount, 0),
				}
			}
		};
		if amount < rules.dust {
			return Err(Unpaid::Dust);
		}
		let mut outputs = vec![transaction::output(to, amount, memo)];
		if change > 0 {
			outputs.push(transaction::output(&self.addresses[0], change, &[0; MEMO]));
		}
		let paid = (to, memo, amount);
		self.planned(&chosen, outputs, fee, None, paid, Does::default())
	}

	/// What `naming` does, paying `rate` units a byte, the rest of what it
	/// spends back to address 0: what's to be signed.
	pub fn plan_names(&self, naming: Naming, rate: u64, rules: &Rules) -> Result<Plan, Unpaid> {
		let record = *naming.record();
		let (ops, updates) = match naming {
			Naming::Commit(_) => {
				let commitment = record.commit(&self.salt(&record.name));
				(vec![Op::Commit { commitment }], Vec::new())
			}
			Naming::Reveal { height, .. } => {
				let salt = self.salt(&record.name);
				(
					vec![Op::Reveal {
						record,
						salt,
						height,
					}],
					Vec::new(),
				)
			}
			Naming::Update { owner, .. } => (Vec::new(), vec![(owner, record)]),
		};
		let does = Does {
			ops: &ops,
			updates: &updates,
			naming: Some(naming),
			stamp: None,
		};
		self.plan_own((&self.addresses[0], 0), does, rate, rules)
	}

	/// The stamp `stamp` sent for a block to have (`docs/stamps.md`), paying
	/// `rate` units a byte, the rest of what it spends back to address 0:
	/// what's to be signed.
	pub fn plan_stamp(&self, stamp: &Hash, rate: u64, rules: &Rules) -> Result<Plan, Unpaid> {
		let does = Does {
			stamp: Some(*stamp),
			..Does::default()
		};
		self.plan_own((stamp, 0), does, rate, rules)
	}

	/// What `does` does, all it spends but the fee back to address 0; its
	/// row to say it's to `to`. It spends the wallet's largest outputs
	/// first, as few as pay the fee and leave at least dust.
	fn plan_own(
		&self,
		(to, amount): (&Hash, u64),
		does: Does<'_>,
		rate: u64,
		rules: &Rules,
	) -> Result<Plan, Unpaid> {
		let Does { ops, updates, .. } = does;
		let mut free: Vec<(u32, Owned)> = (self.spendable())
			.map(|owned| {
				let number = self.number(transaction::address(&owned.output));
				(number.unwrap(), *owned)
			})
			.collect();
		free.sort_by(|(_, a), (_, b)| {
			(b.value().cmp(&a.value())).then(a.position.cmp(&b.position))
		});
		let change = |value| transaction::output(&self.addresses[0], value, &[0; MEMO]);
		let fee_of = |chosen: &[(u32, Owned)]| -> Result<u64, Unpaid> {
			// (Its length is the same whatever the change.)
			let draft = self.draft(chosen, &[change(1)], does);
			let length = draft.as_bytes().len();
			match length <= rules.max_tx {
				true => Ok(rate.saturating_mul(length as u64)),
				false => Err(Unpaid::TooMany),
			}
		};
		let (mut chosen, mut have) = (Vec::new(), 0u64);
		// (With nothing to spend: what one input of address 0 would cost.)
		let signers = 1 + usize::from(updates.iter().any(|(owner, _)| *owner != 0));
		let kinds = (ops.iter().map(Op::kind)).chain(updates.iter().map(|_| name::UPDATE));
		let extra: usize = kinds.map(|kind| name::len_of(kind).expect("one")).sum();
		let extra = extra + does.stamp.map_or(0, |_| STAMP);
		let alone = rate.saturating_mul((bytes(signers, 1, 1) + extra) as u64);
		let mut need = alone.saturating_add(rules.dust);
		for owned in free {
			have = have.saturating_add(owned.1.value());
			chosen.push(owned);
			let fee = fee_of(&chosen)?;
			need = fee.saturating_add(rules.dust);
			if have >= need {
				let outputs = vec![change(have - fee)];
				let paid = (to, &[0; MEMO], amount);
				return self.planned(&chosen, outputs, fee, None, paid, does);
			}
		}
		Err(Unpaid::Short { have, need })
	}

	/// The transaction spending `chosen`, making `outputs`, and doing what
	/// `does` does.
	fn draft(&self, chosen: &[(u32, Owned)], outputs: &[Output], does: Does<'_>) -> Draft {
		let inputs: Vec<(Address, Input)> = (chosen.iter())
			.map(|(n, owned)| {
				(
					self.addresses[*n as usize],
					Input::of(owned.position, &owned.output),
				)
			})
			.collect();
		let updates: Vec<(Address, name::Record)> = (does.updates.iter())
			.map(|(n, record)| (self.addresses[*n as usize], *record))
			.collect();
		let draft = Draft::with_names(&inputs, outputs, does.ops, &updates).expect("a transaction");
		match &does.stamp {
			Some(stamp) => draft.stamped(stamp),
			None => draft,
		}
	}

	fn planned(
		&self,
		chosen: &[(u32, Owned)],
		outputs: Vec<Output>,
		fee: u64,
		replaces: Option<u32>,
		(to, memo, amount): (&Address, &Memo, u64),
		does: Does<'_>,
	) -> Result<Plan, Unpaid> {
		let draft = self.draft(chosen, &outputs, does);
		let mut signers: Vec<u32> = chosen.iter().map(|(n, _)| *n).collect();
		signers.extend(does.updates.iter().map(|(n, _)| *n));
		signers.sort_unstable();
		signers.dedup();
		Ok(Plan {
			draft,
			signers,
			to: *to,
			memo: *memo,
			amount,
			fee,
			replaces,
			cancels: false,
			naming: does.naming,
			stamp: does.stamp,
		})
	}

	/// The transaction of the row `number`, still in the pool, paying more:
	/// `rate` units a byte, at least the floor more than it does.
	pub fn bump(&self, number: u32, rate: u64, rules: &Rules) -> Result<Plan, Unpaid> {
		self.replace(number, rate, rules, false)
	}

	/// The transaction of the row `number`, still in the pool, replaced by
	/// one that pays all of it back to address 0, at `rate` units a byte.
	pub fn cancel(&self, number: u32, rate: u64, rules: &Rules) -> Result<Plan, Unpaid> {
		self.replace(number, rate, rules, true)
	}

	fn replace(&self, number: u32, rate: u64, rules: &Rules, cancel: bool) -> Result<Plan, Unpaid> {
		let row = self
			.row(number)
			.filter(|row| row.kind != Kind::Received && row.stage == Stage::Pending);
		let row = row.ok_or(Unpaid::NoRow)?;
		let sending = self
			.sending
			.iter()
			.find(|s| s.row == number)
			.ok_or(Unpaid::NoRow)?;
		let transaction = sending.transaction();
		let chosen: Vec<(u32, Owned)> = transaction
			.spends()
			.map(|(position, output)| {
				let number = self.number(transaction::address(&output)).expect("its own");
				let owned = Owned {
					position,
					output,
					height: 0,
				};
				(number, owned)
			})
			.collect();
		let have: u64 = chosen.iter().map(|(_, owned)| owned.value()).sum();
		let old_fee = transaction.fee().unwrap_or(0);
		// What it does to names it does still, unless it's cancelled.
		let (ops, updates, naming) = match cancel {
			true => (Vec::new(), Vec::new(), None),
			false => self.named_of(&transaction, row),
		};
		let mut signers: Vec<u32> = chosen.iter().map(|(n, _)| *n).collect();
		signers.extend(updates.iter().map(|(n, _)| *n));
		signers.sort_unstable();
		signers.dedup();
		let signers = signers.len();
		let (to, memo) = match cancel {
			true => (self.addresses[0], [0; MEMO]),
			false => (row.to, row.memo),
		};
		// So with its stamp.
		let stamp = transaction.stamp().copied().filter(|_| !cancel);
		let count = if cancel {
			1
		} else {
			transaction.outputs().len()
		};
		let kinds = (ops.iter().map(Op::kind)).chain(updates.iter().map(|_| name::UPDATE));
		let extra: usize = kinds.map(|kind| name::len_of(kind).expect("one")).sum();
		let extra = extra + stamp.map_or(0, |_| STAMP);
		let length = (bytes(signers, chosen.len(), count) + extra) as u64;
		// The pool's rule: the fee it replaces, and its own floor besides.
		let fee = rate
			.saturating_mul(length)
			.max(old_fee.saturating_add(rules.min_fee * length));
		if fee <= old_fee {
			return Err(Unpaid::FeeTooLow);
		}
		let mut outputs = Vec::new();
		let amount = match cancel {
			true => {
				let amount = have.checked_sub(fee).filter(|a| *a >= rules.dust);
				let amount = amount.ok_or(Unpaid::Short {
					have,
					need: fee + rules.dust,
				})?;
				outputs.push(transaction::output(&to, amount, &memo));
				amount
			}
			false => {
				// What's more comes from the change, the last output if it's
				// one of the wallet's.
				let more = fee - old_fee;
				let mut kept: Vec<Output> = transaction.outputs().to_vec();
				// (One on a name, or for a stamp, has only its change.)
				let least = usize::from(row.kind == Kind::Sent);
				let change = (kept.len() > least).then(|| kept.len() - 1);
				let Some(change) = change else {
					return Err(Unpaid::Short {
						have: 0,
						need: more,
					});
				};
				let value = transaction::value(&kept[change]);
				let left = value.checked_sub(more).filter(|left| *left >= rules.dust);
				let left = left.ok_or(Unpaid::Short {
					have: value,
					need: more + rules.dust,
				})?;
				kept[change] = transaction::output(&self.addresses[0], left, &[0; MEMO]);
				outputs = kept;
				row.amount
			}
		};
		let paid = (&to, &memo, amount);
		let does = Does {
			ops: &ops,
			updates: &updates,
			naming,
			stamp,
		};
		let mut plan = self.planned(&chosen, outputs, fee, Some(number), paid, does)?;
		plan.cancels = cancel;
		Ok(plan)
	}

	/// What `transaction`, of row `row`, does to names: its commit and
	/// reveals, its updates (each with the number of its owner's address),
	/// and what that is.
	fn named_of(
		&self,
		transaction: &Transaction<'_>,
		row: &Row,
	) -> (Vec<Op>, Vec<(u32, name::Record)>, Option<Naming>) {
		let ops: Vec<Op> = transaction.named().iter().collect();
		let updates: Vec<(u32, name::Record)> = (transaction.updates())
			.filter_map(|(key, op)| match op {
				Op::Update { record } => Some((self.number(&key).expect("its own"), record)),
				_ => None,
			})
			.collect();
		let naming = match (ops.first(), updates.first()) {
			(Some(Op::Reveal { record, height, .. }), _) => Some(Naming::Reveal {
				record: *record,
				height: *height,
			}),
			(Some(Op::Commit { .. }), _) => (self.committed.iter())
				.find(|c| c.record.name.bytes() == &row.to)
				.map(|c| Naming::Commit(c.record)),
			(_, Some((owner, record))) => Some(Naming::Update {
				record: *record,
				owner: *owner,
			}),
			_ => None,
		};
		(ops, updates, naming)
	}

	/// `plan`, signed as `bytes`, was taken by the pool: a row for it, and
	/// what it spends held back. Its row's number.
	pub fn sent(&mut self, plan: &Plan, bytes: Vec<u8>, secs: u64) -> u32 {
		let id = Transaction::read(&bytes)
			.expect("taken by the pool")
			.commitment(&self.network);
		let (kind, to, memo) = match plan.naming.filter(|_| !plan.cancels) {
			// (A payment is never of nothing.)
			None if plan.stamp.is_some() && plan.amount == 0 => (Kind::Stamped, plan.to, plan.memo),
			None => (Kind::Sent, plan.to, plan.memo),
			Some(naming) => {
				let record = naming.record();
				let done = match naming {
					Naming::Commit(_) => name::COMMIT,
					Naming::Reveal { .. } => name::REVEAL,
					Naming::Update { owner, .. }
						if record.owner == self.addresses[owner as usize] =>
					{
						name::UPDATE
					}
					Naming::Update { .. } => GIVE,
				};
				(
					Kind::Named,
					*record.name.bytes(),
					std::array::from_fn(|at| if at == 0 { done } else { 0 }),
				)
			}
		};
		if let Some(Naming::Commit(record)) = plan.naming.filter(|_| plan.replaces.is_none()) {
			self.committed.retain(|c| c.record.name != record.name);
			self.committed.push(Committed {
				record,
				since: self.followed.0,
			});
		}
		let number = self.add_row(Row {
			number: 0,
			kind,
			amount: plan.amount,
			fee: plan.fee,
			to,
			memo,
			id,
			stage: Stage::Pending,
			secs,
		});
		if let Some(replaced) = plan.replaces {
			self.set_stage(replaced, Stage::Replaced(number));
		}
		self.sending.push(Sending {
			row: number,
			height: None,
			bytes,
		});
		number
	}

	/// The bytes of its transactions the pool's to have: as the node starts,
	/// with a pool that has none.
	pub fn pending_bytes(&self) -> impl Iterator<Item = &[u8]> {
		self.pending().map(|sending| &sending.bytes[..])
	}

	/// The bytes of the transaction of row `number`, if it's kept: to give
	/// to the pool again.
	pub fn bytes_of(&self, number: u32) -> Option<&[u8]> {
		let sending = self.sending.iter().find(|s| s.row == number)?;
		Some(&sending.bytes)
	}

	/// Row `number` given to the pool again, and taken.
	pub fn resent(&mut self, number: u32) {
		self.set_stage(number, Stage::Pending);
	}

	/// Whether there's what the file doesn't have, but for the block
	/// followed last.
	pub fn changed(&self) -> bool {
		self.page.is_changed()
	}

	/// Whether it's followed another block since its file was written.
	pub fn moved(&self) -> bool {
		self.followed != self.saved_followed && !self.reading
	}

	/// Whether it was made just now from new entropy, so nothing's been paid
	/// to it, and it needn't read the state.
	pub fn fresh(&self) -> bool {
		self.fresh
	}

	fn encode(&self, out: &mut Vec<u8>) {
		out.extend(MAGIC);
		out.extend(VERSION.to_le_bytes());
		out.extend(self.network.nonce);
		out.extend((self.record.len() as u16).to_le_bytes());
		out.extend(&self.record);
		out.extend((self.addresses.len() as u32).to_le_bytes());
		for address in &self.addresses {
			out.extend(address);
		}
		let (height, id) = self.followed().unwrap_or_default();
		out.extend(height.to_le_bytes());
		out.extend(id);
		out.extend(self.next_row.to_le_bytes());
		let owned = |out: &mut Vec<u8>, owned: &Owned| {
			out.extend(owned.position.to_le_bytes());
			out.extend(owned.height.to_le_bytes());
			out.extend(owned.output);
		};
		out.extend((self.outputs.len() as u32).to_le_bytes());
		for o in &self.outputs {
			owned(out, o);
		}
		out.extend((self.spent.len() as u32).to_le_bytes());
		for spent in &self.spent {
			out.extend(spent.height.to_le_bytes());
			owned(out, &spent.owned);
		}
		out.extend((self.rows.len() as u32).to_le_bytes());
		for row in &self.rows {
			out.extend(row.number.to_le_bytes());
			out.push(row.kind as u8);
			let (stage, value) = match row.stage {
				Stage::Pending => (0, 0),
				Stage::Confirmed(height) => (1, height),
				Stage::Replaced(by) => (2, u64::from(by)),
				Stage::Dropped => (3, 0),
			};
			out.push(stage);
			out.extend(value.to_le_bytes());
			out.extend(row.amount.to_le_bytes());
			out.extend(row.fee.to_le_bytes());
			out.extend(row.to);
			out.extend(row.memo);
			out.extend(row.id);
			out.extend(row.secs.to_le_bytes());
		}
		out.extend((self.sending.len() as u32).to_le_bytes());
		for sending in &self.sending {
			out.extend(sending.row.to_le_bytes());
			out.extend(sending.height.unwrap_or(u64::MAX).to_le_bytes());
			out.extend((sending.bytes.len() as u32).to_le_bytes());
			out.extend(&sending.bytes);
		}
		out.extend(self.names_key);
		out.extend((self.committed.len() as u32).to_le_bytes());
		for committed in &self.committed {
			out.extend(committed.record.to_bytes());
			out.extend(committed.since.to_le_bytes());
		}
		out.extend((self.names.len() as u32).to_le_bytes());
		for name in &self.names {
			out.extend(name.bytes());
		}
		let check = blake3::hash(out);
		out.extend(check);
	}

	fn decode(&mut self, bytes: &[u8]) -> Result<(), Error> {
		let corrupt = || Error::new(Code::WalletCorrupt);
		let (body, check) = bytes
			.split_at_checked(bytes.len().wrapping_sub(32))
			.ok_or_else(corrupt)?;
		if blake3::hash(body) != check {
			return Err(corrupt());
		}
		let mut r = Reader(body);
		if r.take(16)? != MAGIC {
			return Err(corrupt());
		}
		if r.u32()? != VERSION {
			return Err(corrupt());
		}
		if r.take(32)? != self.network.nonce {
			return Err(Error::new(Code::WalletOtherNetwork));
		}
		let record = r.u16()? as usize;
		self.record = r.take(record)?.to_vec();
		for _ in 0..r.count(32)? {
			self.addresses.push(r.array()?);
		}
		// Address 0 is where change and what's mined go.
		if self.addresses.is_empty() {
			return Err(corrupt());
		}
		self.reindex();
		self.followed = (r.height()?, r.array()?);
		self.next_row = Some(r.u32()?)
			.filter(|n| *n < u32::MAX)
			.ok_or_else(corrupt)?;
		// Each the wallet's.
		let index = &self.index;
		let owned = |r: &mut Reader| -> Result<Owned, Error> {
			let owned = Owned {
				position: r.position()?,
				height: r.height()?,
				output: r.array()?,
			};
			match number_in(index, transaction::address(&owned.output)) {
				Some(_) => Ok(owned),
				None => Err(corrupt()),
			}
		};
		for _ in 0..r.count(OWNED)? {
			self.outputs.push(owned(&mut r)?);
		}
		// No more than there are, so no sum of them overflows.
		let all = (self.outputs.iter()).try_fold(0u64, |all, owned| all.checked_add(owned.value()));
		if !self.outputs.is_sorted_by(|a, b| a.position < b.position)
			|| !all.is_some_and(|all| all <= coins::ALL)
		{
			return Err(corrupt());
		}
		for _ in 0..r.count(8 + OWNED)? {
			let height = r.height()?;
			self.spent.push(Spent {
				height,
				owned: owned(&mut r)?,
			});
		}
		for _ in 0..r.count(ROW)? {
			let number = r.u32()?;
			let kind = match r.u8()? {
				0 => Kind::Sent,
				1 => Kind::Received,
				2 => Kind::Named,
				3 => Kind::Stamped,
				_ => return Err(corrupt()),
			};
			let (stage, value) = (r.u8()?, r.u64()?);
			let stage = match stage {
				0 => Stage::Pending,
				1 => Stage::Confirmed(Some(value).filter(|h| *h <= LAST).ok_or_else(corrupt)?),
				2 => Stage::Replaced(u32::try_from(value).map_err(|_| corrupt())?),
				3 => Stage::Dropped,
				_ => return Err(corrupt()),
			};
			if number >= self.next_row {
				return Err(corrupt());
			}
			self.rows.push(Row {
				number,
				kind,
				stage,
				amount: r.u64()?,
				fee: r.u64()?,
				to: r.array()?,
				memo: r.array()?,
				id: r.array()?,
				secs: r.u64()?,
			});
		}
		for _ in 0..r.count(4 + 8 + 4)? {
			let row = r.u32()?;
			let height = match r.u64()? {
				u64::MAX => None,
				height if height <= LAST => Some(height),
				_ => return Err(corrupt()),
			};
			let length = r.u32()? as usize;
			let bytes = r.take(length)?.to_vec();
			// Of a row, spending only what's the wallet's, and no more than
			// there is.
			if self.row(row).is_none() || !self.its_own(&bytes) {
				return Err(corrupt());
			}
			self.sending.push(Sending { row, height, bytes });
		}
		self.names_key = r.array()?;
		for _ in 0..r.count(name::RECORD + 8)? {
			let record = name::Record::from_bytes(&r.array()?).ok_or_else(corrupt)?;
			let since = r.height()?;
			self.committed.push(Committed { record, since });
		}
		for _ in 0..r.count(name::MOST)? {
			self.names
				.push(Name::from_bytes(&r.array()?).ok_or_else(corrupt)?);
		}
		if !self.names.is_sorted_by(|a, b| a < b) {
			return Err(corrupt());
		}
		match r.0.is_empty() {
			true => Ok(()),
			false => Err(corrupt()),
		}
	}
}

impl Wallet {
	/// Whether `bytes` are a transaction spending only what's the wallet's,
	/// and of no more units than there will ever be.
	fn its_own(&self, bytes: &[u8]) -> bool {
		let Ok(transaction) = Transaction::read(bytes) else {
			return false;
		};
		let ours =
			|(_, output): (u64, Output)| self.number(transaction::address(&output)).is_some();
		let spent = transaction.spends().map(|(_, output)| output);
		let mut values = spent.chain(transaction.outputs().iter().copied());
		let all = values.try_fold(0u64, |all, output| {
			all.checked_add(transaction::value(&output))
		});
		transaction.spends().all(ours) && all.is_some_and(|all| all <= coins::ALL)
	}
}

/// The last block's height.
const LAST: u64 = coins::LAST_BLOCK as u64;

/// Reads a wallet's file, any shortfall in it a corrupt file.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
	/// A position in the state, of as many bytes as an input has for it.
	fn position(&mut self) -> Result<u64, Error> {
		let position = self.u64()?;
		match position >> (8 * transaction::POSITION) {
			0 => Ok(position),
			_ => Err(Error::new(Code::WalletCorrupt)),
		}
	}

	/// A block's height, which no block's is above.
	fn height(&mut self) -> Result<u64, Error> {
		let height = self.u64()?;
		match height <= LAST {
			true => Ok(height),
			false => Err(Error::new(Code::WalletCorrupt)),
		}
	}

	fn take(&mut self, n: usize) -> Result<&'a [u8], Error> {
		let (taken, rest) = self
			.0
			.split_at_checked(n)
			.ok_or_else(|| Error::new(Code::WalletCorrupt))?;
		self.0 = rest;
		Ok(taken)
	}

	fn array<const N: usize>(&mut self) -> Result<[u8; N], Error> {
		Ok(self.take(N)?.try_into().unwrap())
	}

	fn u8(&mut self) -> Result<u8, Error> {
		Ok(self.take(1)?[0])
	}

	fn u16(&mut self) -> Result<u16, Error> {
		Ok(u16::from_le_bytes(self.array()?))
	}

	fn u32(&mut self) -> Result<u32, Error> {
		Ok(u32::from_le_bytes(self.array()?))
	}

	fn u64(&mut self) -> Result<u64, Error> {
		Ok(u64::from_le_bytes(self.array()?))
	}

	/// A count of things at least `each` bytes long: no more than there's
	/// room for, so a count written over allocates nothing much.
	fn count(&mut self, each: usize) -> Result<usize, Error> {
		let count = self.u32()? as usize;
		match count <= self.0.len() / each {
			true => Ok(count),
			false => Err(Error::new(Code::WalletCorrupt)),
		}
	}
}

fn number_in(index: &[(Address, u32)], address: &Address) -> Option<u32> {
	let at = index.binary_search_by(|(ours, _)| ours.cmp(address)).ok()?;
	Some(index[at].1)
}

impl Small for Wallet {
	fn page(&self) -> &Page {
		&self.page
	}

	fn page_mut(&mut self) -> &mut Page {
		&mut self.page
	}

	fn write_out(&mut self, out: &mut Vec<u8>) {
		self.encode(out);
		self.saved_followed = self.followed;
	}
}

/// The wallet at `path` on `network`, with at least `count` addresses; or a
/// new one, written, with its phrase to be shown. `password` is asked for a
/// new wallet's, and for an old one's only if it's to have more addresses
/// than it has: the keys of the addresses it has aren't made again.
pub fn open<H: sphincs::Params<Signature = [u8; SIGNATURE_SIZE]>>(
	path: &Path,
	network: &Network,
	count: u32,
	password: &mut dyn FnMut(Ask) -> Result<String, Error>,
	rng: &mut Rng,
) -> Result<(Wallet, Option<String>), Error> {
	if let Some(mut wallet) = Wallet::read(path, network)? {
		let has = wallet.addresses.len() as u32;
		// Its seed is needed for more addresses: once.
		if count > has {
			let password = match locked(wallet.record()) {
				true => password(Ask::Unlock)?,
				false => String::new(),
			};
			let entropy = unseal(wallet.record(), &password)?;
			let more = Keys::<H>::of(&entropy, network, has..count).addresses();
			wallet.addresses.extend(more);
			wallet.reindex();
			wallet.save()?;
		}
		return Ok((wallet, None));
	}
	let entropy: Entropy = rng.bytes();
	let mut wallet = made::<H>(path, network, count, &entropy, &password(Ask::New)?, rng)?;
	wallet.fresh = true;
	Ok((wallet, Some(phrase::phrase(&entropy))))
}

/// The wallet of `entropy`, made again at `path`, where there's none: it's
/// to read the state for what it holds.
pub fn restore<H: sphincs::Params<Signature = [u8; SIGNATURE_SIZE]>>(
	path: &Path,
	network: &Network,
	count: u32,
	entropy: &Entropy,
	password: &str,
	rng: &mut Rng,
) -> Result<Wallet, Error> {
	if platform::exists(path) {
		return Err(Error::new(Code::WalletExists));
	}
	made::<H>(path, network, count, entropy, password, rng)
}

fn made<H: sphincs::Params<Signature = [u8; SIGNATURE_SIZE]>>(
	path: &Path,
	network: &Network,
	count: u32,
	entropy: &Entropy,
	password: &str,
	rng: &mut Rng,
) -> Result<Wallet, Error> {
	let addresses = Keys::<H>::new(entropy, network, count).addresses();
	let names_key = names_key(&phrase::seed(entropy, network));
	let record = seal(entropy, password, rng);
	let mut wallet = Wallet::new(path, network, record, addresses, names_key);
	wallet.save()?;
	Ok(wallet)
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::network::{DEV, MAIN};
	use crate::pool::{Pool, Refusal};
	use crate::sphincs::tests::Quick;
	use crate::test_support::{FuzzRng, allocations_during, temp_dir};
	use std::collections::BTreeMap;
	use std::path::PathBuf;

	/// A memo that's drawn at random, say: all its bytes differ.
	const ASKED: Memo = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];

	const TO: Address = [9; 32];
	const RULES: Rules = Rules::DEFAULT;
	const COIN: u64 = 10_000_000_000;

	/// A wallet and its keys, a pool, and a state that is a map of the
	/// unspent outputs, blocks made of what's given.
	struct World {
		dir: PathBuf,
		wallet: Wallet,
		keys: Keys<Quick>,
		pool: Pool<Quick>,
		state: BTreeMap<u64, Output>,
		next: u64,
		height: u64,
		/// Each block's spent outputs, and the next position before it.
		blocks: Vec<(Vec<(u64, Output)>, u64)>,
	}

	impl Drop for World {
		fn drop(&mut self) {
			let _ = fs::remove_dir_all(&self.dir);
		}
	}

	impl World {
		fn new(name: &str) -> Self {
			let dir = temp_dir(name);
			let keys = Keys::<Quick>::new(&[3; 16], &DEV, 4);
			let path = dir.join(FILE);
			let wallet = Wallet::new(
				&path,
				&DEV,
				seal(&[3; 16], "", &mut rng()),
				keys.addresses(),
				names_key(&phrase::seed(&[3; 16], &DEV)),
			);
			Self {
				dir,
				wallet,
				keys,
				pool: Pool::new(DEV, RULES, 1 << 20),
				state: BTreeMap::new(),
				next: 0,
				height: 0,
				blocks: Vec::new(),
			}
		}

		fn address(&self, n: usize) -> Address {
			self.wallet.addresses()[n]
		}

		/// A block that spends `spent` and makes `outputs`.
		fn block(&mut self, spent: &[u64], outputs: &[Output]) {
			let mut spent = spent.to_vec();
			spent.sort_unstable();
			let gone = spent
				.iter()
				.map(|p| (*p, self.state.remove(p).unwrap()))
				.collect();
			self.blocks.push((gone, self.next));
			let first = self.next;
			for output in outputs {
				self.state.insert(self.next, *output);
				self.next += 1;
			}
			self.height += 1;
			let id = [self.height as u8; 32];
			self.wallet
				.taken((self.height, &id), &spent, (first, outputs), 5, 0);
			let state = self.pool.now_at(&id);
			for position in spent {
				self.pool.taken(position, state);
			}
			self.pool.follows(&id, state);
		}

		/// A block of what the pool holds, as a miner makes it.
		fn mine(&mut self) {
			let mut best = Vec::new();
			self.pool.texts().best(&mut best);
			let (mut spent, mut outputs) = (Vec::new(), Vec::new());
			for (id, _) in &best {
				let bytes = self.pool.get(id).unwrap();
				let transaction = Transaction::read(&bytes).unwrap();
				spent.extend(transaction.positions());
				outputs.extend_from_slice(transaction.outputs());
			}
			self.block(&spent, &outputs);
		}

		fn undo(&mut self) -> Vec<Vec<u8>> {
			self.undo_at_once(1)
		}

		/// The last `blocks` of them undone, of which the wallet is told once.
		fn undo_at_once(&mut self, blocks: usize) -> Vec<Vec<u8>> {
			for _ in 0..blocks {
				let (gone, next) = self.blocks.pop().unwrap();
				self.state.retain(|p, _| *p < next);
				self.state.extend(gone);
				self.next = next;
				self.height -= 1;
			}
			let next = self.next;
			let id = [self.height as u8; 32];
			let again = self.wallet.undone((self.height, &id), next);
			let state = &self.state;
			let mut unspent = |p| Ok(state.get(&p).copied());
			let now = self.pool.now_at(&id);
			let looked = self.pool.look_through(0, next, &mut unspent);
			assert_eq!(looked.unwrap(), None);
			while self.pool.back(0, &mut unspent).unwrap() {}
			self.pool.follows(&id, now);
			again
		}

		/// `plan` signed, given to the pool, and kept by the wallet.
		fn send(&mut self, plan: &Plan) -> Result<u32, Refusal> {
			let bytes = self.keys.sign(plan, &DEV);
			let state = &self.state;
			let mut unspent = |p| Ok(state.get(&p).copied());
			self.pool.offer(&bytes, None, 0, &mut unspent).unwrap()?;
			Ok(self.wallet.sent(plan, bytes, 0))
		}

		fn offer(&mut self, bytes: &[u8]) -> Result<Hash, Refusal> {
			let state = &self.state;
			let mut unspent = |p| Ok(state.get(&p).copied());
			self.pool.offer(bytes, None, 0, &mut unspent).unwrap()
		}

		fn pay(&self, amount: u64) -> Result<Plan, Unpaid> {
			self.wallet
				.plan(&TO, &ASKED, Amount::Units(amount), 30, &RULES)
		}
	}

	fn rng() -> Rng {
		Rng::new().unwrap()
	}

	#[test]
	fn a_secret_is_kept_plain_or_locked() {
		let mut rng = rng();
		let entropy = [7; 16];
		let plain = seal(&entropy, "", &mut rng);
		assert_eq!((plain.len(), locked(&plain)), (17, false));
		assert_eq!(unseal(&plain, "").unwrap(), entropy);
		assert_eq!(unseal(&plain, "anything").unwrap(), entropy);
		let sealed = seal(&entropy, "a password", &mut rng);
		assert_eq!((sealed.len(), locked(&sealed)), (LOCKED_HEAD + 32, true));
		assert_eq!(&sealed[1..4], &[4, 1, 1]);
		assert_eq!(unseal(&sealed, "a password").unwrap(), entropy);
		let code = |record: &[u8], password| unseal(record, password).unwrap_err().code().clone();
		assert_eq!(code(&sealed, "another"), Code::WalletPassword);
		// Each locking is salted anew.
		assert_ne!(seal(&entropy, "a password", &mut rng), sealed);
		// Anything changed in it, or a cost no wallet is made with.
		for at in 0..sealed.len() {
			let mut wrong = sealed.clone();
			wrong[at] ^= 1;
			let told = code(&wrong, "a password");
			assert!(
				matches!(told, Code::WalletPassword | Code::WalletCorrupt),
				"{at}"
			);
		}
		for cost in [
			[0, 1, 1],
			[4, 0, 1],
			[4, 1, 0],
			[4, 1, 5],
			[31, 8, 1],
			[64, 1, 1],
		] {
			let mut wrong = sealed.clone();
			wrong[1..4].copy_from_slice(&cost);
			assert_eq!(code(&wrong, "a password"), Code::WalletCorrupt, "{cost:?}");
		}
		for record in [
			&[][..],
			&[0, 1, 2],
			&[2; LOCKED_HEAD],
			&[1; 17],
			&plain[..16],
		] {
			assert_eq!(code(record, ""), Code::WalletCorrupt);
		}
	}

	#[test]
	fn keys_are_of_the_seed_and_their_number() {
		let keys = Keys::<Quick>::new(&[1; 16], &DEV, 3);
		let addresses = keys.addresses();
		assert_eq!(addresses, Keys::<Quick>::new(&[1; 16], &DEV, 3).addresses());
		assert_eq!(
			addresses[..2],
			Keys::<Quick>::new(&[1; 16], &DEV, 2).addresses()[..]
		);
		assert_ne!(addresses[0], addresses[1]);
		assert_ne!(addresses, Keys::<Quick>::new(&[2; 16], &DEV, 3).addresses());
		assert_ne!(
			addresses,
			Keys::<Quick>::new(&[1; 16], &MAIN, 3).addresses()
		);
		assert_eq!(phrase::entropy(&keys.phrase()), Ok([1; 16]));
		assert_eq!(keys.entropy(), &[1; 16]);
	}

	#[test]
	fn a_wallet_follows_what_is_paid_to_it_and_spent() {
		let mut world = World::new("wallet-follows");
		let (a, b) = (world.address(0), world.address(1));
		world.block(
			&[],
			&[
				transaction::output(&TO, 5, &[0; 16]),
				transaction::output(&a, 7, &[1; 16]),
			],
		);
		assert_eq!(world.wallet.followed(), Some((1, [1; 32])));
		assert_eq!(world.wallet.outputs().len(), 1);
		assert_eq!(world.wallet.outputs()[0].position, 1);
		assert_eq!(world.wallet.outputs()[0].height, 1);
		let row = world.wallet.rows()[0];
		assert_eq!(
			(row.kind, row.amount, row.memo, row.stage),
			(Kind::Received, 7, [1; 16], Stage::Confirmed(1))
		);
		world.block(&[1, 0], &[transaction::output(&b, 3, &[0; 16])]);
		assert_eq!(world.wallet.balance(), (3, 3));
		assert_eq!(world.wallet.outputs()[0].position, 2);
		// Undone: what it spent is back, what it made gone, with its row.
		assert!(world.undo().is_empty());
		assert_eq!(world.wallet.balance(), (7, 7));
		assert_eq!(world.wallet.rows().len(), 1);
		assert_eq!(world.wallet.followed(), Some((1, [1; 32])));
		assert!(world.undo().is_empty());
		assert_eq!(
			(world.wallet.balance(), world.wallet.rows().len()),
			((0, 0), 0)
		);
		// What's spent is kept, once its block can't be undone too.
		world.block(&[], &[transaction::output(&a, 7, &[0; 16])]);
		world.block(&[0], &[]);
		for _ in 0..8 {
			world.block(&[], &[]);
		}
		let spent: Vec<(u64, u64)> = world.wallet.spent().map(|(h, o)| (h, o.position)).collect();
		assert_eq!(spent, [(2, 0)]);
		// Undoing a block after it gives back nothing.
		world.undo();
		assert_eq!(world.wallet.spent().count(), 1);
		assert_eq!(world.wallet.balance(), (0, 0));
		// Row numbers aren't used again.
		world.block(&[], &[transaction::output(&a, 9, &[0; 16])]);
		let numbers: Vec<u32> = world.wallet.rows().iter().map(|row| row.number).collect();
		assert_eq!(numbers, [2, 3]);
		world.undo();
		world.block(&[], &[transaction::output(&a, 9, &[0; 16])]);
		let numbers: Vec<u32> = world.wallet.rows().iter().map(|row| row.number).collect();
		assert_eq!(numbers, [2, 4]);
	}

	#[test]
	fn following_a_block_not_of_the_wallet_allocates_nothing() {
		let mut world = World::new("wallet-no-allocation");
		let a = world.address(0);
		world.block(&[], &[transaction::output(&a, 7, &[0; 16])]);
		let outputs = [transaction::output(&TO, 5, &[0; 16]); 64];
		let spent: Vec<u64> = (100..200).collect();
		let allocated = allocations_during(|| {
			world
				.wallet
				.taken((2, &[2; 32]), &spent, (1, &outputs), 5, 0);
		});
		assert_eq!(allocated, 0);
	}

	#[test]
	fn a_payment_is_made_taken_and_mined() {
		let mut world = World::new("wallet-pays");
		let (a, b) = (world.address(0), world.address(1));
		world.block(
			&[],
			&[
				transaction::output(&a, COIN, &[0; 16]),
				transaction::output(&b, 3 * COIN, &[0; 16]),
				transaction::output(&b, COIN, &[0; 16]),
			],
		);
		// As few outputs as pay it, the largest first: one.
		let plan = world.pay(2 * COIN).unwrap();
		assert_eq!(plan.signers, [1]);
		let transaction = Transaction::read(plan.draft.as_bytes()).unwrap();
		assert_eq!(transaction.positions().collect::<Vec<_>>(), [1]);
		let length = bytes(1, 1, 2) as u64;
		assert_eq!((plan.fee, plan.amount), (30 * length, 2 * COIN));
		let outputs = transaction.outputs();
		assert_eq!(outputs[0], transaction::output(&TO, 2 * COIN, &ASKED));
		assert_eq!(
			outputs[1],
			transaction::output(&a, COIN - plan.fee, &[0; 16])
		);
		let row = world.send(&plan).unwrap();
		assert_eq!(world.wallet.row(row).unwrap().stage, Stage::Pending);
		// What it spends is held back; the rest stays spendable.
		assert_eq!(world.wallet.balance(), (5 * COIN, 2 * COIN));
		assert_eq!(
			world.pay(2 * COIN).unwrap_err(),
			Unpaid::Short {
				have: 2 * COIN,
				need: 2 * COIN + 30 * bytes(2, 2, 1) as u64
			}
		);
		world.mine();
		let stage = world.wallet.row(row).unwrap().stage;
		assert_eq!(stage, Stage::Confirmed(2));
		// Its change isn't a payment to it: three received, and one sent.
		assert_eq!(world.wallet.rows().len(), 4);
		assert_eq!(
			world.wallet.balance(),
			(3 * COIN - plan.fee, 3 * COIN - plan.fee)
		);
		// Undone, it's given to the pool again; and mined again.
		let again = world.undo();
		assert_eq!(again.len(), 1);
		assert_eq!(world.wallet.row(row).unwrap().stage, Stage::Pending);
		assert_eq!(world.wallet.balance(), (5 * COIN, 2 * COIN));
		// (The pool had it on its shelf: the wallet's is for when it's let
		// go of it.)
		assert_eq!(world.pool.len(), 1);
		assert_eq!(world.offer(&again[0]), Err(Refusal::Known));
		world.mine();
		assert_eq!(world.wallet.row(row).unwrap().stage, Stage::Confirmed(2));
		// Kept until it can't be undone. The file's to have it no longer then: any other
		// block that isn't the wallet's changes nothing in it.
		for _ in 0..5 {
			world.wallet.save().unwrap();
			let kept = world.wallet.sending.len();
			world.block(&[], &[]);
			assert!(world.wallet.moved());
			assert_eq!(world.wallet.changed(), world.wallet.sending.len() != kept);
		}
		assert!(world.wallet.sending.is_empty());
	}

	#[test]
	fn the_file_is_what_the_wallet_holds_and_a_damaged_one_is_found() {
		let mut world = World::new("wallet-file");
		let (a, b) = (world.address(0), world.address(1));
		world.block(
			&[],
			&[
				transaction::output(&a, 3 * COIN, &[0; 16]),
				transaction::output(&b, COIN, &[5; 16]),
			],
		);
		world.block(&[0], &[transaction::output(&a, 2 * COIN, &[0; 16])]);
		let plan = world.pay(COIN / 2).unwrap();
		let row = world.send(&plan).unwrap();
		assert!(world.wallet.changed() && world.wallet.moved());
		world.wallet.save().unwrap();
		assert!(!world.wallet.changed() && !world.wallet.moved());
		let path = world.wallet.page.path();
		let read = Wallet::read(&path, &DEV).unwrap().unwrap();
		let wallet = &world.wallet;
		assert_eq!(read.addresses(), &world.keys.addresses()[..]);
		assert_eq!(
			(read.followed, read.next_row),
			(wallet.followed, wallet.next_row)
		);
		assert_eq!(
			(&read.outputs, &read.spent, &read.rows),
			(&wallet.outputs, &wallet.spent, &wallet.rows)
		);
		assert_eq!(
			(&read.sending, &read.record),
			(&wallet.sending, &wallet.record)
		);
		assert_eq!(read.row(row).unwrap().stage, Stage::Pending);
		assert!(!read.changed());
		// Each stage, as kept.
		for stage in [Stage::Confirmed(7), Stage::Replaced(3), Stage::Dropped] {
			world.wallet.set_stage(row, stage);
			world.wallet.save().unwrap();
			let read = Wallet::read(&path, &DEV).unwrap().unwrap();
			assert_eq!(read.row(row).unwrap().stage, stage);
		}
		// Not of another network; nor any byte other than it was; nor what's
		// cut short, or left of a write cut short.
		assert_eq!(
			*Wallet::read(&path, &MAIN).err().unwrap().code(),
			Code::WalletOtherNetwork
		);
		let bytes = fs::read(&path).unwrap();
		for at in (0..bytes.len()).step_by(7) {
			let mut wrong = bytes.clone();
			wrong[at] ^= 0x10;
			fs::write(&path, &wrong).unwrap();
			assert_eq!(
				*Wallet::read(&path, &DEV).err().unwrap().code(),
				Code::WalletCorrupt,
				"{at}"
			);
		}
		for length in [0, 31, 32, 100, bytes.len() - 1] {
			fs::write(&path, &bytes[..length]).unwrap();
			assert_eq!(
				*Wallet::read(&path, &DEV).err().unwrap().code(),
				Code::WalletCorrupt
			);
		}
		fs::write(&path, &bytes).unwrap();
		// Nor, though its check holds, one of no addresses, or paying what
		// isn't the wallet's.
		let refused = |wallet: &Wallet| {
			let mut file = Vec::new();
			wallet.encode(&mut file);
			let mut read = Wallet::new(
				Path::new("unwritten"),
				&DEV,
				Vec::new(),
				Vec::new(),
				[0; 32],
			);
			read.decode(&file).err().unwrap().code().clone()
		};
		let none = Wallet::new(
			&path,
			&DEV,
			world.wallet.record.clone(),
			Vec::new(),
			[0; 32],
		);
		assert_eq!(refused(&none), Code::WalletCorrupt);
		let theirs = transaction::output(&[8; 32], COIN, &[0; 16]);
		let draft = Draft::new(&[([8; 32], Input::of(9, &theirs))], &[theirs]).unwrap();
		let mut foreign = Wallet::read(&path, &DEV).unwrap().unwrap();
		foreign.sending[0].bytes = draft.as_bytes().to_vec();
		assert_eq!(refused(&foreign), Code::WalletCorrupt);
		// Nor more coins than there are; nor names out of order.
		let mut rich = Wallet::read(&path, &DEV).unwrap().unwrap();
		let all = transaction::output(&rich.addresses[0], coins::ALL, &[0; 16]);
		rich.outputs.push(Owned {
			position: rich.outputs.last().unwrap().position + 1,
			height: 1,
			output: all,
		});
		assert_eq!(refused(&rich), Code::WalletCorrupt);
		let mut named = Wallet::read(&path, &DEV).unwrap().unwrap();
		named.names = ["bob", "alice"].map(|name| Name::new(name).unwrap()).into();
		assert_eq!(refused(&named), Code::WalletCorrupt);
		fs::write(filing::beside(&path), b"half").unwrap();
		assert!(Wallet::read(&path, &DEV).unwrap().is_some());
		assert!(!filing::beside(&path).exists());
		fs::remove_file(&path).unwrap();
		assert!(Wallet::read(&path, &DEV).unwrap().is_none());
		// A body whose hash holds and that's no wallet's.
		let mut body = bytes[..bytes.len() - 32].to_vec();
		body.push(0);
		let check = blake3::hash(&body);
		fs::write(&path, [&body[..], &check].concat()).unwrap();
		assert_eq!(
			*Wallet::read(&path, &DEV).err().unwrap().code(),
			Code::WalletCorrupt
		);
		fs::remove_dir_all(path.parent().unwrap()).unwrap();
	}

	#[test]
	fn a_wallet_is_made_opened_and_made_again_from_its_phrase() {
		let dir = temp_dir("wallet-open");
		let path = dir.join(FILE);
		let mut rng = rng();
		let asked = std::cell::RefCell::new(Vec::new());
		let mut password = |ask| {
			asked.borrow_mut().push(ask);
			Ok(String::from("a password"))
		};
		let (wallet, phrase) = open::<Quick>(&path, &DEV, 3, &mut password, &mut rng).unwrap();
		let entropy = phrase::entropy(&phrase.unwrap()).unwrap();
		let keys = Keys::<Quick>::new(&entropy, &DEV, 3);
		assert_eq!(
			(wallet.addresses(), wallet.followed()),
			(&keys.addresses()[..], None)
		);
		assert!(locked(wallet.record()) && !wallet.changed() && wallet.fresh());
		assert_eq!(unseal(wallet.record(), "a password").unwrap(), entropy);
		// Opened again: its addresses as kept, and no password asked.
		let (again, none) = open::<Quick>(&path, &DEV, 3, &mut password, &mut rng).unwrap();
		assert_eq!(
			(again.addresses(), none, again.fresh()),
			(wallet.addresses(), None, false)
		);
		let (fewer, _) = open::<Quick>(&path, &DEV, 2, &mut password, &mut rng).unwrap();
		assert_eq!(fewer.addresses(), wallet.addresses());
		// With more: they're made, with the password, and kept.
		let (more, _) = open::<Quick>(&path, &DEV, 5, &mut password, &mut rng).unwrap();
		assert_eq!(
			more.addresses(),
			&Keys::<Quick>::new(&entropy, &DEV, 5).addresses()[..]
		);
		let (kept, _) = open::<Quick>(&path, &DEV, 5, &mut password, &mut rng).unwrap();
		assert_eq!(kept.addresses().len(), 5);
		// (Once: they're in the file.)
		assert_eq!(*asked.borrow(), [Ask::New, Ask::Unlock]);
		let mut wrong = |_| Ok(String::from("another"));
		let told = open::<Quick>(&path, &DEV, 6, &mut wrong, &mut rng)
			.err()
			.unwrap();
		assert_eq!(*told.code(), Code::WalletPassword);
		let mut fails = |_| Err(Error::new(Code::WalletNoTerminal));
		let told = open::<Quick>(&path, &DEV, 6, &mut fails, &mut rng)
			.err()
			.unwrap();
		assert_eq!(*told.code(), Code::WalletNoTerminal);
		// Made again: not over one that's there; the same keys where there's
		// none, with no password.
		let told = restore::<Quick>(&path, &DEV, 3, &entropy, "", &mut rng)
			.err()
			.unwrap();
		assert_eq!(*told.code(), Code::WalletExists);
		fs::remove_file(&path).unwrap();
		let made = restore::<Quick>(&path, &DEV, 3, &entropy, "", &mut rng).unwrap();
		assert_eq!(
			(made.addresses(), locked(made.record())),
			(wallet.addresses(), false)
		);
		assert!(!made.fresh() && made.followed().is_none());
		let mut never = |_| -> Result<String, Error> { panic!("no password asked") };
		assert!(open::<Quick>(&path, &DEV, 4, &mut never, &mut rng).is_ok());
		// Keys of some of its addresses, as signing makes them.
		let some = Keys::<Quick>::of(&entropy, &DEV, [3, 1]);
		assert_eq!(
			some.addresses(),
			[keys_of(&entropy, 3), keys_of(&entropy, 1)]
		);
		fs::remove_dir_all(&dir).unwrap();
	}

	fn keys_of(entropy: &Entropy, number: u32) -> Address {
		Keys::<Quick>::new(entropy, &DEV, number + 1).addresses()[number as usize]
	}

	#[test]
	fn what_is_paid_is_as_much_as_there_is_and_no_dust() {
		let mut world = World::new("wallet-amounts");
		let (a, b, c) = (world.address(0), world.address(1), world.address(2));
		world.block(
			&[],
			&[
				transaction::output(&a, COIN, &[0; 16]),
				transaction::output(&b, COIN, &[0; 16]),
				transaction::output(&c, COIN / 2, &[0; 16]),
			],
		);
		// From two addresses, the larger first, when one isn't enough.
		let plan = world.pay(3 * COIN / 2).unwrap();
		assert_eq!(plan.signers, [0, 1]);
		// All of it: three signers, one output and no change.
		let all = world
			.wallet
			.plan(&TO, &[0; 16], Amount::All, 30, &RULES)
			.unwrap();
		let length = bytes(3, 3, 1) as u64;
		assert_eq!(
			(all.signers.len(), all.fee, all.amount),
			(3, 30 * length, 5 * COIN / 2 - 30 * length)
		);
		assert_eq!(
			Transaction::read(all.draft.as_bytes())
				.unwrap()
				.outputs()
				.len(),
			1
		);
		world.send(&all).unwrap();
		// Change less than dust goes to the fee: what's paid is what's asked.
		let mut world = World::new("wallet-dust");
		let a = world.address(0);
		let fee = 30 * bytes(1, 1, 2) as u64;
		world.block(
			&[],
			&[transaction::output(
				&a,
				COIN + fee + RULES.dust - 1,
				&[0; 16],
			)],
		);
		let plan = world.pay(COIN).unwrap();
		assert_eq!((plan.amount, plan.fee), (COIN, fee + RULES.dust - 1));
		assert_eq!(
			Transaction::read(plan.draft.as_bytes())
				.unwrap()
				.outputs()
				.len(),
			1
		);
		world.send(&plan).unwrap();
		assert_eq!(
			world.pay(RULES.dust - 1).unwrap_err(),
			Unpaid::Short {
				have: 0,
				need: RULES.dust - 1 + 30 * bytes(1, 1, 1) as u64
			}
		);
		let mut world = World::new("wallet-dust-2");
		let a = world.address(0);
		world.block(&[], &[transaction::output(&a, COIN, &[0; 16])]);
		assert_eq!(world.pay(RULES.dust - 1).unwrap_err(), Unpaid::Dust);
		assert_eq!(
			world.pay(COIN).unwrap_err(),
			Unpaid::Short {
				have: COIN,
				need: COIN + 30 * bytes(1, 1, 1) as u64
			}
		);
		let small = Amount::All;
		world.block(
			&[0],
			&[transaction::output(
				&a,
				30 * bytes(1, 1, 1) as u64 + 1,
				&[0; 16],
			)],
		);
		assert_eq!(
			world
				.wallet
				.plan(&TO, &[0; 16], small, 30, &RULES)
				.unwrap_err(),
			Unpaid::Dust
		);
		world.block(
			&[1],
			&[transaction::output(
				&a,
				30 * bytes(1, 1, 1) as u64,
				&[0; 16],
			)],
		);
		let short = world
			.wallet
			.plan(&TO, &[0; 16], small, 30, &RULES)
			.unwrap_err();
		assert!(matches!(short, Unpaid::Short { .. }));
		// More inputs than a transaction holds.
		let mut world = World::new("wallet-many");
		// (One of 1 MB has room for 4,096 inputs.)
		world.pool = Pool::new(DEV, RULES, 1 << 21);
		let a = world.address(0);
		let room = (RULES.max_tx - bytes(1, 0, 2)) / INPUT;
		// (So many as the documents say.)
		assert_eq!(room, 4_156);
		let many = vec![transaction::output(&a, RULES.dust, &[0; 16]); room + 10];
		world.block(&[], &many);
		let need = RULES.dust * (room as u64 + 5);
		assert_eq!(world.pay(need).unwrap_err(), Unpaid::TooMany);
		let all = world
			.wallet
			.plan(&TO, &[0; 16], Amount::All, 30, &RULES)
			.unwrap();
		assert_eq!(
			Transaction::read(all.draft.as_bytes())
				.unwrap()
				.positions()
				.len(),
			room
		);
		assert!(all.draft.as_bytes().len() <= RULES.max_tx);
		world.send(&all).unwrap();
		// The rest meanwhile, as those are held back: in the same block, if it comes to it.
		let rest = world
			.wallet
			.plan(&TO, &[0; 16], Amount::All, 30, &RULES)
			.unwrap();
		let rest = Transaction::read(rest.draft.as_bytes()).unwrap();
		assert_eq!(rest.positions().len(), 10);
	}

	/// A record of `name`, owned by and standing for `owner`.
	fn record(name: &str, owner: Address) -> name::Record {
		name::Record {
			name: Name::new(name).unwrap(),
			owner,
			value: owner,
			data: [0; 32],
		}
	}

	/// `plan` signed by the world's keys and kept, not given to any pool: the
	/// transaction's bytes, and its row.
	fn kept(world: &mut World, plan: &Plan) -> (Vec<u8>, u32) {
		let bytes = world.keys.sign(plan, &DEV);
		Transaction::read(&bytes)
			.unwrap()
			.verify_with::<Quick>(&DEV)
			.unwrap();
		let row = world.wallet.sent(plan, bytes.clone(), 0);
		(bytes, row)
	}

	#[test]
	fn a_name_is_committed_revealed_and_changed_by_its_owner() {
		let mut world = World::new("wallet-names");
		let a = world.address(0);
		let coin = transaction::output(&a, COIN, &[0; 16]);
		world.block(&[], &[coin; 4]);
		let alice = record("alice", a);
		let commit = Naming::Commit(alice);
		let seed = phrase::seed(&[3; 16], &DEV);
		// The salt is of the seed and the name, and of nothing else.
		let salt = world.wallet.salt(&alice.name);
		assert_eq!(
			salt,
			domain::hash(Domain::NameSalt, &[&names_key(&seed), alice.name.bytes()])
		);
		assert_ne!(salt, world.wallet.salt(&Name::new("bob").unwrap()));
		assert_ne!(names_key(&seed), names_key(&phrase::seed(&[4; 16], &DEV)));
		// Committed: one input for the fee, the rest back to address 0.
		let plan = world.wallet.plan_names(commit, 30, &RULES).unwrap();
		let length = plan.draft.as_bytes().len() as u64;
		assert_eq!(
			(plan.fee, plan.amount, &plan.signers[..]),
			(30 * length, 0, &[0][..])
		);
		let transaction = Transaction::read(plan.draft.as_bytes()).unwrap();
		let commitment = alice.commit(&salt);
		assert_eq!(
			transaction.named().iter().collect::<Vec<_>>(),
			[Op::Commit { commitment }]
		);
		assert_eq!(
			transaction.outputs(),
			[transaction::output(&a, COIN - plan.fee, &[0; 16])]
		);
		let (_, row) = kept(&mut world, &plan);
		let shown = *world.wallet.row(row).unwrap();
		assert_eq!(
			(shown.kind, shown.to, shown.memo[0]),
			(Kind::Named, *alice.name.bytes(), name::COMMIT)
		);
		assert_eq!(
			world.wallet.committed(),
			[Committed {
				record: alice,
				since: 1
			}]
		);
		// Paying more, it commits still; cancelled, it doesn't.
		let bumped = world.wallet.bump(row, 60, &RULES).unwrap();
		assert_eq!((bumped.naming, bumped.replaces), (Some(commit), Some(row)));
		let transaction = Transaction::read(bumped.draft.as_bytes()).unwrap();
		assert_eq!(transaction.named().iter().count(), 1);
		assert_eq!(bumped.draft.as_bytes().len() as u64, length);
		let (_, again) = kept(&mut world, &bumped);
		assert_eq!(world.wallet.row(again).unwrap().kind, Kind::Named);
		assert_eq!(world.wallet.committed().len(), 1);
		let cancel = world.wallet.cancel(again, 90, &RULES).unwrap();
		let transaction = Transaction::read(cancel.draft.as_bytes()).unwrap();
		assert_eq!((transaction.ops().iter().count(), cancel.naming), (0, None));
		let (_, cancelled) = kept(&mut world, &cancel);
		assert_eq!(world.wallet.row(cancelled).unwrap().kind, Kind::Sent);
		// Revealed: the record, the salt and the commitment's height.
		let reveal = Naming::Reveal {
			record: alice,
			height: 7,
		};
		let plan = world.wallet.plan_names(reveal, 30, &RULES).unwrap();
		let transaction = Transaction::read(plan.draft.as_bytes()).unwrap();
		assert_eq!(
			transaction.named().iter().collect::<Vec<_>>(),
			[Op::Reveal {
				record: alice,
				salt,
				height: 7
			}]
		);
		// Paying more, it does the same still; so does a change, below.
		let does_as_before = |world: &mut World, plan: &Plan, naming: Naming| {
			let (bytes, row) = kept(world, plan);
			let before = Transaction::read(&bytes).unwrap();
			let bumped = world.wallet.bump(row, 60, &RULES).unwrap();
			assert_eq!((bumped.naming, bumped.replaces), (Some(naming), Some(row)));
			assert_eq!(bumped.fee, 2 * plan.fee);
			assert_eq!(bumped.signers, plan.signers);
			let after = Transaction::read(bumped.draft.as_bytes()).unwrap();
			let ops = |of: &Transaction| of.named().iter().collect::<Vec<_>>();
			assert_eq!(ops(&after), ops(&before));
			let updates = |of: &Transaction| of.updates().collect::<Vec<_>>();
			assert_eq!(updates(&after), updates(&before));
			let (_, again) = kept(world, &bumped);
			let shown = |row| {
				let row = world.wallet.row(row).unwrap();
				(row.kind, row.to, row.memo)
			};
			assert_eq!(shown(again), shown(row));
		};
		does_as_before(&mut world, &plan, reveal);
		// Changed by its owner, address 3, which has nothing to spend: it signs
		// besides the one that pays the fee.
		let owned = name::Record {
			owner: world.address(3),
			..alice
		};
		let given = name::Record {
			owner: TO,
			value: TO,
			..owned
		};
		let update = Naming::Update {
			record: given,
			owner: 3,
		};
		let plan = world.wallet.plan_names(update, 30, &RULES).unwrap();
		assert_eq!(plan.signers, [0, 3]);
		let transaction = Transaction::read(plan.draft.as_bytes()).unwrap();
		let updates: Vec<_> = transaction.updates().collect();
		assert_eq!(updates, [(world.address(3), Op::Update { record: given })]);
		does_as_before(&mut world, &plan, update);
		let (_, row) = kept(&mut world, &plan);
		assert_eq!(world.wallet.row(row).unwrap().memo[0], GIVE);
		let own = name::Record { value: TO, ..owned };
		let plan = world.wallet.plan_names(
			Naming::Update {
				record: own,
				owner: 3,
			},
			30,
			&RULES,
		);
		let (_, row) = kept(&mut world, &plan.unwrap());
		let done: Memo = std::array::from_fn(|at| if at == 0 { name::UPDATE } else { 0 });
		assert_eq!(world.wallet.row(row).unwrap().memo, done);
		// Too little to pay the fee and leave dust.
		let mut poor = World::new("wallet-names-poor");
		let short = poor.wallet.plan_names(commit, 30, &RULES);
		assert!(
			matches!(short, Err(Unpaid::Short { have: 0, .. })),
			"{short:?}"
		);
		poor.block(&[], &[transaction::output(&a, 1000, &[0; 16])]);
		let short = poor.wallet.plan_names(commit, 30, &RULES);
		assert!(
			matches!(short, Err(Unpaid::Short { have: 1000, .. })),
			"{short:?}"
		);
	}

	#[test]
	fn a_wallet_follows_its_names_and_keeps_them() {
		let mut world = World::new("wallet-names-kept");
		let a = world.address(0);
		world.block(&[], &[transaction::output(&a, COIN, &[0; 16]); 2]);
		let (alice, bob) = (record("alice", a), record("bob", a));
		for record in [alice, bob] {
			let plan = world
				.wallet
				.plan_names(Naming::Commit(record), 30, &RULES)
				.unwrap();
			kept(&mut world, &plan);
		}
		assert_eq!(world.wallet.committed().len(), 2);
		// Revealed, alice is its; one handed to it is too; another's isn't.
		let theirs = record("carol", TO);
		let handed = record("dave", world.address(2));
		let salt = [0; 32];
		let ops = [
			Op::Reveal {
				record: alice,
				salt,
				height: 1,
			},
			Op::Reveal {
				record: theirs,
				salt,
				height: 1,
			},
			Op::Update { record: handed },
		];
		world.wallet.named(8, ops.into_iter());
		let names: Vec<&str> = world.wallet.names().iter().map(Name::as_str).collect();
		assert_eq!(names, ["alice", "dave"]);
		assert_eq!(
			world.wallet.committed(),
			[Committed {
				record: bob,
				since: 1
			}]
		);
		// The file has it all.
		world.wallet.save().unwrap();
		let path = world.wallet.page.path();
		let read = Wallet::read(&path, &DEV).unwrap().unwrap();
		assert_eq!(
			(read.names(), read.committed()),
			(world.wallet.names(), world.wallet.committed())
		);
		assert_eq!(read.salt(&bob.name), world.wallet.salt(&bob.name));
		// Too old to be revealed, bob's is let go.
		let most = 1 + 2 * u64::from(name::REVEAL_UNTIL);
		world.wallet.named(most, std::iter::empty());
		assert_eq!(world.wallet.committed().len(), 1);
		world.wallet.named(most + 1, std::iter::empty());
		assert!(world.wallet.committed().is_empty());
	}

	#[test]
	fn a_stamp_is_sent_for_its_fee_and_kept_when_that_goes_up() {
		let mut world = World::new("wallet-stamp");
		let a = world.address(0);
		let length = (bytes(1, 1, 1) + STAMP) as u64;
		let stamp = [9; 32];
		// Nothing to pay it with: what it would take, and dust to leave.
		assert_eq!(
			world.wallet.plan_stamp(&stamp, 30, &RULES).unwrap_err(),
			Unpaid::Short {
				have: 0,
				need: 30 * length + RULES.dust
			}
		);
		world.block(&[], &[transaction::output(&a, COIN, &[0; 16])]);
		let plan = world.wallet.plan_stamp(&stamp, 30, &RULES).unwrap();
		assert_eq!((plan.fee, plan.amount), (30 * length, 0));
		assert_eq!((plan.stamp, plan.to), (Some(stamp), stamp));
		assert_eq!(plan.draft.as_bytes().len() as u64, length);
		let first = world.send(&plan).unwrap();
		let row = *world.wallet.row(first).unwrap();
		assert_eq!((row.kind, row.to), (Kind::Stamped, stamp));
		// Its bytes are kept with it, and its row, in the file.
		world.wallet.save().unwrap();
		let read = Wallet::read(&world.wallet.page.path(), &DEV);
		let read = read.unwrap().unwrap();
		assert_eq!(read.row(first), Some(&row));
		let sent = Transaction::read(read.bytes_of(first).unwrap()).unwrap();
		assert_eq!(sent.stamp(), Some(&stamp));
		// Paying more, it's still there; cancelled, it isn't.
		let bumped = world.wallet.bump(first, 100, &RULES).unwrap();
		assert_eq!((bumped.fee, bumped.stamp), (100 * length, Some(stamp)));
		let second = world.send(&bumped).unwrap();
		assert_eq!(world.wallet.row(second).unwrap().kind, Kind::Stamped);
		let sent = world.wallet.bytes_of(second).unwrap();
		assert_eq!(Transaction::read(sent).unwrap().stamp(), Some(&stamp));
		let cancel = world.wallet.cancel(second, 0, &RULES).unwrap();
		assert_eq!(cancel.stamp, None);
		assert_eq!(cancel.fee, 100 * length + 25 * bytes(1, 1, 1) as u64);
		let third = world.send(&cancel).unwrap();
		assert_eq!(world.wallet.row(third).unwrap().kind, Kind::Sent);
		world.mine();
		let stage = world.wallet.row(third).unwrap().stage;
		assert_eq!(stage, Stage::Confirmed(2));
	}

	#[test]
	fn a_payment_is_replaced_by_one_paying_more_or_none() {
		let mut world = World::new("wallet-replace");
		let a = world.address(0);
		world.block(&[], &[transaction::output(&a, COIN, &[0; 16])]);
		let first = world.send(&world.pay(COIN / 4).unwrap()).unwrap();
		// Not by one paying too little more, nor of a row that isn't one.
		assert_eq!(
			world.wallet.bump(first, 30, &RULES).unwrap().fee,
			30 * 2 * bytes(1, 1, 2) as u64 - 5 * bytes(1, 1, 2) as u64
		);
		assert_eq!(
			world.wallet.bump(99, 60, &RULES).unwrap_err(),
			Unpaid::NoRow
		);
		let bumped = world.wallet.bump(first, 100, &RULES).unwrap();
		assert_eq!(
			(bumped.fee, bumped.amount, bumped.replaces),
			(100 * bytes(1, 1, 2) as u64, COIN / 4, Some(first))
		);
		let second = world.send(&bumped).unwrap();
		assert_eq!(
			world.wallet.row(first).unwrap().stage,
			Stage::Replaced(second)
		);
		assert_eq!(
			world.wallet.bump(first, 200, &RULES).unwrap_err(),
			Unpaid::NoRow
		);
		assert_eq!(world.pool.len(), 1);
		// Cancelled: all of it back, less the fee.
		let cancel = world.wallet.cancel(second, 0, &RULES).unwrap();
		let length = bytes(1, 1, 1) as u64;
		assert_eq!(cancel.fee, 100 * bytes(1, 1, 2) as u64 + 25 * length);
		assert_eq!((cancel.to, cancel.amount), (a, COIN - cancel.fee));
		let third = world.send(&cancel).unwrap();
		world.mine();
		let stage = |n| world.wallet.row(n).unwrap().stage;
		assert_eq!(
			(stage(first), stage(second), stage(third)),
			(
				Stage::Replaced(second),
				Stage::Replaced(third),
				Stage::Confirmed(2)
			)
		);
		assert_eq!(
			world.wallet.balance(),
			(COIN - cancel.fee, COIN - cancel.fee)
		);
		// What was replaced is let go; what's mined is kept while its block
		// can be undone.
		assert_eq!(world.wallet.sending.len(), 1);
		for _ in 0..5 {
			world.block(&[], &[]);
		}
		assert!(world.wallet.sending.is_empty());
	}

	#[test]
	fn a_version_replaced_may_be_the_one_mined() {
		let mut world = World::new("wallet-old-mined");
		let a = world.address(0);
		world.block(&[], &[transaction::output(&a, COIN, &[0; 16])]);
		let plan = world.pay(COIN / 4).unwrap();
		let first = world.send(&plan).unwrap();
		let old = world.wallet.bytes_of(first).unwrap().to_vec();
		let second = world
			.send(&world.wallet.bump(first, 100, &RULES).unwrap())
			.unwrap();
		// A miner that had the first mines it.
		let transaction = Transaction::read(&old).unwrap();
		let spent: Vec<u64> = transaction.positions().collect();
		let outputs = transaction.outputs().to_vec();
		world.block(&spent, &outputs);
		let stage = |n| world.wallet.row(n).unwrap().stage;
		assert_eq!(
			(stage(first), stage(second)),
			(Stage::Confirmed(2), Stage::Replaced(first))
		);
		assert_eq!(world.wallet.balance().0, COIN - plan.fee - COIN / 4);
		assert_eq!(world.pool.len(), 0);
	}

	#[test]
	fn a_payment_the_pool_lets_go_is_dropped_and_can_be_sent_again() {
		let mut world = World::new("wallet-dropped");
		let a = world.address(0);
		world.block(&[], &[transaction::output(&a, COIN, &[0; 16])]);
		let row = world.send(&world.pay(COIN / 4).unwrap()).unwrap();
		assert_eq!(world.wallet.missing(|_| true), []);
		assert_eq!(world.wallet.row(row).unwrap().stage, Stage::Pending);
		world.pool.clear();
		let pool = &world.pool;
		let missing = world.wallet.missing(|id| pool.get(id).is_some());
		assert_eq!(missing, [row]);
		assert_eq!(world.wallet.row(row).unwrap().stage, Stage::Pending);
		world.wallet.dropped(&missing);
		assert_eq!(world.wallet.row(row).unwrap().stage, Stage::Dropped);
		assert_eq!(world.wallet.balance(), (COIN, COIN));
		// Sent again, it's pending; the next block lets go of none that is.
		let bytes = world.wallet.bytes_of(row).unwrap().to_vec();
		world.offer(&bytes).unwrap();
		world.wallet.resent(row);
		assert_eq!(world.wallet.balance(), (COIN, 0));
		world.mine();
		assert_eq!(world.wallet.row(row).unwrap().stage, Stage::Confirmed(2));
		// One dropped is let go after the next block.
		let other = world.send(&world.pay(COIN / 8).unwrap()).unwrap();
		world.pool.clear();
		let pool = &world.pool;
		let missing = world.wallet.missing(|id| pool.get(id).is_some());
		world.wallet.dropped(&missing);
		world.block(&[], &[]);
		assert!(world.wallet.bytes_of(other).is_none());
		assert!(world.wallet.bytes_of(row).is_some());
	}

	/// A wallet's file with bytes changed, cut or added, sealed with its
	/// check again or not: refused, or a wallet that can be used and written
	/// as it was read. Never a panic.
	fn mutated_file(seed: u64, file: &[u8]) {
		let mut r = FuzzRng::new(seed);
		let mut file = file.to_vec();
		for _ in 0..1 + r.below(4) {
			if file.is_empty() {
				break;
			}
			let i = r.below(file.len());
			match r.below(6) {
				0 => file.truncate(i),
				1 => file.insert(i, r.next() as u8),
				2 => file.iter_mut().skip(i).take(8).for_each(|b| *b = 0xFF),
				3 => file.iter_mut().skip(i).take(8).for_each(|b| *b = 0),
				_ => file[i] = r.next() as u8,
			}
		}
		if file.len() >= 32 && !r.one_in(8) {
			let body = file.len() - 32;
			let check = blake3::hash(&file[..body]);
			file[body..].copy_from_slice(&check);
		}
		let mut wallet = Wallet::new(
			Path::new("unwritten"),
			&DEV,
			Vec::new(),
			Vec::new(),
			[0; 32],
		);
		if wallet.decode(&file).is_err() {
			return;
		}
		// What it writes is read as it is, though the bytes it was read from
		// may have held what's not kept (a pending row's height, say).
		let mut again = Vec::new();
		wallet.encode(&mut again);
		let mut read = Wallet::new(
			Path::new("unwritten"),
			&DEV,
			Vec::new(),
			Vec::new(),
			[0; 32],
		);
		read.decode(&again).unwrap();
		let mut written = Vec::new();
		read.encode(&mut written);
		assert_eq!(written, again);
		let _ = wallet.balance();
		let to = [r.next() as u8; 32];
		let rules = Rules::DEFAULT;
		let _ = wallet.plan(&to, &[0; 16], Amount::All, 25, &rules);
		let _ = wallet.plan(
			&to,
			&[0; 16],
			Amount::Units(r.next() >> r.below(64)),
			25,
			&rules,
		);
		for row in 0..wallet.next_row.min(8) {
			let _ = wallet.bump(row, 100, &rules);
			let _ = wallet.cancel(row, 100, &rules);
			let _ = wallet.bytes_of(row);
		}
		let at = wallet.followed.0.saturating_add(1);
		let paid = transaction::output(&to, 1, &[0; 16]);
		let spent: Vec<u64> = wallet
			.outputs
			.iter()
			.map(|owned| owned.position)
			.take(2)
			.collect();
		wallet.taken((at, &[1; 32]), &spent, (u64::MAX / 2, &[paid]), 5, 1);
		let missing = wallet.missing(|_| r.one_in(2));
		wallet.dropped(&missing);
		let _ = wallet.undone((at - 1, &[2; 32]), at);
		let _ = wallet.balance();
	}

	#[test]
	fn what_was_got_and_spent_in_blocks_that_are_undone_has_no_row() {
		let mut world = World::new("wallet-undone-rows");
		let (a, b) = (world.address(0), world.address(1));
		let got = transaction::output(&a, 7, &[1; 16]);
		world.block(&[], &[transaction::output(&a, 5, &[2; 16])]);
		world.block(&[], &[got]);
		world.block(&[1], &[transaction::output(&b, 3, &[3; 16])]);
		let rows = |world: &World| -> Vec<(u64, Stage)> {
			(world
				.wallet
				.rows()
				.iter()
				.map(|row| (row.amount, row.stage)))
			.collect()
		};
		let first = (5, Stage::Confirmed(1));
		let all = [first, (7, Stage::Confirmed(2)), (3, Stage::Confirmed(3))];
		assert_eq!(rows(&world), all);
		// The coin was spent by then, so the wallet hadn't it any more.
		assert!(world.undo_at_once(2).is_empty());
		assert_eq!(rows(&world), [first]);
		assert_eq!(world.wallet.balance(), (5, 5));
		// In a block again, it's there once.
		world.block(&[], &[]);
		world.block(&[], &[got]);
		assert_eq!(rows(&world), [first, (7, Stage::Confirmed(3))]);
	}

	#[test]
	fn a_payment_just_like_one_thats_undone_keeps_its_row() {
		let mut world = World::new("wallet-undone-twin");
		let output = transaction::output(&world.address(0), 7, &[1; 16]);
		world.block(&[], &[output]);
		world.block(&[], &[output]);
		assert_eq!(world.wallet.rows().len(), 2);
		world.undo();
		let stages: Vec<Stage> = world.wallet.rows().iter().map(|row| row.stage).collect();
		assert_eq!(stages, [Stage::Confirmed(1)]);
		assert_eq!(world.wallet.balance(), (7, 7));
	}

	#[test]
	fn a_damaged_file_is_refused_or_read_as_it_is() {
		let mut world = World::new("wallet-mutated");
		let a = world.address(0);
		world.block(&[], &[transaction::output(&a, 3 * COIN, &[0; 16])]);
		world.block(&[], &[transaction::output(&a, COIN, &[0; 16])]);
		let plan = world.pay(COIN / 2).unwrap();
		world.send(&plan).unwrap();
		let mut file = Vec::new();
		world.wallet.encode(&mut file);
		for seed in 0..300 {
			mutated_file(seed, &file);
		}
	}

	#[test]
	#[ignore = "fuzz: slow, has its own CI job"]
	#[cfg(not(coverage))]
	fn fuzz_wallet_file() {
		let mut world = World::new("wallet-fuzz");
		let a = world.address(0);
		world.block(&[], &[transaction::output(&a, 3 * COIN, &[0; 16])]);
		world.block(&[], &[transaction::output(&a, COIN, &[0; 16])]);
		let plan = world.pay(COIN / 2).unwrap();
		world.send(&plan).unwrap();
		let mut file = Vec::new();
		world.wallet.encode(&mut file);
		crate::test_support::fuzz("wallet file", |seed| mutated_file(seed, &file));
	}

	#[test]
	fn what_the_pool_pays_the_wallet_is_unconfirmed() {
		let world = World::new("wallet-unconfirmed");
		let (a, b) = (world.address(0), world.address(1));
		let theirs = transaction::output(&[8; 32], 9 * COIN, &[0; 16]);
		let paying = |outputs: &[Output]| {
			let draft = Draft::new(&[([8; 32], Input::of(5, &theirs))], outputs).unwrap();
			draft.as_bytes().to_vec()
		};
		let to_us = paying(&[
			transaction::output(&a, 2 * COIN, &[0; 16]),
			transaction::output(&[7; 32], COIN, &[0; 16]),
			transaction::output(&b, 3 * COIN, &[1; 16]),
		]);
		let not = paying(&[transaction::output(&[7; 32], 4 * COIN, &[0; 16])]);
		let pool = [&to_us[..], &not[..], b"not a transaction"];
		let coming = world.wallet.unconfirmed(pool.into_iter(), |_| true);
		let seen: Vec<(u32, u64, bool)> = coming
			.iter()
			.map(|c| (c.number, c.value(), c.own))
			.collect();
		assert_eq!(seen, [(0, 2 * COIN, false), (1, 3 * COIN, false)]);
		// What a block has taken already isn't, though the pool holds it still:
		// that's asked only of what pays the wallet.
		let asked = std::cell::Cell::new(0);
		let coming = world.wallet.unconfirmed(pool.into_iter(), |transaction| {
			asked.set(asked.get() + 1);
			assert_eq!(transaction.outputs().len(), 3);
			false
		});
		assert_eq!((coming.len(), asked.get()), (0, 1));
	}

	#[test]
	fn a_wallet_reads_the_state_for_what_it_holds() {
		let mut world = World::new("wallet-scan");
		let (a, b) = (world.address(0), world.address(1));
		world.block(&[], &[transaction::output(&a, COIN, &[0; 16])]);
		let row = world.send(&world.pay(COIN / 4).unwrap()).unwrap();
		let state = [
			(4, transaction::output(&TO, 1, &[0; 16])),
			(7, transaction::output(&b, 2, &[0; 16])),
			(9, transaction::output(&a, 3, &[0; 16])),
		];
		world.wallet.scan((30, &[30; 32]), state);
		assert_eq!(world.wallet.followed(), Some((30, [30; 32])));
		let held: Vec<(u64, u64)> = world
			.wallet
			.outputs()
			.iter()
			.map(|o| (o.position, o.value()))
			.collect();
		assert_eq!(held, [(7, 2), (9, 3)]);
		assert_eq!(world.wallet.balance(), (5, 5));
		assert_eq!(world.wallet.row(row).unwrap().stage, Stage::Dropped);
		assert!(world.wallet.sending.is_empty() && world.wallet.spent.is_empty());
	}
}
