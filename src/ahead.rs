//! Transactions proven ahead of their block: how far a run of them has come,
//! and the row that a part of such a proof begins with (`docs/proof.md`,
//! "Proving transactions before the block is known").
//!
//! A part ahead has the tables of the items, as a part of a block has, and
//! holds its transactions to all the rules but the state's: it knows neither
//! the state nor the block. What they do goes on a list ([`crate::list`]),
//! whose hash it states, for a proof that knows the block to do.
//!
//! # As if in a block
//!
//! Some rules ask the block's height, or its first position: that a way isn't
//! used before a height, that what's spent was made in an earlier block, or so
//! many before. The items are held to them as if in a block of some height
//! that begins at some position: the registers have both, and no item changes
//! them. They hold in every later block too, which is higher and begins
//! further on. So whoever takes the list has only to see that its own block is
//! no earlier than that. The rest that asks the block is for them: which
//! commitment is the block's, the window of a reveal and how many there are,
//! and what's in the blocks' slots.
//!
//! # How far a run has come
//!
//! [`Ahead`]: the logic's registers as the last item left them, the number of
//! the next, and the list: how many blocks it has, which is with the
//! registers, and its hash. A part states two hashes: of how far the run had
//! come before it, and has come with it. So parts follow one another as a
//! block's do, a transaction may go on from one to the next, and what joins
//! proofs joins these ([`crate::chained`]). The hash is in a domain of its
//! own, so none is taken for how far a chain or a block has come.
//!
//! # Between transactions
//!
//! Where the last transaction is whole, its part may end it: the row puts its
//! end on the list ([`crate::list::Entry::End`]), and the registers are as
//! they'd be with no transaction before ([`Registers::between`]). So whoever
//! looks at how far a run has come sees whether one is on its way. A head puts
//! the end of the one before too, so the first of a part that begins between
//! two puts one of nothing spent or made, which changes nothing.
//!
//! What a part begins from is the prover's to say, as it is a block's part's:
//! it proves only what follows from it. A run begins between two transactions,
//! which whoever takes the list looks at.
//!
//! [`ASKS`] compressions, asked of the hashing table. The row allocates
//! nothing.

use crate::ask::{COMPRESSION, ENTRY, LIST, LOGIC, REACH};
use crate::blake3::{CHUNK_END, CHUNK_START, KEYED_HASH, ROOT};
use crate::block::{self, PUBLIC, compress, fix, mask, reg, registers, same, words_of};
use crate::bus::{Bus, Gathered, Part, Silent};
use crate::circuit::{Circuit, Concrete, Ctx, Source, Sum, Symbolic};
use crate::compression::{Call, Compressions};
use crate::domain::{self, Domain, Hash};
use crate::field::F;
use crate::items::{COUNT, REGISTERS, code, register_words};
use crate::list::{self, Entry};
use crate::logic::{Last, Registers};

/// How far a run of transactions has come.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ahead {
	/// The registers as the last item left them, and the number of the next.
	/// Their count is of the list's blocks.
	pub number: u32,
	pub registers: Registers,
	/// The list's hash.
	pub list: Hash,
}

/// How many words that is, as hashed.
pub const WORDS: usize = 52;
/// Where the list's hash is among them, after the registers.
pub(crate) const LISTED: usize = 44;

impl Ahead {
	/// Where a run begins, as if in a block at `height` whose first output
	/// takes `first`.
	pub fn begin(height: u32, first: u64) -> Self {
		Self {
			number: 0,
			registers: Registers::ahead(height, first),
			list: list::EMPTY,
		}
	}

	/// Whether no transaction is on its way: the one before, if any, has ended.
	pub fn is_between(&self) -> bool {
		self.registers == self.registers.between(self.registers.count)
	}

	/// Its words, as hashed: the registers as the logic's lists have them
	/// ([`crate::items`]), two of nothing, and the list's hash.
	pub fn words(&self) -> [u32; WORDS] {
		let mut words = [0; WORDS];
		words[..REGISTERS].copy_from_slice(&register_words(self.number, &self.registers));
		words[LISTED..].copy_from_slice(&words_of(&self.list));
		words
	}

	/// Its hash: what a part ahead ends with, and the next begins from.
	pub fn hash(&self) -> Hash {
		let mut bytes = [0u8; 4 * WORDS];
		for (four, word) in bytes.as_chunks_mut::<4>().0.iter_mut().zip(self.words()) {
			*four = word.to_le_bytes();
		}
		domain::hash(Domain::Ahead, &[&bytes])
	}
}

/// The compressions of a hash of how far a run has come: how many bytes each
/// takes, and its flags.
pub(crate) const HEADS: [(u32, u32); 3] = [
	(64, KEYED_HASH | CHUNK_START),
	(64, KEYED_HASH),
	(4 * (WORDS as u32 - 48), KEYED_HASH | CHUNK_END | ROOT),
];
pub(crate) const CALLS: usize = WORDS.div_ceil(16);

/// How many compressions the row asks for.
pub const ASKS: usize = 2 * CALLS;

/// Where the words of the row are: all of them the prover's to give.
mod at {
	use super::{CALLS, REGISTERS, WORDS};

	/// How far the run had come; the chaining values between, and the hash.
	pub const CAME: usize = 0;
	pub const BEGIN_CVS: usize = CAME + WORDS;
	pub const BEGIN: usize = BEGIN_CVS + 8 * (CALLS - 1);
	/// The logic's kind, and its last registers.
	pub const LOGIC_KIND: usize = BEGIN + 8;
	pub const LAST: usize = LOGIC_KIND + 1;
	/// Whether the last transaction ends here: all ones, or nothing. Then
	/// what's put on the list: the kind and the block's number; the block's
	/// kind; and what the transaction spent and made.
	pub const ENDS: usize = LAST + REGISTERS;
	pub const PUTS: usize = ENDS + 1;
	pub const END: usize = PUTS + 2;
	pub const TOTALS: usize = END + 1;
	/// The kind of the list's thread, and how many blocks there were; and
	/// again, and how many there are.
	pub const BEGINS: usize = TOTALS + 8;
	pub const LISTED: usize = BEGINS + 2;
	/// How far the run has come; the chaining values between, and the hash.
	pub const AFTER: usize = LISTED + 2;
	pub const END_CVS: usize = AFTER + WORDS;
	pub const SAID: usize = END_CVS + 8 * (CALLS - 1);
	/// The kind of what the row asks of itself; the compressions' heads, three
	/// words each, and the key's first word.
	pub const REACH_KIND: usize = SAID + 8;
	pub const HEADS: usize = REACH_KIND + 1;
	pub const KEY: usize = HEADS + 3 * super::HEADS.len();
	pub const FREE: usize = KEY + 1;
}

/// The words of what's fixed in the row: the kinds of its lists, and the
/// heads and key of its hashes.
fn fixed() -> impl Iterator<Item = (usize, u32)> {
	let heads = HEADS.iter().enumerate().flat_map(|(at, (len, flags))| {
		[COMPRESSION, *len, *flags]
			.into_iter()
			.enumerate()
			.map(move |(word, value)| (at::HEADS + 3 * at + word, value))
	});
	// (The two words after the registers, of either, are nothing.)
	let nothing = [at::CAME, at::AFTER]
		.into_iter()
		.flat_map(|from| (REGISTERS..LISTED).map(move |at| (from + at, 0)));
	let kinds = [
		(at::LOGIC_KIND, LOGIC),
		(at::BEGINS, LIST),
		(at::LISTED, LIST),
		(at::REACH_KIND, REACH),
		(at::KEY, Domain::Ahead as u32),
	];
	kinds.into_iter().chain(heads).chain(nothing)
}

/// Where a row has the words of how far a run has come, the chaining values
/// between, and the hash.
pub(crate) type Laid = (usize, usize, usize);

/// Asks for the hash of how far a run has come, of the words of `w` where
/// `laid` has them: with the key and the three heads ([`HEADS`]) of its
/// compressions.
pub(crate) fn hashed<V, B: Bus<V>>(
	bus: &mut B,
	w: &[V],
	(from, cvs, given): Laid,
	(key, heads): (&[V], [&[V]; 3]),
) {
	for call in 0..CALLS {
		let (head, to) = match call {
			0 => (0, cvs),
			_ if call + 1 == CALLS => (2, given),
			_ => (1, cvs + 8 * call),
		};
		let cv = match call {
			0 => [Some(key), None],
			_ => {
				let before = cvs + 8 * (call - 1);
				[
					Some(&w[before..before + 4]),
					Some(&w[before + 4..before + 8]),
				]
			}
		};
		let block: [Part<V>; 4] = std::array::from_fn(|part| {
			let first = 16 * call + 4 * part;
			(first < WORDS).then(|| &w[from + first..from + first + 4])
		});
		compress(bus, heads[head], cv, block, &w[to..to + 8]);
	}
}

/// How far a run has come, put into the words `w` of a row where `laid` has
/// it, its hashes asked of `asked`: and its hash.
pub(crate) fn put(
	w: &mut [u32],
	(from, cvs, given): Laid,
	ahead: &Ahead,
	asked: &mut Compressions,
) -> [u32; 8] {
	let words = ahead.words();
	w[from..from + WORDS].copy_from_slice(&words);
	let mut cv = [0; 8];
	cv[0] = Domain::Ahead as u32;
	for call in 0..CALLS {
		let ((len, flags), to) = match call {
			0 => (HEADS[0], cvs),
			_ if call + 1 == CALLS => (HEADS[2], given),
			_ => (HEADS[1], cvs + 8 * call),
		};
		cv = asked.push(Call {
			cv,
			block: std::array::from_fn(|at| words.get(16 * call + at).copied().unwrap_or(0)),
			len,
			flags,
			counter: 0,
		});
		w[to..to + 8].copy_from_slice(&cv);
	}
	cv
}

/// That where `between` is all ones, the registers at `at` of the row `w` are
/// those that no transaction is on its way at ([`Ahead::is_between`]).
pub(crate) fn is_between<C: Ctx>(c: &mut C, w: &[C::V], at: usize, between: &C::V) {
	let is_output = c.constant(code(Last::Output));
	for word in (0..REGISTERS).filter(|word| !is_kept(*word) && *word != COUNT) {
		let differs = match word {
			reg::LAST => c.xor(&w[at + word], &is_output),
			_ => w[at + word].clone(),
		};
		c.disjoint(&differs, between);
	}
}

/// The row: its constraints and its lists.
fn row<C: Ctx, B: Bus<C::V>>(c: &mut C, bus: &mut B) {
	let w: [C::V; at::FREE] = std::array::from_fn(|_| c.free());
	for (at, value) in fixed() {
		fix(c, &w, at, value);
	}
	let words = |at: usize, count: usize| -> &[C::V] { &w[at..at + count] };
	let halves = |at: usize| -> [Part<C::V>; 2] { [Some(words(at, 4)), Some(words(at + 4, 4))] };
	let (one, ones) = (c.constant(1), c.constant(!0));
	let heads = std::array::from_fn(|which| words(at::HEADS + 3 * which, 3));
	let hashing = (words(at::KEY, 1), heads);
	// How far the run had come, hashed.
	hashed(bus, &w, (at::CAME, at::BEGIN_CVS, at::BEGIN), hashing);
	// The logic: from the registers the items before left, to the last.
	bus.send(&registers(&w, at::LOGIC_KIND, at::CAME));
	bus.receive(&registers(&w, at::LOGIC_KIND, at::LAST));
	// Whether the last transaction ends here: it's whole then, and its end is
	// put on the list.
	let ends = &w[at::ENDS];
	mask(c, ends);
	block::is_whole(c, &w, at::LAST, ends);
	let (entry, end) = (c.constant(ENTRY), c.constant(list::kind::END));
	c.anded(ends, &entry, &w[at::PUTS]);
	c.anded(ends, &w[at::LAST + COUNT], &w[at::PUTS + 1]);
	c.anded(ends, &end, &w[at::END]);
	for word in 0..8 {
		c.anded(
			ends,
			&w[at::LAST + reg::SPENT + word],
			&w[at::TOTALS + word],
		);
	}
	let [spent, made] = halves(at::TOTALS);
	let block = [Some(words(at::END, 1)), spent, made, None];
	bus.send(&[
		Some(words(at::PUTS, 2)),
		block[0],
		block[1],
		block[2],
		block[3],
	]);
	// The list: from the hash it had, to the one it has.
	same(c, words(at::BEGINS + 1, 1), words(at::CAME + COUNT, 1));
	same(c, words(at::LISTED + 1, 1), words(at::AFTER + COUNT, 1));
	for (sent, kind, hash) in [(true, at::BEGINS, at::CAME), (false, at::LISTED, at::AFTER)] {
		let [low, high] = halves(hash + LISTED);
		let list = [Some(words(kind, 2)), low, high];
		match sent {
			true => bus.send(&list),
			false => bus.receive(&list),
		}
	}
	// How far the run has come: the registers as they were left; or if the
	// last transaction ends here, as if there'd been none, but for the block's
	// height and first position, and one more on the list.
	let goes_on = c.xor(ends, &ones);
	let is_output = c.constant(code(Last::Output));
	for word in 0..REGISTERS {
		let (last, after) = (&w[at::LAST + word], &w[at::AFTER + word]);
		match word {
			reg::LAST => {
				let differs = c.xor(last, &is_output);
				let more = c.xor(after, &is_output);
				c.anded(&goes_on, &differs, &more);
			}
			COUNT => {
				let more = c.and(ends, &one);
				let sum = c.add(last, &more);
				let differs = c.xor(after, &sum);
				c.zero(&differs);
			}
			_ if is_kept(word) => same(c, std::slice::from_ref(last), std::slice::from_ref(after)),
			_ => c.anded(&goes_on, last, after),
		}
	}
	hashed(bus, &w, (at::AFTER, at::END_CVS, at::SAID), hashing);
	// The two hashes stated.
	let ([begin_low, begin_high], [said_low, said_high]) = (halves(at::BEGIN), halves(at::SAID));
	bus.receive(&[
		Some(words(at::REACH_KIND, 1)),
		begin_low,
		begin_high,
		said_low,
		said_high,
	]);
}

/// Whether the word at `word` of the registers stays when a transaction ends:
/// the next item's number, and the block's height and first position.
fn is_kept(word: usize) -> bool {
	matches!(word, 0 | reg::HEIGHT) || (reg::FIRST..reg::FIRST + 2).contains(&word)
}

/// The circuit of the row. Allocates: made once.
pub fn circuit() -> Circuit {
	let mut symbolic = Symbolic::new();
	let mut gathered = Gathered::default();
	row(&mut symbolic, &mut gathered);
	gathered.put(&mut symbolic);
	let public = (0..4).map(|at| Sum::of(Source::Public, 4 * at, 4));
	let list = std::iter::once(Sum::constant(F(REACH.into()))).chain(public);
	symbolic.send_public(list.collect());
	symbolic.finish(0, PUBLIC)
}

/// The row, made: the words the prover gives, and the two hashes stated.
#[derive(Clone, Copy, Debug)]
pub struct Row {
	free: [u32; at::FREE],
	pub public: [u32; PUBLIC],
}

impl Default for Row {
	fn default() -> Self {
		Self {
			free: [0; at::FREE],
			public: [0; PUBLIC],
		}
	}
}

/// The entry that ends the transaction before `registers`.
pub fn end_of(registers: &Registers) -> Entry {
	Entry::End {
		spent: registers.spent,
		made: registers.made,
	}
}

/// The row of a part that began from `came`, whose last item left `last`, with
/// the run come to `after`: past the last transaction's end if `ends`, which is
/// on its list then. Its hashes are asked of `asked`. However wrong what it's
/// given, a row is made: it then doesn't hold.
pub fn part(
	(came, last, after): (&Ahead, &Registers, &Ahead),
	ends: bool,
	asked: &mut Compressions,
) -> Row {
	let mut w = [0; at::FREE];
	for (at, value) in fixed() {
		w[at] = value;
	}
	w[at::LAST..][..REGISTERS].copy_from_slice(&register_words(after.number, last));
	if ends {
		(w[at::ENDS], w[at::PUTS], w[at::PUTS + 1]) = (!0, ENTRY, last.count);
		let ([block, _], _) = end_of(last).blocks();
		w[at::END] = block[0];
		w[at::TOTALS..][..8].copy_from_slice(&block[4..12]);
	}
	(w[at::BEGINS + 1], w[at::LISTED + 1]) = (came.registers.count, after.registers.count);
	let mut public = [0; PUBLIC];
	for (which, (laid, ahead)) in [
		((at::CAME, at::BEGIN_CVS, at::BEGIN), came),
		((at::AFTER, at::END_CVS, at::SAID), after),
	]
	.into_iter()
	.enumerate()
	{
		let hash = put(&mut w, laid, ahead, asked);
		public[8 * which..][..8].copy_from_slice(&hash);
	}
	Row { free: w, public }
}

/// Into `out`, the row's table, of the circuit `circuit` is: one row.
pub fn rows(row: &Row, circuit: &Circuit, out: &mut [u32]) {
	assert!(out.len() == 1 << circuit.log_cols, "rows of another number");
	let mut concrete = Concrete::new(out, &row.free, &[], &[], &row.public);
	self::row(&mut concrete, &mut Silent);
	concrete.finish();
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::circuit::{Table, balanced};
	use crate::compression;
	use crate::list::List;
	use crate::network::DEV;
	use crate::test_support::{FuzzRng, allocations_during};
	use crate::transaction::output;
	use std::sync::OnceLock;

	/// The row's circuit, the hashing's, the list's, and that of a table that
	/// stands for the items.
	fn circuits() -> &'static [Circuit; 4] {
		static MADE: OnceLock<[Circuit; 4]> = OnceLock::new();
		MADE.get_or_init(|| {
			[
				circuit(),
				compression::circuit(),
				list::circuit(),
				items_ends(),
			]
		})
	}

	/// A table whose one row receives the logic's first registers and sends its
	/// last, as the items do.
	fn items_ends() -> Circuit {
		let mut symbolic = Symbolic::new();
		let words: Vec<_> = (0..2 * (1 + REGISTERS)).map(|_| symbolic.free()).collect();
		let mut bus = Gathered::default();
		bus.receive(&registers(&words, 0, 1));
		bus.send(&registers(&words, 1 + REGISTERS, 2 + REGISTERS));
		bus.put(&mut symbolic);
		symbolic.finish(0, 0)
	}

	const A: [u8; 32] = *b"one key, its halves not the same";

	/// A run that has come some way, between two transactions.
	fn came() -> Ahead {
		let begun = Ahead::begin(300, (1 << 32) + 5);
		Ahead {
			number: 11,
			registers: begun.registers.between(9),
			list: std::array::from_fn(|at| at as u8 + 1),
		}
	}

	/// The registers after `came()`: with a transaction on its way; and with it
	/// whole.
	fn lasts() -> [Registers; 2] {
		let mut open = came().registers;
		open.head(&DEV, &[7; 32]).unwrap();
		open.signer(&A).unwrap();
		open.output(&output(&A, 5, &[1; 16])).unwrap();
		(open.spent, open.count) = ((1 << 100) + 6, 12);
		let whole = Registers {
			id: open.body,
			..open
		};
		[open, whole]
	}

	/// A part after `came()` whose last item left `last`, with one block more on
	/// its list for each item: its row, the hashes and the list.
	struct Part {
		came: Ahead,
		last: (u32, Registers),
		after: Ahead,
		row: Row,
		asked: Compressions,
		list: List,
	}

	fn parted(came: Ahead, last: Registers, ends: bool) -> Part {
		let mut asked = Compressions::with_room(16);
		let mut list = List::with_room(4);
		list.clear_from(came.registers.count, &came.list);
		for _ in came.registers.count..last.count {
			list.push(&Entry::Made { coin: [5; 32] }, &mut asked);
		}
		let mut after = Ahead {
			number: 14,
			registers: last,
			list: *list.hash(),
		};
		if ends {
			list.push(&end_of(&last), &mut asked);
			after.registers = last.between(list.count());
			after.list = *list.hash();
		}
		let row = part((&came, &last, &after), ends, &mut asked);
		Part {
			came,
			last: (14, last),
			after,
			row,
			asked,
			list,
		}
	}

	fn table<'a>(circuit: &'a Circuit, words: &'a [u32], public: &'a [u32]) -> Table<'a> {
		Table {
			circuit,
			words,
			program: &[],
			public,
		}
	}

	fn made(row: &Row) -> Vec<u32> {
		let mut words = vec![0; 1 << circuits()[0].log_cols];
		rows(row, &circuits()[0], &mut words);
		words
	}

	impl Part {
		/// Whether the row holds, and is balanced with the hashes asked, the list
		/// and the items, whose blocks but the end are said by nobody here.
		fn holds(&self) -> bool {
			let [own, hashing, listing, items] = circuits();
			let words = made(&self.row);
			let mut done = vec![0; (1 << hashing.log_cols) << self.asked.log_rows()];
			self.asked.rows(hashing, &mut done);
			let mut listed = vec![0; (1 << listing.log_cols) << self.list.log_rows()];
			self.list.rows(listing, &mut listed);
			let mut ends = vec![LOGIC];
			ends.extend(register_words(self.came.number, &self.came.registers));
			ends.push(LOGIC);
			ends.extend(register_words(self.last.0, &self.last.1));
			ends.resize(1 << items.log_cols, 0);
			let tables = [
				table(own, &words, &self.row.public),
				table(hashing, &done, &[]),
				table(listing, &listed, &[]),
				table(items, &ends, &[]),
			];
			if tables[0].broken().is_some() {
				return false;
			}
			if self.last.1.count == self.came.registers.count {
				return balanced(&tables);
			}
			// The items' own blocks are received and sent by none here: so all but
			// those is to be the same.
			let (mut sent, mut received) = (Vec::new(), Vec::new());
			for table in &tables {
				let (sends, receives) = table.traffic();
				sent.extend(sends);
				received.extend(receives);
			}
			sent.extend((self.came.registers.count..self.last.1.count).map(|count| {
				let ([block, _], _) = Entry::Made { coin: [5; 32] }.blocks();
				let parts = block.as_chunks::<4>().0;
				let element = |words: &[u32]| {
					let whole = words.iter().rev();
					F(whole.fold(0, |whole, word| whole << 32 | u128::from(*word)))
				};
				std::iter::once(element(&[ENTRY, count]))
					.chain(parts.iter().map(|part| element(part)))
					.collect()
			}));
			let key = |list: &Vec<F>| list.iter().map(|e| e.0).collect::<Vec<_>>();
			sent.sort_by_key(key);
			received.sort_by_key(key);
			sent == received
		}
	}

	fn stated(part: &Part) -> [u32; PUBLIC] {
		let hashes = [part.came.hash(), part.after.hash()];
		let words = hashes.each_ref().map(words_of);
		std::array::from_fn(|at| words[at / 8][at % 8])
	}

	#[test]
	fn its_hash_is_of_its_words() {
		// Each thing is in it, in a domain of its own.
		let ahead = came();
		let words = ahead.words();
		assert_eq!(words[..REGISTERS], register_words(11, &ahead.registers));
		assert_eq!(words[REGISTERS..LISTED], [0, 0]);
		assert_eq!(words[LISTED..], words_of(&ahead.list));
		assert_eq!(words[COUNT], 9);
		let bytes: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
		assert_eq!(ahead.hash(), domain::hash(Domain::Ahead, &[&bytes]));
		assert_ne!(ahead.hash(), domain::hash(Domain::Within, &[&bytes]));
		let edits: [fn(&mut Ahead); 7] = [
			|it| it.number += 1,
			|it| it.registers.count += 1,
			|it| it.registers.height += 1,
			|it| it.registers.first += 1,
			|it| it.registers.spent += 1,
			|it| it.registers.last = Last::Head,
			|it| it.list[31] ^= 1,
		];
		for edit in edits {
			let mut other = ahead;
			edit(&mut other);
			assert_ne!(other.hash(), ahead.hash());
		}
	}

	#[test]
	fn whether_a_transaction_is_on_its_way() {
		assert!(Ahead::begin(3, 4).is_between() && came().is_between());
		for last in lasts() {
			let on_its_way = Ahead {
				registers: last,
				..came()
			};
			assert!(!on_its_way.is_between());
		}
		// Nor with anything spent or made that no end has said.
		let mut left = came();
		left.registers.spent = 1;
		assert!(!left.is_between());
	}

	#[test]
	fn the_circuit() {
		let circuit = &circuits()[0];
		assert_eq!((circuit.log_cols, circuit.program_cols), (8, 0));
		let lens = |lists: &[Vec<Sum>]| lists.iter().map(Vec::len).collect::<Vec<_>>();
		assert_eq!(lens(&circuit.sends), [9, 9, 9, 9, 12, 5, 3, 9, 9, 9, 9]);
		assert_eq!(lens(&circuit.receives), [12, 3, 5]);
		assert_eq!((circuit.public_words, circuit.public_sends.len()), (16, 1));
		assert!(circuit.muls.is_empty());
	}

	#[test]
	fn a_part_that_ends_a_transaction() {
		// It states how far the run had come and has, between transactions: with
		// the last one's end on the list, and nothing left of it but how many
		// items there were and the block it's as if in.
		let [_, whole] = lasts();
		let part = parted(came(), whole, true);
		assert_eq!(part.asked.len(), ASKS + 4);
		assert_eq!(part.row.public, stated(&part));
		assert!(part.holds());
		assert!(part.after.is_between());
		let expected = Registers {
			count: 13,
			..Registers::ahead(300, (1 << 32) + 5)
		};
		assert_eq!(part.after.registers, expected);
		let ended = Entry::End {
			spent: (1 << 100) + 6,
			made: 5,
		};
		let list = (0..3).fold(came().list, |list, _| {
			list::with(&list, &Entry::Made { coin: [5; 32] })
		});
		assert_eq!(part.after.list, list::with(&list, &ended));
	}

	#[test]
	fn a_part_within_a_transaction() {
		// Its registers are as the last item left them, and nothing's put on the
		// list. One that isn't whole can't be said to end.
		for last in lasts() {
			let part = parted(came(), last, false);
			assert_eq!(part.row.public, stated(&part));
			assert!(part.holds());
			assert_eq!(part.after.registers, last);
		}
		let [open, whole] = lasts();
		assert!(!parted(came(), open, true).holds());
		let bound = Registers {
			last: Last::Covered,
			..whole
		};
		assert!(parted(came(), bound, false).holds());
		assert!(!parted(came(), bound, true).holds());
	}

	#[test]
	fn a_part_of_nothing() {
		// From within a transaction or between two, to the same.
		for from in [came().registers, lasts()[0]] {
			let came = Ahead {
				registers: from,
				number: 14,
				..came()
			};
			let part = parted(came, from, false);
			assert!(part.holds());
			assert_eq!(part.row.public[..8], part.row.public[8..]);
		}
	}

	#[test]
	fn nothing_of_the_row_can_be_changed() {
		// A bit of any word the prover gives, changed: the row doesn't hold, or
		// what it says isn't what it was.
		let mut rng = FuzzRng::new(63);
		let [open, whole] = lasts();
		for (last, ends) in [(open, false), (whole, false), (whole, true)] {
			let part = parted(came(), last, ends);
			let words = made(&part.row);
			let own = &circuits()[0];
			let before = table(own, &words, &part.row.public);
			assert_eq!(before.broken(), None);
			let before = before.traffic();
			for word in 0..at::FREE {
				for _ in 0..3 {
					let mut row = part.row;
					row.free[word] ^= 1 << rng.below(32);
					let words = made(&row);
					let table = table(own, &words, &row.public);
					let held = table.broken().is_none();
					assert!(!held || table.traffic() != before, "{ends} word {word}");
				}
			}
			// Those that follow from its registers are the row's own to hold: what
			// it puts on the list, and at which number; and the numbers that the
			// list goes from and to. Others would be believed.
			let follow = [at::BEGINS, at::BEGINS + 1, at::LISTED, at::LISTED + 1];
			let follow = follow.into_iter().chain(at::PUTS..at::PUTS + 2);
			for word in follow.chain([at::END]).chain(at::TOTALS..at::TOTALS + 8) {
				for bit in [0, 7, 31] {
					let mut row = part.row;
					row.free[word] ^= 1 << bit;
					let words = made(&row);
					let table = table(own, &words, &row.public);
					assert!(table.broken().is_some(), "{ends} word {word}");
				}
			}
			// Nor said to end where it doesn't, or not to where it does.
			let mut row = part.row;
			row.free[at::ENDS] ^= !0;
			let words = made(&row);
			assert!(table(own, &words, &row.public).broken().is_some());
			// Nor stating anything else.
			for at in [0, 7, 8, 15] {
				let mut other = parted(came(), last, ends);
				other.row.public[at] ^= 1;
				assert!(!other.holds());
			}
		}
	}

	#[test]
	fn a_transaction_ends_or_it_doesnt() {
		// Said to end in some of the mask's bits alone, with all that follows from
		// it made of those bits: no such row holds, whatever it would say.
		let [_, whole] = lasts();
		let part = parted(came(), whole, true);
		for bits in [1, 1 << 31, 0xffff, !1, ENTRY, !ENTRY, list::kind::END] {
			let mut row = part.row;
			row.free[at::ENDS] = bits;
			let ended = [ENTRY, part.last.1.count].map(|word| word & bits);
			row.free[at::PUTS..][..2].copy_from_slice(&ended);
			row.free[at::END] = list::kind::END & bits;
			for word in &mut row.free[at::TOTALS..][..8] {
				*word &= bits;
			}
			for word in 0..REGISTERS {
				let last = row.free[at::LAST + word];
				let after = &mut row.free[at::AFTER + word];
				*after = match word {
					COUNT => last + (bits & 1),
					reg::LAST => (last & !bits) | (code(Last::Output) & bits),
					_ if is_kept(word) => last,
					_ => last & !bits,
				};
			}
			let words = made(&row);
			let table = table(&circuits()[0], &words, &row.public);
			assert!(table.broken().is_some(), "{bits:x}");
		}
	}

	#[test]
	fn what_a_transactions_end_leaves_is_nothing_of_it() {
		// Each word of how far the run has come, after an end, as if it were
		// other than it is, with the hash made of it: so only the row's own rule
		// can tell.
		let [_, whole] = lasts();
		let part = parted(came(), whole, true);
		let holds = |after: &Ahead| {
			let mut asked = Compressions::with_room(ASKS);
			let row = self::part((&part.came, &part.last.1, after), true, &mut asked);
			let words = made(&row);
			table(&circuits()[0], &words, &row.public)
				.broken()
				.is_none()
		};
		assert!(holds(&part.after));
		let edits: [fn(&mut Registers); 11] = [
			|it| it.id = [1; 32],
			|it| it.body = [1; 32],
			|it| it.key = [1; 32],
			|it| it.below = 1,
			|it| it.last = Last::Signer,
			|it| it.first += 1,
			|it| it.next = 1,
			|it| it.spent = 1,
			|it| it.made = 1 << 127,
			|it| it.height -= 1,
			|it| it.count -= 1,
		];
		for (at, edit) in edits.iter().enumerate() {
			let mut after = part.after;
			edit(&mut after.registers);
			assert!(!holds(&after), "edit {at}");
		}
	}

	#[test]
	fn nothing_allocates() {
		let [_, whole] = lasts();
		let of = parted(came(), whole, true);
		let mut asked = Compressions::with_room(ASKS);
		let mut words = vec![0; 1 << circuits()[0].log_cols];
		let during = allocations_during(|| {
			let row = part((&of.came, &of.last.1, &of.after), true, &mut asked);
			rows(&row, &circuits()[0], &mut words);
		});
		assert_eq!(during, 0);
	}
}
