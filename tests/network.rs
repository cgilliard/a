//! Three real nodes that mine and pay one another, on the dev network
//! (`src/dev.rs`), while the ways between them are cut and the nodes killed: in
//! the end they have to be of one mind. The load test (`docs/load-test.md`)
//! plays a node's peers from a log, so it knows only what we taught it, and a
//! mistake that's in both wouldn't show there. Here there's nothing but nodes.
//!
//! Each is its own process, with its own wallet, and is used as an operator
//! uses it: by its prompt. What they send one another goes through the test,
//! which loses a packet in a hundred, and all of them where a way is cut.
//!
//! 1. **Together,** they pay one another. The first is the quickest to mine, the
//!    third the slowest.
//! 2. **Apart:** each in turn is cut off from the other two. Both sides mine and
//!    pay. Then the way's back, and the side with less work has to undo its
//!    blocks, and put what they paid into new ones. The first, when it's alone,
//!    would have the most work: so it's killed there until the others have more.
//! 3. **Killed,** at any moment, whatever they're at, and started again.
//! 4. **At the end** they have the same tip, and nothing waits to be mined. Every
//!    payment is in the same block for who sent it and who got it, or for
//!    neither: and that only if who sent it has undone blocks since, as what it
//!    spent may have been made in one of them. The three wallets together have
//!    every coin there is, to the unit. And a new node that knows nothing takes
//!    the same chain from one of them.
//!
//! Beside that, one with a longer chain meets one whose other peers answer nothing, as
//! many as anybody can connect.
//!
//! Blocks aren't proven (`--no-proofs`): three that prove at once need more
//! memory than most machines have. `tests/channels.rs` has nodes that do.
//!
//! Slow, so ignored; CI has a job for it. To run it:
//!
//! ```text
//! cargo test --release --features dev --test network -- --ignored --nocapture
//! ```
//!
//! `TABMINER_NETWORK_SEED` says when what happens and to whom; it's printed, so a
//! run that fails can be had again, as far as nodes do the same twice.
//! `TABMINER_NETWORK_PORT` is the first of the four ports the nodes listen on, at
//! 127.0.0.1: 62086 if not set; and those of the second test are 10 and 11 above it. `TABMINER_NETWORK_MINUTES` is how long it may
//! take: 15 if not set.

mod nodes;

use nodes::{Node, TestDir, setting};
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Write};
use std::net::{Ipv4Addr, SocketAddr, SocketAddrV4, UdpSocket};
use std::process::ChildStdin;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::mpsc::{Receiver, RecvTimeoutError, channel};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use tabminer::coins::{COIN, new_coins};
use tabminer::console::{coins, units};
use tabminer::packet::{self, Header, MAX_PACKET_SIZE, Type};

const NAMES: [&str; 3] = ["first", "second", "third"];
/// How soon after the last block each mines the next: so they don't all mine the
/// same height, and the first is always ahead.
const EVERY: [&str; 3] = ["1s", "2s", "3s"];
/// How many blocks a node makes alone before it meets the others again.
const ALONE: u32 = 3;
/// How many times a node is killed at any moment.
const KILLED: u32 = 10;
/// One packet in this many is lost.
const LOST: u64 = 100;
const PASSWORD: &str = "a password";

fn report(what: &str, value: impl std::fmt::Display) {
	println!("NETWORK {what}: {value}");
}

/// Numbers that look drawn, the same from the same seed (splitmix64).
struct Dice(u64);

impl Dice {
	fn roll(&mut self) -> u64 {
		self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
		let mut z = self.0;
		z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
		z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
		z ^ (z >> 31)
	}

	fn below(&mut self, n: u64) -> u64 {
		self.roll() % n
	}
}

// ---- The ways between them.

/// The way between two nodes: what either sends to its end comes out of the other's.
struct Way {
	/// Which two, and the end each of them knows the other by.
	of: [usize; 2],
	ends: [SocketAddr; 2],
	open: Arc<AtomicBool>,
}

/// All of them, until it's dropped.
struct Ways {
	all: Vec<Way>,
	stop: Arc<AtomicBool>,
	carriers: Vec<JoinHandle<()>>,
}

impl Ways {
	fn new(nodes: &[SocketAddr; 3], dice: &mut Dice) -> Self {
		let stop = Arc::new(AtomicBool::new(false));
		let (mut all, mut carriers) = (Vec::new(), Vec::new());
		for of in [[0, 1], [0, 2], [1, 2]] {
			let sockets = [(); 2].map(|()| UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap());
			let open = Arc::new(AtomicBool::new(true));
			for (from, to) in [(0, 1), (1, 0)] {
				let carrier = Carrier {
					inlet: sockets[from].try_clone().unwrap(),
					outlet: sockets[to].try_clone().unwrap(),
					between: [nodes[of[from]], nodes[of[to]]],
					open: open.clone(),
					stop: stop.clone(),
					dice: Dice(dice.roll()),
				};
				carriers.push(thread::spawn(|| carrier.run()));
			}
			let ends = sockets.map(|socket| socket.local_addr().unwrap());
			all.push(Way { of, ends, open });
		}
		Self {
			all,
			stop,
			carriers,
		}
	}

	/// What node `n` knows the others by.
	fn peers(&self, n: usize) -> impl Iterator<Item = SocketAddr> {
		let ends = self
			.all
			.iter()
			.flat_map(|way| way.of.into_iter().zip(way.ends));
		ends.filter(move |(of, _)| *of == n).map(|(_, end)| end)
	}

	/// Cuts node `n` off from the others, or lets it meet them again.
	fn set(&self, n: usize, open: bool) {
		for way in self.all.iter().filter(|way| way.of.contains(&n)) {
			way.open.store(open, Relaxed);
		}
	}
}

impl Drop for Ways {
	fn drop(&mut self) {
		self.stop.store(true, Relaxed);
		for carrier in self.carriers.drain(..) {
			let _ = carrier.join();
		}
	}
}

/// What carries packets one way.
struct Carrier {
	inlet: UdpSocket,
	outlet: UdpSocket,
	/// Whose it takes, and whom it gives them to.
	between: [SocketAddr; 2],
	open: Arc<AtomicBool>,
	stop: Arc<AtomicBool>,
	dice: Dice,
}

impl Carrier {
	fn run(mut self) {
		let wait = Some(Duration::from_millis(50));
		self.inlet.set_read_timeout(wait).unwrap();
		let mut packet = [0; MAX_PACKET_SIZE + 1];
		while !self.stop.load(Relaxed) {
			// (An error is nothing come, or that whoever it gave to last isn't there.)
			let Ok((len, from)) = self.inlet.recv_from(&mut packet) else {
				continue;
			};
			let lost = self.dice.below(LOST) == 0;
			if from == self.between[0] && self.open.load(Relaxed) && !lost {
				let _ = self.outlet.send_to(&packet[..len], self.between[1]);
			}
		}
	}
}

// ---- A node, by its prompt.

struct Typed {
	node: Node,
	stdin: ChildStdin,
	said: Receiver<String>,
	/// How many times it was asked something.
	asked: u32,
}

impl Typed {
	fn start(name: &'static str, dir: &TestDir, args: &[String]) -> Self {
		let mut node = Node::typed(name, dir.path().join(name), args);
		let stdin = node.child.stdin.take().unwrap();
		let stdout = BufReader::new(node.child.stdout.take().unwrap());
		let (say, said) = channel();
		// (It ends when the node does.)
		thread::spawn(move || {
			for line in stdout.lines().map_while(Result::ok) {
				if say.send(line).is_err() {
					return;
				}
			}
		});
		Self {
			node,
			stdin,
			said,
			asked: 0,
		}
	}

	/// What it says to `lines`, typed one after another.
	fn ask(&mut self, lines: &[&str], deadline: Instant) -> Vec<String> {
		// What it says to a command there isn't is the end of it.
		self.asked += 1;
		let last = format!("end-{}", self.asked);
		let typed = format!("{}\n{last}\n", lines.join("\n"));
		if self.stdin.write_all(typed.as_bytes()).is_err() {
			self.node.fail("it takes nothing more that's typed");
		}
		let end = format!("There's no command '{last}': 'help' says what there are");
		let mut all = Vec::new();
		loop {
			let left = deadline.saturating_duration_since(Instant::now());
			match self.said.recv_timeout(left) {
				Ok(line) if line == end => return all,
				Ok(line) => all.push(line),
				Err(RecvTimeoutError::Timeout) => self
					.node
					.fail(&format!("no answer to {lines:?}, but {all:?}")),
				Err(RecvTimeoutError::Disconnected) => {
					self.node.fail(&format!("it stopped, asked {lines:?}"))
				}
			}
		}
	}
}

/// What a node's tip is, and how many transactions wait in its pool.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Status {
	height: u32,
	id: String,
	waiting: u32,
}

/// A payment, by its number, which is its memo.
struct Payment {
	from: usize,
	to: usize,
	units: u64,
	/// Made by a node that was apart from the others.
	apart: bool,
	/// How many blocks its sender had undone before it.
	undone: u32,
}

/// Where a payment is, as its sender or its receiver has it.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Row {
	number: u32,
	units: u64,
	stage: String,
}

// ---- The network.

struct Network {
	/// Those that run.
	nodes: [Option<Typed>; 3],
	at: [SocketAddr; 3],
	addresses: Vec<String>,
	payments: Vec<Payment>,
	mines: bool,
	ways: Ways,
	dice: Dice,
	deadline: Instant,
	/// Removed once they've stopped.
	dir: TestDir,
}

impl Drop for Network {
	fn drop(&mut self) {
		if thread::panicking() {
			for typed in self.nodes.iter().flatten() {
				println!("{}'s log, but its settings:", typed.node.name);
				let log = typed.node.log();
				for line in log.iter().filter(|line| !line.contains(":  ")) {
					println!("{line}");
				}
			}
		}
	}
}

impl Network {
	fn start(&mut self, n: usize) {
		let args = ["--network", "dev", "--no-proofs", "--max-addresses", "1"];
		let mut args: Vec<String> = args.map(String::from).into();
		let password = self.dir.path().join("password");
		args.extend(["--password-file".into(), password.display().to_string()]);
		args.extend(["--listener".into(), self.at[n].to_string()]);
		for peer in self.ways.peers(n) {
			args.extend(["--peer".into(), peer.to_string()]);
		}
		match self.mines {
			true => args.extend(["--debug-block-every", EVERY[n]].map(String::from)),
			false => args.push("--no-mine".into()),
		}
		self.nodes[n] = Some(Typed::start(NAMES[n], &self.dir, &args));
	}

	/// Kills node `n`, whatever it's at.
	fn kill(&mut self, n: usize) {
		let mut typed = self.nodes[n].take().expect("one that runs");
		if let Some(status) = typed.node.child.try_wait().unwrap() {
			typed.node.fail(&format!("it stopped by itself ({status})"));
		}
	}

	fn ask(&mut self, n: usize, lines: &[&str]) -> Vec<String> {
		let typed = self.nodes[n].as_mut().expect("one that runs");
		typed.ask(lines, self.deadline)
	}

	fn status(&mut self, n: usize) -> Status {
		let said = self.ask(n, &["status"]);
		read_status(&said).unwrap_or_else(|| panic!("{}: {said:?}", NAMES[n]))
	}

	/// Asks those that run for their status until it's as it's to be.
	fn until(
		&mut self,
		what: &str,
		is: impl Fn(&[Option<Status>; 3]) -> bool,
	) -> [Option<Status>; 3] {
		loop {
			let all = [0, 1, 2].map(|n| self.nodes[n].is_some().then(|| self.status(n)));
			if is(&all) {
				return all;
			}
			assert!(
				Instant::now() < self.deadline,
				"too long until {what}: {all:?}"
			);
			thread::sleep(Duration::from_millis(100));
		}
	}

	/// Waits until those that run have the same tip: its height.
	fn agree(&mut self, what: &str) -> u32 {
		let all = self.until(what, |all| {
			let mut tips = all.iter().flatten().map(|status| &status.id);
			let first = tips.next();
			tips.all(|tip| Some(tip) == first)
		});
		all.iter().flatten().next().expect("one that runs").height
	}

	/// Node `from` pays another one a little. Whether it had what it takes.
	fn pays(&mut self, from: usize, apart: bool) -> bool {
		let to = (from + 1 + self.dice.below(2) as usize) % 3;
		let units = COIN + self.dice.below(COIN);
		let (amount, address) = (coins(units), self.addresses[to].clone());
		let memo = self.payments.len() + 1;
		let send = format!("send {amount} {address} {memo}");
		let said = self.ask(from, &[&send, "y", PASSWORD]);
		let sent = said.iter().any(|line| line.starts_with("Sent, as row "));
		if sent {
			let undone = self.undid(from);
			self.payments.push(Payment {
				from,
				to,
				units,
				apart,
				undone,
			});
		}
		sent
	}

	/// Node `n` is cut off from the other two, and meets them again. How many blocks it
	/// undid then.
	fn apart(&mut self, n: usize) -> u32 {
		let others = [(n + 1) % 3, (n + 2) % 3];
		let met = self.agree("they agree, before one's cut off");
		let undid = self.undid(n);
		self.ways.set(n, false);
		let began = Instant::now();
		let mut all = self.until("it mined alone", |_| true);
		while all[n].as_ref().unwrap().height < met + ALONE + 1 {
			for from in [n, others[0], others[1]] {
				self.pays(from, true);
			}
			all = self.until("it mined alone", |_| true);
		}
		let mut alone = all[n].clone().unwrap();
		if n == 0 {
			// It's the quickest: only so do the others get ahead.
			alone = self.status(n);
			self.kill(n);
		}
		let most = |all: &[Option<Status>; 3]| {
			let others = others.map(|n| all[n].as_ref().map_or(0, |status| status.height));
			others.into_iter().min().unwrap()
		};
		// (By two more than it has: it may mine another until they've met.)
		self.until("the others have more work", |all| {
			let height = all[n].as_ref().map_or(alone.height, |status| status.height);
			most(all) > height + 2
		});
		self.ways.set(n, true);
		if n == 0 {
			// (It meets them as it starts, before it mines past them again.)
			self.start(n);
		}
		let (apart, again) = (began.elapsed(), Instant::now());
		self.agree("they agree, once one's back");
		let undone = self.undid(n) - undid;
		let name = NAMES[n];
		report(&format!("the {name} was apart for, in s"), apart.as_secs());
		report(
			"and they agreed again after, in s",
			again.elapsed().as_secs(),
		);
		report("with so many blocks undone", undone);
		undone
	}

	/// How many blocks node `n` has undone so far, by its log.
	fn undid(&self, n: usize) -> u32 {
		let node = &self.nodes[n].as_ref().expect("one that runs").node;
		let log = node.log();
		let undid = log.iter().filter_map(|line| {
			let (_, rest) = line.split_once("Undid ")?;
			rest.split(' ').next()?.parse::<u32>().ok()
		});
		undid.sum()
	}

	/// What node `n` has of each payment: as its sender, and as its receiver.
	fn rows(&mut self, n: usize) -> BTreeMap<(usize, bool), Row> {
		let mut rows = BTreeMap::new();
		// (Numbers are left out: those of what was got in blocks that were undone.)
		let list = self.ask(n, &["txs all"]);
		let numbers = list
			.iter()
			.filter_map(|line| line.split(' ').next()?.parse::<u32>().ok());
		for number in numbers {
			let said = self.ask(n, &[&format!("txs {number}")]);
			if let Some((memo, sent, row)) = read_row(number, &said[0]) {
				let before = rows.insert((memo, sent), row);
				assert!(before.is_none(), "{}: {said:?}", NAMES[n]);
			}
		}
		rows
	}
}

/// What `status` says: "Block 12 <id>", and "The pool holds 3 transactions, ...".
fn read_status(said: &[String]) -> Option<Status> {
	let mut tip = said.first()?.strip_prefix("Block ")?.split([' ', ',']);
	let pool = said
		.iter()
		.find_map(|line| line.strip_prefix("The pool holds "))?;
	Some(Status {
		height: tip.next()?.parse().ok()?,
		id: tip.next()?.to_string(),
		waiting: pool.split(' ').next()?.parse().ok()?,
	})
}

/// A payment's row: "Row 3: sent 1.5 to <address>, fee 0.01, memo 7, in block 12", or
/// "received 1.5 at address 0, memo 7, in block 12": its memo, and whether it was sent.
/// None if it's a reward.
fn read_row(number: u32, line: &str) -> Option<(usize, bool, Row)> {
	let (_, row) = line.split_once(": ")?;
	let (kind, rest) = row.split_once(' ')?;
	let (amount, _) = rest.split_once(' ')?;
	let (_, rest) = rest.split_once(", memo ")?;
	let (memo, stage) = rest.split_once(", ")?;
	let memo = memo.parse().ok()?;
	let row = Row {
		number,
		units: units(amount)?,
		stage: stage.to_string(),
	};
	(memo > 0).then_some((memo, kind == "sent", row))
}

#[test]
#[ignore = "slow: has its own CI job"]
fn three_nodes_that_are_cut_off_and_killed_agree() {
	let began = Instant::now();
	let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
	let seed = setting("TABMINER_NETWORK_SEED", now.as_secs());
	report("seed", seed);
	let minutes = setting("TABMINER_NETWORK_MINUTES", 15);
	let deadline = began + Duration::from_secs(60 * minutes);
	let port = setting("TABMINER_NETWORK_PORT", 62_086);
	let at = |n: u64| SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::LOCALHOST, (port + n) as u16));
	let mut dice = Dice(seed);
	let dir = TestDir::new("network");
	std::fs::create_dir_all(dir.path()).unwrap();
	std::fs::write(dir.path().join("password"), format!("{PASSWORD}\n")).unwrap();
	let nodes = [at(0), at(1), at(2)];
	let mut network = Network {
		nodes: [None, None, None],
		at: nodes,
		addresses: Vec::new(),
		payments: Vec::new(),
		mines: true,
		ways: Ways::new(&nodes, &mut dice),
		dice,
		deadline,
		dir,
	};

	// Together. The first has the rewards: the others are paid by it, until they can too.
	for n in 0..3 {
		network.start(n);
	}
	for n in 0..3 {
		let said = network.ask(n, &["address"]);
		// (After what it says as it starts.)
		let address = said.last().unwrap();
		assert!(address.starts_with("tab1"), "{said:?}");
		network.addresses.push(address.clone());
	}
	network.agree("they agree at first");
	let mut paid = [0; 3];
	while paid.iter().any(|paid| *paid < 4) {
		for (n, paid) in paid.iter_mut().enumerate() {
			*paid += u32::from(network.pays(n, false));
		}
	}
	report("ready in s", began.elapsed().as_secs());

	// Apart.
	for n in [2, 1, 0] {
		let undone = network.apart(n);
		assert!(undone >= ALONE, "the {} undid {undone}", NAMES[n]);
	}

	// Killed.
	let killing = Instant::now();
	for _ in 0..KILLED {
		let n = network.dice.below(3) as usize;
		network.pays(n, false);
		thread::sleep(Duration::from_millis(network.dice.below(1_500)));
		network.kill(n);
		thread::sleep(Duration::from_millis(network.dice.below(1_500)));
		network.start(n);
	}
	network.agree("they agree, after the last was killed");
	report("killed ten times in s", killing.elapsed().as_secs());

	// The end: what waits is mined, and nobody mines any more.
	network.until("nothing waits to be mined", |all| {
		let mut all = all.iter().flatten();
		let first = all.next().unwrap();
		first.waiting == 0 && all.all(|status| status == first)
	});
	network.mines = false;
	for n in 0..3 {
		network.kill(n);
	}
	for n in 0..3 {
		network.start(n);
	}
	let height = network.agree("they agree at the end");

	// Every coin there is, is somebody's.
	let all: u64 = (0..3)
		.map(|n| {
			let said = network.ask(n, &["balance"]);
			let held = said.iter().filter_map(|line| {
				let (what, amount) = line.split_once(' ')?;
				["spendable", "locked"].contains(&what).then_some(())?;
				units(amount.split_whitespace().next()?)
			});
			held.sum::<u64>()
		})
		.sum();
	let made: u64 = (0..=height).map(|height| new_coins(height).unwrap()).sum();
	assert_eq!(coins(all), coins(made));

	// Every payment is the same for both.
	let rows = [0, 1, 2].map(|n| network.rows(n));
	let (mut mined, mut dropped) = ([0, 0], [0, 0]);
	let payments = std::mem::take(&mut network.payments);
	for (number, payment) in (1..).zip(&payments) {
		let sent = &rows[payment.from][&(number, true)];
		let got = rows[payment.to].get(&(number, false));
		assert_eq!(sent.units, payment.units, "payment {number}");
		if sent.stage.starts_with("in block ") {
			let got = got.map(|got| (got.units, &got.stage));
			assert_eq!(got, Some((sent.units, &sent.stage)), "payment {number}");
			mined[usize::from(payment.apart)] += 1;
		} else {
			// (What it spent was made in a block that's undone: nothing else lets one go.)
			if network.undid(payment.from) == payment.undone {
				let said = network.ask(payment.from, &[&format!("txs {}", sent.number)]);
				panic!("payment {number} of the {}: {said:?}", NAMES[payment.from]);
			}
			assert!(
				got.is_none_or(|got| !got.stage.starts_with("in block")),
				"{got:?}"
			);
			dropped[usize::from(payment.apart)] += 1;
		}
	}
	report("blocks", height);
	report("payments made together, mined", mined[0]);
	report("payments made apart, mined", mined[1]);
	report(
		"payments made together, of coins that were undone",
		dropped[0],
	);
	report("payments made apart, of coins that were undone", dropped[1]);
	assert!(mined[1] > dropped[1]);

	// A new one has it all from one of them.
	let tip = network.status(0);
	let mut args = [
		"--network",
		"dev",
		"--no-proofs",
		"--no-mine",
		"--no-wallet",
	]
	.map(String::from)
	.to_vec();
	args.extend(["--listener".into(), at(3).to_string()]);
	args.extend(["--peer".into(), at(0).to_string()]);
	let mut new = Typed::start("new", &network.dir, &args);
	while read_status(&new.ask(&["status"], deadline)).as_ref() != Some(&tip) {
		if Instant::now() > deadline {
			new.node.fail(&format!("it didn't come to {tip:?}"));
		}
		thread::sleep(Duration::from_millis(100));
	}

	// Nobody was banned for any of it, nor failed.
	let nodes = network.nodes.iter().flatten().chain([&new]);
	for node in nodes.map(|typed| &typed.node) {
		for wrong in ["Banned ", "panicked"] {
			assert_eq!(node.line(wrong), None, "{}", node.name);
		}
	}
	report("in all, in s", began.elapsed().as_secs());
}

// ---- Peers that answer nothing.

/// Peers of a node that do no more than stay connected, until it's dropped: they answer
/// its `PING`s, and nothing else.
struct Silent {
	stop: Arc<AtomicBool>,
	them: Option<JoinHandle<()>>,
}

impl Silent {
	/// So many, once all of them are connected to `node`, and it has told each what it
	/// follows: so each has its place there before whoever connects next.
	fn connect(count: usize, node: SocketAddr, deadline: Instant) -> Self {
		let mut them = Vec::new();
		for n in 0..count {
			let socket = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
			socket.connect(node).unwrap();
			let wait = Some(Duration::from_millis(200));
			socket.set_read_timeout(wait).unwrap();
			let ours = [n as u8 + 1; 16];
			let theirs = loop {
				assert!(Instant::now() < deadline, "peer {n} isn't connected");
				let _ = socket.send(&packet::hello(ours, [0; 16]));
				let mut bytes = [0; MAX_PACKET_SIZE + 1];
				let Ok(len) = socket.recv(&mut bytes) else {
					continue;
				};
				let hello = Header::parse(&bytes[..len]).unwrap();
				if hello.kind == Type::Hello && packet::hello_echo(&bytes[..len]) == Some(ours) {
					break hello.id;
				}
			};
			socket.send(&packet::hello(ours, theirs)).unwrap();
			them.push((socket, ours));
		}
		for (n, (socket, _)) in them.iter().enumerate() {
			loop {
				assert!(Instant::now() < deadline, "peer {n} isn't told anything");
				let mut bytes = [0; MAX_PACKET_SIZE + 1];
				let Ok(len) = socket.recv(&mut bytes) else {
					continue;
				};
				if Header::parse(&bytes[..len]).unwrap().kind == Type::Follows {
					break;
				}
			}
			socket.set_nonblocking(true).unwrap();
		}
		let stop = Arc::new(AtomicBool::new(false));
		let stopped = stop.clone();
		let them = thread::spawn(move || {
			let mut bytes = [0; MAX_PACKET_SIZE + 1];
			while !stopped.load(Relaxed) {
				for (socket, ours) in &them {
					while let Ok(len) = socket.recv(&mut bytes) {
						let kind = Header::parse(&bytes[..len]).map(|header| header.kind);
						if kind == Ok(Type::Ping) {
							let nonce = packet::nonce(&bytes[..len]).unwrap();
							let _ = socket.send(&packet::pong(*ours, nonce));
						}
					}
				}
				thread::sleep(Duration::from_millis(20));
			}
		});
		let them = Some(them);
		Self { stop, them }
	}
}

impl Drop for Silent {
	fn drop(&mut self) {
		self.stop.store(true, Relaxed);
		let _ = self.them.take().map(JoinHandle::join);
	}
}

/// More peers that answer nothing than a node asks at once for a thing, each connected
/// before the one that has a longer chain: it's taken all the same. (Until 2027-01-01 the
/// node never asked that one for its headers.)
#[test]
#[ignore = "slow: has its own CI job"]
fn silent_peers_dont_keep_a_node_from_a_longer_chain() {
	const SILENT: usize = 20;
	const BLOCKS: u32 = 12;
	let deadline = Instant::now() + Duration::from_secs(120);
	let port = setting("TABMINER_NETWORK_PORT", 62_086) + 10;
	let at = |n: u64| SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::LOCALHOST, (port + n) as u16));
	let dir = TestDir::new("silent");
	let args = |n: u64, more: &[&str]| -> Vec<String> {
		let listener = at(n).to_string();
		let all = [
			"--network",
			"dev",
			"--no-proofs",
			"--no-mine",
			"--no-wallet",
		];
		let its = ["--debug-fill-outputs", "1000", "--listener", &listener];
		let all = all.iter().chain(&its).chain(more);
		all.map(ToString::to_string).collect()
	};
	let most = SILENT.to_string() + "0";
	let alone = ["--max-outbound-peers", "0", "--max-peers", &most];
	let from_one = ["--max-inbound-per-ip", &most, "--max-inbound-per-16", &most];
	let alone = [&alone[..], &from_one[..]].concat();
	let mut node = Node::start("node", dir.path().join("node"), &args(0, &alone));
	node.wait("Server is ready!", deadline);
	let silent = Silent::connect(SILENT, at(0), deadline);
	let (blocks, to) = (BLOCKS.to_string(), at(0).to_string());
	let longer = ["--debug-fill-blocks", &blocks, "--peer", &to];
	let _longer = Node::start("longer", dir.path().join("longer"), &args(1, &longer));
	let (line, _) = node.wait(&format!("Took block {BLOCKS} "), deadline);
	report("beside silent peers", line);
	drop(silent);
}
