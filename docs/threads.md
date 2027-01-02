# Threads, and the node under load: design

Status, 2026-12-31: being built, in the [order below](#order-of-work); steps 1 to
7 are done. **[agreed]** marks what has been settled, **[proposed]** what is put
forward here and still needs a decision, **[built]** what's in the node. Once agreed,
it replaces "Threads" in [the protocol](protocol.md#threads).

## The goal

**[agreed]** The node is a server. Whatever it's busy with (a full block, a reorg,
a sync, a wallet reading the whole state), it goes on doing everything else:
serving blocks, files, leaves and the state, downloading, relaying transactions,
and answering peers. And that's shown by tests at the size of the real network,
not taken as given.

## What was wrong

This is as it was on 2026-12-28. (All that's below is on [threads of its
own](#the-threads) since.)

One thread, the chain thread, applies blocks and also does nearly all the
networking. While it does one thing it does nothing else. Only `HELLO`, `PING` and
the like are answered, by the reader and the timer.

How long applying a block keeps it, with 100 million outputs in the state
(CI, Linux x64, 2026-12-27):

| Block | Time |
|---|---|
| Full, ordinary payments | 1.2 to 2.2 s |
| The same, the state not in the OS's memory | 4.7 to 6.5 s |
| Full of spends, the most changes there can be | 17 to 18 s |
| Undoing one, for a reorg | 1.1 to 1.8 s; at the most, 15 s |

What follows from it:

- **Blocks spread slowly.** A node tells its peers of a block once it has applied
  it, so each hop between miners adds that time.
- **A reorg undoes all its blocks in one go.** 100 full blocks are minutes in
  which nothing is served. The most there can be, 1,008, is over half an hour
  for the undoing and the applying.
- **Packets are lost.** The queue holds 2,048; the rest are dropped.
- **Other things do the same:** a wallet reading the whole state, a fetched file
  synced to disk, pieces of the state put in as it's taken, choosing a block's
  transactions.

Our tests didn't show it, because they measure how long each part takes and
not what the rest of the node does meanwhile.

## The rules

**[proposed]** Every change to the node is held to these:

1. **One thread writes the chain,** and does nothing else. Blocks have to be
   applied in order, so more threads writing would gain nothing.
2. **A thread that answers peers never waits** for a disk sync, for the chain
   thread, or for a full queue. No step of its work takes over 5 ms.
3. **Whoever reads the state never holds up whoever writes it,** nor the other
   way round.
4. **No lock is held during work.** A short mutex, held to copy a few hundred
   bytes, is the only kind there is, as for the peer table.
5. **Every queue has a fixed size,** and one kind of work filling its queue never
   drops another's. Nor does one peer: the reader passes on no more than 20,000 messages
   a second of each (see [Reader](protocol.md#reader)).
6. **No heap after startup** on these paths, as now.

## The threads

**[proposed]**

```text
              ┌─ GET_* ──────────► serving thread ◄──► disk readers
UDP ─► reader ┼─ transactions ───► mempool thread
              └─ all else ───────► network thread ──► chain thread
                                                        │ writes the chain
                       wallet, files and miner threads ◄┘ (all read by views)
```

| Thread | Does | Never does |
|---|---|---|
| Reader | Receives, answers `HELLO` and `PING`, sorts packets into queues. As now | |
| Timer | Peers: introductions, pings, dialing. As now | |
| **Network** [built] | Headers, `TIP`s, fetching blocks, state, leaves and files, how fast to ask, passing on new blocks | Applies blocks, syncs files |
| **Serving** [built] | Sends what peers ask for | Reads what it sends from the disk |
| **Disk readers** (4) [built] | Read what serving asks for | |
| **Mempool** [built] | Checks, keeps and relays transactions | Waits for the chain thread |
| **Chain** [built] | Applies and undoes blocks; puts in the pieces of a state being taken, swaps it in, and frees what went | Talks to peers |
| **Wallet** [built] | Follows blocks, reads the state when restoring, writes the wallet's file, answers the prompt of the wallet, the state and the pool | Holds one version of the state for long |
| **Files** [built] | Writes our leaves, our follow rules, the index of held files and stamps; syncs and names fetched files; removes old ones | |
| **Miner** [built] | Chooses what its next block has, proves it, does its work | Holds the network thread up |

Most of them sleep nearly always. The point isn't to use more processors but
that none waits for another.

**[built] How the network and chain threads share the chain.** They don't: it's handed
over. The network thread has the chain's files, and gives them to the chain thread
with one thing to do: to apply a block or undo one, or its part in [taking a
state](protocol.md#state-download). It gets them back with what came of it. So there's
never a second writer, nor a lock. Meanwhile the network thread goes by what it knew of
the chain before: the last headers and their work.

**Two things wait, by design.** Beginning to take a state needs the chain's files, so it
waits for a block that's being applied. And while a state taken is swapped in, nothing may
be written to `sync.dat`, which the rest of the store is made from: so headers that come
then wait until it's done. Nothing else that peers ask for or send does, nor what's asked
at the prompt.

It writes three things itself, as it needn't wait for them to reach the disk: the
headers of a chain being synced ([`sync.dat`](protocol.md#chain-storage)), the leaves it
keeps, and the pieces of a file being fetched. Each is held to its hash, or its header,
as it's read again, so what a power cut takes is only fetched again.

**Its longest step** is checking a full block as the last of it comes: about 15 to
25 ms, nearly all of it hashing the block and checking its chain's proof. That's once a
block, and nobody who asks for anything waits for it. The largest part is the hash of
what the block spends and makes, which takes in one thing after another, as the proof
reads it: so it can't be divided, nor made side by side. In a block with nothing but
spends, the most there can be, that hash takes 2.9 times as long as in one of ordinary
payments.

### How the others read the chain while it's written

**[built]** (`src/views.rs`, `page_file`, `space_map`. The serving thread, the disk
readers, the mempool thread, the wallet thread and the miner use it.)

A page of `state.dat` or `blocks.dat` is never changed in place: a commit writes
new pages, and then a root record that says which are current. So whoever has a
root record can read that whole version, for as long as the pages it names
aren't used again. The one thing missing was to keep them from being.

**A view** is a root record a thread holds. LMDB, a widely used database, does the
same: one writer, any number of readers, and neither waits.

- **After each commit** the chain thread publishes the new root record, under a
  short mutex.
- **Each reading thread has one place** in a small fixed table (16), where it notes
  which commit it's reading.
- **Space freed by a commit is used again** only once no thread reads a version
  from before it.
- **That goes in rounds.** On a busy node there may never be a moment when nobody
  reads an older version, and waiting for one would let the file grow without end.
  So what's been freed so far waits only for whoever is reading now. Once they're
  done it can be used, and the next round begins with what was freed since.
- **In memory** that's two more bits for each 512 bytes of the file: 6.6 MB more
  for 13 GB, 13 MB in all. Nothing changes on disk. After a crash there are no
  readers, so the map on disk is right as it is.
- **A view held for long makes the file grow,** as nothing is freed meanwhile. So
  nobody holds one for long: each piece of work takes a new one. A wallet reading the
  whole state does so some at a time, and follows the blocks that come in between.

What it comes to, with 2 million outputs in the state, while full blocks are
applied one after another (`tests/store_bench.rs`, on a laptop, 2026-12-29):

| | |
|---|---|
| A full block, while nobody reads | 1.3 s, as before |
| A full block, while it's read | 1.3 to 1.7 s |
| Looking up an output meanwhile, half within | 33 µs |
| 999 of 1000 within | 0.06 to 0.11 ms |
| The longest of 200,000 | 4 to 35 ms |
| How much the file grew | nothing |

### How the others learn of a block

They're woken, and look. The wake says only "the chain moved". Each thread
remembers the last block it followed, and goes from there to the tip its view
has, undoing and following the blocks between, which are kept for a week. So a
wake that's lost or late does no harm, the chain thread never waits for anyone,
and a thread that was slow catches up the same way as one that just started.

**[built]** for the mempool thread, the miner and the wallet thread. (Nobody waits for
the last, so it isn't woken: it looks each second, and before it answers.)

### Passing a block on before it's applied

**[agreed, 2026-12-30] [built]** A node offers a block to its peers as soon as it has
been checked, but for what it does to the state, and serves it from memory. Bitcoin
does much the same (compact blocks, BIP 152).

**Its proof of work is checked first,** always. If it weren't, anyone could make up a
block for nothing, and each node would send its 2 MB on to others: an attack that the
network makes larger. What has been checked before a node offers a block:

1. **Its header's work,** at the target our chain has there, as its `TIP` comes: before
   any of the block is even asked for.
2. **That these are the header's bytes:** the header has the hash of all that the block
   spends and makes.
3. **Its chain's proof,** and that its header says rightly how far the chain comes.

What isn't known by then is whether what it spends is there, and so whether the state
after it is what its header says. A block that lies about that still cost its maker a
whole block's work. Every node refuses it when applying it, and passing it on is no
offence, as before. A node that finds one tells its peers of its real tip again.

- **As many as four** can be offered ahead of the state, each on the one before.
- **A block that's mined here** goes the same way: it's told of, and then applied.
- **On the way to another chain,** its tip is offered once our own blocks that aren't
  on it are undone, and all of its are here.
- **The node's own tip,** the one it mines on, moves only once the block is applied.

Measured (a laptop, 2 million outputs in the state, 241 peers): a full block is offered
0 to 7 ms after its last part has come, where it was 2.1 to 2.35 s
([load test](load-test.md#what-it-found)).

### A reorg

**[built]** Each block undone or applied is a commit, and is published, so readers go
along with it and freed space is used again. The network thread hands each over by
itself, and does all else between them and meanwhile. Peers are told of the new tip once
no more than four blocks are left to apply. Nothing is mined until all are, but the pool
goes on relaying. It goes on taking transactions in too, each held to the state there is
as it comes, and once more if the chain has moved on since.

### Serving

**[agreed]** What's served is a **resource**: a block, a whole file, or all of a
block's leaves; each batch of headers and piece of the state is one of
its own.

- **[built] Eight peers at a time for each resource,** not in all. With 256 peers
  after one new block, the first eight have it soon and pass it on, where all at once
  would all have it late. Different resources don't wait for each other.
- **[built, but within one peer] No rule by type.** What was added for leaves and
  files (waiting behind the chain's needs, smaller turns) is gone between peers. A
  peer's own asks for them still wait behind its others, as its downloader counts on
  the order.

**[proposed]**

- **One stream to a peer at a time,** since the peer sets the pace for its own
  connection. If what it asked for first has no place free, it's sent the next
  thing that has. **Today** it waits, in order, and transactions are a second stream.
- **[built] A peer with nothing left to ask gives up its place,** and is first in line
  if it asks for the same again within a second.
- **The downloader** takes a later part as a sign that an earlier ask was lost only
  within one resource, as resources may now come out of order.
- **[built] Memory:** eight blocks are held whole at once, 2 MB each, and 64 of the
  smaller things, about 110 KB each.

### Making the worst block faster

With the threads apart, a slow block no longer stops the server, but it still delays
the node's own tip. Of the 17 s the worst block took, 14 were one processor hashing. The
same went for every block of a reorg.

**[built] Side by side.** Four hashes that don't wait on one another take about as long
as two (`src/blake3.rs`), on x86-64 and ARM: a level of a leaf's tree at a time, and the
chunks of a page or a file. So hashing in the tree is 2.5 times as quick as it was, and a
page's checksum 1.7 times (x86-64, 2026-12-31). It's all on the thread it was on, and
there's no `unsafe` in it. RISC-V has no such instructions for certain, so there it's as
before.

**[built] Divided among threads.** Each changed leaf is read, changed, laid out and
hashed by itself, and only then do the nodes above need it: so that's done [ahead of the
update](protocol.md#state-tree), 512 leaves at a time, on up to eight threads. The chain
thread alone still writes, in the same order. The threads are the prover's
(`src/par.rs`), which every node now starts, and which sleep otherwise. If the miner or
another has them, the chain thread makes the leaves itself, as it did.

What it takes the chain thread to apply a full block, but for waiting on the disk (60
million outputs, a laptop with 6 cores, 2026-12-31):

| Block | Before both | Side by side | And divided |
|---|---|---|---|
| Payments of any age | 1.1 s | 0.9 s | 0.6 s |
| The worst, only spends | 10.1 s | 6.5 s | 3.5 s |
| Undoing the worst | 10.2 s | 6.5 s | 3.5 s |

On 4 hardware threads the worst takes 4.8 s. The node has 9 MB more memory, and nothing
asked of it waits longer. At 180 million outputs, CI measures it.

**What's left is mostly the disk.** The worst block writes 0.8 to 1.6 GB, however many
threads make it. While the disk keeps up, it's applied in 3.7 to 4.4 s in all. But when
such blocks follow at once, that laptop's SSD (95% full) at times fell from over 1 GB a
second to 150 MB or less. Then a block took 8 to 17 s, and undoing one 10 to 15 s, once
72 s. One thread asks the same of it over a longer time, and it fell less: a block took
7 to 8 s, undoing one 7 to 10 s. A program that only writes slowed it too. With the SSD
76% full, three such runs with eight threads had no slow block of these, and undoing was
slow once, in the third run. Blocks are 10 minutes apart, so this is for a reorg, or
catching up, over blocks that are nothing but spends.

A hard disk is another matter: worked out from the reads and writes, a full block
takes 44 to 89 s on one, and the worst 138 s. That's within the 10 minutes between
blocks, but a reorg of a day would take hours. See
[To decide](#to-decide).

**After 1,000 years of full blocks** there have been about 7,500 outputs for each of 180
million unspent, not 18 as now, so those are as much farther apart. The file is no bigger:
it goes by how many there are. But a leaf's outputs have more levels of the tree to
themselves, each a hash, so what the processor does takes up to three times as long. What
was spent lately lies close together however old the chain is, and most payments spend
that. At 180 million unspent, on that laptop (2027-01-01, `TABMINER_BENCH_EVER=7500`),
with the longest in brackets, and how long the chain thread itself was on a processor,
besides those that make leaves:

| Full block | 18 for each | 7,500 for each | The chain thread's own |
|---|---|---|---|
| Mostly recent outputs, as payments spend | 1.3 s (1.9) | 0.8 s (0.8) | 0.4 and 0.7 s |
| Outputs of any age, all as likely | 3.0 s (3.5) | 2.0 s (2.2) | 0.8 and 1.6 s |
| The worst, only spends | 35.5 s (37.7) | 36.5 s (95.5) | 6 and 21 s |
| Undoing the worst | 31 s | 50 s | 6 and 6 s |

(The disk took longer in the first run, so the last column compares the two best.)

**[agreed]** The worst may take this long. It spends some 260,000 outputs from all over the
state, all of whoever makes it, and is still applied well within the 10 minutes between
blocks; and meanwhile the node serves as ever. So no hashes are kept in the leaves for it.

## Showing that it works at scale

**[agreed]** The network is simulated by its messages. Peers are only UDP packets
to a node, so one program sends and answers the packets of all its peers, over real
sockets, to a real node. What it sends is a log: recorded from a real node, or made.
How is in [load testing](load-test.md).

### Run as a seed would be, at the network's capacity

**[agreed]** The node is the real program, with a state of 180 million outputs and
all 256 of its peers connected, as a seed or any well-connected node will be. There's
a log, or **driver**, for each kind of thing that goes on. Each runs at the rate the
network has when it's at its capacity, with a margin. Each can run alone, to find
what's to blame; the test is all of them at once.

**[proposed]** The rates. A node dials 16 others by default, so about one in 16 of
a well-connected node's 240 inbound peers gets any one thing from it: **15 copies**
sent of each block and each transaction.

| Driver | Does | Expected | Tested at |
|---|---|---|---|
| **Chain** | Gives the node new blocks, and asks it for them; headers and `TIP`s; other branches, for reorgs | A block of up to 2 MB every 10 minutes, sent on 15 times | Full blocks, sent on 24 times, a minute apart so a short run has several; reorgs of 1 to 3 blocks, and now and then of 10, 100 and 1,008 |
| **Mempool** | Sends transactions, tells of them, and asks for those the node tells of | 15 to 20 a second in, 300 out | **30 in, 450 out**; the pool full, and some replaced by fee |
| **Peers** | Peers come, go, vanish without a word, ask for peers; more want in than there's room for | One new connection every 10 s | One every 5 s; once a run, a third of all at once |
| **Files and leaves** | Gives the node each block's leaves and the files it follows; asks for them | Up to 1 MiB of stamps a block, sent on 15 times; a file of 1 MB now and then | 1 MiB for each block, sent on 24 times; three files of 1 to 20 MB at once |
| **Sync** | New nodes take the headers and the state from the node | One at a time: 8 GB each | Two at a time |
| **Operator** | Uses the prompt: `status`, `balance`, `send`, a wallet restored | Now and then | Always one of them going |
| **Abuse** | False parts, asks never finished, floods, garbage, false blocks and transactions | Little | [Hostile hosts](load-test.md#hostile-hosts) of nine kinds at once, on top of full blocks |

**The margin [agreed]** is about half as much again as expected: 15 to 20
transactions a second are expected, so 30 have to work. (Full blocks hold 28 a
second: 16,700 payments of one input and two outputs in 10 minutes.)

**Transactions are most of the load.** 300 a second of 6.4 KB is about 15 Mbit/s
going out, all the time, and 23 at the tested rate. Blocks, sent 15 times, are 0.4
Mbit/s on average, but come all at once: 24 Mbit/s for ten seconds. So a seed
needs an upload of about 50 Mbit/s.

**Three runs:**

1. **As expected,** for a day: everything within the limits [below](#what-passes).
2. **At the tested rates:** the same limits.
3. **Rising until it gives,** each driver alone and then together: not to pass, but
   to know where the limit is, what gives first, and that the node then slows or
   refuses, and recovers, and doesn't stop.

**What's measured:** how long each answer took, by driver, and that each was right.
A few peers ask for something small all the time: the longest any of them waits is
the node's **longest pause**.

**The node is also killed at random** and started again. At the end it must have the
log's best chain, with the state its header says, and be following it.

**The other way round,** a node with nothing syncs from the tool: the headers, the
state, and the blocks after, with some peers slow, some gone and some lying.

### How fast things spread

What one node adds is measured: from a block's last part arriving to its first
going out, and how soon each set of eight peers has it whole. How long a block
takes to cross a network of thousands follows from that, and is worked out from
it, not measured.

### What simulated peers can't show

- **That real nodes agree with each other.** The tool only knows what we taught it,
  so a mistake made in both wouldn't show. Three real nodes on one machine are a
  test of their own: see [three real nodes](#three-real-nodes).
- **What real routers, providers and clocks do.** For that, a public test network
  runs for weeks before launch, with the tool against some of its nodes.

### Full blocks without weeks of proving

A full block's proof takes hundreds of parts, more than a test can prove. So the node
is told not to check proofs, on the dev network only: see
[blocks without proofs](load-test.md#blocks-without-proofs). The full sync test keeps
real proofs.


### Three real nodes

**[built, 2027-01-01]** `tests/network.rs` runs three nodes of the dev network, each its
own process with its own wallet, used by its prompt. They mine and pay one another, and
what they send goes through the test, which loses a packet in a hundred.

- **Cut off:** each in turn from the other two. Both sides mine and pay, then meet again,
  and the one with less work undoes its blocks, at least three.
- **Killed:** ten times, at any moment, and started again.
- **At the end** they have the same tip and nothing waits in their pools. Each payment is
  in the same block for its sender and its receiver, or in none for both. The three wallets
  have every coin there is, to the unit. A new node takes the same chain from one of them,
  and nobody was banned.

A payment can be in no block only if its sender has undone blocks since it made it: what
it spent may have been made in one of them. Blocks aren't proven here; `tests/channels.rs`
has two nodes that prove theirs.

The first runs found a mistake in the wallet: a payment that was received and spent again
in blocks that were then undone stayed in its history, and was there twice once it was in a
block again. (The balance was right.)

### What passes

**[proposed]** A result over these fails the test:

| | At most |
|---|---|
| Longest any peer waits for something small, during any block or reorg | 50 ms, 250 ms on CI's shared machines |
| Downloads from the node, while it applies a block | no more than 20% slower than while idle |
| From a block's last part arriving to offering it on | 50 ms |
| A new 2 MB block whole at the first eight peers, on a 100 Mbit/s upload | 2 s |
| Applying a full block of payments, 180 million outputs, on an SSD | 3 s |
| Applying the worst block, the same | well under the 10 minutes between blocks |
| Memory, over a day at full blocks | no growth after the first hour |
| Disk, over the same | no growth beyond the state's own |
| Transactions or files lost, peers wrongly banned | none |

The limits are goals, not measurements. The first run of each test says which
hold.

### When they run

| | Size | When |
|---|---|---|
| All drivers against a node, at the tested rates | 2 million outputs, a few minutes | every push |
| The same | 180 million outputs, 3 GB of memory, ten minutes | every night |
| A node syncing from the tool | 2 million; 180 million | every push; every night |
| Three real nodes | about a minute and a half | every push |
| Nodes that run on, a full block every few seconds ([the long run](protocol.md#the-dev-network-for-trying-the-node-at-scale)) | 2.5 million outputs; 10 million | 5 minutes, every push; 5 hours, every week |
| The same for a day | as large as there's room for | before each release |

Ten minutes a night and not an hour, as each payment sent has to be signed first: 18,000
of them for ten minutes. CI keeps the signatures for the nights after.

## Order of work

**[agreed, 2026-12-28]** The features come first ([policies](policies.md) are the
last), then this, so that it's measured with all of them in.

**[proposed]** Tests first, and the node works after every step.

1. **[built, for these] [Load testing](load-test.md),** first of blocks and
   transactions, run against today's node. It has to fail: that shows it sees the
   problem, and gives numbers to compare with. The other drivers follow, one at a time.
2. **[built] Views** in the page file, with its tests of power cuts, and new ones of
   reading while it's written.
3. **[built] The serving thread** and its disk readers: see
   [what it does](protocol.md#serving-threads). While full blocks are applied, the
   longest wait for a payment asked for fell from 2.05 s to 36 to 45 ms. (A payment
   *sent to* the node still waited for the chain thread, until step 5.)
4. **[built, after step 5] The network and chain threads parted,** and blocks
   [passed on before they're applied](#passing-a-block-on-before-its-applied): within
   10 ms of having all of one, where it was over 2 s.
5. **[built, before step 4] The mempool thread:** see
   [what it does](protocol.md#mempool-thread). While full blocks are applied, 99 of
   100 payments are passed on within 0.25 s, as when no block is, where it was 1.6 s.
   With it, a full pool makes room without moving what it holds: 0.035 ms for each
   payment put in a full 128 MiB, where it was 24 ms half the time and 61 ms at the
   most (a laptop, 2026-12-30).
6. What the network thread [still does](#the-threads) that's another's, in four parts:
   1. **[built] The miner chooses what its blocks have,** on its own thread: see
      [Mining](protocol.md#choosing-what-a-block-has).
   2. **[built] The files thread:** see
      [what it does](protocol.md#files-thread).
   3. **[built] The wallet thread:** see
      [what it does](protocol.md#wallet-thread).
   4. **[built] The pieces of a state being taken** put in by the chain thread, which
      swaps the state in too, and frees what went: see
      [State download](protocol.md#state-download). While one is taken on a slow disk
      (20 ms a sync), half of what's asked at the prompt is answered within 0.2 ms,
      where it was 100 ms (a laptop, 2026-12-30).
7. **Hashing in parallel,** in two parts, as [above](#making-the-worst-block-faster):
   1. **[built] Side by side** on one processor.
   2. **[built] Divided among threads,** the leaves a block changes.
8. **The nightly runs at 180 million outputs, and the three real nodes,** in two parts:
   1. **[built] Full blocks on a large state,** every night: see
      [what it found](load-test.md#what-it-found).
   2. **[built] [Three real nodes](#three-real-nodes),** on every push.
9. **The public test network.**

## To decide

1. **The rates and the limits above.** They say what "a working server at capacity"
   means here.
2. **The least hardware a node is meant for.** Recommended: an SSD. On a hard disk
   it would run, but a long reorg or falling behind would take hours.
3. **Where the public test network runs, and who pays.** Not needed until step 9.
